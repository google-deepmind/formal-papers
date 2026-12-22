module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Analysis.Normed.Algebra.Basic
public import TauCeti.Analysis.Normed.Algebra.BCH.Local
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
public import TauCeti.Geometry.Lie.Exponential.BCH.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.RepresentationTheory.Lie.Ado.CharacteristicZero

/-!
# Homogeneous Baker--Campbell--Hausdorff Series and Global Lie-Group Exponential Law

This module develops the homogeneous Baker--Campbell--Hausdorff (BCH) Lie polynomials via the
Darboux recurrence on real Lie algebras, proves local convergence via Ado's theorem, and proves
`lieExp u * lieExp v = lieExp (LieAlgebra.bch u v)` on any finite-dimensional smooth real Lie group
whenever `LieAlgebra.BCHConverges u v` holds.

## Main declarations

- `LieAlgebra.bchBracketCoeff`, `LieAlgebra.bchTerm`: Darboux recurrence, `bchTerm_two`,
  `bchTerm_three`, `bchTerm_smul`, `LieHom.map_bchTerm`, `bchTerm_eq_zero_of_lie_eq_zero`,
  `bchTerm_eq_zero_of_step_two`.
- `LieAlgebra.BCHConverges`, `LieAlgebra.bch`, `LieAlgebra.bchRay`: convergence predicate, sum,
  radial series, and homomorphism naturality.
- `NormedSpace.eventually_bch_eq_log_exp_mul_exp`, `LieAlgebra.eventually_bchConverges`,
  `LieAlgebra.analyticAt_bch_comp_zero`: local convergence and real-analyticity via Ado's theorem.
- `LieAlgebra.BCHConverges.analyticOnNhd_map_bchRay`,
  `LieAlgebra.BCHConverges.integral_exp_neg_ad_bchRay_deriv`,
  `LieAlgebra.BCHConverges.continuousOn_bchRay_Icc`: Darboux integral ODE and Abel continuity.
- `LieAlgebra.BCHConverges.lieExp_mul_lieExp_eq_bch`,
  `LieIntegration.eventually_lieLog_lieExp_eq_bch`, `LieIntegration.lieLocalBCH_eq_bch`,
  `LieIntegration.bch_heisenberg_eq`, `LieAlgebra.exists_not_bchConverges_matrix_fin_two`.

## References

* Mohamed Elhamdadi, Bryce Virgin, *Classifying Leibniz racks*, arXiv:2610.35534 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Function Manifold Set
open scoped ContDiff ENNReal Manifold NNReal Topology

/-! ### 1. Darboux Recurrence and Homogeneous BCH Polynomials -/

namespace LieAlgebra
section Algebraic
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
/-- Iterated Cauchy-convolution coefficients `C_m(H)_n` for `(ad_{Z(t)})^m (Z'(t))`. -/
def bchBracketCoeff (H : ℕ → L) : ℕ → ℕ → L
  | 0, n => ((n + 1 : ℕ) : ℝ) • H (n + 1)
  | m + 1, n => ∑ k ∈ Finset.Icc 1 n, ⁅H k, bchBracketCoeff H m (n - k)⁆
/-- Recursive unfolding of `LieAlgebra.bchBracketCoeff`. -/
theorem bchBracketCoeff_def (H : ℕ → L) (m n : ℕ) :
    bchBracketCoeff H m n = match m with
      | 0 => ((n + 1 : ℕ) : ℝ) • H (n + 1)
      | m' + 1 => ∑ k ∈ Finset.Icc 1 n, ⁅H k, bchBracketCoeff H m' (n - k)⁆ := by
  cases m <;> rw [bchBracketCoeff]
@[simp, grind =] theorem bchBracketCoeff_zero (H : ℕ → L) (n : ℕ) :
    bchBracketCoeff H 0 n = ((n + 1 : ℕ) : ℝ) • H (n + 1) := by rw [bchBracketCoeff]
@[simp, grind =] theorem bchBracketCoeff_succ (H : ℕ → L) (m n : ℕ) :
    bchBracketCoeff H (m + 1) n = ∑ k ∈ Finset.Icc 1 n, ⁅H k, bchBracketCoeff H m (n - k)⁆ := by
  rw [bchBracketCoeff]
/-- `bchBracketCoeff H m n` vanishes whenever `n < m`. -/
theorem bchBracketCoeff_eq_zero_of_lt (H : ℕ → L) {m n : ℕ} (hnm : n < m) :
    bchBracketCoeff H m n = 0 := by
  induction m generalizing n with
  | zero => exact absurd hnm (Nat.not_lt_zero n)
  | succ m ih =>
    rw [bchBracketCoeff_succ]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [ih (by omega), lie_zero]
/-- For `m ≥ 1`, `bchBracketCoeff H m d` depends only on `H k` with `1 ≤ k ≤ d`. -/
theorem bchBracketCoeff_congr {H₁ H₂ : ℕ → L} {m d : ℕ} (hm : 1 ≤ m)
    (hH : ∀ k, 1 ≤ k → k ≤ d → H₁ k = H₂ k) :
    bchBracketCoeff H₁ m d = bchBracketCoeff H₂ m d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [bchBracketCoeff_succ, bchBracketCoeff_succ]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [hH k hk.1 hk.2]; rcases m with _ | m
    · simp only [bchBracketCoeff_zero]; rw [hH (d - k + 1) (by omega) (by omega)]
    · rw [ih (by omega) fun j hj1 hj2 ↦ hH j hj1 (by omega)]
private def bchPrefix (u v : L) : ℕ → ℕ → L
  | 0 => fun _ ↦ 0
  | 1 => fun k ↦ if k = 1 then u + v else 0
  | n + 2 =>
    let prev := bchPrefix u v (n + 1)
    Function.update prev (n + 2) <| ((n + 2 : ℕ) : ℝ)⁻¹ •
      (((-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((LieAlgebra.ad ℝ L v) ^ (n + 1)) u -
        ∑ m ∈ Finset.Icc 1 (n + 1),
          ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • bchBracketCoeff prev m (n + 1))
private lemma bchPrefix_eq_of_le (u v : L) {k N : ℕ} (hkN : k ≤ N) :
    bchPrefix u v N k = bchPrefix u v k k := by
  induction N with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkN; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hkN with rfl | hlt; · rfl
    rcases N with _ | N
    · obtain rfl : k = 0 := by omega
      rfl
    · simp only [bchPrefix, Function.update_of_ne (by omega : k ≠ N + 2)]; exact ih (by omega)
/-- The homogeneous degree-`n` Baker--Campbell--Hausdorff Lie polynomial `H_n(u, v)`. -/
def bchTerm (n : ℕ) (u v : L) : L := bchPrefix u v n n
@[simp, grind =] theorem bchTerm_zero (u v : L) : bchTerm 0 u v = 0 := by rw [bchTerm, bchPrefix]
@[simp, grind =] theorem bchTerm_one (u v : L) : bchTerm 1 u v = u + v := by
  simp [bchTerm, bchPrefix]
/-- Explicit Darboux recurrence for `bchTerm (n + 2) u v`. -/
theorem bchTerm_succ_succ (n : ℕ) (u v : L) :
    bchTerm (n + 2) u v = ((n + 2 : ℕ) : ℝ)⁻¹ •
      (((-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((LieAlgebra.ad ℝ L v) ^ (n + 1)) u -
        ∑ m ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
          bchBracketCoeff (fun k ↦ bchTerm k u v) m (n + 1)) := by
  simp only [bchTerm, bchPrefix, Function.update_self]; congr 2
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [bchBracketCoeff_congr (Finset.mem_Icc.mp hm).1 fun k _ hk ↦ bchPrefix_eq_of_le u v hk]
/-- Complete case-split characterization of `LieAlgebra.bchTerm`. -/
theorem bchTerm_def (n : ℕ) (u v : L) :
    bchTerm n u v = match n with
      | 0 => 0
      | 1 => u + v
      | m + 2 => ((m + 2 : ℕ) : ℝ)⁻¹ •
          (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) • ((LieAlgebra.ad ℝ L v) ^ (m + 1)) u -
            ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
              bchBracketCoeff (fun k ↦ bchTerm k u v) j (m + 1)) := by
  rcases n with _ | _ | m; · exact bchTerm_zero u v
  · exact bchTerm_one u v
  · exact bchTerm_succ_succ m u v
/-- Degree-2 homogeneous BCH term: `H_2(u, v) = (1/2) • ⁅u, v⁆`. -/
theorem bchTerm_two (u v : L) : bchTerm 2 u v = (2⁻¹ : ℝ) • ⁅u, v⁆ := by
  rw [bchTerm_succ_succ 0]; have hsum : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, LieAlgebra.ad_apply,
    hsum, Finset.sum_singleton, bchBracketCoeff_succ, bchBracketCoeff_zero, Nat.sub_self,
    one_smul, lie_self, smul_zero, sub_zero, neg_one_smul, ← lie_skew v u, neg_neg, Nat.cast_ofNat]
/-- Degree-3 homogeneous BCH term: `H_3(u, v) = (1/12) • (⁅u, ⁅u, v⁆⁆ + ⁅v, ⁅v, u⁆⁆)`. -/
theorem bchTerm_three (u v : L) :
    bchTerm 3 u v = (12⁻¹ : ℝ) • (⁅u, ⁅u, v⁆⁆ + ⁅v, ⁅v, u⁆⁆) := by
  rw [bchTerm_succ_succ 1]
  have hIcc2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := rfl
  have hIcc1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := rfl
  have hc22 : bchBracketCoeff (fun k ↦ bchTerm k u v) 2 2 = 0 := by
    rw [bchBracketCoeff_succ, hIcc2, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, Nat.sub_self, Nat.reduceAdd, bchBracketCoeff_succ, hIcc1, hIcc0,
      Finset.sum_singleton, Finset.sum_empty, bchBracketCoeff_zero, Nat.cast_one, one_smul,
      bchTerm_one, lie_self, lie_zero, add_zero]
  have hc12 : bchBracketCoeff (fun k ↦ bchTerm k u v) 1 2 =
      (2⁻¹ : ℝ) • (⁅u, ⁅u, v⁆⁆ - ⁅v, ⁅v, u⁆⁆) := by
    rw [bchBracketCoeff_succ, hIcc2, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, Nat.sub_self, Nat.reduceAdd, bchBracketCoeff_zero, bchTerm_one,
      bchTerm_two, Nat.cast_ofNat, Nat.cast_one, one_smul, lie_smul, smul_smul]
    rw [show ⁅(2⁻¹ : ℝ) • ⁅u, v⁆, u + v⁆ = -(2⁻¹ : ℝ) • ⁅u + v, ⁅u, v⁆⁆ by
      rw [← lie_skew, lie_smul, neg_smul], add_lie,
      show ⁅v, ⁅u, v⁆⁆ = -⁅v, ⁅v, u⁆⁆ by rw [← lie_skew u v, lie_neg]]; module
  rw [hIcc2, Finset.sum_pair (by decide), hc22, hc12,
    show ((LieAlgebra.ad ℝ L v) ^ 2) u = ⁅v, ⁅v, u⁆⁆ by simp [sq]]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
    smul_zero, add_zero]; module
private lemma bchBracketCoeff_scale {H₁ H₂ : ℕ → L} (t : ℝ) {m d : ℕ} (hm : 1 ≤ m)
    (hH : ∀ k, 1 ≤ k → k ≤ d → H₁ k = t ^ k • H₂ k) :
    bchBracketCoeff H₁ m d = t ^ (d + 1) • bchBracketCoeff H₂ m d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [bchBracketCoeff_succ, bchBracketCoeff_succ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [hH k hk.1 hk.2]; rcases m with _ | m
    · simp only [bchBracketCoeff_zero]
      rw [hH (d - k + 1) (by omega) (by omega), smul_lie, lie_smul, lie_smul, lie_smul,
        smul_comm ((d - k + 1 : ℕ) : ℝ), smul_smul, ← pow_add,
        show k + (d - k + 1) = d + 1 by omega, smul_comm]
    · rw [ih (by omega) fun j hj1 hj2 ↦ hH j hj1 (by omega), smul_lie, lie_smul, smul_smul,
        ← pow_add, show k + (d - k + 1) = d + 1 by omega]
private lemma ad_smul_pow_apply (t : ℝ) (n : ℕ) (u v : L) :
    ((LieAlgebra.ad ℝ L (t • v)) ^ n) (t • u) = t ^ (n + 1) • ((LieAlgebra.ad ℝ L v) ^ n) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((LieAlgebra.ad ℝ L (t • v)) ^ (n + 1)) (t • u) =
        ⁅t • v, ((LieAlgebra.ad ℝ L (t • v)) ^ n) (t • u)⁆ := by
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    have h2 : ((LieAlgebra.ad ℝ L v) ^ (n + 1)) u = ⁅v, ((LieAlgebra.ad ℝ L v) ^ n) u⁆ := by
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    rw [h1, h2, ih, smul_lie, lie_smul, smul_smul]; congr 1; ring
/-- Homogeneous scaling of degree `n`: `H_n(t • u, t • v) = t^n • H_n(u, v)`. -/
theorem bchTerm_smul (t : ℝ) (n : ℕ) (u v : L) :
    bchTerm n (t • u) (t • v) = t ^ n • bchTerm n u v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m; · simp
    · simp [smul_add]
    · rw [bchTerm_succ_succ, bchTerm_succ_succ, ad_smul_pow_apply]
      have hsum : ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
            bchBracketCoeff (fun k ↦ bchTerm k (t • u) (t • v)) j (m + 1) =
          t ^ (m + 2) • ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
            bchBracketCoeff (fun k ↦ bchTerm k u v) j (m + 1) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [bchBracketCoeff_scale t (Finset.mem_Icc.mp hj).1 fun k _ hk ↦ ih k (by omega),
          smul_comm]
      rw [hsum, smul_comm (((-1 : ℝ) ^ (m + 1)) / _), show m + 1 + 1 = m + 2 from rfl,
        ← smul_sub, smul_comm ((m + 2 : ℕ) : ℝ)⁻¹]
private lemma bchTerm_eq_zero_of_ad_two {u v : L} (huv : ⁅u, ⁅u, v⁆⁆ = 0)
    (hvu : ⁅v, ⁅u, v⁆⁆ = 0) {n : ℕ} (hn : 3 ≤ n) : bchTerm n u v = 0 := by
  have had_step : ∀ k : ℕ, ((LieAlgebra.ad ℝ L v) ^ (k + 2)) u = 0 := fun k ↦ by
    induction k with
    | zero =>
      rw [sq, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew v u,
        lie_neg, hvu, neg_zero]
    | succ k ihk =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ', mul_apply_eq_comp, ihk, map_zero]
  have h12 : ⁅bchTerm 1 u v, bchTerm 2 u v⁆ = 0 := by
    rw [bchTerm_one, bchTerm_two, lie_smul, add_lie, huv, hvu, add_zero, smul_zero]
  have h21 : ⁅bchTerm 2 u v, bchTerm 1 u v⁆ = 0 := by rw [← lie_skew _ _, h12, neg_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := Nat.exists_eq_add_of_le' hn
    have hcoeff : ∀ j d, 1 ≤ j → d ≤ m + 2 →
        bchBracketCoeff (fun k ↦ bchTerm k u v) j d = 0 := by
      intro j; induction j with
      | zero => intro _ hj; omega
      | succ j ihj =>
        intro d _ hd; rw [bchBracketCoeff_succ]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk; rcases j with _ | j
        · simp only [bchBracketCoeff_zero, lie_smul]
          by_cases hk3 : 3 ≤ k
          · rw [ih k (by omega) hk3, zero_lie, smul_zero]
          · by_cases hdk3 : 3 ≤ d - k + 1
            · rw [ih (d - k + 1) (by omega) hdk3, lie_zero, smul_zero]
            · set m' := d - k + 1
              have hk12 : k = 1 ∨ k = 2 := by omega
              have hm12 : m' = 1 ∨ m' = 2 := by omega
              rcases hk12 with rfl | rfl <;> rcases hm12 with hm' | hm' <;>
                rw [hm'] <;> simp [-bchTerm_one, h12, h21]
        · rw [ihj (d - k) (by omega) (by omega), lie_zero]
    rw [bchTerm_succ_succ (m + 1), had_step m, smul_zero, Finset.sum_eq_zero fun j hj ↦ by
      rw [hcoeff j (m + 2) (Finset.mem_Icc.mp hj).1 le_rfl, smul_zero], sub_zero, smul_zero]
/-- If `⁅u, v⁆ = 0`, all homogeneous BCH terms of degree `n ≥ 2` vanish. -/
theorem bchTerm_eq_zero_of_lie_eq_zero {u v : L} (h : ⁅u, v⁆ = 0) {n : ℕ} (hn : 2 ≤ n) :
    bchTerm n u v = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn3; · rw [bchTerm_two, h, smul_zero]
  exact bchTerm_eq_zero_of_ad_two (by rw [h, lie_zero]) (by rw [h, lie_zero]) hn3
@[simp, grind =] theorem bchTerm_zero_left (n : ℕ) (v : L) :
    bchTerm n 0 v = if n = 1 then v else 0 := by
  rcases n with _ | _ | m; · simp
  · simp
  · split_ifs with h; · omega
    exact bchTerm_eq_zero_of_lie_eq_zero (zero_lie v) (by omega)
@[simp, grind =] theorem bchTerm_zero_right (n : ℕ) (u : L) :
    bchTerm n u 0 = if n = 1 then u else 0 := by
  rcases n with _ | _ | m; · simp
  · simp
  · split_ifs with h; · omega
    exact bchTerm_eq_zero_of_lie_eq_zero (lie_zero u) (by omega)
/-- In any two-step nilpotent real Lie algebra, all BCH terms of degree `n ≥ 3` vanish. -/
theorem bchTerm_eq_zero_of_step_two (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (u v : L) {n : ℕ}
    (hn : 3 ≤ n) : bchTerm n u v = 0 :=
  bchTerm_eq_zero_of_ad_two (h2 u u v) (h2 v u v) hn
end Algebraic
end LieAlgebra
section LieHomNaturality
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
private lemma map_bchBracketCoeff_lieHom (f : L →ₗ⁅ℝ⁆ L') {H : ℕ → L} {H' : ℕ → L'}
    {m d : ℕ} (hm : 1 ≤ m) (hf : ∀ k, 1 ≤ k → k ≤ d → f (H k) = H' k) :
    f (LieAlgebra.bchBracketCoeff H m d) = LieAlgebra.bchBracketCoeff H' m d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [LieAlgebra.bchBracketCoeff_succ, LieAlgebra.bchBracketCoeff_succ, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [f.map_lie, hf k hk.1 hk.2]; rcases m with _ | m
    · simp only [LieAlgebra.bchBracketCoeff_zero]
      rw [map_smul, hf (d - k + 1) (by omega) (by omega)]
    · rw [ih (by omega) fun j hj1 hj2 ↦ hf j hj1 (by omega)]
private lemma map_ad_pow_lieHom (f : L →ₗ⁅ℝ⁆ L') (n : ℕ) (u v : L) :
    f (((LieAlgebra.ad ℝ L v) ^ n) u) = ((LieAlgebra.ad ℝ L' (f v)) ^ n) (f u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
      f.map_lie, ih, LieAlgebra.ad_apply]
/-- Every real Lie algebra homomorphism preserves every homogeneous BCH Lie polynomial. -/
theorem LieHom.map_bchTerm (f : L →ₗ⁅ℝ⁆ L') (n : ℕ) (u v : L) :
    f (LieAlgebra.bchTerm n u v) = LieAlgebra.bchTerm n (f u) (f v) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m; · simp
    · simp
    · rw [LieAlgebra.bchTerm_succ_succ, LieAlgebra.bchTerm_succ_succ, map_smul, map_sub,
        map_smul, map_ad_pow_lieHom, map_sum]
      congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_smul, map_bchBracketCoeff_lieHom f (Finset.mem_Icc.mp hj).1 fun k _ hk ↦
        ih k (by omega)]
/-- Every real Lie algebra isomorphism preserves every homogeneous BCH Lie polynomial. -/
@[simp] theorem LieEquiv.map_bchTerm (e : L ≃ₗ⁅ℝ⁆ L') (n : ℕ) (u v : L) :
    e (LieAlgebra.bchTerm n u v) = LieAlgebra.bchTerm n (e u) (e v) :=
  e.toLieHom.map_bchTerm n u v
end LieHomNaturality

/-! ### 2. Topological Convergence, Sum, Ray, and Homomorphism Naturality -/

namespace LieAlgebra
section Topological
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
/-- Convergence predicate for the homogeneous Baker--Campbell--Hausdorff series at `(u, v)`. -/
def BCHConverges (u v : L) : Prop := Summable fun n ↦ bchTerm n u v
/-- Definitional unfolding of `LieAlgebra.BCHConverges`. -/
theorem bchConverges_def (u v : L) : BCHConverges u v = Summable fun n ↦ bchTerm n u v := by
  rw [BCHConverges]
@[grind =] theorem bchConverges_iff {u v : L} :
    BCHConverges u v ↔ Summable fun n ↦ bchTerm n u v := by rw [BCHConverges]
/-- The Baker--Campbell--Hausdorff sum `∑' n, bchTerm n u v` in `L`. -/
def bch (u v : L) : L := ∑' n, bchTerm n u v
/-- Definitional unfolding of `LieAlgebra.bch`. -/
theorem bch_def (u v : L) : bch u v = ∑' n, bchTerm n u v := by rw [bch]
/-- The radial Baker--Campbell--Hausdorff curve `t ↦ ∑' n, t ^ n • bchTerm n u v`. -/
def bchRay (u v : L) (t : ℝ) : L := ∑' n, t ^ n • bchTerm n u v
/-- Definitional unfolding of `LieAlgebra.bchRay`. -/
theorem bchRay_def (u v : L) (t : ℝ) : bchRay u v t = ∑' n, t ^ n • bchTerm n u v := by
  rw [bchRay]
/-- By homogeneity, `bchRay u v t` agrees with `bch (t • u) (t • v)`. -/
theorem bchRay_eq_bch_smul (u v : L) (t : ℝ) : bchRay u v t = bch (t • u) (t • v) := by
  simp only [bchRay_def, bch_def, bchTerm_smul]
@[simp, grind =] theorem bchRay_one (u v : L) : bchRay u v 1 = bch u v := by
  simp [bchRay_def, bch_def]
/-- If `⁅u, v⁆ = 0`, the BCH series has finite support `{1}` and hence converges. -/
theorem bchConverges_of_lie_eq_zero {u v : L} (h : ⁅u, v⁆ = 0) : BCHConverges u v := by
  rw [bchConverges_iff]; refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
  rw [Finset.mem_singleton] at hn; rcases n with _ | _ | m; · exact bchTerm_zero u v
  · exact absurd rfl hn
  · exact bchTerm_eq_zero_of_lie_eq_zero h (by omega)
@[simp] theorem bchConverges_zero_left (v : L) : BCHConverges 0 v :=
  bchConverges_of_lie_eq_zero (zero_lie v)
@[simp] theorem bchConverges_zero_right (u : L) : BCHConverges u 0 :=
  bchConverges_of_lie_eq_zero (lie_zero u)
/-- If `⁅u, v⁆ = 0`, the BCH sum equals `u + v`. -/
theorem bch_of_lie_eq_zero {u v : L} (h : ⁅u, v⁆ = 0) : bch u v = u + v := by
  rw [bch_def, tsum_eq_single 1]; · exact bchTerm_one u v
  intro n hn; rcases n with _ | _ | m; · exact bchTerm_zero u v
  · exact absurd rfl hn
  · exact bchTerm_eq_zero_of_lie_eq_zero h (by omega)
@[simp, grind =] theorem bch_zero_left (v : L) : bch 0 v = v := by
  rw [bch_of_lie_eq_zero (zero_lie v), zero_add]
@[simp, grind =] theorem bch_zero_right (u : L) : bch u 0 = u := by
  rw [bch_of_lie_eq_zero (lie_zero u), add_zero]
@[simp, grind =] theorem bchRay_zero (u v : L) : bchRay u v 0 = 0 := by
  rw [bchRay_eq_bch_smul, zero_smul, zero_smul, bch_zero_left]
/-- In any two-step nilpotent topological real Lie algebra, `BCHConverges u v` holds globally. -/
theorem bchConverges_of_step_two (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0)
    (u v : L) : BCHConverges u v := by
  rw [bchConverges_iff]; refine summable_of_ne_finset_zero (s := {1, 2}) fun n hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases n with _ | _ | _ | m; · exact bchTerm_zero u v
  · exact absurd rfl hn.1
  · exact absurd rfl hn.2
  · exact bchTerm_eq_zero_of_step_two h2 u v (by omega)
/-- In any two-step nilpotent topological real Lie algebra,
`bch u v = u + v + (1/2) • ⁅u, v⁆`. -/
theorem bch_eq_of_step_two (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0)
    (u v : L) : bch u v = u + v + (2⁻¹ : ℝ) • ⁅u, v⁆ := by
  rw [bch_def, tsum_eq_sum (s := {1, 2})]
  · rw [Finset.sum_pair (by decide), bchTerm_one, bchTerm_two]
  · intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases n with _ | _ | _ | m; · exact bchTerm_zero u v
    · exact absurd rfl hn.1
    · exact absurd rfl hn.2
    · exact bchTerm_eq_zero_of_step_two h2 u v (by omega)
end Topological
section HomNaturality
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
  [LieRing L'] [LieAlgebra ℝ L'] [TopologicalSpace L']
/-- A continuous Lie algebra homomorphism preserves BCH convergence. -/
theorem BCHConverges.map_lieHom {u v : L} (h : BCHConverges u v) (f : L →ₗ⁅ℝ⁆ L')
    (hf : Continuous f) : BCHConverges (f u) (f v) := by
  rw [bchConverges_iff] at h ⊢
  exact (h.hasSum.map f hf).summable.congr fun n ↦ f.map_bchTerm n u v
variable [IsTopologicalAddGroup L'] [ContinuousSMul ℝ L']
/-- Under the module topology on `L`, every Lie algebra homomorphism preserves BCH convergence. -/
theorem BCHConverges.map_lieHom_of_isModuleTopology [IsModuleTopology ℝ L]
    {u v : L} (h : BCHConverges u v) (f : L →ₗ⁅ℝ⁆ L') : BCHConverges (f u) (f v) :=
  h.map_lieHom f (IsModuleTopology.continuous_of_linearMap f.toLinearMap)
/-- On finite-dimensional Hausdorff `L`, every Lie homomorphism preserves BCH convergence. -/
theorem BCHConverges.map_lieHom_of_finiteDimensional [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L] {u v : L} (h : BCHConverges u v)
    (f : L →ₗ⁅ℝ⁆ L') : BCHConverges (f u) (f v) :=
  h.map_lieHom f f.toLinearMap.continuous_of_finiteDimensional
end HomNaturality
end LieAlgebra

section HomNaturalityMapBch
open LieAlgebra
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
  [LieRing L'] [LieAlgebra ℝ L'] [TopologicalSpace L']
/-- A continuous Lie algebra homomorphism into a Hausdorff Lie algebra commutes with `bch`. -/
theorem LieHom.map_bch [T2Space L'] (f : L →ₗ⁅ℝ⁆ L') (hf : Continuous f)
    {u v : L} (h : BCHConverges u v) : f (bch u v) = bch (f u) (f v) := by
  rw [bchConverges_iff] at h
  rw [bch_def, bch_def,
    ((h.hasSum.map f hf).congr_fun fun n ↦ (f.map_bchTerm n u v).symm).tsum_eq]
variable [IsTopologicalAddGroup L'] [ContinuousSMul ℝ L']
/-- Under the module topology on `L`, every Lie homomorphism into `L'` commutes with `bch`. -/
theorem LieHom.map_bch_of_isModuleTopology [IsModuleTopology ℝ L] [T2Space L']
    (f : L →ₗ⁅ℝ⁆ L') {u v : L} (h : BCHConverges u v) : f (bch u v) = bch (f u) (f v) :=
  f.map_bch (IsModuleTopology.continuous_of_linearMap f.toLinearMap) h
/-- On finite-dimensional Hausdorff `L`, every Lie homomorphism into `L'` commutes with `bch`. -/
theorem LieHom.map_bch_of_finiteDimensional [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [T2Space L'] [FiniteDimensional ℝ L] (f : L →ₗ⁅ℝ⁆ L')
    {u v : L} (h : BCHConverges u v) : f (bch u v) = bch (f u) (f v) :=
  f.map_bch f.toLinearMap.continuous_of_finiteDimensional h
/-- Any Lie isomorphism between finite-dimensional Hausdorff Lie algebras commutes with `bch`. -/
@[simp] theorem LieEquiv.map_bch_of_finiteDimensional [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [T2Space L'] [FiniteDimensional ℝ L] [FiniteDimensional ℝ L']
    (e : L ≃ₗ⁅ℝ⁆ L') (u v : L) : e (bch u v) = bch (e u) (e v) := by
  by_cases h : BCHConverges u v; · exact e.toLieHom.map_bch_of_finiteDimensional h
  have h' : ¬ BCHConverges (e u) (e v) := fun he ↦ h <| by
    simpa using he.map_lieHom_of_finiteDimensional e.symm.toLieHom
  rw [bchConverges_iff] at h h'
  rw [bch_def, bch_def, tsum_eq_zero_of_not_summable h, map_zero, tsum_eq_zero_of_not_summable h']
end HomNaturalityMapBch

/-! ### 3. Complete Normed Algebras, Darboux Series Fubini, and Local Ado Convergence -/

namespace LieIntegration
private def seriesOfSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ → E) :
    FormalMultilinearSeries ℝ ℝ E := fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
@[simp] private lemma seriesOfSeq_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (n : ℕ) : (seriesOfSeq a).coeff n = a n := by
  rw [FormalMultilinearSeries.coeff]; simp [seriesOfSeq]
private lemma seriesOfSeq_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (n : ℕ) (t : ℝ) : seriesOfSeq a n (fun _ ↦ t) = t ^ n • a n := by
  simp [seriesOfSeq]
private lemma norm_seriesOfSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (n : ℕ) : ‖seriesOfSeq a n‖ = ‖a n‖ := ContinuousMultilinearMap.norm_mkPiRing (a n)
private lemma enorm_real_lt_coe_iff {t : ℝ} {r : ℝ≥0} : ‖t‖ₑ < (r : ℝ≥0∞) ↔ |t| < r := by
  rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
private lemma enorm_real_lt_one_iff {t : ℝ} : ‖t‖ₑ < 1 ↔ |t| < 1 := by
  simpa using enorm_real_lt_coe_iff (t := t) (r := 1)
private lemma exp_neg_mul_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  let _ : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel, NormedSpace.exp_zero]
private lemma summable_norm_pow_smul_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ ℝ E) {r' : ℝ≥0} (hr' : (r' : ℝ≥0∞) < p.radius) {t : ℝ}
    (ht : |t| ≤ r') : Summable fun k ↦ ‖t ^ k • p.coeff k‖ := by
  refine (p.summable_norm_mul_pow hr').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have hle : ‖p.coeff k‖ ≤ ‖p k‖ := by
    rw [FormalMultilinearSeries.coeff]; exact ((p k).le_opNorm (fun _ ↦ (1 : ℝ))).trans_eq (by simp)
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht k) hle
    (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
private lemma hasFPowerSeriesOnBall_deriv_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {p : FormalMultilinearSeries ℝ ℝ E} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 r) {t : ℝ} (ht : ‖t‖ₑ < r) :
    (Summable fun k ↦ ‖t ^ k • p.coeff k‖) ∧ HasSum (fun k ↦ t ^ k • p.coeff k) (f t) ∧
      (Summable fun j ↦ ‖t ^ j • (((j + 1 : ℕ) : ℝ) • p.coeff (j + 1))‖) ∧
      HasSum (fun j ↦ t ^ j • (((j + 1 : ℕ) : ℝ) • p.coeff (j + 1))) (deriv f t) := by
  obtain ⟨r', htr'_enorm, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have htr' : |t| ≤ r' := (enorm_real_lt_coe_iff.mp htr'_enorm).le
  have hteball : t ∈ Metric.eball (0 : ℝ) r := by rwa [Metric.mem_eball, edist_zero_right]
  have hz_sum : HasSum (fun k ↦ t ^ k • p.coeff k) (f t) := by
    simpa only [zero_add, p.apply_eq_pow_smul_coeff] using hp.hasSum hteball
  have hfderiv := hp.fderiv
  let ev1 : (ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E 1
  have hdz_sum : HasSum (fun j ↦ t ^ j • (((j + 1 : ℕ) : ℝ) • p.coeff (j + 1))) (deriv f t) := by
    have hdf := (hfderiv.hasSum hteball).map ev1 ev1.continuous
    have hd_at := (hp.analyticAt_of_mem hteball).differentiableAt.hasDerivAt
    have hev_eq : ev1 (fderiv ℝ f t) = deriv f t := by
      change (fderiv ℝ f t) 1 = deriv f t
      rw [hd_at.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [zero_add, hev_eq] at hdf
    simpa only [ev1, Function.comp_def, ContinuousLinearMap.apply_apply,
      p.derivSeries.apply_eq_pow_smul_coeff, FunLike.coe_smul, Pi.smul_apply,
      p.derivSeries_coeff_one, Nat.cast_smul_eq_nsmul ℝ] using hdf
  have hdz_norm : Summable fun j ↦ ‖t ^ j • (((j + 1 : ℕ) : ℝ) • p.coeff (j + 1))‖ := by
    refine (summable_norm_pow_smul_coeff p.derivSeries (hr'.trans_le hfderiv.r_le) htr'
      ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [norm_smul (t ^ j), norm_smul (t ^ j)]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show ((j + 1 : ℕ) : ℝ) • p.coeff (j + 1) = p.derivSeries.coeff j 1 by
      rw [p.derivSeries_coeff_one, Nat.cast_smul_eq_nsmul ℝ]]
    simpa using (p.derivSeries.coeff j).le_opNorm 1
  exact ⟨summable_norm_pow_smul_coeff p (hr'.trans_le hp.r_le) htr', hz_sum, hdz_norm, hdz_sum⟩
private theorem hasSum_tsum_comm_of_summable_norm {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (F : ℕ → ℕ → E) (hrow : ∀ m, Summable fun n ↦ ‖F m n‖)
    (htot : Summable fun m ↦ ∑' n, ‖F m n‖) :
    HasSum (fun n ↦ ∑' m, F m n) (∑' m, ∑' n, F m n) := by
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖ :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖)
      fun _ ↦ norm_nonneg _).2 ⟨hrow, htot⟩
  have hprod : Summable (Function.uncurry F) := (hprod_norm.congr fun ⟨_, _⟩ ↦ rfl).of_norm
  have hcol : HasSum (fun n ↦ ∑' m, F m n) (∑' n, ∑' m, F m n) := by
    simpa only [Function.uncurry, Prod.swap_prod_mk] using hprod.prod_symm.prod.hasSum
  rwa [Summable.tsum_comm hprod] at hcol
private lemma hasSum_commutator_series_raw {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {a b : ℕ → A} (ha0 : a 0 = 0) (t : ℝ)
    (ha : Summable fun k ↦ ‖t ^ k • a k‖) (hb : Summable fun j ↦ ‖t ^ j • b j‖) :
    let commTerm := fun n ↦ t ^ n • ∑ k ∈ Finset.Icc 1 n, (a k * b (n - k) - b (n - k) * a k)
    HasSum commTerm ((∑' k, t ^ k • a k) * (∑' j, t ^ j • b j) -
        (∑' j, t ^ j • b j) * (∑' k, t ^ k • a k)) ∧ (Summable fun n ↦ ‖commTerm n‖) ∧
      (∑' n, ‖commTerm n‖) ≤ (2 * ∑' k, ‖t ^ k • a k‖) * (∑' j, ‖t ^ j • b j‖) := by
  let fa : ℕ → A := fun k ↦ t ^ k • a k; let fb : ℕ → A := fun j ↦ t ^ j • b j
  have hcomm_eq : ∀ n k, k ≤ n →
      t ^ n • (a k * b (n - k) - b (n - k) * a k) = fa k * fb (n - k) - fb (n - k) * fa k := by
    intro n k hk; have hexp : k + (n - k) = n := by omega
    simp only [fa, fb, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      ← pow_add, hexp, add_comm (n - k) k]
  have hmul1 := hasSum_sum_range_mul_of_summable_norm (f := fa) (g := fb) ha hb
  have hmul2 := hasSum_sum_range_mul_of_summable_norm (f := fb) (g := fa) hb ha
  have hterm : ∀ n, t ^ n • ∑ k ∈ Finset.Icc 1 n, (a k * b (n - k) - b (n - k) * a k) =
      (∑ k ∈ Finset.range (n + 1), fa k * fb (n - k)) -
        (∑ j ∈ Finset.range (n + 1), fb j * fa (n - j)) := by
    intro n; have hrefl := Finset.sum_range_reflect (fun k ↦ fb k * fa (n - k)) (n + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hrefl' : ∑ j ∈ Finset.range (n + 1), fb j * fa (n - j) =
        ∑ k ∈ Finset.range (n + 1), fb (n - k) * fa k := by
      rw [← hrefl]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [show n - (n - k) = k by omega]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrefl', ← Finset.sum_sub_distrib, Finset.smul_sum, hrange, Finset.sum_insert (by simp),
      show fa 0 * fb (n - 0) - fb (n - 0) * fa 0 = 0 by simp [fa, ha0], zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ hcomm_eq n k (Finset.mem_Icc.mp hk).2
  have hscal := hasSum_sum_range_mul_of_summable_norm
    (show Summable fun k ↦ ‖(‖fa k‖ : ℝ)‖ by simpa using ha)
    (show Summable fun j ↦ ‖(‖fb j‖ : ℝ)‖ by simpa using hb)
  have hle : ∀ n, ‖t ^ n • ∑ k ∈ Finset.Icc 1 n, (a k * b (n - k) - b (n - k) * a k)‖ ≤
      2 * ∑ k ∈ Finset.range (n + 1), ‖fa k‖ * ‖fb (n - k)‖ := by
    intro n; rw [Finset.smul_sum]; refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun k hk ↦
      Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hk).2])
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    rw [hcomm_eq n k (Finset.mem_Icc.mp hk).2]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
      (by ring))
  have hsum_norm := (hscal.summable.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hbound := (hsum_norm.tsum_le_tsum hle (hscal.summable.mul_left 2)).trans_eq <| by
    rw [tsum_mul_left, hscal.tsum_eq, ← mul_assoc]
  exact ⟨(hmul1.sub hmul2).congr_fun hterm, hsum_norm, hbound⟩
private lemma hasSum_fubini_oneSubExpNegDivSelf {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (B : ℕ → ℕ → A) (z w : A) (α β : ℝ)
    (hsupp : ∀ m n, n < m → B m n = 0)
    (hrow : ∀ m, HasSum (B m) (((TauCeti.Lie.continuousCommutator ℝ z) ^ m) w))
    (hrow_norm : ∀ m, Summable fun n ↦ ‖B m n‖)
    (hrow_bound : ∀ m, (∑' n, ‖B m n‖) ≤ α ^ m * β) :
    HasSum (fun n ↦ B 0 n + ∑ m ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • B m n)
      (oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ z) w) := by
  have hF_norm : ∀ m, Summable fun n ↦ ‖((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • B m n‖ :=
    fun m ↦ ((hrow_norm m).mul_left _).congr fun _ ↦ (norm_smul _ _).symm
  have htsum_norm : Summable fun m ↦ ∑' n, ‖((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • B m n‖ := by
    refine ((Real.summable_pow_div_factorial α).mul_right β).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hcoef : ‖(-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)‖ ≤ (m.factorial : ℝ)⁻¹ := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast, one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
    calc _ = ‖(-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)‖ * ∑' n, ‖B m n‖ := by
          simp_rw [norm_smul]; exact tsum_mul_left
      _ ≤ (m.factorial : ℝ)⁻¹ * (α ^ m * β) :=
        mul_le_mul hcoef (hrow_bound m) (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = (α ^ m / (m.factorial : ℝ)) * β := by rw [div_eq_inv_mul, mul_assoc]
  have hhas_col := hasSum_tsum_comm_of_summable_norm
    (fun m n ↦ ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • B m n) hF_norm htsum_norm
  have hsum_m_first : (∑' m, ∑' n, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • B m n) =
      oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ z) w := by
    have heval := ((summable_oneSubExpNegDivSelf (𝕂 := ℝ)
      (TauCeti.Lie.continuousCommutator ℝ z)).hasSum.map
        (ContinuousLinearMap.apply ℝ A w) (ContinuousLinearMap.apply ℝ A w).continuous).tsum_eq
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at heval
    rw [oneSubExpNegDivSelf_eq_tsum, ← heval]; refine tsum_congr fun m ↦ ?_
    rw [((hrow m).const_smul ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))).tsum_eq]
    rw [show (-TauCeti.Lie.continuousCommutator ℝ z) ^ m =
      ((-1 : ℝ) ^ m) • (TauCeti.Lie.continuousCommutator ℝ z) ^ m by
        rw [← neg_one_smul ℝ (TauCeti.Lie.continuousCommutator ℝ z), smul_pow]]
    simp only [smul_smul, FunLike.coe_smul, Pi.smul_apply, div_eq_inv_mul]
  rw [hsum_m_first] at hhas_col; refine hhas_col.congr_fun fun n ↦ ?_
  rw [tsum_eq_sum (s := insert 0 (Finset.Icc 1 n)) fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_Icc, not_or, not_and_or] at hm
    rw [hsupp m n (by omega), smul_zero], Finset.sum_insert (by simp)]; simp
section LogExpRay
attribute [local instance] TauCeti.normedAlgebraRatOfReal
private lemma eventually_darboux_log_exp_ray {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x y : A) :
    let z : ℝ → A := fun t ↦ NormedSpace.log (NormedSpace.exp (t • x) * NormedSpace.exp (t • y))
    ∀ᶠ t : ℝ in 𝓝 0,
      oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (z t)) (deriv z t) =
        NormedSpace.exp (-(t • TauCeti.Lie.continuousCommutator ℝ y)) x + y := by
  intro z
  have hprod_ana : AnalyticAt ℝ
      (fun t : ℝ ↦ NormedSpace.exp (t • x) * NormedSpace.exp (t • y)) 0 :=
    ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const)).mul
      ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const))
  have h01 : NormedSpace.exp ((0 : ℝ) • x) * NormedSpace.exp ((0 : ℝ) • y) = 1 := by simp
  have hz_ana : AnalyticAt ℝ z 0 := by
    change AnalyticAt ℝ
      (NormedSpace.log ∘ fun t ↦ NormedSpace.exp (t • x) * NormedSpace.exp (t • y)) 0
    exact (NormedSpace.analyticAt_log_one ℝ A).comp_of_eq hprod_ana h01
  have htend_prod : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • x) * NormedSpace.exp (t • y))
      (𝓝 0) (𝓝 1) := h01 ▸ hprod_ana.continuousAt.tendsto
  have hcancel : ∀ a b u : A, NormedSpace.exp (-b) * NormedSpace.exp (-a) *
      (NormedSpace.exp a * u) = NormedSpace.exp (-b) * u := fun a b u ↦ by
    calc _ = NormedSpace.exp (-b) * (NormedSpace.exp (-a) * NormedSpace.exp a) * u := by
          noncomm_ring
      _ = _ := by rw [exp_neg_mul_exp, mul_one]
  filter_upwards [hz_ana.eventually_analyticAt,
    (htend_prod.eventually (NormedSpace.eventually_exp_log A)).eventually_nhds] with t hzt heqz
  have heq_fn : (fun s ↦ NormedSpace.exp (s • x) * NormedSpace.exp (s • y)) =ᶠ[𝓝 t]
      fun s ↦ NormedSpace.exp (z s) := EventuallyEq.symm heqz
  have hderiv_lhs : HasDerivAt (fun s ↦ NormedSpace.exp (z s))
      (NormedSpace.exp (z t) * TauCeti.Lie.banachDexpFactor (z t) (deriv z t)) t := by
    have hf := ((NormedSpace.exp_analytic (𝕂 := ℝ) (z t)).differentiableAt.hasFDerivAt
      ).comp_hasDerivAt t hzt.differentiableAt.hasDerivAt
    rwa [TauCeti.Lie.fderiv_exp_eq_exp_mul_banachDexpFactor, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply'] at hf
  have heq_deriv := (hderiv_lhs.congr_of_eventuallyEq heq_fn).unique
    ((hasDerivAt_exp_smul_const' x t).mul (hasDerivAt_exp_smul_const' y t))
  have hmul_left := congrArg
    (fun u : A ↦ NormedSpace.exp (-(t • y)) * NormedSpace.exp (-(t • x)) * u) heq_deriv
  have hzt_eq : NormedSpace.exp (z t) = NormedSpace.exp (t • x) * NormedSpace.exp (t • y) :=
    mem_of_mem_nhds heqz
  rw [hzt_eq] at hmul_left
  have hlhs : NormedSpace.exp (-(t • y)) * NormedSpace.exp (-(t • x)) *
      ((NormedSpace.exp (t • x) * NormedSpace.exp (t • y)) *
        TauCeti.Lie.banachDexpFactor (z t) (deriv z t)) =
      oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (z t)) (deriv z t) := by
    rw [mul_assoc (NormedSpace.exp (t • x)), hcancel, ← mul_assoc, exp_neg_mul_exp, one_mul,
      TauCeti.Lie.banachDexpFactor_eq_oneSubExpNegDivSelf]
  have hrhs : NormedSpace.exp (-(t • y)) * NormedSpace.exp (-(t • x)) *
      (x * NormedSpace.exp (t • x) * NormedSpace.exp (t • y) +
        NormedSpace.exp (t • x) * (y * NormedSpace.exp (t • y))) =
      NormedSpace.exp (-(t • TauCeti.Lie.continuousCommutator ℝ y)) x + y := by
    rw [((Commute.refl x).smul_right t).exp_right, ((Commute.refl y).smul_right t).exp_right,
      mul_add, mul_assoc (NormedSpace.exp (t • x)), hcancel, hcancel,
      ← mul_assoc (NormedSpace.exp (-(t • y))), ← mul_assoc (NormedSpace.exp (-(t • y))),
      exp_neg_mul_exp, one_mul, ← map_smul, ← map_neg,
      TauCeti.Lie.exp_continuousCommutator_apply, neg_neg]
  rwa [hlhs, hrhs] at hmul_left
end LogExpRay
section AssociativeLieBridge
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
private lemma hasSum_bchBracketCoeff_series {a : ℕ → A} (ha0 : a 0 = 0) (t : ℝ)
    (ha : Summable fun k ↦ ‖t ^ k • a k‖)
    (hda : Summable fun j ↦ ‖t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))‖) (m : ℕ) :
    HasSum (fun n ↦ t ^ n • LieAlgebra.bchBracketCoeff a m n)
        (((TauCeti.Lie.continuousCommutator ℝ (∑' k, t ^ k • a k)) ^ m)
          (∑' j, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1)))) ∧
      (Summable fun n ↦ ‖t ^ n • LieAlgebra.bchBracketCoeff a m n‖) ∧
      (∑' n, ‖t ^ n • LieAlgebra.bchBracketCoeff a m n‖) ≤
        (2 * ∑' k, ‖t ^ k • a k‖) ^ m * (∑' j, ‖t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))‖) := by
  induction m with
  | zero =>
    simp only [LieAlgebra.bchBracketCoeff_zero, pow_zero, one_apply_eq_self, one_mul]
    exact ⟨hda.of_norm.hasSum, hda, le_rfl⟩
  | succ m ih =>
    obtain ⟨hhas_m, hsum_m, hbound_m⟩ := ih
    obtain ⟨hhas_c, hsum_c, hbound_c⟩ := hasSum_commutator_series_raw ha0 t ha hsum_m
    simp only [LieAlgebra.bchBracketCoeff_succ, LieRing.of_associative_ring_bracket]
    refine ⟨?_, hsum_c, ?_⟩
    · rw [hhas_m.tsum_eq] at hhas_c
      rwa [show (∑' k, t ^ k • a k) * ((TauCeti.Lie.continuousCommutator ℝ (∑' k, t ^ k • a k)) ^ m)
            (∑' j, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))) -
          ((TauCeti.Lie.continuousCommutator ℝ (∑' k, t ^ k • a k)) ^ m)
            (∑' j, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))) * (∑' k, t ^ k • a k) =
          ((TauCeti.Lie.continuousCommutator ℝ (∑' k, t ^ k • a k)) ^ (m + 1))
            (∑' j, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))) by
        rw [pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]] at hhas_c
    · exact (hbound_c.trans (mul_le_mul_of_nonneg_left hbound_m
        (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ norm_nonneg _)))).trans_eq (by ring)
private theorem hasSum_oneSubExpNegDivSelf_commutator_raw {a : ℕ → A} (ha0 : a 0 = 0) (t : ℝ)
    (ha : Summable fun k ↦ ‖t ^ k • a k‖)
    (hda : Summable fun j ↦ ‖t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))‖) :
    HasSum (fun n ↦ t ^ n • (((n + 1 : ℕ) : ℝ) • a (n + 1) +
        ∑ m ∈ Finset.Icc 1 n,
          ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • LieAlgebra.bchBracketCoeff a m n))
      (oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (∑' k, t ^ k • a k))
        (∑' j, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1)))) :=
  (hasSum_fubini_oneSubExpNegDivSelf (fun m n ↦ t ^ n • LieAlgebra.bchBracketCoeff a m n)
    (∑' k, t ^ k • a k) (∑' j, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1)))
    (2 * ∑' k, ‖t ^ k • a k‖) (∑' j, ‖t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1))‖)
    (fun m n hnm ↦ by rw [LieAlgebra.bchBracketCoeff_eq_zero_of_lt a hnm, smul_zero])
    (fun m ↦ (hasSum_bchBracketCoeff_series ha0 t ha hda m).1)
    (fun m ↦ (hasSum_bchBracketCoeff_series ha0 t ha hda m).2.1)
    (fun m ↦ (hasSum_bchBracketCoeff_series ha0 t ha hda m).2.2)).congr_fun fun n ↦ by
      simp only [LieAlgebra.bchBracketCoeff_zero, smul_add, Finset.smul_sum, smul_comm (t ^ n)]
private lemma hasSum_exp_neg_commutator_add (x y : A) (t : ℝ) :
    HasSum (fun n : ℕ ↦ if n = 0 then x + y
        else t ^ n • (((-1 : ℝ) ^ n / (n.factorial : ℝ)) • ((LieAlgebra.ad ℝ A y) ^ n) x))
      (NormedSpace.exp (-(t • TauCeti.Lie.continuousCommutator ℝ y)) x + y) := by
  let T : A →L[ℝ] A := -(t • TauCeti.Lie.continuousCommutator ℝ y)
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial⁻¹ : ℝ) • T ^ n) x) (NormedSpace.exp T x) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      NormedSpace.expSeries_apply_eq'] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
        (ContinuousLinearMap.apply ℝ A x) (ContinuousLinearMap.apply ℝ A x).continuous
  refine (hexp.add (hasSum_ite_eq 0 y)).congr_fun fun n ↦ ?_
  rcases n with _ | n; · simp [T]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero,
    FunLike.coe_smul, Pi.smul_apply]
  have hpow : ∀ k : ℕ, (T ^ k) x = (-t) ^ k • ((LieAlgebra.ad ℝ A y) ^ k) x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (T ^ (k + 1)) x = T ((T ^ k) x) := by rw [pow_succ', mul_apply_eq_comp]
      have h2 : ((LieAlgebra.ad ℝ A y) ^ (k + 1)) x = ⁅y, ((LieAlgebra.ad ℝ A y) ^ k) x⁆ := by
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      rw [h1, h2, ih, map_smul]
      simp only [T, neg_apply, FunLike.coe_smul, Pi.smul_apply,
        TauCeti.Lie.continuousCommutator_apply, LieRing.of_associative_ring_bracket, pow_succ']
      ring_nf; module
  rw [hpow (n + 1), smul_smul, smul_smul]; congr 1; rw [neg_eq_neg_one_mul t, mul_pow]; ring
private lemma coeff_eq_bchTerm_of_hasFPowerSeriesAt_log_exp_ray (x y : A)
    {p : FormalMultilinearSeries ℝ ℝ A}
    (hp : HasFPowerSeriesAt
      (fun t : ℝ ↦ NormedSpace.log (NormedSpace.exp (t • x) * NormedSpace.exp (t • y))) p 0) :
    ∀ n : ℕ, p.coeff n = LieAlgebra.bchTerm n x y := by
  let z : ℝ → A := fun t ↦ NormedSpace.log (NormedSpace.exp (t • x) * NormedSpace.exp (t • y))
  obtain ⟨r, hr⟩ := hp
  obtain ⟨r', hr'0_enorm, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have hr'0 : 0 < (r' : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp hr'0_enorm
  have ha0 : p.coeff 0 = 0 := by simpa using hr.coeff_zero 1
  let lhsCoeff : ℕ → A := fun n ↦ ((n + 1 : ℕ) : ℝ) • p.coeff (n + 1) +
    ∑ m ∈ Finset.Icc 1 n,
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • LieAlgebra.bchBracketCoeff p.coeff m n
  let rhsCoeff : ℕ → A := fun n ↦ if n = 0 then x + y
    else ((-1 : ℝ) ^ n / (n.factorial : ℝ)) • ((LieAlgebra.ad ℝ A y) ^ n) x
  have hlhs_series : HasFPowerSeriesAt
      (fun t : ℝ ↦ oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (z t)) (deriv z t))
      (seriesOfSeq lhsCoeff) 0 := by
    rw [hasFPowerSeriesAt_iff]; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr'0] with t ht
    rw [zero_add]; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    obtain ⟨hz_norm, hz_sum, hdz_norm, hdz_sum⟩ :=
      hasFPowerSeriesOnBall_deriv_data hr ((enorm_real_lt_coe_iff.mpr ht).trans hr')
    have hfub := hasSum_oneSubExpNegDivSelf_commutator_raw ha0 t hz_norm hdz_norm
    rw [hz_sum.tsum_eq, hdz_sum.tsum_eq] at hfub
    simpa only [seriesOfSeq_coeff, lhsCoeff] using hfub
  have hrhs_series : HasFPowerSeriesAt
      (fun t : ℝ ↦ NormedSpace.exp (-(t • TauCeti.Lie.continuousCommutator ℝ y)) x + y)
      (seriesOfSeq rhsCoeff) 0 := by
    rw [hasFPowerSeriesAt_iff]; refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [zero_add]; exact (hasSum_exp_neg_commutator_add x y t).congr_fun fun n ↦ by
      rcases n with _ | n <;> simp [rhsCoeff]
  have heq_series := hlhs_series.eq_formalMultilinearSeries_of_eventually hrhs_series
    (eventually_darboux_log_exp_ray x y)
  have heq_coeff : ∀ n, lhsCoeff n = rhsCoeff n := fun n ↦ by
    simpa only [seriesOfSeq_coeff] using congrArg (fun s ↦ s.coeff n) heq_series
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m; · exact ha0
    · simpa [lhsCoeff, rhsCoeff] using heq_coeff 0
    · have hm1 := heq_coeff (m + 1)
      simp only [lhsCoeff, rhsCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hm1
      rw [show p.coeff (m + 2) = ((m + 2 : ℕ) : ℝ)⁻¹ • (((m + 2 : ℕ) : ℝ) • p.coeff (m + 2)) by
        rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul],
        eq_sub_of_add_eq hm1, LieAlgebra.bchTerm_succ_succ]
      congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [LieAlgebra.bchBracketCoeff_congr (Finset.mem_Icc.mp hj).1 fun k _ hk ↦ ih k (by omega)]
private theorem oneSubExpNegDivSelf_commutator_bchRay_deriv {x y : A}
    (h : LieAlgebra.BCHConverges x y) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (LieAlgebra.bchRay x y t))
        (deriv (LieAlgebra.bchRay x y) t) =
      NormedSpace.exp (-(t • TauCeti.Lie.continuousCommutator ℝ y)) x + y := by
  let a : ℕ → A := fun n ↦ LieAlgebra.bchTerm n x y
  let p := seriesOfSeq a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have ht0 : Tendsto (fun n ↦ ‖p n‖ * (1 : ℝ≥0) ^ n) atTop (𝓝 0) := by
      simpa [p, norm_seriesOfSeq, Function.comp_def, a] using
        tendsto_norm_zero.comp (LieAlgebra.bchConverges_iff.mp h).tendsto_atTop_zero
    simpa using p.le_radius_of_tendsto ht0
  have hp_ball : HasFPowerSeriesOnBall (LieAlgebra.bchRay x y) p 0 1 :=
    ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun s _ ↦ by
      simp [LieAlgebra.bchRay_def, p, FormalMultilinearSeries.sum, a]
  obtain ⟨hz_norm, _, hdz_norm, hdz_sum⟩ :=
    hasFPowerSeriesOnBall_deriv_data hp_ball (enorm_real_lt_one_iff.mpr (abs_lt.mpr ht))
  simp only [p, seriesOfSeq_coeff] at hz_norm hdz_norm hdz_sum
  have ha0 : a 0 = 0 := LieAlgebra.bchTerm_zero x y
  have hfub := hasSum_oneSubExpNegDivSelf_commutator_raw ha0 t hz_norm hdz_norm
  have hray_eq : (∑' k, t ^ k • a k) = LieAlgebra.bchRay x y t := (LieAlgebra.bchRay_def x y t).symm
  rw [hray_eq, hdz_sum.tsum_eq] at hfub
  refine hfub.unique ((hasSum_exp_neg_commutator_add x y t).congr_fun fun n ↦ ?_)
  rcases n with _ | m; · simp [a]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, a]
  congr 1; rw [LieAlgebra.bchTerm_succ_succ m x y, smul_smul,
    mul_inv_cancel₀ (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0), one_smul, sub_add_cancel]
end AssociativeLieBridge
end LieIntegration
section BanachAlgebraPublic
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal
namespace NormedSpace
variable (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
private theorem eventually_hasSum_bchTerm_log_exp_mul_exp :
    ∀ᶠ p : A × A in 𝓝 (0, 0),
      (Summable fun n ↦ ‖LieAlgebra.bchTerm n p.1 p.2‖) ∧
        HasSum (fun n ↦ LieAlgebra.bchTerm n p.1 p.2) (log (exp p.1 * exp p.2)) := by
  obtain ⟨pf, rf, hpf⟩ := analyticAt_localBCH_representative A ℝ
  have h0eq : ((0, 0) : A × A) = 0 := rfl
  filter_upwards [Metric.eball_mem_nhds (0 : A × A) hpf.r_pos] with p hp
  have hp_norm : ‖p‖ₑ < rf := by simpa [Metric.mem_eball, edist_zero_right] using hp
  obtain ⟨s, hs_lt, hs_rf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp_norm
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hs_lt)
  have hden_pos : 0 < ‖p‖ + 1 := by positivity
  have hray : HasFPowerSeriesAt (fun t : ℝ ↦ log (exp (t • p.1) * exp (t • p.2)))
      (LieIntegration.seriesOfSeq fun n ↦ pf n (fun _ ↦ p)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hs_pos hden_pos)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht_eball : t • p ∈ Metric.eball (0 : A × A) rf := by
      rw [Metric.mem_eball, edist_zero_right]
      have hlt_s : ‖t • p‖ < (s : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)).trans_lt
          ((lt_div_iff₀ hden_pos).mp ht)
      exact (by rwa [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] : ‖t • p‖ₑ < s).trans hs_rf
    have hsum := hpf.hasSum ht_eball; rw [h0eq, zero_add] at hsum
    simpa only [zero_add, Prod.smul_fst, Prod.smul_snd, LieIntegration.seriesOfSeq_coeff,
      (pf _).map_smul_univ (fun _ ↦ t) (fun _ ↦ p), Finset.prod_const, Finset.card_fin] using hsum
  have hcoeff := LieIntegration.coeff_eq_bchTerm_of_hasFPowerSeriesAt_log_exp_ray
    p.1 p.2 hray
  simp only [LieIntegration.seriesOfSeq_coeff] at hcoeff
  have hs := hpf.hasSum hp; rw [h0eq, zero_add] at hs
  refine ⟨(pf.summable_norm_mul_pow (hs_rf.trans_le hpf.r_le)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_, by simpa only [hcoeff] using hs⟩
  rw [← hcoeff n]; have hp_le_s : ‖p‖ ≤ (s : ℝ) := by exact_mod_cast hs_lt.le
  exact ((pf n).le_opNorm _).trans ((by simp : ‖pf n‖ * ∏ _ : Fin n, ‖p‖ ≤ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p) hp_le_s n) (norm_nonneg _)))
/-- In any complete normed real algebra `A`, `LieAlgebra.BCHConverges` holds near `(0, 0)`. -/
theorem eventually_bchConverges :
    ∀ᶠ p : A × A in 𝓝 (0, 0), LieAlgebra.BCHConverges p.1 p.2 :=
  (eventually_hasSum_bchTerm_log_exp_mul_exp A).mono fun _ hp ↦
    LieAlgebra.bchConverges_iff.mpr hp.2.summable
/-- In any complete normed real algebra `A`, `bch x y = log (exp x * exp y)` near `(0, 0)`. -/
theorem eventually_bch_eq_log_exp_mul_exp :
    ∀ᶠ p : A × A in 𝓝 (0, 0), LieAlgebra.bch p.1 p.2 = log (exp p.1 * exp p.2) :=
  (eventually_hasSum_bchTerm_log_exp_mul_exp A).mono fun _ hp ↦ by
    rw [LieAlgebra.bch_def, hp.2.tsum_eq]
end NormedSpace
namespace LieIntegration
private def endFinToCLMLieEquiv (d : ℕ) :
    Module.End ℝ (Fin d → ℝ) ≃ₗ⁅ℝ⁆ ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  { LinearMap.toContinuousLinearMap with map_lie' := fun {_ _} ↦ by ext v; rfl }
private theorem exists_ado_clm_embedding (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] :
    ∃ (d : ℕ) (Φ : L →ₗ⁅ℝ⁆ ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
      (ψ : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →ₗ[ℝ] L),
      Function.Injective Φ ∧ ∀ x : L, ψ (Φ x) = x := by
  obtain ⟨V, _, _, _, ρ, hρ⟩ := TauCeti.adoCharZero ℝ L
  let d := Module.finrank ℝ V; let eV : V ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ V).equivFun
  let Φ : L →ₗ⁅ℝ⁆ ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
    (endFinToCLMLieEquiv d).toLieHom.comp (eV.lieConj.toLieHom.comp ρ)
  have hΦ_inj : Function.Injective Φ :=
    (endFinToCLMLieEquiv d).injective.comp (eV.lieConj.injective.comp hρ)
  obtain ⟨ψ, hψ⟩ := Φ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΦ_inj)
  exact ⟨d, Φ, ψ, hΦ_inj, fun x ↦ LinearMap.congr_fun hψ x⟩
end LieIntegration
end BanachAlgebraPublic
namespace LieAlgebra
section AdoConsequences
/-- **Local convergence of the BCH series via Ado's theorem** on finite-dimensional `L`. -/
theorem eventually_bchConverges {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] : ∀ᶠ p : L × L in 𝓝 (0, 0), BCHConverges p.1 p.2 := by
  obtain ⟨d, Φ, ψ, _, hψ⟩ := LieIntegration.exists_ado_clm_embedding L
  let A := (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ A := LieAlgebra.ofAssociativeAlgebra
  have hΦ_cont : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  have htend : Tendsto (fun p : L × L ↦ (Φ p.1, Φ p.2)) (𝓝 (0, 0)) (𝓝 ((0, 0) : A × A)) := by
    simpa using ((hΦ_cont.comp continuous_fst).prodMk (hΦ_cont.comp continuous_snd)).tendsto (0, 0)
  filter_upwards [htend.eventually (NormedSpace.eventually_bchConverges A)] with p hp
  rw [bchConverges_iff] at hp ⊢
  refine (hp.hasSum.map ψ ψ.continuous_of_finiteDimensional).summable.congr fun n ↦ ?_
  change ψ (bchTerm n (Φ p.1) (Φ p.2)) = bchTerm n p.1 p.2; rw [← Φ.map_bchTerm, hψ]
/-- In any normed vector space coordinates `e : L ≃ₗ[ℝ] F`, `bch` is real-analytic at `(0, 0)`. -/
theorem analyticAt_bch_comp_zero {L F : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : L ≃ₗ[ℝ] F) :
    AnalyticAt ℝ (fun q : F × F ↦ e (bch (e.symm q.1) (e.symm q.2))) (0, 0) := by
  have _ : FiniteDimensional ℝ F := Module.Finite.equiv e
  obtain ⟨d, Φ, ψ, _, hψ⟩ := LieIntegration.exists_ado_clm_embedding L
  let A := (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)
  let _ : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  let Φlin : F →ₗ[ℝ] A :=
    let _ : LieRing A := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℝ A := LieAlgebra.ofAssociativeAlgebra
    Φ.toLinearMap.comp e.symm.toLinearMap
  let ΦF : F →L[ℝ] A := Φlin.toContinuousLinearMap
  let ψF : A →L[ℝ] F := (e.toLinearMap.comp ψ).toContinuousLinearMap
  have hpair : AnalyticAt ℝ (fun q : F × F ↦ (ΦF q.1, ΦF q.2)) (0, 0) :=
    ((ΦF.analyticAt 0).comp_of_eq analyticAt_fst rfl).prod
      ((ΦF.analyticAt 0).comp_of_eq analyticAt_snd rfl)
  have hmodel : AnalyticAt ℝ
      (fun q : F × F ↦ ψF (NormedSpace.log (NormedSpace.exp (ΦF q.1) * NormedSpace.exp (ΦF q.2))))
      (0, 0) := (ψF.analyticAt 0).comp_of_eq
    ((NormedSpace.analyticAt_localBCH_representative A ℝ).comp_of_eq hpair (by simp)) (by simp)
  have htend : Tendsto (fun q : F × F ↦ (ΦF q.1, ΦF q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa using hpair.continuousAt.tendsto
  refine hmodel.congr ?_
  filter_upwards [htend.eventually (NormedSpace.eventually_hasSum_bchTerm_log_exp_mul_exp A)]
    with q hq
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ A := LieAlgebra.ofAssociativeAlgebra
  have hsum : HasSum (fun n ↦ bchTerm n (e.symm q.1) (e.symm q.2))
      (ψ (NormedSpace.log (NormedSpace.exp (ΦF q.1) * NormedSpace.exp (ΦF q.2)))) :=
    (hq.2.map ψ ψ.continuous_of_finiteDimensional).congr_fun fun n ↦ by
      change bchTerm n (e.symm q.1) (e.symm q.2) = ψ (bchTerm n (Φ (e.symm q.1)) (Φ (e.symm q.2)))
      rw [← Φ.map_bchTerm, hψ]
  rw [bch_def, hsum.tsum_eq]; rfl
/-- On any finite-dimensional Hausdorff topological real Lie algebra, `bch` is continuous at `0`. -/
theorem continuousAt_bch_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] : ContinuousAt (fun p : L × L ↦ bch p.1 p.2) (0, 0) := by
  let e : L ≃ₗ[ℝ] (Fin (Module.finrank ℝ L) → ℝ) := (Module.finBasis ℝ L).equivFun
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he_symm_cont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hpair : Tendsto (fun p : L × L ↦ (e p.1, e p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa using ((he_cont.comp continuous_fst).prodMk (he_cont.comp continuous_snd)).tendsto (0, 0)
  have hana : Tendsto (fun q : (Fin (Module.finrank ℝ L) → ℝ) × _ ↦
      e (bch (e.symm q.1) (e.symm q.2))) (𝓝 (0, 0)) (𝓝 (e 0)) := by
    simpa using (analyticAt_bch_comp_zero e).continuousAt.tendsto
  simpa only [ContinuousAt, Function.comp_def, LinearEquiv.symm_apply_apply, bch_zero_left]
    using (he_symm_cont.tendsto (e 0)).comp (hana.comp hpair)
end AdoConsequences
end LieAlgebra

/-! ### 4. Analyticity, Darboux ODE on `(-1, 1)`, and Abel Radial Continuity on `[0, 1]` -/

namespace LieAlgebra.BCHConverges
section FiniteDimensional
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [FiniteDimensional ℝ L]
/-- For every `t ∈ (-1, 1)`, `BCHConverges u v` implies that `bchRay u v` is summable at `t`. -/
theorem summable_bchRay {u v : L} (h : BCHConverges u v) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable fun n ↦ t ^ n • bchTerm n u v := by
  let e : L ≃ₗ[ℝ] (Fin (Module.finrank ℝ L) → ℝ) := (Module.finBasis ℝ L).equivFun
  have he_symm_cont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have he_sum : Summable fun n ↦ e (bchTerm n u v) :=
    ((bchConverges_iff.mp h).hasSum.map e e.toLinearMap.continuous_of_finiteDimensional).summable
  have hev : ∀ᶠ n in atTop, ‖e (bchTerm n u v)‖ < 1 :=
    (tendsto_norm_zero.comp he_sum.tendsto_atTop_zero).eventually (gt_mem_nhds zero_lt_one)
  have hnorm_sum : Summable fun n ↦ t ^ n • e (bchTerm n u v) := by
    have _ : CompleteSpace (Fin (Module.finrank ℝ L) → ℝ) := FiniteDimensional.completeSpace ℝ _
    refine Summable.of_norm <|
      (summable_geometric_of_lt_one (abs_nonneg t) (abs_lt.mpr ht)).of_norm_bounded_eventually ?_
    filter_upwards [Nat.cofinite_eq_atTop ▸ hev] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) n) hn.le
  exact (hnorm_sum.hasSum.map e.symm he_symm_cont).summable.congr fun n ↦ by simp
/-- In any normed coordinates `e : L ≃ₗ[ℝ] F`, `e ∘ bchRay u v` is real-analytic on `(-1, 1)`. -/
theorem analyticOnNhd_map_bchRay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : L ≃ₗ[ℝ] F) {u v : L} (h : BCHConverges u v) :
    AnalyticOnNhd ℝ (fun t ↦ e (bchRay u v t)) (Set.Ioo (-1 : ℝ) 1) := by
  have _ : FiniteDimensional ℝ F := Module.Finite.equiv e
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he_sum : Summable fun n ↦ e (bchTerm n u v) :=
    ((bchConverges_iff.mp h).hasSum.map e he_cont).summable
  let p := LieIntegration.seriesOfSeq fun n ↦ e (bchTerm n u v)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have ht0 : Tendsto (fun n ↦ ‖p n‖ * (1 : ℝ≥0) ^ n) atTop (𝓝 0) := by
      simpa [p, LieIntegration.norm_seriesOfSeq, Function.comp_def] using
        tendsto_norm_zero.comp he_sum.tendsto_atTop_zero
    simpa using p.le_radius_of_tendsto ht0
  have hp_ball : HasFPowerSeriesOnBall (fun t ↦ e (bchRay u v t)) p 0 1 := by
    refine ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr ?_
    intro s hs
    rw [Metric.mem_eball, edist_zero_right, LieIntegration.enorm_real_lt_one_iff] at hs
    have hmap : HasSum (fun n ↦ s ^ n • e (bchTerm n u v)) (e (bchRay u v s)) := by
      rw [bchRay_def]; exact ((h.summable_bchRay (abs_lt.mp hs)).hasSum.map e he_cont).congr_fun
        fun n ↦ (map_smul e (s ^ n) (bchTerm n u v)).symm
    simpa only [zero_add, p, FormalMultilinearSeries.sum,
      LieIntegration.seriesOfSeq_apply] using hmap.tsum_eq
  exact fun t ht ↦ hp_ball.analyticAt_of_mem <| by
    rw [Metric.mem_eball, edist_zero_right, LieIntegration.enorm_real_lt_one_iff]
    exact abs_lt.mpr ht
/-- **Abel's radial limit theorem on finite-dimensional real Lie algebras.** -/
theorem tendsto_bchRay_nhdsLT_one {u v : L} (h : BCHConverges u v) :
    Tendsto (bchRay u v) (𝓝[<] 1) (𝓝 (bch u v)) := by
  let e : L ≃ₗ[ℝ] (Fin (Module.finrank ℝ L) → ℝ) := (Module.finBasis ℝ L).equivFun
  have he_symm_cont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hcoord : Tendsto (fun t : ℝ ↦ e (bchRay u v t)) (𝓝[<] 1) (𝓝 (e (bch u v))) := by
    rw [tendsto_pi_nhds]; intro i
    let ℓ : L →ₗ[ℝ] ℝ := (LinearMap.proj i).comp e.toLinearMap
    have hℓ_cont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    have hℓ_sum : HasSum (fun n ↦ ℓ (bchTerm n u v)) (ℓ (bch u v)) := by
      rw [bch_def]; exact (bchConverges_iff.mp h).hasSum.map ℓ hℓ_cont
    refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hℓ_sum.tendsto_sum_nat).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
    have ht_sum := ((h.summable_bchRay ht).hasSum.map ℓ hℓ_cont).tsum_eq
    change (∑' n, ℓ (bchTerm n u v) * t ^ n) = ℓ (bchRay u v t)
    rw [bchRay_def, ← ht_sum]
    exact tsum_congr fun n ↦ by rw [Function.comp_apply, map_smul, smul_eq_mul, mul_comm]
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (he_symm_cont.tendsto (e (bch u v))).comp hcoord
/-- Whenever `BCHConverges u v` holds, `bchRay u v` is continuous on `[0, 1]`. -/
theorem continuousOn_bchRay_Icc {u v : L} (h : BCHConverges u v) :
    ContinuousOn (bchRay u v) (Set.Icc 0 1) := by
  let e : L ≃ₗ[ℝ] (Fin (Module.finrank ℝ L) → ℝ) := (Module.finBasis ℝ L).equivFun
  have he_symm_cont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  intro t ht; rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [ContinuousWithinAt, bchRay_one]
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ insert 1 (Set.Iio 1) := fun s hs ↦
      (eq_or_lt_of_le hs.2).elim Or.inl Or.inr
    refine Tendsto.mono_left ?_ (nhdsWithin_mono 1 hsub)
    rw [nhdsWithin_insert]
    exact Tendsto.sup (by simpa using tendsto_pure_nhds (bchRay u v) 1) h.tendsto_bchRay_nhdsLT_one
  · have hc := (he_symm_cont.tendsto _).comp
      (h.analyticOnNhd_map_bchRay e t ⟨by linarith [ht.1], ht_lt⟩).continuousAt
    exact (show ContinuousAt (bchRay u v) t by
      simpa only [ContinuousAt, Function.comp_def, LinearEquiv.symm_apply_apply] using
        hc).continuousWithinAt
private lemma intertwine_tsum_pow {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedRing A] [NormedAlgebra ℝ A]
    (ΦF : F →L[ℝ] A) (T : F →L[ℝ] F) (S : A →L[ℝ] A) (hTS : ∀ w, ΦF (T w) = S (ΦF w))
    (c : ℕ → ℝ) (hT : Summable fun m ↦ c m • T ^ m) (hS : Summable fun m ↦ c m • S ^ m)
    (w : F) {w' : A} (hw : ΦF w = w') :
    ΦF ((∑' m, c m • T ^ m) w) = (∑' m, c m • S ^ m) w' := by
  have hpow : ∀ m, ΦF ((T ^ m) w) = (S ^ m) w' := fun m ↦ by
    induction m with
    | zero => simpa using hw
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, hTS, ih]
  have h1 := ((hT.hasSum.map (ContinuousLinearMap.apply ℝ F w)
    (ContinuousLinearMap.apply ℝ F w).continuous).map ΦF ΦF.continuous).tsum_eq
  have h2 := (hS.hasSum.map (ContinuousLinearMap.apply ℝ A w')
    (ContinuousLinearMap.apply ℝ A w').continuous).tsum_eq
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h1 h2
  rw [← h1, ← h2]; exact tsum_congr fun m ↦ by simp [hpow m]
/-- **Darboux operator identity along `bchRay` on `(-1, 1)`** in coordinates `e : L ≃ₗ[ℝ] F`. -/
theorem oneSubExpNegDivSelf_ad_bchRay_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : L ≃ₗ[ℝ] F) {u v : L} (h : BCHConverges u v) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    oneSubExpNegDivSelf ℝ
        (LinearMap.toContinuousLinearMap (e.conj (LieAlgebra.ad ℝ L (bchRay u v t))))
        (deriv (fun s ↦ e (bchRay u v s)) t) =
      NormedSpace.exp
        (-(t • LinearMap.toContinuousLinearMap (e.conj (LieAlgebra.ad ℝ L v)))) (e u) + e v := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let adF : L → F →L[ℝ] F := fun x ↦ LinearMap.toContinuousLinearMap (e.conj (LieAlgebra.ad ℝ L x))
  obtain ⟨d, Φ, _, hΦ_inj, _⟩ := LieIntegration.exists_ado_clm_embedding L
  let A := (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)
  let Φlin : F →ₗ[ℝ] A :=
    let _ : LieRing A := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℝ A := LieAlgebra.ofAssociativeAlgebra
    Φ.toLinearMap.comp e.symm.toLinearMap
  let ΦF : F →L[ℝ] A := Φlin.toContinuousLinearMap
  have hΦF_inj : Function.Injective ΦF := fun _ _ hxy ↦ e.symm.injective (hΦ_inj hxy)
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ A := LieAlgebra.ofAssociativeAlgebra
  have hΦ_cont : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  have hA_darboux := LieIntegration.oneSubExpNegDivSelf_commutator_bchRay_deriv
    (h.map_lieHom Φ hΦ_cont) ht
  have hray_eq : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ΦF (e (bchRay u v s)) = bchRay (Φ u) (Φ v) s := by
    intro s hs
    have hmap : HasSum (fun n ↦ s ^ n • bchTerm n (Φ u) (Φ v)) (Φ (bchRay u v s)) := by
      rw [bchRay_def]; exact ((h.summable_bchRay hs).hasSum.map Φ hΦ_cont).congr_fun fun n ↦ by
        simp only [Function.comp_apply, map_smul, Φ.map_bchTerm]
    change Φ (e.symm (e (bchRay u v s))) = bchRay (Φ u) (Φ v) s
    rw [LinearEquiv.symm_apply_apply, ← hmap.tsum_eq, ← bchRay_def]
  have hderiv_eq : ΦF (deriv (fun s ↦ e (bchRay u v s)) t) = deriv (bchRay (Φ u) (Φ v)) t := by
    have hcomp := ΦF.hasFDerivAt.comp_hasDerivAt t
      (h.analyticOnNhd_map_bchRay e t ht).differentiableAt.hasDerivAt
    have hev : (fun s ↦ ΦF (e (bchRay u v s))) =ᶠ[𝓝 t] bchRay (Φ u) (Φ v) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hray_eq s hs
    exact (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm
  have hinter : ∀ (x : L) (w : F),
      ΦF (adF x w) = TauCeti.Lie.continuousCommutator ℝ (Φ x) (ΦF w) := fun x w ↦ by
    change Φ (e.symm (e ⁅x, e.symm w⁆)) = _
    rw [LinearEquiv.symm_apply_apply, Φ.map_lie, TauCeti.Lie.continuousCommutator_apply,
      LieRing.of_associative_ring_bracket]; rfl
  apply hΦF_inj
  have hSt : Φ (bchRay u v t) = bchRay (Φ u) (Φ v) t := by simpa [ΦF, Φlin] using hray_eq t ht
  have hlhs : ΦF (oneSubExpNegDivSelf ℝ (adF (bchRay u v t))
      (deriv (fun s ↦ e (bchRay u v s)) t)) =
      oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (bchRay (Φ u) (Φ v) t))
        (deriv (bchRay (Φ u) (Φ v)) t) := by
    rw [oneSubExpNegDivSelf_eq_tsum, oneSubExpNegDivSelf_eq_tsum]
    exact intertwine_tsum_pow ΦF (-adF (bchRay u v t))
      (-TauCeti.Lie.continuousCommutator ℝ (bchRay (Φ u) (Φ v) t))
      (fun w ↦ by simp [hinter, hSt]) (fun m ↦ ((m + 1).factorial⁻¹ : ℝ))
      (summable_oneSubExpNegDivSelf (𝕂 := ℝ) (adF (bchRay u v t)))
      (summable_oneSubExpNegDivSelf (𝕂 := ℝ)
        (TauCeti.Lie.continuousCommutator ℝ (bchRay (Φ u) (Φ v) t))) _ hderiv_eq
  have hrhs : ΦF (NormedSpace.exp (-(t • adF v)) (e u) + e v) =
      NormedSpace.exp (-(t • TauCeti.Lie.continuousCommutator ℝ (Φ v))) (Φ u) + Φ v := by
    rw [map_add]
    have hΦu : ΦF (e u) = Φ u := by change Φ (e.symm (e u)) = Φ u; rw [LinearEquiv.symm_apply_apply]
    have hΦv : ΦF (e v) = Φ v := by change Φ (e.symm (e v)) = Φ v; rw [LinearEquiv.symm_apply_apply]
    rw [hΦv]; congr 1
    have hexp1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-(t • adF v))
    have hexp2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (-(t • TauCeti.Lie.continuousCommutator ℝ (Φ v)))
    rw [← hexp1.tsum_eq, ← hexp2.tsum_eq]
    simpa only [NormedSpace.expSeries_apply_eq'] using intertwine_tsum_pow ΦF (-(t • adF v))
      (-(t • TauCeti.Lie.continuousCommutator ℝ (Φ v))) (fun w ↦ by simp [hinter])
      (fun m ↦ (m.factorial⁻¹ : ℝ))
      (by simpa only [NormedSpace.expSeries_apply_eq'] using hexp1.summable)
      (by simpa only [NormedSpace.expSeries_apply_eq'] using hexp2.summable) _ hΦu
  change ΦF (oneSubExpNegDivSelf ℝ (adF (bchRay u v t)) _) =
    ΦF (NormedSpace.exp (-(t • adF v)) _ + _)
  rw [hlhs, hrhs]; exact hA_darboux
/-- **Darboux integral ODE along `bchRay` on `(-1, 1)`** in coordinates `e : L ≃ₗ[ℝ] F`. -/
theorem integral_exp_neg_ad_bchRay_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : L ≃ₗ[ℝ] F) {u v : L} (h : BCHConverges u v) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫ σ in (0 : ℝ)..1,
        NormedSpace.exp
          (-(σ • LinearMap.toContinuousLinearMap (e.conj (LieAlgebra.ad ℝ L (bchRay u v t)))))
          (deriv (fun s ↦ e (bchRay u v s)) t)) =
      NormedSpace.exp
        (-(t • LinearMap.toContinuousLinearMap (e.conj (LieAlgebra.ad ℝ L v)))) (e u) + e v := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let adt : F →L[ℝ] F :=
    LinearMap.toContinuousLinearMap (e.conj (LieAlgebra.ad ℝ L (bchRay u v t)))
  rw [← h.oneSubExpNegDivSelf_ad_bchRay_deriv e ht, oneSubExpNegDivSelf_eq_integral_exp]
  simp_rw [← smul_neg]
  have hint : IntervalIntegrable
      (fun σ : ℝ ↦ NormedSpace.exp (σ • (-adt))) MeasureTheory.volume 0 1 :=
    ((continuous_iff_continuousAt.mpr fun T ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) T).continuousAt).comp
      (continuous_id.smul continuous_const)).intervalIntegrable 0 1
  simpa only [adt, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ F (deriv (fun s ↦ e (bchRay u v s)) t)
      ).intervalIntegral_comp_comm hint
end FiniteDimensional
end LieAlgebra.BCHConverges

/-! ### 5. Global Lie-Group Exponential Law and Local Logarithm Agreement -/

section LieGroupGlobalBCH
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] TauCeti.normedAlgebraRatOfReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
private local instance instFiniteDimensionalLieAlgBCH :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
private local instance instCompleteSpaceLieAlgBCH :
    CompleteSpace (LeftInvariantDerivation I G) :=
  FiniteDimensional.completeSpace ℝ _
private local instance instCompleteSpaceModelBCH : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
namespace LieIntegration
omit [FiniteDimensional ℝ E] [T2Space G] [BoundarylessManifold I G] in
private lemma hasMFDerivAt_mul_curves {c₁ c₂ : ℝ → G} {s : ℝ}
    {v₁ : TangentSpace I (c₁ s)} {v₂ : TangentSpace I (c₂ s)}
    (hc₁ : HasMFDerivAt 𝓘(ℝ, ℝ) I c₁ s ((1 : ℝ →L[ℝ] ℝ).smulRight v₁))
    (hc₂ : HasMFDerivAt 𝓘(ℝ, ℝ) I c₂ s ((1 : ℝ →L[ℝ] ℝ).smulRight v₂)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ c₁ τ * c₂ τ) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv I I (· * c₂ s) (c₁ s) v₁ + mfderiv I I (c₁ s * ·) (c₂ s) v₂)) := by
  have hmul : HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (c₁ s, c₂ s)
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (c₁ s, c₂ s)) :=
    ((contMDiff_mul I ∞ (c₁ s, c₂ s)).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (hmul.comp s (hc₁.prodMk hc₂)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  let c : ℝ := (1 : ℝ →L[ℝ] ℝ) r
  let w : TangentSpace (I.prod I) (c₁ s, c₂ s) := (v₁, v₂)
  change mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (c₁ s, c₂ s) (c • w) =
    c • (mfderiv I I (· * c₂ s) (c₁ s) v₁ + mfderiv I I (c₁ s * ·) (c₂ s) v₂)
  rw [map_smul]; congr 1
  exact congrArg Bundle.TotalSpace.snd <|
    tangentMap_mul_prod_apply (I := I) (G := G) (⟨c₁ s, v₁⟩ : TangentBundle I G) (⟨c₂ s, v₂⟩)
omit [FiniteDimensional ℝ E] in
private lemma eqOn_Ioo_of_hasMFDerivAt_mulInvariantVectorField {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    {γ₁ γ₂ : ℝ → G} {ξ : ℝ → GroupLieAlgebra I G}
    (hγ₁ : ∀ t ∈ Set.Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ₁ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ t) (γ₁ t))))
    (hγ₂ : ∀ t ∈ Set.Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ₂ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ t) (γ₂ t))))
    (h0 : γ₁ t₀ = γ₂ t₀) : Set.EqOn γ₁ γ₂ (Set.Ioo a b) := by
  let q : ℝ → G := fun t ↦ γ₁ t * (γ₂ t)⁻¹
  have hq_int : IsMIntegralCurveOn (I := I) q (fun _ : G ↦ (0 : E)) (Set.Ioo a b) := by
    intro t ht
    have hd_inv : HasMFDerivAt I I (fun g : G ↦ g⁻¹) (γ₂ t)
        (mfderiv I I (fun g : G ↦ g⁻¹) (γ₂ t)) :=
      ((contMDiff_inv I ∞ (γ₂ t)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd2_inv : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ (γ₂ τ)⁻¹) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mfderiv I I (fun g : G ↦ g⁻¹) (γ₂ t) (mulInvariantVectorField (ξ t) (γ₂ t)))) := by
      refine (hd_inv.comp t (hγ₂ t ht)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
      let c : ℝ := (1 : ℝ →L[ℝ] ℝ) r
      change mfderiv I I (fun g : G ↦ g⁻¹) (γ₂ t) (c • mulInvariantVectorField (ξ t) (γ₂ t)) =
        c • mfderiv I I (fun g : G ↦ g⁻¹) (γ₂ t) (mulInvariantVectorField (ξ t) (γ₂ t))
      exact map_smul _ _ _
    refine (hasMFDerivAt_mul_curves (hγ₁ t ht) hd2_inv).hasMFDerivWithinAt.congr_mfderiv
      (ContinuousLinearMap.ext fun r ↦ ?_)
    let c : ℝ := (1 : ℝ →L[ℝ] ℝ) r
    change c • (mfderiv I I (· * (γ₂ t)⁻¹) (γ₁ t) (mulInvariantVectorField (ξ t) (γ₁ t)) +
        mfderiv I I (γ₁ t * ·) (γ₂ t)⁻¹
          (mfderiv I I (fun g : G ↦ g⁻¹) (γ₂ t) (mulInvariantVectorField (ξ t) (γ₂ t)))) =
      c • (0 : E)
    congr 1; rw [GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField, map_neg]
    have hR : MDifferentiableAt I I (· * (γ₂ t)⁻¹) (γ₁ t) :=
      (contMDiff_mul_right (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hR' : MDifferentiableAt I I (· * (γ₂ t)⁻¹) 1 :=
      (contMDiff_mul_right (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have ht1 : mfderiv I I (· * (γ₂ t)⁻¹) (γ₁ t) (mulInvariantVectorField (ξ t) (γ₁ t)) =
        mfderiv I I ((· * (γ₂ t)⁻¹) ∘ (γ₁ t * ·)) (1 : G) (ξ t) := by
      rw [GroupLieAlgebra.mulInvariantVectorField_apply]
      exact (mfderiv_comp_apply_of_eq (I' := I) (1 : G) hR mdifferentiableAt_mul_left
        (mul_one (γ₁ t)) (ξ t)).symm
    have ht2 : mfderiv I I (γ₁ t * ·) (γ₂ t)⁻¹ (mulRightInvariantVectorField (ξ t) (γ₂ t)⁻¹) =
        mfderiv I I ((γ₁ t * ·) ∘ (· * (γ₂ t)⁻¹)) (1 : G) (ξ t) := by
      rw [mulRightInvariantVectorField_apply]
      exact (mfderiv_comp_apply_of_eq (I' := I) (1 : G) mdifferentiableAt_mul_left hR'
        (one_mul (γ₂ t)⁻¹) (ξ t)).symm
    have hassoc : ((· * (γ₂ t)⁻¹) ∘ (γ₁ t * ·) : G → G) = (γ₁ t * ·) ∘ (· * (γ₂ t)⁻¹) := by
      funext y; simp [mul_assoc]
    change @Eq E _ 0
    rw [ht1, ht2, congrArg (fun f : G → G ↦ mfderiv I I f (1 : G) (ξ t)) hassoc]
    exact add_neg_cancel _
  have hconst_int : IsMIntegralCurveOn (I := I) (fun _ : ℝ ↦ (1 : G)) (fun _ : G ↦ (0 : E))
      (Set.Ioo a b) := fun t _ ↦
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (1 : G) t).hasMFDerivWithinAt.congr_mfderiv <|
      ContinuousLinearMap.ext fun r ↦ by
        let c : ℝ := (1 : ℝ →L[ℝ] ℝ) r; change (0 : E) = c • (0 : E); simp
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀
    (contMDiff_tangentBundle_mk_zero contMDiff_id) hq_int hconst_int (by simp [q, h0])
  exact fun t ht ↦ eq_of_mul_inv_eq_one (heq ht)
end LieIntegration
namespace LieAlgebra.BCHConverges
/-- On `LeftInvariantDerivation I G`, `bchRay u v` is real-analytic on `(-1, 1)`. -/
theorem analyticOnNhd_bchRay {u v : LeftInvariantDerivation I G} (h : BCHConverges u v) :
    AnalyticOnNhd ℝ (bchRay u v) (Set.Ioo (-1 : ℝ) 1) :=
  h.analyticOnNhd_map_bchRay (LinearEquiv.refl ℝ _)
/-- Along `(-1, 1)`, `lieExp (t • u) * lieExp (t • v) = lieExp (bchRay u v t)`. -/
theorem lieExp_smul_mul_lieExp_smul_eq_bchRay {u v : LeftInvariantDerivation I G}
    (h : BCHConverges u v) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    lieExp (I := I) (t • u) * lieExp (I := I) (t • v) = lieExp (I := I) (bchRay u v t) := by
  let 𝔤 := LeftInvariantDerivation I G
  let ε := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let ξ : ℝ → GroupLieAlgebra I G := fun s ↦
    ε (NormedSpace.exp (-(s • LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 v))) u + v)
  let γ₁ : ℝ → G := fun s ↦ lieExp (I := I) (s • u) * lieExp (I := I) (s • v)
  let γ₂ : ℝ → G := fun s ↦ lieExp (I := I) (bchRay u v s)
  have hexp_line : ∀ (w : 𝔤) (s : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ lieExp (I := I) (τ • w)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ε w) (lieExp (I := I) (s • w)))) := by
    intro w s
    have hfun : (fun τ : ℝ ↦ lieExp (I := I) (τ • w)) = mulInvariantIntegralCurve (ε w) 1 := by
      funext τ; simp [lieExp_eq_mulInvariantExp, ε,
        leftInvariantDerivationLieEquivGroupLieAlgebra_apply, mulInvariantExp_smul]
    rw [hfun, congrFun hfun s]
    exact isMIntegralCurve_mulInvariantIntegralCurve (I := I) (G := G) (ε w) 1 s
  have hγ₁ : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) I γ₁ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ s) (γ₁ s))) := by
    intro s _
    refine (LieIntegration.hasMFDerivAt_mul_curves
      (hexp_line u s) (hexp_line v s)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    let c : ℝ := (1 : ℝ →L[ℝ] ℝ) r
    change c • (mfderiv I I (· * lieExp (s • v)) (lieExp (s • u))
        (mulInvariantVectorField (ε u) (lieExp (s • u))) +
      mfderiv I I (lieExp (s • u) * ·) (lieExp (s • v))
        (mulInvariantVectorField (ε v) (lieExp (s • v)))) =
      c • mulInvariantVectorField (ξ s) (γ₁ s)
    congr 1; rw [TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
      mfderiv_mul_left_mulInvariantVectorField, ← lieExp_neg, ← neg_smul]
    have hAd : TauCeti.Lie.adjointContinuousLinearMap (I := I)
        (lieExp (I := I) ((-s) • v)) (ε u) =
        ε (NormedSpace.exp (-(s • LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 v))) u) := by
      rw [← TauCeti.Lie.tangentAd_apply,
        ← TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
        LeftInvariantDerivation.Ad_lieExp_apply, neg_smul, map_neg, map_smul]; rfl
    change @Eq E _ _; rw [hAd]
    simp only [ξ, map_add, mulInvariantVectorField_add, Pi.add_apply]; rfl
  have hγ₂ : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) I γ₂ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (ξ s) (γ₂ s))) := by
    intro s hs
    have hd_ray := (h.analyticOnNhd_bchRay s hs).differentiableAt.hasDerivAt
    have hd_exp : HasMFDerivAt 𝓘(ℝ, 𝔤) I (lieExp (I := I) (G := G)) (bchRay u v s)
        (mfderiv 𝓘(ℝ, 𝔤) I (lieExp (I := I) (G := G)) (bchRay u v s)) :=
      ((contMDiff_lieExp (I := I) (G := G)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    refine (hd_exp.comp s hd_ray.hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun r ↦ ?_)
    let c : ℝ := (1 : ℝ →L[ℝ] ℝ) r
    let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (bchRay u v s)).symm (deriv (bchRay u v) s)
    change mfderiv 𝓘(ℝ, 𝔤) I (lieExp (I := I) (G := G)) (bchRay u v s) (c • w) =
      c • mulInvariantVectorField (ξ s) (γ₂ s)
    rw [map_smul]; congr 1
    have h1 := LeftInvariantDerivation.mfderiv_lieExp_apply (I := I) (G := G)
      (bchRay u v s) (deriv (bchRay u v) s)
    dsimp only at h1
    have hdarb := h.oneSubExpNegDivSelf_ad_bchRay_deriv (LinearEquiv.refl ℝ 𝔤) hs
    simp only [LinearEquiv.refl_apply] at hdarb
    have hconj : ∀ x : 𝔤, (LinearEquiv.refl ℝ 𝔤).conj (LieAlgebra.ad ℝ 𝔤 x) =
        LieAlgebra.ad ℝ 𝔤 x := fun _ ↦ by ext; rfl
    rw [hconj, hconj] at hdarb; rw [hdarb] at h1
    simpa [-LeftInvariantDerivation.mfderiv_lieExp_apply, w, ε, ξ, γ₂,
      leftInvariantDerivationLieEquivGroupLieAlgebra_apply] using h1
  exact LieIntegration.eqOn_Ioo_of_hasMFDerivAt_mulInvariantVectorField
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) hγ₁ hγ₂ (by simp [γ₁, γ₂]) ht
/-- **Global Baker--Campbell--Hausdorff exponential product law on smooth real Lie groups.** -/
theorem lieExp_mul_lieExp_eq_bch {u v : LeftInvariantDerivation I G} (h : BCHConverges u v) :
    lieExp (I := I) u * lieExp (I := I) v = lieExp (I := I) (bch u v) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hexp_cont : Continuous (lieExp (I := I) (G := G)) := (contMDiff_lieExp (I := I)).continuous
  have hγ₁_cont : Continuous (fun t : ℝ ↦ lieExp (I := I) (t • u) * lieExp (I := I) (t • v)) :=
    (hexp_cont.comp (continuous_id.smul continuous_const)).mul
      (hexp_cont.comp (continuous_id.smul continuous_const))
  have hγ₁_lim : Tendsto (fun t : ℝ ↦ lieExp (I := I) (t • u) * lieExp (I := I) (t • v))
      (𝓝[<] 1) (𝓝 (lieExp (I := I) u * lieExp (I := I) v)) := by
    simpa using (hγ₁_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ ↦ lieExp (I := I) (t • u) * lieExp (I := I) (t • v)) =ᶠ[𝓝[<] 1]
      (fun t ↦ lieExp (I := I) (bchRay u v t)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
    exact h.lieExp_smul_mul_lieExp_smul_eq_bchRay ht
  exact tendsto_nhds_unique (hγ₁_lim.congr' heq)
    ((hexp_cont.tendsto (bch u v)).comp h.tendsto_bchRay_nhdsLT_one)
end LieAlgebra.BCHConverges
namespace LieIntegration
open TauCeti
/-- Top-level form of `LieAlgebra.BCHConverges.lieExp_mul_lieExp_eq_bch`. -/
theorem lieExp_mul_lieExp_eq_bch {u v : LeftInvariantDerivation I G}
    (h : LieAlgebra.BCHConverges u v) :
    lieExp (I := I) u * lieExp (I := I) v = lieExp (I := I) (LieAlgebra.bch u v) :=
  h.lieExp_mul_lieExp_eq_bch
/-- **Local Lie-group logarithm agreement**: `lieLocalBCH I G` equals the germ of `bch`. -/
theorem lieLocalBCH_eq_bch :
    lieLocalBCH I G = ↑(fun p : LeftInvariantDerivation I G × LeftInvariantDerivation I G ↦
        LieAlgebra.bch p.1 p.2) := by
  symm; refine eq_lieLocalBCH_of_tendsto_of_map_lieExp_eq _ ?_ ?_
  · rw [Germ.coe_tendsto]; simpa using LieAlgebra.continuousAt_bch_zero.tendsto
  · rw [lieLocalBCH_map_lieExp, Germ.map_coe, Germ.coe_eq]
    filter_upwards [LieAlgebra.eventually_bchConverges] with p hp
    exact hp.lieExp_mul_lieExp_eq_bch.symm
/-- Near `(0, 0)` in `𝔤 × 𝔤`, `lieLog (lieExp u * lieExp v) = LieAlgebra.bch u v`. -/
theorem eventually_lieLog_lieExp_eq_bch :
    ∀ᶠ p : LeftInvariantDerivation I G × LeftInvariantDerivation I G in 𝓝 (0, 0),
      lieLog (I := I) (lieExp p.1 * lieExp p.2) = LieAlgebra.bch p.1 p.2 := by
  have h := lieLocalBCH_eq_bch (I := I) (G := G); rwa [lieLocalBCH_def, Germ.coe_eq] at h
end LieIntegration
end LieGroupGlobalBCH

/-! ### 6. Concrete Non-Abelian Witnesses and Sharpness Counterexample -/

namespace LieIntegration
open TauCeti
/-- On `TauCeti.heisenberg ℝ`, `bchTerm 2 (heisenbergX ℝ) (heisenbergY ℝ) ≠ 0`. -/
theorem bchTerm_two_heisenbergX_heisenbergY_ne_zero :
    LieAlgebra.bchTerm 2 (heisenbergX ℝ) (heisenbergY ℝ) ≠ 0 := by
  rw [LieAlgebra.bchTerm_two, lie_heisenbergX_heisenbergY]
  exact smul_ne_zero (by norm_num) heisenbergZ_ne_zero
/-- On `TauCeti.heisenberg ℝ`, all homogeneous BCH terms of degree `n ≥ 3` vanish. -/
theorem bchTerm_heisenberg_eq_zero (u v : heisenberg ℝ) {n : ℕ} (hn : 3 ≤ n) :
    LieAlgebra.bchTerm n u v = 0 :=
  LieAlgebra.bchTerm_eq_zero_of_step_two
    (fun x y z ↦ by rw [← lie_skew x ⁅y, z⁆, lie_lie_heisenberg_eq_zero, neg_zero]) u v hn
private lemma continuousAdd_heisenberg : ContinuousAdd (heisenberg ℝ) :=
  ⟨continuous_induced_rng.mpr ((continuous_subtypeVal.comp continuous_fst).add
    (continuous_subtypeVal.comp continuous_snd))⟩
/-- On `TauCeti.heisenberg ℝ`, `LieAlgebra.BCHConverges u v` holds globally for all `u, v`. -/
theorem bchConverges_heisenberg (u v : heisenberg ℝ) : LieAlgebra.BCHConverges u v := by
  let _ := continuousAdd_heisenberg
  exact LieAlgebra.bchConverges_of_step_two
    (fun x y z ↦ by rw [← lie_skew x ⁅y, z⁆, lie_lie_heisenberg_eq_zero, neg_zero]) u v
/-- Global closed-form BCH formula on `TauCeti.heisenberg ℝ`. -/
theorem bch_heisenberg_eq (u v : heisenberg ℝ) :
    LieAlgebra.bch u v = u + v + (2⁻¹ : ℝ) • ⁅u, v⁆ := by
  let _ := continuousAdd_heisenberg
  exact LieAlgebra.bch_eq_of_step_two
    (fun x y z ↦ by rw [← lie_skew x ⁅y, z⁆, lie_lie_heisenberg_eq_zero, neg_zero]) u v
end LieIntegration
section Sharpness
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal
namespace NormedSpace
/-- Global exponential product law in any finite-dimensional normed real algebra `R`. -/
theorem exp_mul_exp_eq_exp_bch {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] {u v : R} (h : LieAlgebra.BCHConverges u v) :
    exp u * exp v = exp (LieAlgebra.bch u v) := by
  let e : LeftInvariantDerivation 𝓘(ℝ, R) Rˣ ≃ₗ⁅ℝ⁆ R := TauCeti.Lie.unitsLieAlgebraLieEquiv
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hgrp := congrArg (fun g : Rˣ ↦ (g : R))
    (h.map_lieHom_of_finiteDimensional e.symm.toLieHom).lieExp_mul_lieExp_eq_bch
  simp only [Units.val_mul, lieExp_eq_expUnit, TauCeti.expUnit_coe,
    ← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply] at hgrp
  change exp (e (e.symm u)) * exp (e (e.symm v)) =
    exp (e (LieAlgebra.bch (e.symm u) (e.symm v))) at hgrp
  rwa [e.map_bch_of_finiteDimensional, e.apply_symm_apply, e.apply_symm_apply] at hgrp
end NormedSpace
namespace LieAlgebra
private lemma clm_exp_apply_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (w : E) (c : ℝ) (hw : T w = c • w) :
    NormedSpace.exp T w = Real.exp c • w := by
  have hpow : ∀ n : ℕ, (T ^ n) w = c ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw, smul_smul, pow_succ', mul_comm]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
    (ContinuousLinearMap.apply ℝ E w) (ContinuousLinearMap.apply ℝ E w).continuous
  have hreal : HasSum (fun n : ℕ ↦ ((n.factorial⁻¹ : ℝ) * c ^ n) • w) (Real.exp c • w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const w |>.congr_fun fun _ ↦
      by simp [smul_eq_mul]
  exact hs.unique (hreal.congr_fun fun n ↦ by simp [hpow n, smul_smul])
/-- **Sharpness of `BCHConverges` in `Matrix (Fin 2) (Fin 2) ℝ`.** Global BCH convergence fails at
`2 × 2` real matrices whose exponential product `diag(-e, -e⁻¹)` has no real matrix logarithm. -/
theorem exists_not_bchConverges_matrix_fin_two :
    ∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ, ¬ BCHConverges M₁ M₂ := by
  let A := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  let Jlin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![-(v 1), v 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let Vlin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, -(v 1)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let J : A := Jlin.toContinuousLinearMap; let U : A := Real.pi • J
  let V : A := Vlin.toContinuousLinearMap
  have hJ_sq : J * J = -1 := by ext v i; fin_cases i <;> simp [J, Jlin, mul_apply_eq_comp]
  let γ : ℝ → A := fun t ↦ Real.cos (Real.pi * t) • (1 : A) + Real.sin (Real.pi * t) • J
  have hexpU : NormedSpace.exp U = -1 := by
    have hconst : ∀ t : ℝ, HasDerivAt (fun s ↦ γ s * NormedSpace.exp (s • (-U))) 0 t := fun t ↦ by
      have hd_cos :=
        (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
      have hd_sin :=
        (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
      have hdγ : HasDerivAt γ (γ t * U) t :=
        (hd_cos.smul_const (1 : A) |>.add (hd_sin.smul_const J)).congr_deriv <| by
          simp only [γ, U, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, hJ_sq,
            smul_neg]; ext v i; fin_cases i <;> simp <;> ring
      exact (hdγ.mul (hasDerivAt_exp_smul_const' (-U) t)).congr_deriv
        (by rw [mul_assoc, ← mul_add, ← add_mul, add_neg_cancel, zero_mul, mul_zero])
    have heq01 := is_const_of_deriv_eq_zero (fun t ↦ (hconst t).differentiableAt)
      (fun t ↦ (hconst t).deriv) 1 0
    simp only [γ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
      zero_smul, add_zero, one_smul, NormedSpace.exp_zero, neg_smul, neg_mul, one_mul] at heq01
    have hmul := LieIntegration.exp_neg_mul_exp U
    rw [neg_eq_iff_eq_neg.mp heq01, neg_mul, one_mul] at hmul
    exact neg_eq_iff_eq_neg.mp hmul
  have hUV : ¬ BCHConverges U V := fun hconv ↦ by
    have hprod := NormedSpace.exp_mul_exp_eq_exp_bch hconv
    set W : A := bch U V
    let e₀ : Fin 2 → ℝ := ![1, 0]; let e₁ : Fin 2 → ℝ := ![0, 1]
    have hVe₀ : V e₀ = (1 : ℝ) • e₀ := by
      change Vlin e₀ = _; ext i; fin_cases i <;> simp [Vlin, e₀]
    have hVe₁ : V e₁ = (-1 : ℝ) • e₁ := by
      change Vlin e₁ = _; ext i; fin_cases i <;> simp [Vlin, e₁]
    let P : A := NormedSpace.exp U * NormedSpace.exp V
    have hPe₀ : P e₀ = (-Real.exp 1) • e₀ := by
      simp [P, hexpU, clm_exp_apply_eigenvector V e₀ 1 hVe₀, neg_smul]
    have hPe₁ : P e₁ = (-Real.exp (-1)) • e₁ := by
      simp [P, hexpU, clm_exp_apply_eigenvector V e₁ (-1) hVe₁, neg_smul]
    have hP_vec : ∀ x : Fin 2 → ℝ, (P x) 1 = -Real.exp (-1) * x 1 := fun x ↦ by
      have hx : x = x 0 • e₀ + x 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
      have hPx : P x = x 0 • P e₀ + x 1 • P e₁ := by rw [← map_smul, ← map_smul, ← map_add, ← hx]
      rw [hPx, hPe₀, hPe₁]; simp [e₀, e₁]; ring
    have hcommW : W * P = P * W := by dsimp only [P]; rw [hprod]; exact (Commute.refl W).exp_right
    have hWe₀_1 : (W e₀) 1 = 0 := by
      have h1 := congrFun (congrArg (fun T : A ↦ T e₀) hcommW) 1
      simp only [mul_apply_eq_comp, hPe₀, map_smul, Pi.smul_apply, smul_eq_mul, hP_vec] at h1
      have hne : -Real.exp 1 ≠ -Real.exp (-1) := by
        linarith [Real.one_lt_exp_iff.mpr zero_lt_one,
          Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
      exact (mul_eq_zero.mp (by linarith : (-Real.exp 1 - -Real.exp (-1)) * (W e₀) 1 = 0)
        ).resolve_left (sub_ne_zero.mpr hne)
    have hexpWe₀ := clm_exp_apply_eigenvector W e₀ (W e₀ 0)
      (by ext i; fin_cases i <;> simp [e₀, hWe₀_1])
    rw [← hprod, hPe₀] at hexpWe₀
    have h0_coord := congrFun hexpWe₀ 0
    simp only [Pi.smul_apply, e₀, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0_coord
    linarith [Real.exp_pos (W e₀ 0), Real.exp_pos 1]
  let eM : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ⁅ℝ⁆ A :=
    (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin 2)).toLieEquiv.trans
      (LieIntegration.endFinToCLMLieEquiv 2)
  refine ⟨eM.symm U, eM.symm V, fun hM ↦ hUV ?_⟩
  simpa using hM.map_lieHom_of_finiteDimensional eM.toLieHom
end LieAlgebra
end Sharpness
