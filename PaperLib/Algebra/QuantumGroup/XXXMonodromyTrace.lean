module

public import PaperLib.Algebra.QuantumGroup.XXXQKZSubchain
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Lax Monodromy Trace Identities, Ordered R-Matrix Leg Products, and Holomorphy

Reusable auxiliary-space trace identities, inhomogeneous Lax self-evaluation sweep formulas,
ordered Yang--Baxter leg products, and complex differentiability of subchain monodromy matrices on
`QuantumInformation.QubitSpace N`.

## Formalization notes

None.

## References

* Parameshwar R. Pasnoori, *Quantum Knizhnik-Zamolodchikov Equations and Integrability of
  Quantum Field Theories with Time-dependent Interaction Strength*, arXiv:2510.14764 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace XXXSpinChain

open QuantumInformation
open scoped BigOperators

section AuxiliaryTraceAndContinuity

/-- Squaring the auxiliary-space permutation matrix yields the identity. -/
lemma auxSwap_mul_auxSwap {R : Type*} [Semiring R] :
    (auxSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) * auxSwap = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, auxSwap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- Cyclicity of the matrix trace against `auxSwap` over any semiring. -/
lemma trace_auxSwap_mul {R : Type*} [Semiring R]
    (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    (auxSwap * Y).trace = (Y * auxSwap).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    auxSwap_apply, Fin.sum_univ_two]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  abel

/-- Cyclicity of the matrix trace against `auxRPoly lam c` over `Module.End ℂ (QubitSpace N)`. -/
lemma trace_mul_auxRPoly {N : ℕ} (lam c : ℂ)
    (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Module.End ℂ (QubitSpace N))) :
    (Y * auxRPoly lam c).trace = (auxRPoly lam c * Y).trace := by
  simp only [auxRPoly_def, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, trace_auxSwap_mul]

/-- Unitarity polynomial identity `auxRPoly (-lam) c * auxRPoly lam c = (c ^ 2 - lam ^ 2) • 1`. -/
lemma auxRPoly_mul_neg {N : ℕ} (lam c : ℂ) :
    (auxRPoly (-lam) c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Module.End ℂ (QubitSpace N))) *
      auxRPoly lam c = (c ^ 2 - lam ^ 2) • 1 := by
  rw [auxRPoly_def, auxRPoly_def, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    auxSwap_mul_auxSwap, smul_smul]
  module

/-- Trace factorization `(kronLeft A * kronRight B).trace = A.trace * B.trace`. -/
lemma trace_kronLeft_mul_kronRight {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (kronLeft A * kronRight B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    kronLeft_apply, kronRight_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add]
  noncomm_ring

/-- Trace factorization `(kronRight B * kronLeft A).trace = B.trace * A.trace`. -/
lemma trace_kronRight_mul_kronLeft {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (kronRight B * kronLeft A).trace = B.trace * A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    kronLeft_apply, kronRight_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add]
  noncomm_ring

/-- Vanishing of `subMono` when any site in `ks` hits the Lax denominator pole `w k - v - c = 0`. -/
lemma subMono_eq_zero_of_exists {N : ℕ} (w : Fin N → ℂ) (v c : ℂ) (ks : List (Fin N))
    (hk : ∃ k ∈ ks, w k - v - c = 0) : subMono w v c ks = 0 := by
  induction ks with
  | nil => rcases hk with ⟨_, hm, _⟩; exact (List.not_mem_nil hm).elim
  | cons k ks ih =>
    rcases hk with ⟨k', hk', hz⟩
    rcases List.mem_cons.mp hk' with rfl | hmem
    · have hl : laxMatrix (w k') v c k' = 0 := by
        ext a b; rw [laxMatrix_apply, hz, inv_zero, zero_smul, Matrix.zero_apply]
      rw [subMono_cons, hl, zero_mul]
    · rw [subMono_cons, ih ⟨k', hmem, hz⟩, mul_zero]

/-- Continuity in the spectral parameter `v` of matrix-entry amplitudes of `subMono w v c ks`
away from the Lax poles on `ks`. -/
lemma subMono_continuousAt_entry {N : ℕ} (w : Fin N → ℂ) (v c : ℂ) (ks : List (Fin N))
    (hks : ∀ k ∈ ks, w k - v - c ≠ 0) :
    ∀ (ψ : QubitSpace N) (a b : Fin 2) (x : Fin N → Bool),
      ContinuousAt (fun v' ↦ (subMono w v' c ks a b ψ).ofLp x) v := by
  induction ks with
  | nil =>
    intro ψ a b x
    simpa only [subMono_nil] using continuousAt_const
  | cons k ks ih =>
    intro ψ a b x
    have hk : w k - v - c ≠ 0 := hks k List.mem_cons_self
    have hks' : ∀ k' ∈ ks, w k' - v - c ≠ 0 := fun k' hk' ↦ hks k' (List.mem_cons_of_mem k hk')
    have hinv : ContinuousAt (fun v' ↦ (w k - v' - c)⁻¹) v :=
      ((continuousAt_const.sub continuousAt_id).sub continuousAt_const).inv₀ hk
    have hsub : ContinuousAt (fun v' ↦ w k - v') v := continuousAt_const.sub continuousAt_id
    have hterm : ∀ d : Fin 2, ContinuousAt
        (fun v' ↦ (laxMatrix (w k) v' c k a d (subMono w v' c ks d b ψ)).ofLp x) v := by
      intro d
      have ih_x := ih hks' ψ d b x
      have ih_f := ih hks' ψ d b (bitFlip k x)
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      all_goals obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
      · simp only [laxMatrix_apply, laxPolyMatrix_apply_zero_zero, LinearMap.smul_apply,
          LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, spinProjUpOp_apply]
        cases x k <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
        · exact hinv.mul ((hsub.mul ih_x).sub (continuousAt_const.mul ih_x))
        · exact hinv.mul (hsub.mul ih_x)
      · simp only [laxMatrix_apply, laxPolyMatrix_apply_zero_one, LinearMap.smul_apply,
          PiLp.smul_apply, smul_eq_mul, spinLoweringOp_apply]
        cases x k <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        · exact continuousAt_const
        · exact hinv.mul (continuousAt_const.mul ih_f)
      · simp only [laxMatrix_apply, laxPolyMatrix_apply_one_zero, LinearMap.smul_apply,
          PiLp.smul_apply, smul_eq_mul, spinRaisingOp_apply]
        cases x k <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        · exact hinv.mul (continuousAt_const.mul ih_f)
        · exact continuousAt_const
      · simp only [laxMatrix_apply, laxPolyMatrix_apply_one_one, LinearMap.smul_apply,
          LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, spinProjDownOp_apply]
        cases x k <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
        · exact hinv.mul (hsub.mul ih_x)
        · exact hinv.mul ((hsub.mul ih_x).sub (continuousAt_const.mul ih_x))
    simp_rw [subMono_cons, Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
    exact (hterm 0).add (hterm 1)

end AuxiliaryTraceAndContinuity

section InhomogeneitySweep

/-- Explicit spin-operator entries of `laxMatrix w w c j` when `c ≠ 0`. -/
lemma laxMatrix_self_entry {N : ℕ} (w c : ℂ) (hc : c ≠ 0) (j : Fin N) :
    laxMatrix w w c j 0 0 = spinProjUpOp j ∧
      laxMatrix w w c j 0 1 = spinLoweringOp j ∧
      laxMatrix w w c j 1 0 = spinRaisingOp j ∧
      laxMatrix w w c j 1 1 = spinProjDownOp j := by
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [laxMatrix_apply, laxPolyMatrix_apply_zero_zero, sub_self, zero_smul, zero_sub,
      zero_sub, smul_neg, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_smul,
      one_smul, neg_neg]
  · rw [laxMatrix_apply, laxPolyMatrix_apply_zero_one, sub_self, zero_sub, smul_smul,
      inv_mul_cancel₀ hnc, one_smul]
  · rw [laxMatrix_apply, laxPolyMatrix_apply_one_zero, sub_self, zero_sub, smul_smul,
      inv_mul_cancel₀ hnc, one_smul]
  · rw [laxMatrix_apply, laxPolyMatrix_apply_one_one, sub_self, zero_smul, zero_sub,
      zero_sub, smul_neg, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_smul,
      one_smul, neg_neg]

private lemma siteSwapOp_eq_spinOps {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    siteSwapOp j k = spinProjUpOp j * spinProjUpOp k + spinProjDownOp j * spinProjDownOp k +
      spinRaisingOp j * spinLoweringOp k + spinLoweringOp j * spinRaisingOp k := by
  have hpj : pauliZOp j = spinProjUpOp j - spinProjDownOp j := by
    rw [spinProjUpOp_eq_pauli, spinProjDownOp_eq_pauli]; module
  have hpk : pauliZOp k = spinProjUpOp k - spinProjDownOp k := by
    rw [spinProjUpOp_eq_pauli, spinProjDownOp_eq_pauli]; module
  have hid : (1 : Module.End ℂ (QubitSpace N)) =
      (spinProjUpOp j + spinProjDownOp j) * (spinProjUpOp k + spinProjDownOp k) := by
    rw [spinProjUpOp_add_spinProjDownOp, spinProjUpOp_add_spinProjDownOp, mul_one]
  have hzz : (1 : Module.End ℂ (QubitSpace N)) + pauliZOp j * pauliZOp k =
      (2 : ℂ) • (spinProjUpOp j * spinProjUpOp k + spinProjDownOp j * spinProjDownOp k) := by
    rw [hid, hpj, hpk]; noncomm_ring; module
  have hdot := pauliDotOp_eq_two_smul_siteSwapOp_sub_one hjk
  rw [pauliDotOp_eq_ladder hjk] at hdot
  have h2 : (2 : ℂ) • siteSwapOp j k = (2 : ℂ) • (spinProjUpOp j * spinProjUpOp k +
      spinProjDownOp j * spinProjDownOp k + spinRaisingOp j * spinLoweringOp k +
      spinLoweringOp j * spinRaisingOp k) := by
    calc (2 : ℂ) • siteSwapOp j k
        = ((2 : ℂ) • siteSwapOp j k - 1) + 1 := by module
      _ = (2 : ℂ) • (spinRaisingOp j * spinLoweringOp k + spinLoweringOp j * spinRaisingOp k) +
            (1 + pauliZOp j * pauliZOp k) := by rw [← hdot]; module
      _ = _ := by rw [hzz]; module
  exact (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp h2

private lemma spinOps_site_mul {N : ℕ} (j : Fin N) :
    spinProjUpOp j * spinLoweringOp j = 0 ∧ spinLoweringOp j * spinProjUpOp j = spinLoweringOp j ∧
      spinProjDownOp j * spinLoweringOp j = spinLoweringOp j ∧
      spinLoweringOp j * spinProjDownOp j = 0 ∧
      spinProjUpOp j * spinRaisingOp j = spinRaisingOp j ∧
      spinRaisingOp j * spinProjUpOp j = 0 ∧
      spinProjDownOp j * spinRaisingOp j = 0 ∧
      spinRaisingOp j * spinProjDownOp j = spinRaisingOp j := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext ψ x
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
        PiLp.zero_apply, spinProjUpOp_apply, spinProjDownOp_apply, spinLoweringOp_apply,
        spinRaisingOp_apply]
      cases hxj : x j <;> simp [hxj, bitFlip_same]

/-- Sweeping `laxMatrix w w c j` left past `laxMatrix wk w c k` (`j ≠ k`) produces a left
factor `xxxRMatrix (wk - w) c j k`. -/
lemma laxMatrix_self_mul_ne {N : ℕ} (w c : ℂ) (hc : c ≠ 0) {j k : Fin N} (hjk : j ≠ k)
    (wk : ℂ) (b c' : Fin 2) :
    ∑ d : Fin 2, laxMatrix w w c j b d * laxMatrix wk w c k d c' =
      xxxRMatrix (wk - w) c j k * laxMatrix w w c j b c' := by
  have hE := laxMatrix_self_entry w c hc j
  have hsm := spinOps_site_mul j
  have hsw := siteSwapOp_eq_spinOps hjk
  rw [Fin.sum_univ_two, laxMatrix_apply wk w c k 0 c', laxMatrix_apply wk w c k 1 c',
    mul_smul_comm, mul_smul_comm, ← smul_add, xxxRMatrix_def, smul_mul_assoc]
  congr 1
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  all_goals obtain rfl | rfl : c' = 0 ∨ c' = 1 := by fin_cases c' <;> simp
  · rw [hE.1, hE.2.1, laxPolyMatrix_apply_zero_zero, laxPolyMatrix_apply_one_zero,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, spinProjUpOp_comm k j, (spinProjUpOp_spinProjDownOp_comm j k).symm,
      spinLoweringOp_spinProjUpOp_comm_of_ne hjk.symm,
      spinRaisingOp_spinProjUpOp_comm_of_ne hjk.symm]
    simp only [← mul_assoc, spinProjUpOp_mul_self, spinProjDownOp_mul_spinProjUpOp, hsm.2.2.2.2.2.1,
      hsm.2.1, zero_mul, add_zero]
    module
  · rw [hE.1, hE.2.1, laxPolyMatrix_apply_zero_one, laxPolyMatrix_apply_one_one,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, (spinLoweringOp_spinProjUpOp_comm_of_ne hjk).symm,
      (spinLoweringOp_spinProjDownOp_comm_of_ne hjk).symm, (spinLoweringOp_comm_of_ne hjk).symm,
      (spinLoweringOp_spinRaisingOp_comm_of_ne hjk).symm]
    simp only [← mul_assoc, hsm.1, hsm.2.2.1, spinRaisingOp_mul_spinLoweringOp,
      spinLoweringOp_mul_self, zero_mul, add_zero, zero_add]
    module
  · rw [hE.2.2.1, hE.2.2.2, laxPolyMatrix_apply_zero_zero, laxPolyMatrix_apply_one_zero,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, (spinRaisingOp_spinProjUpOp_comm_of_ne hjk).symm,
      (spinRaisingOp_spinProjDownOp_comm_of_ne hjk).symm,
      spinLoweringOp_spinRaisingOp_comm_of_ne hjk.symm, (spinRaisingOp_comm_of_ne hjk).symm]
    simp only [← mul_assoc, hsm.2.2.2.2.1, hsm.2.2.2.2.2.2.1, spinRaisingOp_mul_self,
      spinLoweringOp_mul_spinRaisingOp, zero_mul, add_zero]
    module
  · rw [hE.2.2.1, hE.2.2.2, laxPolyMatrix_apply_zero_one, laxPolyMatrix_apply_one_one,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, spinProjUpOp_spinProjDownOp_comm k j, spinProjDownOp_comm k j,
      spinLoweringOp_spinProjDownOp_comm_of_ne hjk.symm,
      spinRaisingOp_spinProjDownOp_comm_of_ne hjk.symm]
    simp only [← mul_assoc, spinProjUpOp_mul_spinProjDownOp, spinProjDownOp_mul_self,
      hsm.2.2.2.2.2.2.2, hsm.2.2.2.1, zero_mul, add_zero, zero_add]
    module

/-- Sweeping `laxMatrix w w c j` right past `laxMatrix wk w c k` (`j ≠ k`) produces a right
factor `xxxRMatrix (wk - w) c j k`. -/
lemma laxMatrix_ne_mul_self {N : ℕ} (w c : ℂ) (hc : c ≠ 0) {j k : Fin N} (hjk : j ≠ k)
    (wk : ℂ) (b c' : Fin 2) :
    ∑ d : Fin 2, laxMatrix wk w c k b d * laxMatrix w w c j d c' =
      laxMatrix w w c j b c' * xxxRMatrix (wk - w) c j k := by
  have hE := laxMatrix_self_entry w c hc j
  have hsm := spinOps_site_mul j
  have hsw := siteSwapOp_eq_spinOps hjk
  rw [Fin.sum_univ_two, laxMatrix_apply wk w c k b 0, laxMatrix_apply wk w c k b 1,
    smul_mul_assoc, smul_mul_assoc, ← smul_add, xxxRMatrix_def, mul_smul_comm]
  congr 1
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  all_goals obtain rfl | rfl : c' = 0 ∨ c' = 1 := by fin_cases c' <;> simp
  · rw [hE.1, hE.2.2.1, laxPolyMatrix_apply_zero_zero, laxPolyMatrix_apply_zero_one,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, ← mul_assoc, spinProjUpOp_mul_self, spinProjUpOp_mul_spinProjDownOp,
      hsm.1, hsm.2.2.2.2.1, zero_mul, add_zero, spinProjUpOp_comm k j,
      spinLoweringOp_spinRaisingOp_comm_of_ne hjk.symm]
    module
  · rw [hE.2.1, hE.2.2.2, laxPolyMatrix_apply_zero_zero, laxPolyMatrix_apply_zero_one,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, ← mul_assoc, hsm.2.1, hsm.2.2.2.1, spinLoweringOp_mul_spinRaisingOp,
      spinLoweringOp_mul_self, zero_mul, add_zero,
      (spinLoweringOp_spinProjUpOp_comm_of_ne hjk).symm,
      spinLoweringOp_spinProjDownOp_comm_of_ne hjk.symm]
    module
  · rw [hE.1, hE.2.2.1, laxPolyMatrix_apply_one_zero, laxPolyMatrix_apply_one_one,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, ← mul_assoc, hsm.2.2.2.2.2.1, hsm.2.2.2.2.2.2.2, spinRaisingOp_mul_self,
      spinRaisingOp_mul_spinLoweringOp, zero_mul, add_zero, zero_add,
      spinRaisingOp_spinProjUpOp_comm_of_ne hjk.symm,
      (spinRaisingOp_spinProjDownOp_comm_of_ne hjk).symm]
    module
  · rw [hE.2.1, hE.2.2.2, laxPolyMatrix_apply_one_zero, laxPolyMatrix_apply_one_one,
      xxxRPoly_def, hsw]
    simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, ← mul_assoc, spinProjDownOp_mul_self, spinProjDownOp_mul_spinProjUpOp,
      hsm.2.2.2.2.2.2.1, hsm.2.2.1, zero_mul, add_zero,
      (spinLoweringOp_spinRaisingOp_comm_of_ne hjk).symm, spinProjDownOp_comm k j]
    module

/-- Subchain monodromy entries over `ks` commute with `siteSwapOp j k` when `j, k ∉ ks`. -/
lemma subMono_comm_siteSwapOp {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) {j k : Fin N}
    (ks : List (Fin N)) (hj : j ∉ ks) (hk : k ∉ ks) (a b : Fin 2) :
    subMono w u c ks a b * siteSwapOp j k = siteSwapOp j k * subMono w u c ks a b := by
  have hcomm_lax : ∀ i : Fin N, i ≠ j → i ≠ k → ∀ a' b' : Fin 2,
      laxMatrix (w i) u c i a' b' * siteSwapOp j k = siteSwapOp j k * laxMatrix (w i) u c i a' b' :=
    fun i hij hik a' b' ↦ by
      have hsw : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij hik
      have hbf : ∀ x : Fin N → Bool, bitSwap j k (bitFlip i x) = bitFlip i (bitSwap j k x) :=
        fun x ↦ by
          ext y; simp only [bitSwap_apply, bitFlip_apply]
          by_cases hy : y = i
          · subst hy; rw [hsw, Function.update_self, Function.update_self]
          · have hne' : Equiv.swap j k y ≠ i :=
              fun e ↦ hy ((Equiv.swap j k).injective (e.trans hsw.symm))
            rw [Function.update_of_ne hne', Function.update_of_ne hy, bitSwap_apply]
      rw [laxMatrix_apply, smul_mul_assoc, mul_smul_comm]; congr 1
      obtain rfl | rfl : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
      all_goals obtain rfl | rfl : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
      · simp only [laxPolyMatrix_apply_zero_zero, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one]
        congr 2; ext ψ x; simp [siteSwapOp_apply, spinProjUpOp_apply, bitSwap_apply, hsw]
      · simp only [laxPolyMatrix_apply_zero_one, smul_mul_assoc, mul_smul_comm]; congr 1
        ext ψ x; simp [siteSwapOp_apply, spinLoweringOp_apply, bitSwap_apply, hsw, hbf]
      · simp only [laxPolyMatrix_apply_one_zero, smul_mul_assoc, mul_smul_comm]; congr 1
        ext ψ x; simp [siteSwapOp_apply, spinRaisingOp_apply, bitSwap_apply, hsw, hbf]
      · simp only [laxPolyMatrix_apply_one_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one]
        congr 2; ext ψ x; simp [siteSwapOp_apply, spinProjDownOp_apply, bitSwap_apply, hsw]
  induction ks generalizing a b with
  | nil =>
    simp only [subMono_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons i ks ih =>
    have hij : i ≠ j := fun e ↦ hj (e ▸ List.mem_cons_self)
    have hik : i ≠ k := fun e ↦ hk (e ▸ List.mem_cons_self)
    have hj' : j ∉ ks := fun h ↦ hj (List.mem_cons_of_mem i h)
    have hk' : k ∉ ks := fun h ↦ hk (List.mem_cons_of_mem i h)
    simp only [subMono_cons, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_add]
    congr 1 <;> rw [mul_assoc, ih hj' hk' _ b, ← mul_assoc, hcomm_lax i hij hik, mul_assoc]

/-- Subchain monodromy entries over `ks` commute with `xxxRMatrix v c j k` when `j, k ∉ ks`. -/
lemma subMono_comm_xxxRMatrix {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) {j k : Fin N}
    (ks : List (Fin N)) (hj : j ∉ ks) (hk : k ∉ ks) (a b : Fin 2) :
    subMono w u c ks a b * xxxRMatrix v c j k = xxxRMatrix v c j k * subMono w u c ks a b := by
  rw [xxxRMatrix_def, xxxRPoly_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    subMono_comm_siteSwapOp w u c ks hj hk a b]

end InhomogeneitySweep

section OrderedRLegProducts

/-- Left-fold multiplication factoring `T` out to the left. -/
lemma list_foldl_mul_op {α R : Type*} [Monoid R] (f : α → R) (l : List α) (T : R) :
    l.foldl (fun A x ↦ A * f x) T = T * l.foldl (fun A x ↦ A * f x) 1 := by
  induction l generalizing T with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, one_mul]; rw [ih (T * f a), ih (f a), mul_assoc]

/-- Ordered product of rational XXX $R$-matrices with first leg fixed at site `j`. -/
noncomputable def rLegProd {N : ℕ} (j : Fin N) (c : ℂ) (ps : List (Fin N × ℂ)) :
    Module.End ℂ (QubitSpace N) := ps.foldl (fun T p ↦ T * xxxRMatrix p.2 c j p.1) 1

lemma rLegProd_def {N : ℕ} (j : Fin N) (c : ℂ) (ps : List (Fin N × ℂ)) :
    rLegProd j c ps = ps.foldl (fun T p ↦ T * xxxRMatrix p.2 c j p.1) 1 := by rfl

lemma rLegProd_cons {N : ℕ} (j : Fin N) (c : ℂ) (p : Fin N × ℂ) (ps : List (Fin N × ℂ)) :
    rLegProd j c (p :: ps) = xxxRMatrix p.2 c j p.1 * rLegProd j c ps := by
  simp only [rLegProd_def, List.foldl_cons, one_mul]; exact list_foldl_mul_op _ ps _

lemma rLegProd_append {N : ℕ} (j : Fin N) (c : ℂ) (l₁ l₂ : List (Fin N × ℂ)) :
    rLegProd j c (l₁ ++ l₂) = rLegProd j c l₁ * rLegProd j c l₂ := by
  induction l₁ with
  | nil => simp [rLegProd_def]
  | cons p l₁ ih => rw [List.cons_append, rLegProd_cons, rLegProd_cons, ih, mul_assoc]

lemma rLegProd_map_congr {N : ℕ} (j : Fin N) (c : ℂ) {f g : Fin N → ℂ} (ms : List (Fin N))
    (h : ∀ m ∈ ms, f m = g m) :
    rLegProd j c (ms.map fun m ↦ (m, f m)) = rLegProd j c (ms.map fun m ↦ (m, g m)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, rLegProd_cons, h m List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem m hx)]

/-- Commutation of a single $R$-matrix with a disjoint ordered leg product. -/
lemma xxxRMatrix_comm_rLegProd {N : ℕ} {j k m : Fin N} (u c : ℂ) (hjk : j ≠ k)
    (hkm : k ≠ m) (ps : List (Fin N × ℂ)) (h1 : ∀ p ∈ ps, p.1 ≠ j) (h2 : ∀ p ∈ ps, p.1 ≠ m) :
    xxxRMatrix u c j m * rLegProd k c ps = rLegProd k c ps * xxxRMatrix u c j m := by
  induction ps with
  | nil => simp [rLegProd_def]
  | cons p ps ih =>
    rw [rLegProd_cons, ← mul_assoc, xxxRMatrix_disjoint_comm u p.2 c c hjk
      (h1 p List.mem_cons_self).symm hkm.symm (h2 p List.mem_cons_self).symm, mul_assoc,
      ih (fun q hq ↦ h1 q (List.mem_cons_of_mem p hq))
        (fun q hq ↦ h2 q (List.mem_cons_of_mem p hq)), ← mul_assoc]

/-- Commutation of two ordered leg products on mutually disjoint target site lists. -/
lemma rLegProd_comm_disjoint {N : ℕ} {j k : Fin N} (c : ℂ) (hjk : j ≠ k)
    (ps₁ ps₂ : List (Fin N × ℂ)) (h0 : ∀ p ∈ ps₁, p.1 ≠ j) (h1 : ∀ p ∈ ps₁, p.1 ≠ k)
    (h2 : ∀ p ∈ ps₂, p.1 ≠ j) (h12 : ∀ p₁ ∈ ps₁, ∀ p₂ ∈ ps₂, p₁.1 ≠ p₂.1) :
    rLegProd j c ps₁ * rLegProd k c ps₂ = rLegProd k c ps₂ * rLegProd j c ps₁ := by
  induction ps₁ with
  | nil => simp [rLegProd_def]
  | cons p ps₁ ih =>
    have hc := xxxRMatrix_comm_rLegProd p.2 c hjk (h1 p List.mem_cons_self).symm ps₂ h2
      fun q hq ↦ (h12 p List.mem_cons_self q hq).symm
    rw [rLegProd_cons, mul_assoc, ih (fun q hq ↦ h0 q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ h1 q (List.mem_cons_of_mem p hq))
      (fun q₁ hq₁ q₂ hq₂ ↦ h12 q₁ (List.mem_cons_of_mem p hq₁) q₂ hq₂), ← mul_assoc, hc, mul_assoc]

/-- Yang--Baxter sliding identity: `xxxRMatrix d c j k` intertwines ordered leg products on `j`
and `k` whenever `a m - b m = d` along a duplicate-free list `ms` disjoint from `{j, k}`. -/
lemma rLegProd_ybe_slide {N : ℕ} {j k : Fin N} (c : ℂ) (hjk : j ≠ k) (ms : List (Fin N))
    (hnd : ms.Nodup) (hne : ∀ m ∈ ms, m ≠ j ∧ m ≠ k) (a b : Fin N → ℂ) (d : ℂ)
    (hd : ∀ m ∈ ms, a m - b m = d) :
    xxxRMatrix d c j k * rLegProd j c (ms.map fun m ↦ (m, a m)) *
        rLegProd k c (ms.map fun m ↦ (m, b m)) =
      rLegProd k c (ms.map fun m ↦ (m, b m)) * rLegProd j c (ms.map fun m ↦ (m, a m)) *
        xxxRMatrix d c j k := by
  induction ms with
  | nil => simp [rLegProd_def]
  | cons m ms ih =>
    rw [List.nodup_cons] at hnd
    have hmj := (hne m List.mem_cons_self).1; have hmk := (hne m List.mem_cons_self).2
    have hab : a m - d = b m := by linear_combination hd m List.mem_cons_self
    let La := ms.map fun x ↦ (x, a x); let Lb := ms.map fun x ↦ (x, b x)
    have hc1 := xxxRMatrix_comm_rLegProd (b m) c hjk.symm hmj.symm La
      (fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact (hne x (List.mem_cons_of_mem m hx)).2)
      (fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact fun e ↦ hnd.1 (e ▸ hx))
    have hc2 := xxxRMatrix_comm_rLegProd (a m) c hjk hmk.symm Lb
      (fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact (hne x (List.mem_cons_of_mem m hx)).1)
      (fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact fun e ↦ hnd.1 (e ▸ hx))
    have hybe := xxxRMatrix_yangBaxter hjk hmj.symm hmk.symm d (a m) c
    rw [hab] at hybe
    have ih' := ih hnd.2 (fun x hx ↦ hne x (List.mem_cons_of_mem m hx))
      fun x hx ↦ hd x (List.mem_cons_of_mem m hx)
    simp only [List.map_cons, rLegProd_cons]
    change xxxRMatrix d c j k * (xxxRMatrix (a m) c j m * rLegProd j c La) *
        (xxxRMatrix (b m) c k m * rLegProd k c Lb) =
      xxxRMatrix (b m) c k m * rLegProd k c Lb *
        (xxxRMatrix (a m) c j m * rLegProd j c La) * xxxRMatrix d c j k
    change xxxRMatrix d c j k * rLegProd j c La * rLegProd k c Lb =
        rLegProd k c Lb * rLegProd j c La * xxxRMatrix d c j k at ih'
    calc xxxRMatrix d c j k * (xxxRMatrix (a m) c j m * rLegProd j c La) *
          (xxxRMatrix (b m) c k m * rLegProd k c Lb)
        = xxxRMatrix d c j k * xxxRMatrix (a m) c j m *
            (rLegProd j c La * xxxRMatrix (b m) c k m) * rLegProd k c Lb := by simp only [mul_assoc]
      _ = (xxxRMatrix d c j k * xxxRMatrix (a m) c j m * xxxRMatrix (b m) c k m) *
            rLegProd j c La * rLegProd k c Lb := by rw [← hc1]; simp only [mul_assoc]
      _ = xxxRMatrix (b m) c k m * xxxRMatrix (a m) c j m *
            (xxxRMatrix d c j k * rLegProd j c La * rLegProd k c Lb) := by
              rw [hybe]; simp only [mul_assoc]
      _ = xxxRMatrix (b m) c k m * (xxxRMatrix (a m) c j m * rLegProd k c Lb) *
            rLegProd j c La * xxxRMatrix d c j k := by rw [ih']; simp only [mul_assoc]
      _ = _ := by rw [hc2]; simp only [mul_assoc]

/-- Interval splitting of `(List.finRange N).take k.1` and `.drop (j.1 + 1)` when `j < k`. -/
lemma finRange_split_lt {N : ℕ} {j k : Fin N} (hlt : j < k) :
    (List.finRange N).take k.val = (List.finRange N).take j.val ++
      j :: ((List.finRange N).take k.val).drop (j.val + 1) ∧
    (List.finRange N).drop (j.val + 1) =
      ((List.finRange N).take k.val).drop (j.val + 1) ++ k :: (List.finRange N).drop (k.val +
          1) := by
  have hk_len : ((List.finRange N).take k.val).length = k.val := by simp [k.isLt.le]
  have h1 : (List.finRange N).take k.val = (List.finRange N).take j.val ++
      j :: ((List.finRange N).take k.val).drop (j.val + 1) := by
    have ht := (List.take_append_drop j.val ((List.finRange N).take k.val)).symm
    have htl : ((List.finRange N).take k.val).take j.val = (List.finRange N).take j.val := by
      rw [List.take_take, Nat.min_eq_left hlt.le]
    have hdl : ((List.finRange N).take k.val).drop j.val =
        j :: ((List.finRange N).take k.val).drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [hk_len]; exact hlt)]
      congr 1; simp [List.getElem_take, List.getElem_finRange]
    rw [← htl, ← hdl]; exact ht
  have h2 : (List.finRange N).drop (j.val + 1) =
      ((List.finRange N).take k.val).drop (j.val + 1) ++ k :: (List.finRange N).drop (k.val +
          1) := by
    have hfr : List.finRange N =
      (List.finRange N).take k.val ++ k :: (List.finRange N).drop (k.val + 1) := by
      have ht := (List.take_append_drop k.val (List.finRange N)).symm
      have hdk : (List.finRange N).drop k.val = k :: (List.finRange N).drop (k.val + 1) := by
        simpa [List.getElem_finRange] using
          List.drop_eq_getElem_cons (i := k.val) (l := List.finRange N) (by simp)
      rwa [hdk] at ht
    have hdrop := congrArg (List.drop (j.val + 1)) hfr
    rw [List.drop_append, hk_len, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hlt)] at hdrop
    simpa using hdrop
  exact ⟨h1, h2⟩

/-- Conjugating `xxxRMatrix u c i k` by `siteSwapOp i j` exchanges leg `i` and leg `j`. -/
lemma siteSwapOp_mul_xxxRMatrix {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (u c : ℂ) :
    siteSwapOp i j * xxxRMatrix u c i k = xxxRMatrix u c j k * siteSwapOp i j := by
  have hb := (siteSwapOp_braid_left hjk hij.symm hik.symm).1
  rw [siteSwapOp_comm_indices j i, siteSwapOp_comm_indices k i] at hb
  rw [xxxRMatrix_def, xxxRPoly_def, xxxRMatrix_def, xxxRPoly_def, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, hb]

end OrderedRLegProducts

section LaxDifferentiability

/-- Complex differentiability in `w` of `laxMatrix (w k) u c k a b` away from `w k - u = c`. -/
lemma differentiableAt_laxMatrix {N : ℕ} (u c : ℂ) (k : Fin N) (a b : Fin 2)
    {w : Fin N → ℂ} (hw : w k - u - c ≠ 0) :
    DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦
      LinearMap.toContinuousLinearMap (laxMatrix (w' k) u c k a b)) w := by
  have hk : DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦ w' k) w := differentiableAt_apply k w
  have hinv : DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦ (w' k - u - c)⁻¹) w :=
    ((hk.sub_const u).sub_const c).inv hw
  have hne_nhds : ∀ᶠ w' : Fin N → ℂ in nhds w, w' k - u - c ≠ 0 :=
    ((hk.continuousAt.sub continuousAt_const).sub continuousAt_const).eventually_ne hw
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · have hev : (fun w' : Fin N →
    ℂ ↦ LinearMap.toContinuousLinearMap (laxMatrix (w' k) u c k 0 0)) =ᶠ[nhds w]
        fun w' ↦ (1 : QubitSpace N →L[ℂ] QubitSpace N) +
          ((w' k - u - c)⁻¹ * c) • (1 - LinearMap.toContinuousLinearMap (spinProjUpOp k)) := by
      filter_upwards [hne_nhds] with w' hw'
      ext1 ψ
      simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self,
        LinearMap.coe_toContinuousLinearMap', laxMatrix_apply, laxPolyMatrix_apply_zero_zero,
        LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
        smul_sub, smul_smul]
      rw [show (w' k - u - c)⁻¹ * (w' k - u) = 1 + (w' k - u - c)⁻¹ * c by field_simp; ring,
        add_smul, one_smul]
      abel
    exact ((differentiableAt_const _).add
      ((hinv.mul_const c).smul (differentiableAt_const _))).congr_of_eventuallyEq hev
  · have heq : (fun w' : Fin N → ℂ ↦ LinearMap.toContinuousLinearMap (laxMatrix (w' k) u c k 0 1)) =
        fun w' ↦ ((w' k - u -
          c)⁻¹ * (-c)) • LinearMap.toContinuousLinearMap (spinLoweringOp k) := by
      ext1 w'; ext1 ψ; simp [laxMatrix_apply, laxPolyMatrix_apply_zero_one, smul_smul]
    rw [heq]; exact (hinv.mul_const (-c)).smul (differentiableAt_const _)
  · have heq : (fun w' : Fin N → ℂ ↦ LinearMap.toContinuousLinearMap (laxMatrix (w' k) u c k 1 0)) =
        fun w' ↦ ((w' k - u - c)⁻¹ * (-c)) • LinearMap.toContinuousLinearMap (spinRaisingOp k) := by
      ext1 w'; ext1 ψ; simp [laxMatrix_apply, laxPolyMatrix_apply_one_zero, smul_smul]
    rw [heq]; exact (hinv.mul_const (-c)).smul (differentiableAt_const _)
  · have hev : (fun w' : Fin N →
    ℂ ↦ LinearMap.toContinuousLinearMap (laxMatrix (w' k) u c k 1 1)) =ᶠ[nhds w]
        fun w' ↦ (1 : QubitSpace N →L[ℂ] QubitSpace N) +
          ((w' k - u - c)⁻¹ * c) • (1 - LinearMap.toContinuousLinearMap (spinProjDownOp k)) := by
      filter_upwards [hne_nhds] with w' hw'
      ext1 ψ
      simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self,
        LinearMap.coe_toContinuousLinearMap', laxMatrix_apply, laxPolyMatrix_apply_one_one,
        LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
        smul_sub, smul_smul]
      rw [show (w' k - u - c)⁻¹ * (w' k - u) = 1 + (w' k - u - c)⁻¹ * c by field_simp; ring,
        add_smul, one_smul]
      abel
    exact ((differentiableAt_const _).add
      ((hinv.mul_const c).smul (differentiableAt_const _))).congr_of_eventuallyEq hev

/-- Complex differentiability in `w` of subchain monodromy entries away from Lax poles on `ks`. -/
lemma differentiableAt_subMono {N : ℕ} (u c : ℂ) (ks : List (Fin N)) (a b : Fin 2)
    {w : Fin N → ℂ} (hw : ∀ k ∈ ks, w k - u - c ≠ 0) :
    DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦
      LinearMap.toContinuousLinearMap (subMono w' u c ks a b)) w := by
  induction ks generalizing a b with
  | nil => simp only [subMono_nil]; exact differentiableAt_const _
  | cons k ks ih =>
    have hk := hw k List.mem_cons_self
    have hks : ∀ k' ∈ ks, w k' - u - c ≠ 0 := fun k' hk' ↦ hw k' (List.mem_cons_of_mem k hk')
    have hsum : (fun w' : Fin N → ℂ ↦
          LinearMap.toContinuousLinearMap (subMono w' u c (k :: ks) a b)) =
        ∑ d : Fin 2, (fun w' ↦ LinearMap.toContinuousLinearMap (laxMatrix (w' k) u c k a d)) *
          fun w' ↦ LinearMap.toContinuousLinearMap (subMono w' u c ks d b) := by
      ext1 w'; simp [Finset.sum_apply, Pi.mul_apply, subMono_cons, Matrix.mul_apply,
        Module.End.mul_eq_comp, LinearMap.toContinuousLinearMap_comp, ContinuousLinearMap.mul_def]
    rw [hsum]
    exact DifferentiableAt.sum fun d _ ↦
      (differentiableAt_laxMatrix u c k a d hk).mul (ih d b hks)

end LaxDifferentiability

end XXXSpinChain

end
