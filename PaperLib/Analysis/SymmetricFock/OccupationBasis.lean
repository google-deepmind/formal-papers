/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.QuantumFidelity
public import PaperLib.Analysis.SymmetricFock.Weyl
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Multi-Mode Fock Occupation Bases, Displaced Thermal States, and Coherent Overlaps

Multi-mode bosonic Fock occupation bases, geometric thermal states, displaced thermal states,
and coherent-state overlap formulas on $\Gamma_{\mathrm{sym}}(\mathbb{C}^k)$:

1. **Bargmann occupation isometry and Fock occupation basis**: canonical linear isometric
   equivalence `SymmetricFock.bargmannIsometry`
   $\Phi_k : \Gamma_{\mathrm{sym}}(\mathbb{C}^k) \simeq_{\ell i} \ell^2(\mathbb{N}^k, \mathbb{C})$
   and orthonormal Hilbert basis `SymmetricFock.fockOccupationBasis`
   $(|n\rangle)_{n \in \mathbb{N}^k}$ with $|0\rangle = \Omega$.
2. **Diagonal occupation operators and displaced thermal states**: bounded diagonal operators
   `SymmetricFock.fockDiagOp` in the Fock occupation basis, single-mode geometric thermal weights
   `SymmetricFock.thermalWeight` $w_N(n)$ ($N \ge 0$), multi-mode thermal state
   `SymmetricFock.thermalState` $S_N^k(0)$, and displaced thermal state
   `SymmetricFock.displacedThermalState` $S_N^k(\alpha) = W(\alpha) S_N^k(0) W(\alpha)^*$,
   together with density-operator membership and the noiseless limit
   $S_0^k(\alpha) = |C(\alpha)\rangle\langle C(\alpha)|$.
3. **Coherent-state overlap identity**:
   $\mathrm{tr}(S_N^k(\alpha) |C(\beta)\rangle\langle C(\beta)|)
   = (N + 1)^{-k} \exp(-\|\alpha - \beta\|^2 / (N + 1)) \le \exp(-\|\alpha - \beta\|^2 / (N + 1))$.

## Main declarations

- `SymmetricFock.bargmannIsometry`, `SymmetricFock.fockOccupationBasis`,
  `SymmetricFock.fockOccupationBasis_zero`: Bargmann occupation isomorphism and Fock basis.
- `SymmetricFock.fockDiagOp`, `SymmetricFock.fockDiagOp_apply_basis`,
  `SymmetricFock.fockDiagOp_nonneg_of_real`, `SymmetricFock.fockDiagOp_le_one_of_real`,
  `SymmetricFock.fockDiagOp_mem_traceClass_of_real`, `SymmetricFock.fockDiagOp_posSqrt_of_real`:
  diagonal occupation operators, Loewner order, trace-class membership, and square roots.
- `SymmetricFock.thermalWeight`, `SymmetricFock.multiThermalWeight`,
  `SymmetricFock.thermalState`, `SymmetricFock.displacedThermalState`,
  `SymmetricFock.isDensityOperator_displacedThermalState`,
  `SymmetricFock.displacedThermalState_zero_eq_rankOne_coherentState`: thermal and displaced
  thermal states and noiseless limit.
- `SymmetricFock.operatorTrace_displacedThermalState_comp_rankOne_coherentState`,
  `SymmetricFock.re_operatorTrace_displacedThermalState_comp_rankOne_coherentState_le_exp`:
  exact coherent-state overlap and exponential upper bound.

## References

* Gökhan Elmas, Janis Nötzel, *Deterministic Multi-User Identification over Bosonic Channels*,
  arXiv:2604.22804 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace lp Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Bargmann Occupation Isometry and Multi-Mode Fock Basis -/

section BargmannBasis

private def finFunSuccEquiv (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) where
  toFun n := (n 0, fun j ↦ n j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv n := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

/-- Tail-mode projection `EuclideanSpace ℂ (Fin (k + 1)) → EuclideanSpace ℂ (Fin k)`. -/
def tailModeVec {k : ℕ} (α : EuclideanSpace ℂ (Fin (k + 1))) :
    EuclideanSpace ℂ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ α.ofLp j.succ)

/-- Coordinate evaluation of `SymmetricFock.tailModeVec`. -/
@[simp]
theorem tailModeVec_ofLp {k : ℕ} (α : EuclideanSpace ℂ (Fin (k + 1))) (j : Fin k) :
    (tailModeVec α).ofLp j = α.ofLp j.succ := rfl

private theorem summable_inv_sqrt_factorial :
    Summable (fun m : ℕ ↦ (Real.sqrt (m.factorial : ℝ))⁻¹) := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hexp : Summable (fun m : ℕ ↦ (4 : ℝ) ^ m / (m.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (4 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((hgeom.add hexp).mul_left (1 / 2 : ℝ))
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hpow_mul : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have hsq1 : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hsq2 : ((2 : ℝ) ^ m / Real.sqrt (m.factorial : ℝ)) ^ 2 =
      (4 : ℝ) ^ m / (m.factorial : ℝ) := by
    rw [div_pow, Real.sq_sqrt hfac.le, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hamgm : (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m / Real.sqrt (m.factorial : ℝ)) ≤
      (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ m) ^ 2 + ((2 : ℝ) ^ m / Real.sqrt (m.factorial : ℝ)) ^ 2) := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ m - (2 : ℝ) ^ m / Real.sqrt (m.factorial : ℝ))]
  calc (Real.sqrt (m.factorial : ℝ))⁻¹
      = ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) / Real.sqrt (m.factorial : ℝ) := by rw [hpow_mul, one_div]
    _ = (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m / Real.sqrt (m.factorial : ℝ)) := mul_div_assoc _ _ _
    _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ m) ^ 2 + ((2 : ℝ) ^ m / Real.sqrt (m.factorial : ℝ)) ^ 2) :=
        hamgm
    _ = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ m + (4 : ℝ) ^ m / (m.factorial : ℝ)) := by rw [hsq1, hsq2]

private theorem eq_zero_of_summable_norm_of_hasSum_real_pow {a : ℕ → ℂ}
    (ha_sum : Summable (fun k : ℕ ↦ ‖a k‖))
    (hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, a (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsplit := (hasSum_nat_add_iff' m).mpr (hsum t)
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsplit
      have hpow_ne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := hsplit.mul_right (((t : ℂ) ^ m)⁻¹)
      rw [zero_mul] at hmul
      refine (hmul.congr_fun fun j ↦ ?_).tsum_eq
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
    have htail_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr ha_sum).congr fun j ↦
        congrArg (fun k ↦ ‖a k‖) (by omega)
    let C : ℝ := ∑' j : ℕ, ‖a (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖a m‖ ≤ t * C := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'
      have hsum_j : Summable (fun j : ℕ ↦ a (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr ha_sum) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      rw [hsum_j.tsum_eq_zero_add] at h0
      simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have ham : a m = -∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1) :=
        eq_neg_of_add_eq_zero_left h0
      have hbound : ∀ j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖a (j + 1 + m)‖ := fun j ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le
      have hshift_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (htail_sum.mul_left t)
      calc
        ‖a m‖ = ‖∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by rw [ham, norm_neg]
        _ ≤ ∑' j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hshift_sum
        _ ≤ ∑' j : ℕ, t * ‖a (j + 1 + m)‖ :=
          Summable.tsum_le_tsum hbound hshift_sum (htail_sum.mul_left t)
        _ = t * C := tsum_mul_left
    have htend : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) * C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const C
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend
      fun (k : ℕ) ↦ hle (((k : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

/-- Bargmann occupation-number coefficient
`n ↦ ∏ j, α_j^(n_j) / √(n_j!)` for `α : EuclideanSpace ℂ (Fin k)`. -/
def bargmannCoeff (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) : ℂ :=
  ∏ j : Fin k, α.ofLp j ^ n j / (Real.sqrt ((n j).factorial : ℝ) : ℂ)

/-- Unfolding lemma for `bargmannCoeff`. -/
theorem bargmannCoeff_def (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) :
    bargmannCoeff k α n =
      ∏ j : Fin k, α.ofLp j ^ n j / (Real.sqrt ((n j).factorial : ℝ) : ℂ) := rfl

/-- Mode-splitting recurrence for `SymmetricFock.bargmannCoeff` on `Fin (k + 1) → ℕ`. -/
theorem bargmannCoeff_succ (k : ℕ) (α : EuclideanSpace ℂ (Fin (k + 1)))
    (m : ℕ) (n' : Fin k → ℕ) :
    bargmannCoeff (k + 1) α (Fin.cons m n') =
      (α.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) * bargmannCoeff k (tailModeVec α) n' := by
  simp only [bargmannCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- Squared modulus of a single-mode Bargmann occupation coefficient. -/
theorem norm_sq_bargmannCoeff_single (z : ℂ) (m : ℕ) :
    ‖z ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2 = (‖z‖ ^ 2) ^ m / (m.factorial : ℝ) := by
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hpos.le, ← pow_mul, mul_comm m 2, pow_mul]

/-- Square-summability of `bargmannCoeff k α` on `Fin k → ℕ`. -/
theorem memℓp_bargmannCoeff (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) :
    Memℓp (bargmannCoeff k α) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  induction k with
  | zero =>
    exact (hasSum_single (0 : Fin 0 → ℕ) fun b hb ↦
      False.elim (hb (funext fun i ↦ Fin.elim0 i))).summable
  | succ k ih =>
    rw [← (finFunSuccEquiv k).symm.summable_iff]
    have h0 : Summable (fun m : ℕ ↦ ‖α.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) := by
      simpa only [norm_sq_bargmannCoeff_single] using
        (NormedSpace.expSeries_div_hasSum_exp (‖α.ofLp 0‖ ^ 2)).summable
    have hprod := h0.mul_of_nonneg (ih (tailModeVec α)) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    refine hprod.congr fun p ↦ ?_
    change _ = ‖bargmannCoeff (k + 1) α (Fin.cons p.1 p.2)‖ ^ 2
    rw [bargmannCoeff_succ, norm_mul, mul_pow]

/-- Coherent vector `bargmannCoeff k α` in `lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2`. -/
def bargmannVec (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) :
    lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 :=
  ⟨bargmannCoeff k α, memℓp_bargmannCoeff k α⟩

/-- Coordinate evaluation of `SymmetricFock.bargmannVec`. -/
@[simp]
theorem bargmannVec_apply (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) :
    bargmannVec k α n = bargmannCoeff k α n := rfl

private lemma summable_norm_mul_bargmannCoeff (k : ℕ) (α β : EuclideanSpace ℂ (Fin k)) :
    Summable (fun n : Fin k → ℕ ↦ ‖star (bargmannCoeff k α n) * bargmannCoeff k β n‖) := by
  refine (lp.summable_inner (𝕜 := ℂ) (bargmannVec k α) (bargmannVec k β)).norm.congr fun n ↦ ?_
  rw [RCLike.inner_apply, bargmannVec_apply, bargmannVec_apply, ← Complex.star_def, mul_comm]

/-- Reproducing-kernel inner product on `lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2`:
`⟪bargmannVec k α, bargmannVec k β⟫_ℂ = Complex.exp ⟪α, β⟫_ℂ`. -/
theorem inner_bargmannVec (k : ℕ) (α β : EuclideanSpace ℂ (Fin k)) :
    ⟪bargmannVec k α, bargmannVec k β⟫_ℂ = Complex.exp ⟪α, β⟫_ℂ := by
  induction k with
  | zero =>
    rw [lp.inner_eq_tsum,
      tsum_eq_single (0 : Fin 0 → ℕ) (fun b hb ↦ False.elim (hb (funext fun i ↦ Fin.elim0 i)))]
    have hip : ⟪α, β⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]; simp
    simp [bargmannVec, bargmannCoeff, hip]
  | succ k ih =>
    rw [lp.inner_eq_tsum, ← (finFunSuccEquiv k).symm.tsum_eq]
    have hsingle : HasSum
        (fun m : ℕ ↦ (star (α.ofLp 0) * β.ofLp 0) ^ m / (m.factorial : ℂ))
        (Complex.exp (star (α.ofLp 0) * β.ofLp 0)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (star (α.ofLp 0) * β.ofLp 0)
    have hterm1 : ∀ m : ℕ,
        star (α.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) *
          (β.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) =
        (star (α.ofLp 0) * β.ofLp 0) ^ m / (m.factorial : ℂ) := by
      intro m
      have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
      rw [star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
    have hs1 : Summable (fun m : ℕ ↦
        ‖star (α.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) *
          (β.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ))‖) := by
      simp_rw [hterm1]
      refine Summable.of_norm_bounded
        ((NormedSpace.expSeries_div_hasSum_exp (‖star (α.ofLp 0) * β.ofLp 0‖)).summable)
        fun m ↦ ?_
      rw [norm_norm, norm_div, norm_pow, Complex.norm_natCast]
    have hs2 := summable_norm_mul_bargmannCoeff k (tailModeVec α) (tailModeVec β)
    have hcongr : (fun p : ℕ × (Fin k → ℕ) ↦
        ⟪bargmannVec (k + 1) α ((finFunSuccEquiv k).symm p),
          bargmannVec (k + 1) β ((finFunSuccEquiv k).symm p)⟫_ℂ) =
        fun p : ℕ × (Fin k → ℕ) ↦
          (star (α.ofLp 0 ^ p.1 / (Real.sqrt (p.1.factorial : ℝ) : ℂ)) *
            (β.ofLp 0 ^ p.1 / (Real.sqrt (p.1.factorial : ℝ) : ℂ))) *
          (star (bargmannCoeff k (tailModeVec α) p.2) *
            bargmannCoeff k (tailModeVec β) p.2) := by
      ext ⟨m, n'⟩
      simp only [finFunSuccEquiv, Equiv.coe_fn_symm_mk, bargmannVec_apply, RCLike.inner_apply,
        bargmannCoeff_succ, map_mul, Complex.star_def]
      ring
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm hs1 hs2]
    have htsum1 : (∑' m : ℕ,
        star (α.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)) *
          (β.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ))) =
        Complex.exp (star (α.ofLp 0) * β.ofLp 0) := by
      simp_rw [hterm1]
      exact hsingle.tsum_eq
    have htsum2 : (∑' n' : Fin k → ℕ,
        star (bargmannCoeff k (tailModeVec α) n') * bargmannCoeff k (tailModeVec β) n') =
        Complex.exp ⟪tailModeVec α, tailModeVec β⟫_ℂ := by
      have hih := ih (tailModeVec α) (tailModeVec β)
      rw [lp.inner_eq_tsum] at hih
      rw [← hih]
      refine tsum_congr fun n' ↦ ?_
      rw [bargmannVec_apply, bargmannVec_apply, RCLike.inner_apply, mul_comm]
      rfl
    rw [htsum1, htsum2, ← Complex.exp_add]
    congr 1
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
    simp [tailModeVec, mul_comm]

private lemma fin_cons_injective {α : Type*} {k : ℕ} (r : α) :
    Function.Injective (@Fin.cons k (fun _ ↦ α) r) :=
  fun _ _ h ↦ funext fun j ↦ by simpa using congrFun h j.succ

private def sliceLp {k : ℕ} (φ : lp (fun _ : (Fin (k + 1) → ℕ) ↦ ℂ) 2) (r : ℕ) :
    lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 :=
  ⟨fun n' ↦ φ (Fin.cons r n'), by
    have hφ_sum : Summable (fun n : Fin (k + 1) → ℕ ↦ ‖φ n‖ ^ 2) := by
      have hm : Memℓp (fun n ↦ φ n) 2 := φ.memℓp
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
    change Memℓp (fun n' ↦ φ (Fin.cons r n')) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hφ_sum.comp_injective (fin_cons_injective r)⟩

private lemma norm_sliceLp_le {k : ℕ} (φ : lp (fun _ : (Fin (k + 1) → ℕ) ↦ ℂ) 2) (r : ℕ) :
    ‖sliceLp φ r‖ ≤ ‖φ‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two, ← Real.rpow_two,
    ← h2, lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hφ_sum : Summable (fun n : Fin (k + 1) → ℕ ↦ ‖φ n‖ ^ 2) := by
    have hm : Memℓp (fun n ↦ φ n) 2 := φ.memℓp
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
  let g : ℕ × (Fin k → ℕ) → ℝ := fun p ↦ ‖φ ((finFunSuccEquiv k).symm p)‖ ^ 2
  have hprod_sum : Summable g := (finFunSuccEquiv k).symm.summable_iff.mpr hφ_sum
  have hrow : ∀ r' : ℕ, Summable (fun n' : Fin k → ℕ ↦ g (r', n')) :=
    fun r' ↦ hφ_sum.comp_injective (fin_cons_injective r')
  have htsum_eq : (∑' n : Fin (k + 1) → ℕ, ‖φ n‖ ^ 2) = ∑' p : ℕ × (Fin k → ℕ), g p :=
    ((finFunSuccEquiv k).symm.tsum_eq (fun n ↦ ‖φ n‖ ^ 2)).symm
  rw [htsum_eq, hprod_sum.tsum_prod' hrow]
  have houter : Summable (fun r' : ℕ ↦ ∑' n' : Fin k → ℕ, g (r', n')) :=
    ((summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mp hprod_sum).2
  exact Summable.le_tsum houter r fun r' _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _

private lemma eq_zero_of_forall_inner_bargmannVec_eq_zero (k : ℕ)
    {φ : lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2} (hφ : ∀ α, ⟪φ, bargmannVec k α⟫_ℂ = 0) :
    φ = 0 := by
  induction k with
  | zero =>
    refine lp.ext (funext fun n ↦ ?_)
    have hn : n = 0 := funext fun i ↦ Fin.elim0 i
    subst hn
    have h0 := hφ 0
    rw [lp.inner_eq_tsum,
      tsum_eq_single (0 : Fin 0 → ℕ) (fun b hb ↦ False.elim (hb (funext fun i ↦ Fin.elim0 i)))]
      at h0
    simp only [RCLike.inner_apply, bargmannVec_apply, bargmannCoeff_def, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, map_eq_zero] at h0
    rw [h0]
    rfl
  | succ k ih =>
    have hstep : ∀ (m : ℕ), sliceLp φ m = 0 := by
      intro m
      refine ih fun α ↦ ?_
      let coeff : ℕ → ℂ := fun r ↦
        ((Real.sqrt (r.factorial : ℝ) : ℂ)⁻¹) *
          ∑' n' : Fin k → ℕ, star (φ (Fin.cons r n')) * bargmannCoeff k α n'
      have hbound : ∀ r : ℕ, ‖coeff r‖ ≤
          (Real.sqrt (r.factorial : ℝ))⁻¹ * (‖φ‖ * ‖bargmannVec k α‖) := by
        intro r
        have hcs : ‖∑' n' : Fin k → ℕ, star (φ (Fin.cons r n')) * bargmannCoeff k α n'‖ ≤
            ‖sliceLp φ r‖ * ‖bargmannVec k α‖ := by
          have heq : (∑' n' : Fin k → ℕ, star (φ (Fin.cons r n')) * bargmannCoeff k α n') =
              ⟪sliceLp φ r, bargmannVec k α⟫_ℂ := by
            rw [lp.inner_eq_tsum]
            refine tsum_congr fun n' ↦ ?_
            rw [RCLike.inner_apply, bargmannVec_apply, mul_comm]
            rfl
          rw [heq]
          exact norm_inner_le_norm (sliceLp φ r) (bargmannVec k α)
        dsimp only [coeff]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right (norm_sliceLp_le φ r)
          (norm_nonneg _))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hcoeff_sum : Summable (fun r : ℕ ↦ ‖coeff r‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
          (summable_inv_sqrt_factorial.mul_right (‖φ‖ * ‖bargmannVec k α‖))
      have hpow : ∀ t : ℝ, HasSum (fun r : ℕ ↦ coeff r * (t : ℂ) ^ r) 0 := fun t ↦ by
        let αt : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 (Fin.cons (t : ℂ) α.ofLp)
        have hinner := lp.summable_inner (𝕜 := ℂ) φ (bargmannVec (k + 1) αt)
        have htsum0 : (∑' n : Fin (k + 1) → ℕ, ⟪φ n, bargmannVec (k + 1) αt n⟫_ℂ) = 0 := by
          rw [← lp.inner_eq_tsum]; exact hφ αt
        have hsum_orig :
            HasSum (fun n : Fin (k + 1) → ℕ ↦ ⟪φ n, bargmannVec (k + 1) αt n⟫_ℂ) 0 := by
          rw [← htsum0]
          exact hinner.hasSum
        let g : ℕ × (Fin k → ℕ) → ℂ := fun p ↦
          ⟪φ ((finFunSuccEquiv k).symm p), bargmannVec (k + 1) αt ((finFunSuccEquiv k).symm p)⟫_ℂ
        have hre : HasSum g 0 := (finFunSuccEquiv k).symm.hasSum_iff.mpr hsum_orig
        have hnorm_prod : Summable (fun p : ℕ × (Fin k → ℕ) ↦ ‖g p‖) :=
          (finFunSuccEquiv k).symm.summable_iff.mpr hinner.norm
        have hprod_sum : Summable g := Summable.of_norm hnorm_prod
        have hrow_c : ∀ r : ℕ, Summable (fun n' : Fin k → ℕ ↦ g (r, n')) :=
          fun r ↦ hinner.comp_injective (fin_cons_injective r)
        have houter_sum : Summable (fun r : ℕ ↦ ∑' n' : Fin k → ℕ, g (r, n')) :=
          Summable.of_norm_bounded
            (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm_prod).2)
            fun r ↦ norm_tsum_le_tsum_norm (hrow_c r).norm
        have houter_has : HasSum (fun r : ℕ ↦ ∑' n' : Fin k → ℕ, g (r, n')) 0 := by
          rw [← hre.tsum_eq, hprod_sum.tsum_prod' hrow_c]
          exact houter_sum.hasSum
        refine houter_has.congr_fun fun r ↦ ?_
        have htail_eq : tailModeVec αt = α :=
          PiLp.ext fun j ↦ by simp [tailModeVec, αt]
        have hcongr_row : (fun n' : Fin k → ℕ ↦ g (r, n')) =
            fun n' : Fin k → ℕ ↦
              ((Real.sqrt (r.factorial : ℝ) : ℂ)⁻¹ * (t : ℂ) ^ r) *
                (star (φ (Fin.cons r n')) * bargmannCoeff k α n') := by
          ext n'
          simp only [g, finFunSuccEquiv, Equiv.coe_fn_symm_mk, bargmannVec_apply,
            RCLike.inner_apply, bargmannCoeff_succ, htail_eq, αt,
            Fin.cons_zero, div_eq_mul_inv, Complex.star_def]
          ring
        rw [hcongr_row, tsum_mul_left]
        dsimp only [coeff]
        ring
      have h0 := eq_zero_of_summable_norm_of_hasSum_real_pow hcoeff_sum hpow m
      dsimp only [coeff] at h0
      have hne : ((Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne')
      have hsum_zero := (mul_eq_zero.mp h0).resolve_left hne
      rw [lp.inner_eq_tsum, ← hsum_zero]
      refine tsum_congr fun n' ↦ ?_
      rw [RCLike.inner_apply, bargmannVec_apply, mul_comm]
      rfl
    refine lp.ext (funext fun n ↦ ?_)
    have hn : n = Fin.cons (n 0) (fun j : Fin k ↦ n j.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hn]
    exact congrFun (lp.ext_iff.mp (hstep (n 0))) (fun j : Fin k ↦ n j.succ)

/-- Linear combination map `(EuclideanSpace ℂ (Fin k) →₀ ℂ) →ₗ[ℂ] lp (Fin k → ℕ) 2`
sending `δ_α` to `bargmannVec k α`. -/
def bargmannCombo (k : ℕ) :
    (EuclideanSpace ℂ (Fin k) →₀ ℂ) →ₗ[ℂ] lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 :=
  Finsupp.linearCombination ℂ (bargmannVec k)

private lemma bargmannCombo_eq_sum (k : ℕ) (c : EuclideanSpace ℂ (Fin k) →₀ ℂ) :
    bargmannCombo k c = ∑ g ∈ c.support, c g • bargmannVec k g := by
  rw [bargmannCombo, Finsupp.linearCombination_apply, Finsupp.sum]

private lemma expCombo_eq_sum_mode (k : ℕ) (c : EuclideanSpace ℂ (Fin k) →₀ ℂ) :
    expCombo c = ∑ g ∈ c.support, c g • expVec g := by
  rw [show expCombo c = ((expComboDom c : (numberOpSqrt (H := EuclideanSpace ℂ (Fin k))).domain) :
      SymFock (EuclideanSpace ℂ (Fin k))) from rfl, expComboDom_eq_sum, Submodule.coe_sum]
  rfl

private lemma inner_bargmannCombo_eq (k : ℕ) (c₁ c₂ : EuclideanSpace ℂ (Fin k) →₀ ℂ) :
    ⟪bargmannCombo k c₁, bargmannCombo k c₂⟫_ℂ = ⟪expCombo c₁, expCombo c₂⟫_ℂ := by
  rw [bargmannCombo_eq_sum, bargmannCombo_eq_sum, expCombo_eq_sum_mode, expCombo_eq_sum_mode,
    sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, inner_bargmannVec, inner_expVec]

/-- Norm-preserving property of `bargmannCombo k` relative to `expCombo`. -/
theorem norm_bargmannCombo_eq (k : ℕ) (c : EuclideanSpace ℂ (Fin k) →₀ ℂ) :
    ‖bargmannCombo k c‖ = ‖expCombo c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_bargmannCombo_eq]

/-- Isometric Bargmann map `SymFock (EuclideanSpace ℂ (Fin k)) →ₗᵢ[ℂ] lp (Fin k → ℕ) 2`. -/
def bargmannIsometryMap (k : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin k)) →ₗᵢ[ℂ] lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 :=
  (bargmannCombo k).extendOfIsometry denseRange_expCombo (norm_bargmannCombo_eq k)

/-- Action of `SymmetricFock.bargmannIsometryMap` on exponential vectors. -/
theorem bargmannIsometryMap_expVec (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) :
    bargmannIsometryMap k (expVec α) = bargmannVec k α := by
  have h1 := (bargmannCombo k).extendOfIsometry_eq denseRange_expCombo (norm_bargmannCombo_eq k)
    (Finsupp.single α 1)
  have hexp : expCombo (Finsupp.single α (1 : ℂ)) = expVec α := by
    simp [expCombo_eq_sum_mode]
  have hbarg : bargmannCombo k (Finsupp.single α (1 : ℂ)) = bargmannVec k α := by
    simp [bargmannCombo_eq_sum]
  change (bargmannCombo k).extendOfIsometry denseRange_expCombo (norm_bargmannCombo_eq k)
    (expVec α) = _
  rwa [hexp, hbarg] at h1

/-- Surjectivity of `SymmetricFock.bargmannIsometryMap k` onto `lp (Fin k → ℕ) 2`. -/
theorem surjective_bargmannIsometryMap (k : ℕ) :
    Function.Surjective (bargmannIsometryMap k) := by
  let S : Submodule ℂ (lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2) :=
    LinearMap.range (bargmannIsometryMap k).toLinearMap
  have hcomp : IsComplete (S : Set (lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2)) := by
    have hrange : (S : Set (lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2)) =
        (bargmannIsometryMap k) '' Set.univ := by
      rw [Set.image_univ]
      rfl
    rw [hrange, LinearIsometry.isComplete_image_iff]
    exact completeSpace_iff_isComplete_univ.mp inferInstance
  have hclosed : IsClosed (S : Set (lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2)) := hcomp.isClosed
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    refine eq_zero_of_forall_inner_bargmannVec_eq_zero k fun α ↦ ?_
    have hmem : bargmannVec k α ∈ S := ⟨expVec α, bargmannIsometryMap_expVec k α⟩
    simpa [inner_conj_symm] using (Submodule.mem_orthogonal' S φ).mp hφ (bargmannVec k α) hmem
  have htop : S = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_eq_bot_iff,
      hclosed.submodule_topologicalClosure_eq]
    exact horth
  intro y
  have hy : y ∈ S := htop.symm ▸ Submodule.mem_top
  rcases hy with ⟨x, hx⟩
  exact ⟨x, hx⟩

/-- **Bargmann occupation isometry**
`Φ_k : SymFock (EuclideanSpace ℂ (Fin k)) ≃ₗᵢ[ℂ] lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2`
sending each exponential vector `expVec α` to `bargmannVec k α`. -/
def bargmannIsometry (k : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin k)) ≃ₗᵢ[ℂ] lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofSurjective (bargmannIsometryMap k) (surjective_bargmannIsometryMap k)

/-- Action of `SymmetricFock.bargmannIsometry` on exponential vectors. -/
@[simp]
theorem bargmannIsometry_expVec (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) :
    bargmannIsometry k (expVec α) = bargmannVec k α :=
  bargmannIsometryMap_expVec k α

/-- **Multi-mode Fock occupation basis** `(|n⟩)_{n ∈ Fin k → ℕ}` of
`SymFock (EuclideanSpace ℂ (Fin k))`. -/
def fockOccupationBasis (k : ℕ) :
    HilbertBasis (Fin k → ℕ) ℂ (SymFock (EuclideanSpace ℂ (Fin k))) :=
  HilbertBasis.ofRepr (bargmannIsometry k)

/-- Representation equivalence of `SymmetricFock.fockOccupationBasis k`. -/
theorem fockOccupationBasis_repr (k : ℕ) :
    (fockOccupationBasis k).repr = bargmannIsometry k := rfl

/-- Inner product between an occupation basis vector and an exponential vector. -/
@[simp]
theorem inner_fockOccupationBasis_expVec (k : ℕ) (n : Fin k → ℕ)
    (α : EuclideanSpace ℂ (Fin k)) :
    ⟪fockOccupationBasis k n, expVec α⟫_ℂ = bargmannCoeff k α n := by
  rw [← (fockOccupationBasis k).repr_apply_apply, fockOccupationBasis_repr,
    bargmannIsometry_expVec, bargmannVec_apply]

/-- Inner product between an exponential vector and an occupation basis vector. -/
@[simp]
theorem inner_expVec_fockOccupationBasis (k : ℕ) (α : EuclideanSpace ℂ (Fin k))
    (n : Fin k → ℕ) :
    ⟪expVec α, fockOccupationBasis k n⟫_ℂ = star (bargmannCoeff k α n) := by
  rw [← inner_conj_symm, inner_fockOccupationBasis_expVec]
  rfl

/-- The `0`-occupation basis vector equals the Fock vacuum `vacuum`. -/
@[simp]
theorem fockOccupationBasis_zero (k : ℕ) :
    fockOccupationBasis k 0 = vacuum := by
  refine eq_of_forall_inner_expVec_right fun α ↦ ?_
  rw [inner_fockOccupationBasis_expVec, ← expVec_zero_vec, inner_expVec, inner_zero_left,
    Complex.exp_zero]
  simp [bargmannCoeff]

end BargmannBasis

/-! ### 2. Diagonal Occupation Operators and Displaced Thermal States -/

section ThermalStates

/-- Bounded diagonal operator on `SymFock (EuclideanSpace ℂ (Fin k))` with eigenvalues
`w : (Fin k → ℕ) → ℂ` in `fockOccupationBasis k`. -/
def fockDiagOp (k : ℕ) (w : (Fin k → ℕ) → ℂ) (C : ℝ) (hC : ∀ n, ‖w n‖ ≤ C) :
    SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
  ((bargmannIsometry k).symm : lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k))) ∘L
    (lp.diagonalCLM (p := 2)
      ⟨w, memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩) ∘L
    ((bargmannIsometry k) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2)

/-- Unfolding formula for `SymmetricFock.fockDiagOp` applied to a Fock vector. -/
theorem fockDiagOp_apply (k : ℕ) (w : (Fin k → ℕ) → ℂ) (C : ℝ) (hC : ∀ n, ‖w n‖ ≤ C)
    (ψ : SymFock (EuclideanSpace ℂ (Fin k))) :
    fockDiagOp k w C hC ψ =
      (bargmannIsometry k).symm
        (lp.diagonalCLM (p := 2) ⟨w, memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩
          (bargmannIsometry k ψ)) := rfl

/-- Pointwise congruence for `SymmetricFock.fockDiagOp`. -/
theorem fockDiagOp_congr (k : ℕ) {w₁ w₂ : (Fin k → ℕ) → ℂ} (hw : ∀ n, w₁ n = w₂ n)
    (C₁ C₂ : ℝ) (hC₁ : ∀ n, ‖w₁ n‖ ≤ C₁) (hC₂ : ∀ n, ‖w₂ n‖ ≤ C₂) :
    fockDiagOp k w₁ C₁ hC₁ = fockDiagOp k w₂ C₂ hC₂ := by
  have heq : w₁ = w₂ := funext hw
  subst heq
  rfl

/-- Action of `SymmetricFock.fockDiagOp` on Fock occupation basis vectors. -/
@[simp]
theorem fockDiagOp_apply_basis (k : ℕ) (w : (Fin k → ℕ) → ℂ) (C : ℝ) (hC : ∀ n, ‖w n‖ ≤ C)
    (n : Fin k → ℕ) :
    fockDiagOp k w C hC (fockOccupationBasis k n) = w n • fockOccupationBasis k n := by
  classical
  have hb : fockOccupationBasis k n = (bargmannIsometry k).symm (lp.single 2 n 1) := by
    rw [← (fockOccupationBasis k).repr_symm_single n, fockOccupationBasis_repr]
  have hdiag : lp.diagonalCLM (p := 2) ⟨w, memℓp_infty ⟨C, by rintro _ ⟨m, rfl⟩; exact hC m⟩⟩
      (lp.single 2 n 1) = w n • lp.single 2 n 1 := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.diagonalCLM_apply, FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single,
      Pi.single_apply, smul_eq_mul]
    by_cases hm : m = n
    · subst hm; simp
    · simp [hm]
  rw [hb, fockDiagOp_apply, LinearIsometryEquiv.apply_symm_apply, hdiag, map_smul]

/-- Composition of two diagonal Fock occupation operators multiplies their eigenvalues. -/
theorem fockDiagOp_comp (k : ℕ) (w₁ w₂ : (Fin k → ℕ) → ℂ) (C₁ C₂ : ℝ)
    (hC₁ : ∀ n, ‖w₁ n‖ ≤ C₁) (hC₂ : ∀ n, ‖w₂ n‖ ≤ C₂) :
    fockDiagOp k w₁ C₁ hC₁ ∘L fockDiagOp k w₂ C₂ hC₂ =
      fockDiagOp k (fun n ↦ w₁ n * w₂ n) (C₁ * C₂)
        (fun n ↦ (norm_mul (w₁ n) (w₂ n)).trans_le (mul_le_mul (hC₁ n) (hC₂ n) (norm_nonneg _)
          ((norm_nonneg (w₁ n)).trans (hC₁ n)))) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [comp_apply, fockDiagOp_apply, fockDiagOp_apply, fockDiagOp_apply,
    LinearIsometryEquiv.apply_symm_apply]
  congr 1
  refine lp.ext (funext fun n ↦ ?_)
  simp only [lp.diagonalCLM_apply, lp.coe_mk, mul_assoc]

/-- Adjoint of a diagonal Fock occupation operator conjugates its eigenvalues. -/
theorem fockDiagOp_adjoint (k : ℕ) (w : (Fin k → ℕ) → ℂ) (C : ℝ) (hC : ∀ n, ‖w n‖ ≤ C) :
    ContinuousLinearMap.adjoint (fockDiagOp k w C hC) =
      fockDiagOp k (fun n ↦ star (w n)) C (fun n ↦ by simpa using hC n) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [adjoint_inner_right, fockDiagOp_apply, fockDiagOp_apply,
    ← (bargmannIsometry k).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    ← (bargmannIsometry k).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [lp.diagonalCLM_apply, lp.coe_mk, RCLike.inner_apply, map_mul, Complex.star_def]
  ring

/-- A diagonal Fock occupation operator with nonnegative real eigenvalues is positive. -/
theorem fockDiagOp_nonneg_of_real (k : ℕ) (r : (Fin k → ℕ) → ℝ) (hr₀ : ∀ n, 0 ≤ r n)
    (C : ℝ) (hC : ∀ n, ‖((r n : ℝ) : ℂ)‖ ≤ C) :
    0 ≤ fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC := by
  have hadj : ContinuousLinearMap.adjoint (fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC) =
      fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC := by
    rw [fockDiagOp_adjoint]
    exact fockDiagOp_congr k (fun n ↦ Complex.conj_ofReal (r n)) _ _ _ _
  refine nonneg_iff_isPositive.mpr ⟨fun x y ↦ ?_, fun ψ ↦ ?_⟩
  · conv_lhs => rw [← hadj]
    exact adjoint_inner_left _ _ _
  rw [reApplyInnerSelf_apply, fockDiagOp_apply, ← (bargmannIsometry k).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, lp.inner_eq_tsum]
  have hsum := lp.summable_inner (𝕜 := ℂ)
    (lp.diagonalCLM (p := 2)
      ⟨fun n ↦ ((r n : ℝ) : ℂ), memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩
      (bargmannIsometry k ψ))
    (bargmannIsometry k ψ)
  change 0 ≤ Complex.reCLM (∑' n, ⟪(lp.diagonalCLM (p := 2) _ (bargmannIsometry k ψ)) n,
    bargmannIsometry k ψ n⟫_ℂ)
  rw [Complex.reCLM.map_tsum hsum]
  refine tsum_nonneg fun n ↦ ?_
  simp only [Complex.reCLM_apply, lp.diagonalCLM_apply, lp.coe_mk, RCLike.inner_apply]
  have hm : bargmannIsometry k ψ n *
      starRingEnd ℂ (((r n : ℝ) : ℂ) * bargmannIsometry k ψ n) =
      ((r n * ‖bargmannIsometry k ψ n‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hm, Complex.ofReal_re]
  exact mul_nonneg (hr₀ n) (sq_nonneg _)

/-- A diagonal Fock occupation operator with real eigenvalues `≤ 1` satisfies `≤ 1`. -/
theorem fockDiagOp_le_one_of_real (k : ℕ) (r : (Fin k → ℕ) → ℝ) (hr₁ : ∀ n, r n ≤ 1)
    (C : ℝ) (hC : ∀ n, ‖((r n : ℝ) : ℂ)‖ ≤ C) :
    fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC ≤ 1 := by
  rw [← sub_nonneg]
  have hid : (1 : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k))) =
      fockDiagOp k (fun _ ↦ 1) 1 (fun _ ↦ by simp) := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    rw [one_apply_eq_self, fockDiagOp_apply]
    change ψ = (bargmannIsometry k).symm (lp.diagonalCLM (p := 2) 1 (bargmannIsometry k ψ))
    rw [lp.diagonalCLM_one, ContinuousLinearMap.id_apply, LinearIsometryEquiv.symm_apply_apply]
  have hsub : (1 : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k))) -
      fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC =
      fockDiagOp k (fun n ↦ (((1 - r n : ℝ) : ℂ))) (1 + max C 0) (fun n ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hrn : |r n| ≤ max C 0 := by
          have h := hC n
          rw [Complex.norm_real, Real.norm_eq_abs] at h
          exact h.trans (le_max_left C 0)
        have htri : |1 - r n| ≤ 1 + |r n| := by
          simpa using abs_sub_le (1 : ℝ) 0 (r n)
        linarith) := by
    rw [hid]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    rw [sub_apply, fockDiagOp_apply, fockDiagOp_apply, fockDiagOp_apply, ← map_sub]
    congr 1
    refine lp.ext (funext fun n ↦ ?_)
    simp only [FunLike.coe_sub, Pi.sub_apply, lp.diagonalCLM_apply, lp.coe_mk, one_mul]
    push_cast
    ring
  rw [hsub]
  exact fockDiagOp_nonneg_of_real k (fun n ↦ 1 - r n) (fun n ↦ sub_nonneg.mpr (hr₁ n)) _ _

/-- A diagonal Fock occupation operator with summable nonnegative real eigenvalues is trace
class. -/
theorem fockDiagOp_mem_traceClass_of_real (k : ℕ) (r : (Fin k → ℕ) → ℝ)
    (hr₀ : ∀ n, 0 ≤ r n) (hr_sum : Summable r) (C : ℝ) (hC : ∀ n, ‖((r n : ℝ) : ℂ)‖ ≤ C) :
    fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymFock (EuclideanSpace ℂ (Fin k)))
        (SymFock (EuclideanSpace ℂ (Fin k)))).finiteSubmodule := by
  have hpos := nonneg_iff_isPositive.mp (fockDiagOp_nonneg_of_real k r hr₀ C hC)
  rw [← hpos.summable_re_inner_iff_mem_traceClass (fockOccupationBasis k)]
  refine hr_sum.congr fun n ↦ ?_
  rw [fockDiagOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (fockOccupationBasis k).orthonormal.1 n]
  simp

/-- Real part of the canonical trace of a summable nonnegative diagonal Fock occupation
operator. -/
theorem re_operatorTrace_fockDiagOp_of_real (k : ℕ) (r : (Fin k → ℕ) → ℝ)
    (hr₀ : ∀ n, 0 ≤ r n) (hr_sum : Summable r) (C : ℝ) (hC : ∀ n, ‖((r n : ℝ) : ℂ)‖ ≤ C) :
    RCLike.re (fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC).operatorTrace = ∑' n, r n := by
  rw [← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass
    (fockDiagOp_mem_traceClass_of_real k r hr₀ hr_sum C hC) (fockOccupationBasis k)]
  refine tsum_congr fun n ↦ ?_
  rw [fockDiagOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (fockOccupationBasis k).orthonormal.1 n]
  simp

/-- Positive square root of a nonnegative real-eigenvalue diagonal Fock occupation operator. -/
theorem fockDiagOp_posSqrt_of_real (k : ℕ) (r : (Fin k → ℕ) → ℝ)
    (hr₀ : ∀ n, 0 ≤ r n) (C : ℝ) (hC : ∀ n, ‖((r n : ℝ) : ℂ)‖ ≤ C) :
    (fockDiagOp k (fun n ↦ ((r n : ℝ) : ℂ)) C hC).posSqrt =
      fockDiagOp k (fun n ↦ ((Real.sqrt (r n) : ℝ) : ℂ)) (Real.sqrt C) (fun n ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hn := hC n
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr₀ n)] at hn
        exact Real.sqrt_le_sqrt hn) := by
  symm
  refine (eq_posSqrt_iff (fockDiagOp_nonneg_of_real k r hr₀ C hC)).mpr ⟨?_, ?_⟩
  · exact fockDiagOp_nonneg_of_real k (fun n ↦ Real.sqrt (r n))
      (fun n ↦ Real.sqrt_nonneg _) _ _
  · rw [fockDiagOp_comp]
    exact fockDiagOp_congr k
      (fun n ↦ by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr₀ n)]) _ _ _ _

/-- Single-mode geometric thermal weight $w_N(n)$ ($n \in \mathbb{N}$), totalized to $\delta_{n,0}$
for $N \le 0$ and equal to $\frac{1}{N+1}\bigl(\frac{N}{N+1}\bigr)^n$ for $N > 0$. -/
def thermalWeight (N : ℝ) (n : ℕ) : ℝ :=
  if N ≤ 0 then (if n = 0 then 1 else 0) else (1 / (N + 1)) * (N / (N + 1)) ^ n

/-- Unfolding lemma for `SymmetricFock.thermalWeight`. -/
theorem thermalWeight_def (N : ℝ) (n : ℕ) :
    thermalWeight N n =
      if N ≤ 0 then (if n = 0 then 1 else 0) else (1 / (N + 1)) * (N / (N + 1)) ^ n := rfl

/-- Closed-form expression for `SymmetricFock.thermalWeight N n` whenever `0 ≤ N`. -/
theorem thermalWeight_eq_of_nonneg {N : ℝ} (hN : 0 ≤ N) (n : ℕ) :
    thermalWeight N n = (1 / (N + 1)) * (N / (N + 1)) ^ n := by
  rw [thermalWeight_def]
  rcases eq_or_lt_of_le hN with rfl | hpos
  · simp only [le_refl, ↓reduceIte, zero_add, div_one]
    cases n with
    | zero => simp
    | succ m => simp
  · simp [not_le.mpr hpos]

/-- Nonnegativity of `SymmetricFock.thermalWeight`. -/
theorem thermalWeight_nonneg (N : ℝ) (n : ℕ) : 0 ≤ thermalWeight N n := by
  rw [thermalWeight_def]
  split_ifs with hN hn
  · exact zero_le_one
  · exact le_rfl
  · have hpos : 0 < N := lt_of_not_ge hN
    positivity

/-- Unit upper bound `thermalWeight N n ≤ 1`. -/
theorem thermalWeight_le_one (N : ℝ) (n : ℕ) : thermalWeight N n ≤ 1 := by
  rw [thermalWeight_def]
  split_ifs with hN hn
  · exact le_rfl
  · exact zero_le_one
  · have hpos : 0 < N := lt_of_not_ge hN
    have h1 : 1 / (N + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : (N / (N + 1)) ^ n ≤ 1 := pow_le_one₀ (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))
    exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- Summability of the single-mode thermal weight sequence `thermalWeight N`. -/
theorem summable_thermalWeight (N : ℝ) : Summable (thermalWeight N) := by
  by_cases hN : N ≤ 0
  · refine (hasSum_single 0 fun n hn ↦ ?_).summable
    simp [thermalWeight_def, hN, hn]
  · have hpos : 0 < N := lt_of_not_ge hN
    have hlt : N / (N + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (1 / (N + 1))).congr
      fun n ↦ ?_
    simp [thermalWeight_def, hN]

/-- Total probability mass `(∑' n : ℕ, thermalWeight N n) = 1`. -/
theorem tsum_thermalWeight (N : ℝ) : (∑' n : ℕ, thermalWeight N n) = 1 := by
  by_cases hN : N ≤ 0
  · have hfun : thermalWeight N = fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n; simp [thermalWeight_def, hN]
    rw [hfun, tsum_ite_eq]
  · have hpos : 0 < N := lt_of_not_ge hN
    have hlt : N / (N + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hfun : thermalWeight N = fun n : ℕ ↦ (1 / (N + 1)) * (N / (N + 1)) ^ n := by
      ext n; simp [thermalWeight_def, hN]
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
    have hne : N + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring

/-- Multi-mode product thermal weight $\prod_{j=0}^{k-1} w_N(n_j)$ on `Fin k → ℕ`. -/
def multiThermalWeight (k : ℕ) (N : ℝ) (n : Fin k → ℕ) : ℝ :=
  ∏ j : Fin k, thermalWeight N (n j)

/-- Unfolding lemma for `SymmetricFock.multiThermalWeight`. -/
theorem multiThermalWeight_def (k : ℕ) (N : ℝ) (n : Fin k → ℕ) :
    multiThermalWeight k N n = ∏ j : Fin k, thermalWeight N (n j) := rfl

/-- Nonnegativity of `SymmetricFock.multiThermalWeight`. -/
theorem multiThermalWeight_nonneg (k : ℕ) (N : ℝ) (n : Fin k → ℕ) :
    0 ≤ multiThermalWeight k N n :=
  Finset.prod_nonneg fun j _ ↦ thermalWeight_nonneg N (n j)

/-- Unit upper bound `multiThermalWeight k N n ≤ 1`. -/
theorem multiThermalWeight_le_one (k : ℕ) (N : ℝ) (n : Fin k → ℕ) :
    multiThermalWeight k N n ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ thermalWeight_nonneg N (n j))
    (fun j _ ↦ thermalWeight_le_one N (n j))

/-- Summability of `SymmetricFock.multiThermalWeight k N` over `Fin k → ℕ`. -/
theorem summable_multiThermalWeight (k : ℕ) (N : ℝ) :
    Summable (multiThermalWeight k N) := by
  induction k with
  | zero =>
    exact (hasSum_single (0 : Fin 0 → ℕ) fun b hb ↦
      False.elim (hb (funext fun i ↦ Fin.elim0 i))).summable
  | succ k ih =>
    rw [← (finFunSuccEquiv k).symm.summable_iff]
    refine ((summable_thermalWeight N).mul_of_nonneg ih (thermalWeight_nonneg N)
      (multiThermalWeight_nonneg k N)).congr fun ⟨m, n'⟩ ↦ ?_
    simp [finFunSuccEquiv, multiThermalWeight_def, Fin.prod_univ_succ]

/-- Total probability mass `(∑' n : Fin k → ℕ, multiThermalWeight k N n) = 1`. -/
theorem tsum_multiThermalWeight (k : ℕ) (N : ℝ) :
    (∑' n : Fin k → ℕ, multiThermalWeight k N n) = 1 := by
  induction k with
  | zero =>
    rw [tsum_eq_single (0 : Fin 0 → ℕ) (fun b hb ↦ False.elim (hb (funext fun i ↦ Fin.elim0 i)))]
    simp [multiThermalWeight_def]
  | succ k ih =>
    rw [← (finFunSuccEquiv k).symm.tsum_eq]
    have hprod := (summable_thermalWeight N).mul_of_nonneg (summable_multiThermalWeight k N)
      (thermalWeight_nonneg N) (multiThermalWeight_nonneg k N)
    have hcongr : (fun p : ℕ × (Fin k → ℕ) ↦
        multiThermalWeight (k + 1) N ((finFunSuccEquiv k).symm p)) =
        fun p : ℕ × (Fin k → ℕ) ↦ thermalWeight N p.1 * multiThermalWeight k N p.2 := by
      ext ⟨m, n'⟩
      simp [finFunSuccEquiv, multiThermalWeight_def, Fin.prod_univ_succ]
    rw [hcongr, hprod.tsum_prod'
      (fun m ↦ (summable_multiThermalWeight k N).mul_left (thermalWeight N m))]
    simp_rw [tsum_mul_left]
    have hmul_r : (∑' m : ℕ, thermalWeight N m * ∑' n' : Fin k → ℕ, multiThermalWeight k N n') =
        (∑' m : ℕ, thermalWeight N m) * ∑' n' : Fin k → ℕ, multiThermalWeight k N n' :=
      tsum_mul_right
    rw [hmul_r, tsum_thermalWeight, ih, mul_one]

/-- The $k$-mode **thermal state** $S_N^k(0)$ on `SymFock (EuclideanSpace ℂ (Fin k))`. -/
def thermalState (k : ℕ) (N : ℝ) :
    SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
  fockDiagOp k (fun n ↦ ((multiThermalWeight k N n : ℝ) : ℂ)) 1 (fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (multiThermalWeight_nonneg k N n)]
    exact multiThermalWeight_le_one k N n)

/-- Definitional unfolding of `SymmetricFock.thermalState`. -/
theorem thermalState_def (k : ℕ) (N : ℝ) :
    thermalState k N = fockDiagOp k (fun n ↦ ((multiThermalWeight k N n : ℝ) : ℂ)) 1 (fun n ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (multiThermalWeight_nonneg k N n)]
      exact multiThermalWeight_le_one k N n) := rfl

/-- Action of `SymmetricFock.thermalState` on Fock occupation basis vectors. -/
@[simp]
theorem thermalState_apply_basis (k : ℕ) (N : ℝ) (n : Fin k → ℕ) :
    thermalState k N (fockOccupationBasis k n) =
      ((multiThermalWeight k N n : ℝ) : ℂ) • fockOccupationBasis k n :=
  fockDiagOp_apply_basis k _ 1 _ n

/-- The $k$-mode **displaced thermal state**
$S_N^k(\alpha) \coloneqq W(\alpha)\, S_N^k(0)\, W(\alpha)^*$ on
`SymFock (EuclideanSpace ℂ (Fin k))`. -/
def displacedThermalState (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) :
    SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
  ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k))) ∘L
    thermalState k N ∘L
    ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k)))

/-- Definitional unfolding of `SymmetricFock.displacedThermalState`. -/
theorem displacedThermalState_def (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) :
    displacedThermalState k N α =
      ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        thermalState k N ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) := rfl

/-- `thermalState k N` is a density operator on `SymFock (EuclideanSpace ℂ (Fin k))`. -/
theorem isDensityOperator_thermalState (k : ℕ) (N : ℝ) :
    IsDensityOperator (thermalState k N) := by
  refine ⟨fockDiagOp_nonneg_of_real k _ (multiThermalWeight_nonneg k N) 1 _,
    fockDiagOp_mem_traceClass_of_real k _ (multiThermalWeight_nonneg k N)
      (summable_multiThermalWeight k N) 1 _, ?_⟩
  rw [thermalState_def, re_operatorTrace_fockDiagOp_of_real k _ (multiThermalWeight_nonneg k N)
    (summable_multiThermalWeight k N) 1 _, tsum_multiThermalWeight]

/-- `displacedThermalState k N α` is a density operator on `SymFock (EuclideanSpace ℂ (Fin k))`. -/
theorem isDensityOperator_displacedThermalState (k : ℕ) (N : ℝ)
    (α : EuclideanSpace ℂ (Fin k)) :
    IsDensityOperator (displacedThermalState k N α) := by
  simpa only [displacedThermalState_def, weylOp_symm] using
    isDensityOperator_conj (weylOp α) (isDensityOperator_thermalState k N)

/-- Operator extensionality on `SymFock (EuclideanSpace ℂ (Fin k))` via `fockOccupationBasis k`. -/
theorem clm_ext_fockBasis (k : ℕ)
    {S T : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k))}
    (h : ∀ m : Fin k → ℕ, S (fockOccupationBasis k m) = T (fockOccupationBasis k m)) :
    S = T := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hS := ((fockOccupationBasis k).hasSum_repr ψ).mapL S
  have hT := ((fockOccupationBasis k).hasSum_repr ψ).mapL T
  have heq : (fun m ↦ S ((fockOccupationBasis k).repr ψ m • fockOccupationBasis k m)) =
      fun m ↦ T ((fockOccupationBasis k).repr ψ m • fockOccupationBasis k m) := by
    ext m
    simp [map_smul, h m]
  rw [heq] at hS
  exact hS.unique hT

/-- At $N = 0$, the thermal state $S_0^k(0)$ equals the vacuum projector
$|\Omega\rangle\langle\Omega|$. -/
theorem thermalState_zero_eq_rankOne_vacuum (k : ℕ) :
    thermalState k 0 = rankOne ℂ (vacuum (H := EuclideanSpace ℂ (Fin k))) vacuum := by
  rw [← fockOccupationBasis_zero k]
  refine clm_ext_fockBasis k fun n ↦ ?_
  rw [thermalState_apply_basis, rankOne_apply]
  by_cases hn : n = 0
  · subst hn
    have hw : multiThermalWeight k 0 0 = 1 := by
      simp [multiThermalWeight_def, thermalWeight_def]
    rw [hw, Complex.ofReal_one, one_smul, inner_self_eq_norm_sq_to_K,
      (fockOccupationBasis k).orthonormal.1 0]
    simp
  · have hex : ∃ j : Fin k, n j ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (funext h)
    rcases hex with ⟨j₀, hj₀⟩
    have hw : multiThermalWeight k 0 n = 0 := by
      rw [multiThermalWeight_def]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [thermalWeight_def, hj₀]
    rw [hw, Complex.ofReal_zero, zero_smul, (fockOccupationBasis k).orthonormal.2 (Ne.symm hn),
      zero_smul]

/-- At $N = 0$, the displaced thermal state $S_0^k(\alpha)$ equals the coherent-state projector
$|C(\alpha)\rangle\langle C(\alpha)|$. -/
theorem displacedThermalState_zero_eq_rankOne_coherentState (k : ℕ)
    (α : EuclideanSpace ℂ (Fin k)) :
    displacedThermalState k 0 α = rankOne ℂ (coherentState α) (coherentState α) := by
  rw [displacedThermalState_def, thermalState_zero_eq_rankOne_vacuum]
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change weylOp α (⟪vacuum, weylOp (-α) ψ⟫_ℂ • vacuum) = ⟪coherentState α, ψ⟫_ℂ • coherentState α
  have hadj : ⟪vacuum, weylOp (-α) ψ⟫_ℂ = ⟪coherentState α, ψ⟫_ℂ := by
    rw [← weylOp_vacuum_eq_coherentState α, (weylOp α).inner_map_eq_flip, weylOp_symm]
  rw [hadj, map_smul, weylOp_vacuum_eq_coherentState]

end ThermalStates

/-! ### 3. Coherent-State Overlap Identity -/

section CoherentOverlap

private lemma rankOne_conj_weylOp (k : ℕ) (α β : EuclideanSpace ℂ (Fin k)) :
    ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) ∘L
      rankOne ℂ (coherentState β) (coherentState β) ∘L
      ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) =
      rankOne ℂ (coherentState (β - α)) (coherentState (β - α)) := by
  have hw : weylOp (-α) (coherentState β) =
      Complex.exp (-Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ)) • coherentState (β - α) := by
    rw [← weylOp_vacuum_eq_coherentState β, weylOp_comp_apply, neg_add_eq_sub,
      weylOp_vacuum_eq_coherentState (β - α)]
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change weylOp (-α) (⟪coherentState β, weylOp α ψ⟫_ℂ • coherentState β) =
    ⟪coherentState (β - α), ψ⟫_ℂ • coherentState (β - α)
  have hadj : ⟪coherentState β, weylOp α ψ⟫_ℂ = ⟪weylOp (-α) (coherentState β), ψ⟫_ℂ := by
    symm
    rw [(weylOp (-α)).inner_map_eq_flip, weylOp_symm, neg_neg]
  rw [hadj, hw, inner_smul_left, map_smul, hw, smul_smul, mul_right_comm,
    ← Complex.exp_conj, ← Complex.exp_add]
  have hzero : starRingEnd ℂ (-Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ)) +
      (-Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ)) = 0 := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hzero, Complex.exp_zero, one_mul]

private lemma tsum_multiThermalWeight_mul_norm_sq (k : ℕ) (N : ℝ) (hN : 0 ≤ N)
    (δ : EuclideanSpace ℂ (Fin k)) :
    (∑' n : Fin k → ℕ, multiThermalWeight k N n * ‖bargmannCoeff k δ n‖ ^ 2) =
      (1 / (N + 1) ^ k) * Real.exp ((N / (N + 1)) * ‖δ‖ ^ 2) := by
  induction k with
  | zero =>
    rw [tsum_eq_single (0 : Fin 0 → ℕ) (fun b hb ↦ False.elim (hb (funext fun i ↦ Fin.elim0 i)))]
    have hnorm : ‖δ‖ = 0 := by
      rw [← sq_eq_zero_iff, EuclideanSpace.norm_sq_eq]; simp
    simp [multiThermalWeight_def, bargmannCoeff_def, hnorm]
  | succ k ih =>
    rw [← (finFunSuccEquiv k).symm.tsum_eq]
    have h0_sum : Summable (fun m : ℕ ↦
        thermalWeight N m * ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (thermalWeight_nonneg N m) (sq_nonneg _))
        (fun m ↦ mul_le_of_le_one_left (sq_nonneg _) (thermalWeight_le_one N m)) ?_
      simpa only [norm_sq_bargmannCoeff_single] using
        (NormedSpace.expSeries_div_hasSum_exp (‖δ.ofLp 0‖ ^ 2)).summable
    have hk_sum : Summable (fun n' : Fin k → ℕ ↦
        multiThermalWeight k N n' * ‖bargmannCoeff k (tailModeVec δ) n'‖ ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun n' ↦ mul_nonneg (multiThermalWeight_nonneg k N n') (sq_nonneg _))
        (fun n' ↦ mul_le_of_le_one_left (sq_nonneg _) (multiThermalWeight_le_one k N n')) ?_
      have hm := memℓp_bargmannCoeff k (tailModeVec δ)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
    have hprod := h0_sum.mul_of_nonneg hk_sum
      (fun m ↦ mul_nonneg (thermalWeight_nonneg N m) (sq_nonneg _))
      (fun n' ↦ mul_nonneg (multiThermalWeight_nonneg k N n') (sq_nonneg _))
    have hcongr : (fun p : ℕ × (Fin k → ℕ) ↦
        multiThermalWeight (k + 1) N ((finFunSuccEquiv k).symm p) *
          ‖bargmannCoeff (k + 1) δ ((finFunSuccEquiv k).symm p)‖ ^ 2) =
        fun p : ℕ × (Fin k → ℕ) ↦
          (thermalWeight N p.1 * ‖δ.ofLp 0 ^ p.1 / (Real.sqrt (p.1.factorial : ℝ) : ℂ)‖ ^ 2) *
          (multiThermalWeight k N p.2 * ‖bargmannCoeff k (tailModeVec δ) p.2‖ ^ 2) := by
      ext ⟨m, n'⟩
      change multiThermalWeight (k + 1) N (Fin.cons m n') *
          ‖bargmannCoeff (k + 1) δ (Fin.cons m n')‖ ^ 2 = _
      rw [multiThermalWeight_def, Fin.prod_univ_succ, bargmannCoeff_succ, norm_mul, mul_pow]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← multiThermalWeight_def]
      ring
    rw [hcongr, hprod.tsum_prod' (fun m ↦ hk_sum.mul_left
      (thermalWeight N m * ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2))]
    simp_rw [tsum_mul_left]
    have hmul_r : (∑' m : ℕ, (thermalWeight N m *
          ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) *
          ∑' n' : Fin k → ℕ, multiThermalWeight k N n' * ‖bargmannCoeff k (tailModeVec δ) n'‖ ^ 2) =
        (∑' m : ℕ, thermalWeight N m *
          ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) *
          ∑' n' : Fin k → ℕ, multiThermalWeight k N n' * ‖bargmannCoeff k (tailModeVec δ) n'‖ ^ 2 :=
      tsum_mul_right
    rw [hmul_r, ih (tailModeVec δ)]
    have h1d : (∑' m : ℕ, thermalWeight N m *
        ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) =
        (1 / (N + 1)) * Real.exp ((N / (N + 1)) * ‖δ.ofLp 0‖ ^ 2) := by
      rcases eq_or_lt_of_le hN with rfl | hpos
      · have hfun : (fun m : ℕ ↦ thermalWeight 0 m *
            ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) =
            fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0 := by
          ext m
          simp only [thermalWeight_def, le_refl, ↓reduceIte]
          split_ifs with hm
          · subst hm; simp
          · simp
        rw [hfun, tsum_ite_eq]
        simp
      · have hfun : (fun m : ℕ ↦ thermalWeight N m *
            ‖δ.ofLp 0 ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ)‖ ^ 2) =
            fun m : ℕ ↦ (1 / (N + 1)) * (((N / (N + 1)) * ‖δ.ofLp 0‖ ^ 2) ^ m /
              (m.factorial : ℝ)) := by
          ext m
          simp only [thermalWeight_def, not_le.mpr hpos, ↓reduceIte,
            norm_sq_bargmannCoeff_single, mul_pow]
          ring
        rw [hfun, tsum_mul_left, Real.exp_eq_exp_ℝ,
          (NormedSpace.expSeries_div_hasSum_exp ((N / (N + 1)) * ‖δ.ofLp 0‖ ^ 2)).tsum_eq]
    rw [h1d]
    have hnorm_sq : ‖δ‖ ^ 2 = ‖δ.ofLp 0‖ ^ 2 + ‖tailModeVec δ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      rfl
    have hne : N + 1 ≠ 0 := by linarith
    rw [hnorm_sq, mul_add, Real.exp_add, pow_succ]
    field_simp [hne]
    ring

/-- **Exact coherent-state overlap trace formula.** For $N \ge 0$ and
$\alpha, \beta \in \mathbb{C}^k$,
$\mathrm{tr}(S_N^k(\alpha) |C(\beta)\rangle\langle C(\beta)|)
= \frac{1}{(N + 1)^k} \exp\bigl(-\frac{\|\alpha - \beta\|^2}{N + 1}\bigr)$. -/
theorem operatorTrace_displacedThermalState_comp_rankOne_coherentState (k : ℕ)
    {N : ℝ} (hN : 0 ≤ N) (α β : EuclideanSpace ℂ (Fin k)) :
    (displacedThermalState k N α ∘L rankOne ℂ (coherentState β) (coherentState β)).operatorTrace =
      (((1 / (N + 1) ^ k) * Real.exp (-‖α - β‖ ^ 2 / (N + 1)) : ℝ) : ℂ) := by
  let U : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    (weylOp α : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)))
  let Uinv : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    (weylOp (-α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)))
  let T : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    thermalState k N ∘L Uinv ∘L rankOne ℂ (coherentState β) (coherentState β)
  have hT_lt : T.nuclearENorm < ∞ := by
    have h1 := (isDensityOperator_thermalState k N).nuclearENorm_lt_top
    have hid : T = ContinuousLinearMap.id ℂ _ ∘L thermalState k N ∘L
        (Uinv ∘L rankOne ℂ (coherentState β) (coherentState β)) := by
      refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [T]
    rw [hid]
    exact (nuclearENorm_comp_comp_le _ _ _).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top h1) eNorm_lt_top)
  have hassoc : displacedThermalState k N α ∘L rankOne ℂ (coherentState β) (coherentState β) =
      U ∘L T := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [displacedThermalState_def, U, Uinv, T]
  have hconj : T ∘L U =
      thermalState k N ∘L rankOne ℂ (coherentState (β - α)) (coherentState (β - α)) := by
    have h1 : T ∘L U = thermalState k N ∘L
        (Uinv ∘L rankOne ℂ (coherentState β) (coherentState β) ∘L U) := by
      refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [T]
    rw [h1, rankOne_conj_weylOp]
  have hrank : thermalState k N ∘L
      rankOne ℂ (coherentState (β - α)) (coherentState (β - α)) =
      rankOne ℂ (thermalState k N (coherentState (β - α))) (coherentState (β - α)) := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [rankOne_apply]
  rw [hassoc, operatorTrace_comp_comm hT_lt U, hconj, hrank, operatorTrace_rankOne]
  let δ : EuclideanSpace ℂ (Fin k) := β - α
  have hcoh : ⟪coherentState δ, thermalState k N (coherentState δ)⟫_ℂ =
      Complex.exp (-((‖δ‖ ^ 2 : ℝ) : ℂ)) * ⟪expVec δ, thermalState k N (expVec δ)⟫_ℂ := by
    rw [coherentState_def, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
    ring
  have hexp_inner : ⟪expVec δ, thermalState k N (expVec δ)⟫_ℂ =
      ((∑' n : Fin k → ℕ, multiThermalWeight k N n * ‖bargmannCoeff k δ n‖ ^ 2 : ℝ) : ℂ) := by
    have hrepr := (fockOccupationBasis k).hasSum_repr (expVec δ)
    have h1 := ((hrepr.mapL (thermalState k N)).mapL (innerSL ℂ (expVec δ))).tsum_eq
    change (∑' n, ⟪expVec δ, thermalState k N ((fockOccupationBasis k).repr (expVec δ) n •
      fockOccupationBasis k n)⟫_ℂ) = ⟪expVec δ, thermalState k N (expVec δ)⟫_ℂ at h1
    have hterm : (fun n : Fin k → ℕ ↦
        ⟪expVec δ, thermalState k N ((fockOccupationBasis k).repr (expVec δ) n •
          fockOccupationBasis k n)⟫_ℂ) =
        fun n : Fin k → ℕ ↦ ((multiThermalWeight k N n * ‖bargmannCoeff k δ n‖ ^ 2 : ℝ) : ℂ) := by
      ext n
      rw [fockOccupationBasis_repr, bargmannIsometry_expVec, bargmannVec_apply, map_smul,
        thermalState_apply_basis, inner_smul_right, inner_smul_right,
        inner_expVec_fockOccupationBasis, mul_left_comm, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hterm] at h1
    rw [← h1]
    exact (Complex.ofReal_tsum
      (fun n ↦ multiThermalWeight k N n * ‖bargmannCoeff k δ n‖ ^ 2)).symm
  rw [hcoh, hexp_inner, tsum_multiThermalWeight_mul_norm_sq k N hN δ, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← mul_assoc, mul_comm (Real.exp (-‖δ‖ ^ 2)), mul_assoc, ← Real.exp_add]
  congr 3
  have hnorm_symm : ‖δ‖ = ‖α - β‖ := norm_sub_rev β α
  rw [hnorm_symm]
  have hne : N + 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Real-part coherent-state overlap trace identity
$\mathrm{Re}\,\mathrm{tr}(S_N^k(\alpha) |C(\beta)\rangle\langle C(\beta)|)
= \frac{1}{(N + 1)^k} \exp\bigl(-\frac{\|\alpha - \beta\|^2}{N + 1}\bigr)$. -/
theorem re_operatorTrace_displacedThermalState_comp_rankOne_coherentState (k : ℕ)
    {N : ℝ} (hN : 0 ≤ N) (α β : EuclideanSpace ℂ (Fin k)) :
    RCLike.re (displacedThermalState k N α ∘L
        rankOne ℂ (coherentState β) (coherentState β)).operatorTrace =
      (1 / (N + 1) ^ k) * Real.exp (-‖α - β‖ ^ 2 / (N + 1)) := by
  rw [operatorTrace_displacedThermalState_comp_rankOne_coherentState k hN α β,
    RCLike.re_to_complex, Complex.ofReal_re]

/-- Symmetric real-part coherent-state overlap trace identity
$\mathrm{Re}\,\mathrm{tr}(|C(\beta)\rangle\langle C(\beta)| S_N^k(\alpha))
= \frac{1}{(N + 1)^k} \exp\bigl(-\frac{\|\alpha - \beta\|^2}{N + 1}\bigr)$. -/
theorem re_operatorTrace_rankOne_coherentState_comp_displacedThermalState (k : ℕ)
    {N : ℝ} (hN : 0 ≤ N) (α β : EuclideanSpace ℂ (Fin k)) :
    RCLike.re (rankOne ℂ (coherentState β) (coherentState β) ∘L
        displacedThermalState k N α).operatorTrace =
      (1 / (N + 1) ^ k) * Real.exp (-‖α - β‖ ^ 2 / (N + 1)) := by
  have hlt : (rankOne ℂ (coherentState β) (coherentState β)).nuclearENorm < ∞ := by
    rw [nuclearENorm_rankOne]; exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
  rw [← operatorTrace_comp_comm hlt (displacedThermalState k N α),
    re_operatorTrace_displacedThermalState_comp_rankOne_coherentState k hN α β]

/-- **Coherent-state overlap upper bound**: for $N \ge 0$,
$\mathrm{Re}\,\mathrm{tr}(S_N^k(\alpha) |C(\beta)\rangle\langle C(\beta)|)
\le \exp\bigl(-\frac{\|\alpha - \beta\|^2}{N + 1}\bigr)$. -/
theorem re_operatorTrace_displacedThermalState_comp_rankOne_coherentState_le_exp (k : ℕ)
    {N : ℝ} (hN : 0 ≤ N) (α β : EuclideanSpace ℂ (Fin k)) :
    RCLike.re (displacedThermalState k N α ∘L
        rankOne ℂ (coherentState β) (coherentState β)).operatorTrace ≤
      Real.exp (-‖α - β‖ ^ 2 / (N + 1)) := by
  rw [re_operatorTrace_displacedThermalState_comp_rankOne_coherentState k hN α β]
  have h1 : 1 / (N + 1) ^ k ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  exact mul_le_of_le_one_left (Real.exp_nonneg _) h1

end CoherentOverlap

end SymmetricFock

end
