/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.OccupationBasis

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Weyl-Contraction Kernels and Multi-Mode Fock Product Factorization

Single-mode Weyl-contraction kernels and multi-mode exponential-vector product factorization on
$\Gamma_{\mathrm{sym}}(\mathbb{C}^k)$:

1. **Single-mode Weyl-contraction kernel**: exponential-vector matrix element of
   $D_a W(\gamma_1) D_b W(\gamma_2)$ on $\Gamma_{\mathrm{sym}}(\mathbb{C})$, its diagonal Fock
   matrix element
   $\langle |m\rangle_1, D_a W(\gamma_1) D_b W(\gamma_2) |m\rangle_1 \rangle
   = e^A \sum_{r=0}^m \binom{m}{r} \frac{(B C)^r}{r!} (a b)^{m-r}$,
   and exact absolute trace sum $e^A (1 - a b)^{-1} \exp(B C / (1 - a b))$ for $\|a b\| < 1$.
2. **Multi-mode Fock product factorization**: extracting product Fock matrix elements
   $\langle |n\rangle, T |m\rangle \rangle = \prod_{j=0}^{k-1}
   \langle |n_j\rangle_1, T_j |m_j\rangle_1 \rangle$ and product trace sums from factored real
   exponential-vector kernels $\langle \varepsilon(s), T \varepsilon(t) \rangle$.

## Main declarations

- `SymmetricFock.singleModeVec`, `SymmetricFock.singleModeKet`,
  `SymmetricFock.norm_sq_singleModeVec`, `SymmetricFock.singleModeVec_add`,
  `SymmetricFock.singleModeVec_sub`, `SymmetricFock.singleModeVec_neg`,
  `SymmetricFock.singleModeVec_smul`, `SymmetricFock.inner_singleModeVec`: single-mode
  coherent-amplitude vectors and Fock number states.
- `SymmetricFock.singleContraction`: diagonal Fock contraction $D_a |m\rangle_1 = a^m |m\rangle_1$
  for $\|a\| \le 1$.
- `SymmetricFock.inner_expVec_singleContraction_weyl_kernel`,
  `SymmetricFock.inner_singleModeKet_kernel`, `SymmetricFock.hasSum_inner_singleModeKet_kernel`:
  single-mode Weyl-contraction kernel, Fock diagonal matrix element, and trace sum.
- `SymmetricFock.realModeVec`, `SymmetricFock.realModeVec_ofLp`,
  `SymmetricFock.eq_prod_inner_fockOccupationBasis_of_expVec`,
  `SymmetricFock.hasSum_fockOccupationBasis_prod_of_expVec`: real-coordinate mode embedding,
  multi-mode Fock matrix-element factorization, and product trace summation.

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

/-! ### 1. Master Two-Variable Weyl-Contraction Kernel -/

section MasterKernel

private def finFunSuccEquiv (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) where
  toFun n := (n 0, fun j ↦ n j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv n := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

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

/-- Single-mode amplitude vector in `EuclideanSpace ℂ (Fin 1)`. -/
def singleModeVec (z : ℂ) : EuclideanSpace ℂ (Fin 1) :=
  EuclideanSpace.single 0 z

/-- Single-mode Fock number state $|m\rangle$ in `SymFock (EuclideanSpace ℂ (Fin 1))`. -/
def singleModeKet (m : ℕ) : SymFock (EuclideanSpace ℂ (Fin 1)) :=
  fockOccupationBasis 1 (fun _ ↦ m)

/-- Inner product of two single-mode amplitude vectors `singleModeVec w` and `singleModeVec z`. -/
theorem inner_singleModeVec (w z : ℂ) :
    ⟪singleModeVec w, singleModeVec z⟫_ℂ = star w * z := by
  simp [singleModeVec, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Squared Euclidean norm of `singleModeVec z` equals `‖z‖ ^ 2`. -/
theorem norm_sq_singleModeVec (z : ℂ) :
    ‖singleModeVec z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp [singleModeVec]

/-- Addition law for `SymmetricFock.singleModeVec`. -/
@[simp]
theorem singleModeVec_add (u v : ℂ) :
    singleModeVec u + singleModeVec v = singleModeVec (u + v) := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [singleModeVec]

/-- Subtraction law for `SymmetricFock.singleModeVec`. -/
@[simp]
theorem singleModeVec_sub (u v : ℂ) :
    singleModeVec u - singleModeVec v = singleModeVec (u - v) := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [singleModeVec]

/-- Negation law for `SymmetricFock.singleModeVec`. -/
@[simp]
theorem singleModeVec_neg (u : ℂ) :
    -singleModeVec u = singleModeVec (-u) := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [singleModeVec]

/-- Scalar multiplication law for `SymmetricFock.singleModeVec`. -/
@[simp]
theorem singleModeVec_smul (u v : ℂ) :
    u • singleModeVec v = singleModeVec (u * v) := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [singleModeVec]

private lemma inner_singleModeKet_expVec (m : ℕ) (z : ℂ) :
    ⟪singleModeKet m, expVec (singleModeVec z)⟫_ℂ =
      z ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ) := by
  simp [singleModeKet, inner_fockOccupationBasis_expVec, bargmannCoeff_def, singleModeVec]

private lemma inner_expVec_singleModeKet (t : ℝ) (m : ℕ) :
    ⟪expVec (singleModeVec (t : ℂ)), singleModeKet m⟫_ℂ =
      (t : ℂ) ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ) := by
  rw [← inner_conj_symm, inner_singleModeKet_expVec]
  simp only [map_div₀, map_pow, Complex.conj_ofReal]

private lemma norm_singleModeKet (r : ℕ) : ‖singleModeKet r‖ = 1 :=
  (fockOccupationBasis 1).orthonormal.1 (fun _ ↦ r)

private lemma hasSum_conj {ι : Type*} {f : ι → ℂ} {L : ℂ} (h : HasSum f L) :
    HasSum (fun i ↦ starRingEnd ℂ (f i)) (starRingEnd ℂ L) := by
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, starRingEnd ℂ (f i)) _ (𝓝 (starRingEnd ℂ L))
  simpa only [Function.comp_def, Complex.star_def, map_sum] using
    (continuous_star.tendsto L).comp h

private lemma hasSum_inner_expVec_singleModeKet (s : ℝ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin 1))) :
    HasSum (fun r : ℕ ↦
        (⟪singleModeKet r, Ψ⟫_ℂ / (Real.sqrt (r.factorial : ℝ) : ℂ)) * (s : ℂ) ^ r)
      ⟪expVec (singleModeVec (s : ℂ)), Ψ⟫_ℂ := by
  have hrepr := (fockOccupationBasis 1).hasSum_repr Ψ
  have hinner := hrepr.mapL (innerSL ℂ (expVec (singleModeVec (s : ℂ))))
  let e1 : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun r _ ↦ r, invFun := fun f ↦ f 0,
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← e1.hasSum_iff] at hinner
  refine hinner.congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right,
    (fockOccupationBasis 1).repr_apply_apply, e1, Equiv.coe_fn_mk]
  change ⟪singleModeKet r, Ψ⟫_ℂ / (Real.sqrt (r.factorial : ℝ) : ℂ) * (s : ℂ) ^ r =
    ⟪singleModeKet r, Ψ⟫_ℂ * ⟪expVec (singleModeVec (s : ℂ)), singleModeKet r⟫_ℂ
  rw [inner_expVec_singleModeKet]
  ring

private lemma hasSum_inner_singleModeKet_expVec (t : ℝ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin 1))) :
    HasSum (fun r : ℕ ↦
        (⟪Ψ, singleModeKet r⟫_ℂ / (Real.sqrt (r.factorial : ℝ) : ℂ)) * (t : ℂ) ^ r)
      ⟪Ψ, expVec (singleModeVec (t : ℂ))⟫_ℂ := by
  have hstar := hasSum_conj (hasSum_inner_expVec_singleModeKet t Ψ)
  rw [inner_conj_symm] at hstar
  refine hstar.congr_fun fun r ↦ ?_
  rw [map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm]

/-- Single-mode Fock-diagonal contraction $D_a |m\rangle = a^m |m\rangle$ for $\|a\| \le 1$. -/
def singleContraction (a : ℂ) (ha : ‖a‖ ≤ 1) :
    SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1)) :=
  fockDiagOp 1 (fun n ↦ a ^ (n 0)) 1
    (fun n ↦ (norm_pow a (n 0)).trans_le (pow_le_one₀ (norm_nonneg a) ha))

/-- Definitional unfolding of `SymmetricFock.singleContraction`. -/
theorem singleContraction_def (a : ℂ) (ha : ‖a‖ ≤ 1) :
    singleContraction a ha =
      fockDiagOp 1 (fun n ↦ a ^ (n 0)) 1
        (fun n ↦ (norm_pow a (n 0)).trans_le (pow_le_one₀ (norm_nonneg a) ha)) := rfl

/-- Action of `SymmetricFock.singleContraction` on Fock occupation basis vectors. -/
@[simp]
theorem singleContraction_apply_basis (a : ℂ) (ha : ‖a‖ ≤ 1) (n : Fin 1 → ℕ) :
    singleContraction a ha (fockOccupationBasis 1 n) = a ^ (n 0) • fockOccupationBasis 1 n := by
  rw [singleContraction_def, fockDiagOp_apply_basis]

private lemma singleContraction_expVec (a : ℂ) (ha : ‖a‖ ≤ 1) (z : ℂ) :
    singleContraction a ha (expVec (singleModeVec z)) = expVec (singleModeVec (a * z)) := by
  apply (fockOccupationBasis 1).repr.injective
  refine lp.ext (funext fun n ↦ ?_)
  rw [(fockOccupationBasis 1).repr_apply_apply, (fockOccupationBasis 1).repr_apply_apply,
    ← adjoint_inner_left]
  change ⟪ContinuousLinearMap.adjoint (fockDiagOp 1 (fun m ↦ a ^ (m 0)) 1 _)
      (fockOccupationBasis 1 n), expVec (singleModeVec z)⟫_ℂ = _
  rw [fockDiagOp_adjoint, fockDiagOp_apply_basis, inner_smul_left,
    inner_fockOccupationBasis_expVec, inner_fockOccupationBasis_expVec,
    Complex.star_def, Complex.conj_conj]
  simp [bargmannCoeff_def, singleModeVec, mul_pow, mul_div_assoc']

/-- Exact exponential-vector kernel of $D_a W(\gamma_1) D_b W(\gamma_2)$ on
$\Gamma_{\mathrm{sym}}(\mathbb{C})$. -/
theorem inner_expVec_singleContraction_weyl_kernel (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (g₁ g₂ : ℂ) (s t : ℝ) :
    ⟪expVec (singleModeVec (s : ℂ)),
        singleContraction a ha
          (weylOp (singleModeVec g₁)
            (singleContraction b hb
              (weylOp (singleModeVec g₂) (expVec (singleModeVec (t : ℂ))))))⟫_ℂ =
      Complex.exp
        ((-((‖g₁‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖g₂‖ ^ 2 : ℝ) : ℂ) / 2 - b * star g₁ * g₂) +
          (a * (b * g₂ + g₁)) * (s : ℂ) +
          (-(star g₂ + b * star g₁)) * (t : ℂ) +
          (a * b) * (s : ℂ) * (t : ℂ)) := by
  rw [weylOp_expVec, singleModeVec_add, map_smul, singleContraction_expVec, map_smul,
    weylOp_expVec, singleModeVec_add, map_smul, map_smul, singleContraction_expVec,
    inner_smul_right, inner_smul_right, inner_expVec, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  rw [norm_sq_singleModeVec, norm_sq_singleModeVec, inner_singleModeVec, inner_singleModeVec,
    inner_singleModeVec, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Exact Fock diagonal matrix element
$\langle m | D_a W(\gamma_1) D_b W(\gamma_2) | m \rangle$ on
$\Gamma_{\mathrm{sym}}(\mathbb{C})$. -/
theorem inner_singleModeKet_kernel (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (g₁ g₂ : ℂ) (m : ℕ) :
    ⟪singleModeKet m,
        singleContraction a ha
          (weylOp (singleModeVec g₁)
            (singleContraction b hb
              (weylOp (singleModeVec g₂) (singleModeKet m))))⟫_ℂ =
      Complex.exp (-((‖g₁‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖g₂‖ ^ 2 : ℝ) : ℂ) / 2 - b * star g₁ * g₂) *
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) *
            ((a * (b * g₂ + g₁)) * (-(star g₂ + b * star g₁))) ^ r / (r.factorial : ℂ) *
            (a * b) ^ (m - r) := by
  let A : ℂ := -((‖g₁‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖g₂‖ ^ 2 : ℝ) : ℂ) / 2 - b * star g₁ * g₂
  let B : ℂ := a * (b * g₂ + g₁)
  let C : ℂ := -(star g₂ + b * star g₁)
  let T : SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1)) :=
    singleContraction a ha ∘L
      (weylOp (singleModeVec g₁) : SymFock _ →L[ℂ] SymFock _) ∘L
      singleContraction b hb ∘L
      (weylOp (singleModeVec g₂) : SymFock _ →L[ℂ] SymFock _)
  have hT_exp : ∀ s t : ℝ,
      ⟪expVec (singleModeVec (s : ℂ)), T (expVec (singleModeVec (t : ℂ)))⟫_ℂ =
        Complex.exp (A + B * (s : ℂ) + C * (t : ℂ) + (a * b) * (s : ℂ) * (t : ℂ)) :=
    inner_expVec_singleContraction_weyl_kernel a b ha hb g₁ g₂
  have h_s_coeff : ∀ t : ℝ,
      ⟪singleModeKet m, T (expVec (singleModeVec (t : ℂ)))⟫_ℂ /
          (Real.sqrt (m.factorial : ℝ) : ℂ) =
        Complex.exp (A + C * (t : ℂ)) * (B + a * b * (t : ℂ)) ^ m / (m.factorial : ℂ) := by
    intro t
    let Φ : SymFock (EuclideanSpace ℂ (Fin 1)) := T (expVec (singleModeVec (t : ℂ)))
    let lhs_c : ℕ → ℂ := fun r ↦
      ⟪singleModeKet r, Φ⟫_ℂ / (Real.sqrt (r.factorial : ℝ) : ℂ)
    let rhs_c : ℕ → ℂ := fun r ↦
      Complex.exp (A + C * (t : ℂ)) * (B + a * b * (t : ℂ)) ^ r / (r.factorial : ℂ)
    have hlhs_sum : Summable (fun r : ℕ ↦ ‖lhs_c r‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (summable_inv_sqrt_factorial.mul_right ‖Φ‖)
      dsimp only [lhs_c]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      simpa [norm_singleModeKet] using norm_inner_le_norm (𝕜 := ℂ) (singleModeKet r) Φ
    have hrhs_sum : Summable (fun r : ℕ ↦ ‖rhs_c r‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (((NormedSpace.expSeries_div_hasSum_exp (‖B + a * b * (t : ℂ)‖)).summable).mul_left
          ‖Complex.exp (A + C * (t : ℂ))‖)
      dsimp only [rhs_c]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_div_assoc]
    have hdiff_has : ∀ s : ℝ, HasSum (fun r : ℕ ↦ (lhs_c r - rhs_c r) * (s : ℂ) ^ r) 0 := by
      intro s
      have h1 : HasSum (fun r : ℕ ↦ lhs_c r * (s : ℂ) ^ r)
          ⟪expVec (singleModeVec (s : ℂ)), Φ⟫_ℂ :=
        hasSum_inner_expVec_singleModeKet s Φ
      have h2 : HasSum (fun r : ℕ ↦ rhs_c r * (s : ℂ) ^ r)
          ⟪expVec (singleModeVec (s : ℂ)), Φ⟫_ℂ := by
        rw [hT_exp s t]
        have hexp_eq : Complex.exp (A + B * (s : ℂ) + C * (t : ℂ) + (a * b) * (s : ℂ) * (t : ℂ)) =
            Complex.exp (A + C * (t : ℂ)) * Complex.exp ((B + a * b * (t : ℂ)) * (s : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp_eq]
        nth_rw 2 [Complex.exp_eq_exp_ℂ]
        have hs := (NormedSpace.expSeries_div_hasSum_exp ((B + a * b * (t : ℂ)) * (s : ℂ))).mul_left
          (Complex.exp (A + C * (t : ℂ)))
        refine hs.congr_fun fun r ↦ ?_
        dsimp only [rhs_c]
        rw [mul_pow]
        ring
      simpa only [sub_mul, sub_self] using h1.sub h2
    have h0 := eq_zero_of_summable_norm_of_hasSum_real_pow
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun r ↦ norm_sub_le _ _) (hlhs_sum.add hrhs_sum)) hdiff_has m
    exact sub_eq_zero.mp h0
  let lhs_t : ℕ → ℂ := fun n ↦
    ⟪singleModeKet m, T (singleModeKet n)⟫_ℂ /
      ((Real.sqrt (m.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ))
  let binCoeff : ℕ → ℂ := fun j ↦
    (m.choose j : ℂ) * (a * b) ^ j * B ^ (m - j)
  let rhs_t : ℕ → ℂ := fun n ↦
    (Complex.exp A / (m.factorial : ℂ)) *
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ n then binCoeff j * C ^ (n - j) / ((n - j).factorial : ℂ) else 0
  have hlhs_t_sum : Summable (fun n : ℕ ↦ ‖lhs_t n‖) := by
    let Ψ : SymFock (EuclideanSpace ℂ (Fin 1)) := ContinuousLinearMap.adjoint T (singleModeKet m)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_inv_sqrt_factorial.mul_right (‖Ψ‖ / Real.sqrt (m.factorial : ℝ)))
    dsimp only [lhs_t]
    rw [← adjoint_inner_left, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hip : ‖⟪Ψ, singleModeKet n⟫_ℂ‖ ≤ ‖Ψ‖ := by
      simpa [norm_singleModeKet] using norm_inner_le_norm (𝕜 := ℂ) Ψ (singleModeKet n)
    calc ‖⟪Ψ, singleModeKet n⟫_ℂ‖ / (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))
        ≤ ‖Ψ‖ / (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) := by gcongr
      _ = (Real.sqrt (n.factorial : ℝ))⁻¹ * (‖Ψ‖ / Real.sqrt (m.factorial : ℝ)) := by
          rw [div_eq_inv_mul, mul_inv, div_eq_mul_inv]; ring
  have hrhs_t_sum : Summable (fun n : ℕ ↦ ‖rhs_t n‖) := by
    have hterm_sum : ∀ j ∈ Finset.range (m + 1), Summable (fun n : ℕ ↦
        ‖if j ≤ n then binCoeff j * C ^ (n - j) / ((n - j).factorial : ℂ) else 0‖) := by
      intro j _
      rw [← (summable_nat_add_iff j)]
      refine ((NormedSpace.expSeries_div_hasSum_exp (‖C‖)).summable.mul_left ‖binCoeff j‖).congr
        fun l ↦ ?_
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, norm_div, norm_mul, norm_pow,
        Complex.norm_natCast, mul_div_assoc]
    have hfin := summable_sum hterm_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hfin.mul_left ‖Complex.exp A / (m.factorial : ℂ)‖)
    dsimp only [rhs_t]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  have hdiff_t : ∀ t : ℝ, HasSum (fun n : ℕ ↦ (lhs_t n - rhs_t n) * (t : ℂ) ^ n) 0 := by
    intro t
    have hval := h_s_coeff t
    have h1 : HasSum (fun n : ℕ ↦ lhs_t n * (t : ℂ) ^ n)
        (⟪singleModeKet m, T (expVec (singleModeVec (t : ℂ)))⟫_ℂ /
          (Real.sqrt (m.factorial : ℝ) : ℂ)) := by
      let Ψ : SymFock (EuclideanSpace ℂ (Fin 1)) := ContinuousLinearMap.adjoint T (singleModeKet m)
      have hs := (hasSum_inner_singleModeKet_expVec t Ψ).div_const (Real.sqrt (m.factorial : ℝ) : ℂ)
      rw [adjoint_inner_left] at hs
      refine hs.congr_fun fun n ↦ ?_
      dsimp only [lhs_t, Ψ]
      rw [adjoint_inner_left]
      ring
    have h2 : HasSum (fun n : ℕ ↦ rhs_t n * (t : ℂ) ^ n)
        (Complex.exp (A + C * (t : ℂ)) * (B + a * b * (t : ℂ)) ^ m / (m.factorial : ℂ)) := by
      have hbin : (B + a * b * (t : ℂ)) ^ m =
          ∑ j ∈ Finset.range (m + 1), binCoeff j * (t : ℂ) ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [binCoeff]; rw [mul_pow]; ring
      have hprod_eq :
          Complex.exp (A + C * (t : ℂ)) * (B + a * b * (t : ℂ)) ^ m / (m.factorial : ℂ) =
          (Complex.exp A / (m.factorial : ℂ)) *
            ∑ j ∈ Finset.range (m + 1),
              binCoeff j * (t : ℂ) ^ j * Complex.exp (C * (t : ℂ)) := by
        rw [hbin, Finset.mul_sum, Complex.exp_add]
        simp only [div_eq_mul_inv]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hprod_eq]
      have hterm_has : ∀ j ∈ Finset.range (m + 1),
          HasSum (fun n : ℕ ↦
            (if j ≤ n then binCoeff j * C ^ (n - j) / ((n - j).factorial : ℂ) else 0) * (t : ℂ) ^ n)
            (binCoeff j * (t : ℂ) ^ j * Complex.exp (C * (t : ℂ))) := by
        intro j _
        rw [← hasSum_nat_add_iff' j]
        have hzero_fin : ∑ i ∈ Finset.range j,
            (if j ≤ i then binCoeff j * C ^ (i - j) / ((i - j).factorial : ℂ) else 0) *
              (t : ℂ) ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [not_le.mpr (Finset.mem_range.mp hi)]
        rw [hzero_fin, sub_zero, Complex.exp_eq_exp_ℂ]
        have hexp := (NormedSpace.expSeries_div_hasSum_exp (C * (t : ℂ))).mul_left
          (binCoeff j * (t : ℂ) ^ j)
        refine hexp.congr_fun fun l ↦ ?_
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, mul_pow, pow_add]
        ring
      have hsum_j := (hasSum_sum hterm_has).mul_left (Complex.exp A / (m.factorial : ℂ))
      refine hsum_j.congr_fun fun n ↦ ?_
      dsimp only [rhs_t]
      rw [mul_assoc, Finset.sum_mul]
    rw [hval] at h1
    simpa only [sub_mul, sub_self] using h1.sub h2
  have hm_eq := eq_zero_of_summable_norm_of_hasSum_real_pow
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_sub_le _ _) (hlhs_t_sum.add hrhs_t_sum)) hdiff_t m
  have hm_eq' : lhs_t m = rhs_t m := sub_eq_zero.mp hm_eq
  dsimp only [lhs_t, rhs_t] at hm_eq'
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hsqrt_sq : ((Real.sqrt (m.factorial : ℝ) : ℂ) * (Real.sqrt (m.factorial : ℝ) : ℂ)) =
      (m.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hfac_pos.le, Complex.ofReal_natCast]
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_pos.ne'
  rw [hsqrt_sq, div_eq_iff hfac_ne] at hm_eq'
  have hcancel : Complex.exp A / (m.factorial : ℂ) *
      (∑ j ∈ Finset.range (m + 1),
        if j ≤ m then binCoeff j * C ^ (m - j) / ((m - j).factorial : ℂ) else 0) *
      (m.factorial : ℂ) =
      Complex.exp A * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (a * b) ^ j * (B * C) ^ (m - j) / ((m - j).factorial : ℂ) := by
    rw [mul_right_comm, div_mul_cancel₀ _ hfac_ne]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hle, ↓reduceIte, binCoeff, mul_pow]
    ring
  rw [hcancel] at hm_eq'
  change ⟪singleModeKet m, T (singleModeKet m)⟫_ℂ = _
  rw [hm_eq']
  congr 1
  rw [← Finset.sum_range_reflect (fun r ↦
    (m.choose r : ℂ) * (B * C) ^ r / (r.factorial : ℂ) * (a * b) ^ (m - r)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m - (m - j) = j := Nat.sub_sub_self hle
  rw [hsub, Nat.choose_symm hle, hsub2]
  ring

private lemma hockey_stick_choose (r n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (r + i).choose r) = (r + 1 + n).choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm ((r + 1 + n).choose (r + 1)),
      show r + (n + 1) = r + n + 1 by omega,
      show r + 1 + n = r + n + 1 by omega,
      show r + 1 + (n + 1) = (r + n + 1) + 1 by omega,
      Nat.choose_succ_succ (r + n + 1) r]

private def natSigmaEquivProd : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv := fun ⟨m, ⟨r, hr⟩⟩ ↦ by
    have hgen : ∀ (m' : ℕ) (hm' : r + (m - r) = m') (hr' : r < m' + 1),
        (⟨r + (m - r), ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r (m - r))⟩⟩ :
          Σ k : ℕ, Fin (k + 1)) = ⟨m', ⟨r, hr'⟩⟩ := by
      rintro _ rfl _; rfl
    exact hgen m (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hr)) hr
  right_inv := fun ⟨i, l⟩ ↦ by ext <;> simp

private lemma summable_and_hasSum_choose_mul_pow (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun j : ℕ ↦ ((r + j).choose r : ℝ) * ‖q‖ ^ j) ∧
      HasSum (fun j : ℕ ↦ ((r + j).choose r : ℂ) * q ^ j) ((1 - q)⁻¹ ^ (r + 1)) := by
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa using summable_geometric_of_lt_one (norm_nonneg q) hq
    · simpa using hasSum_geometric_of_norm_lt_one hq
  | succ r ih =>
    rcases ih with ⟨hsum_r, hhas_r⟩
    have hgeom_r : Summable (fun l : ℕ ↦ ‖q‖ ^ l) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hprod_r := hsum_r.mul_of_nonneg hgeom_r (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hsigma_r : Summable (fun p : Σ m : ℕ, Fin (m + 1) ↦
        (((r + (natSigmaEquivProd p).1).choose r : ℝ) * ‖q‖ ^ (natSigmaEquivProd p).1) *
          ‖q‖ ^ (natSigmaEquivProd p).2) :=
      natSigmaEquivProd.summable_iff.mpr hprod_r
    have hsum_succ : Summable (fun j : ℕ ↦ ((r + 1 + j).choose (r + 1) : ℝ) * ‖q‖ ^ j) := by
      have houter := hsigma_r.sigma' fun j ↦ (hasSum_fintype _).summable
      simp_rw [tsum_fintype] at houter
      refine houter.congr fun j ↦ ?_
      rw [Finset.sum_fin_eq_sum_range]
      have hcongr : (∑ i ∈ Finset.range (j + 1),
          if h : i < j + 1 then
            (((r + (natSigmaEquivProd ⟨j, ⟨i, h⟩⟩).1).choose r : ℝ) *
              ‖q‖ ^ (natSigmaEquivProd ⟨j, ⟨i, h⟩⟩).1) *
              ‖q‖ ^ (natSigmaEquivProd ⟨j, ⟨i, h⟩⟩).2
          else 0) =
          (∑ i ∈ Finset.range (j + 1), ((r + i).choose r : ℝ)) * ‖q‖ ^ j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < j + 1 := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceDIte, natSigmaEquivProd, Equiv.coe_fn_mk]
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hlt)]
      rw [hcongr]
      congr 1
      exact_mod_cast hockey_stick_choose r j
    refine ⟨hsum_succ, ?_⟩
    have hnorm_r : Summable (fun i : ℕ ↦ ‖((r + i).choose r : ℂ) * q ^ i‖) := by
      simpa [norm_mul, norm_pow] using hsum_r
    have hnorm_g : Summable (fun l : ℕ ↦ ‖q ^ l‖) := by
      simpa [norm_pow] using hgeom_r
    have hprod_c := summable_mul_of_summable_norm hnorm_r hnorm_g
    have htsum_prod := (tsum_mul_tsum_of_summable_norm hnorm_r hnorm_g).symm
    have hsigma_c : Summable (fun p : Σ m : ℕ, Fin (m + 1) ↦
        (((r + (natSigmaEquivProd p).1).choose r : ℂ) * q ^ (natSigmaEquivProd p).1) *
          q ^ (natSigmaEquivProd p).2) :=
      natSigmaEquivProd.summable_iff.mpr hprod_c
    have htsum_eq : (∑' j : ℕ, ((r + 1 + j).choose (r + 1) : ℂ) * q ^ j) =
        (1 - q)⁻¹ ^ (r + 1 + 1) := by
      have hre := natSigmaEquivProd.tsum_eq
        (fun p : ℕ × ℕ ↦ (((r + p.1).choose r : ℂ) * q ^ p.1) * q ^ p.2)
      rw [hsigma_c.tsum_sigma' (fun j ↦ (hasSum_fintype _).summable)] at hre
      simp_rw [tsum_fintype] at hre
      rw [htsum_prod, hhas_r.tsum_eq, (hasSum_geometric_of_norm_lt_one hq).tsum_eq, ← pow_succ]
        at hre
      rw [← hre]
      refine tsum_congr fun j ↦ ?_
      rw [Finset.sum_fin_eq_sum_range]
      have hcongr : (∑ i ∈ Finset.range (j + 1),
          if h : i < j + 1 then
            (((r + (natSigmaEquivProd ⟨j, ⟨i, h⟩⟩).1).choose r : ℂ) *
              q ^ (natSigmaEquivProd ⟨j, ⟨i, h⟩⟩).1) *
              q ^ (natSigmaEquivProd ⟨j, ⟨i, h⟩⟩).2
          else 0) =
          (∑ i ∈ Finset.range (j + 1), ((r + i).choose r : ℂ)) * q ^ j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < j + 1 := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceDIte, natSigmaEquivProd, Equiv.coe_fn_mk]
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hlt)]
      rw [hcongr]
      congr 1
      exact_mod_cast (hockey_stick_choose r j).symm
    rw [← htsum_eq]
    refine (Summable.of_norm ?_).hasSum
    simpa [norm_mul, norm_pow] using hsum_succ

private theorem hasSum_choose_exp_series (x q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ ↦ ‖∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * x ^ r / (r.factorial : ℂ) * q ^ (m - r)‖) ∧
      HasSum (fun m : ℕ ↦ ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * x ^ r / (r.factorial : ℂ) * q ^ (m - r))
        ((1 - q)⁻¹ * Complex.exp (x / (1 - q))) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((p.1 + p.2).choose p.1 : ℂ) * x ^ p.1 / (p.1.factorial : ℂ) * q ^ p.2
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hrow_norm : ∀ r : ℕ, Summable (fun j : ℕ ↦ ‖F (r, j)‖) := by
    intro r
    have hs := (summable_and_hasSum_choose_mul_pow r hq).1
    refine (hs.mul_left (‖x‖ ^ r / (r.factorial : ℝ))).congr fun j ↦ ?_
    dsimp only [F]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    ring
  have hrow_tsum : ∀ r : ℕ, (∑' j : ℕ, ‖F (r, j)‖) =
      (1 - ‖q‖)⁻¹ * ((‖x‖ / (1 - ‖q‖)) ^ r / (r.factorial : ℝ)) := by
    intro r
    have hcongr : (fun j : ℕ ↦ ‖F (r, j)‖) = fun j : ℕ ↦
        (‖x‖ ^ r / (r.factorial : ℝ)) * (((r + j).choose r : ℝ) * ‖q‖ ^ j) := by
      ext j
      dsimp only [F]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_natCast]
      ring
    have hgeom_real : HasSum (fun j : ℕ ↦ ((r + j).choose r : ℝ) * ‖q‖ ^ j)
        ((1 - ‖q‖)⁻¹ ^ (r + 1)) := by
      have hq' : ‖((‖q‖ : ℝ) : ℂ)‖ < 1 := by
        simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)] using hq
      have hc := (summable_and_hasSum_choose_mul_pow r hq').2
      have hre := Complex.reCLM.hasSum hc
      have hcast : Complex.reCLM ((1 - ((‖q‖ : ℝ) : ℂ))⁻¹ ^ (r + 1)) =
          (1 - ‖q‖)⁻¹ ^ (r + 1) := by
        have hc_eq : ((1 - ((‖q‖ : ℝ) : ℂ))⁻¹ ^ (r + 1)) =
            (((1 - ‖q‖)⁻¹ ^ (r + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hc_eq, Complex.reCLM_apply, Complex.ofReal_re]
      rw [← hcast]
      refine hre.congr_fun fun j ↦ ?_
      rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hcongr, tsum_mul_left, hgeom_real.tsum_eq, pow_succ, div_pow]
    ring
  have hF_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow_norm, ?_⟩
    simp_rw [hrow_tsum]
    exact (NormedSpace.expSeries_div_hasSum_exp (‖x‖ / (1 - ‖q‖))).summable.mul_left _
  have hF_sum : Summable F := Summable.of_norm hF_norm
  have hsigma : Summable (fun p : Σ m : ℕ, Fin (m + 1) ↦ F (natSigmaEquivProd p)) :=
    natSigmaEquivProd.summable_iff.mpr hF_sum
  have hsigma_norm : Summable (fun p : Σ m : ℕ, Fin (m + 1) ↦ ‖F (natSigmaEquivProd p)‖) :=
    natSigmaEquivProd.summable_iff.mpr hF_norm
  have hnorm_m : Summable (fun m : ℕ ↦ ‖∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℂ) * x ^ r / (r.factorial : ℂ) * q ^ (m - r)‖) := by
    have houter_n := hsigma_norm.sigma' fun m ↦ (hasSum_fintype _).summable
    simp_rw [tsum_fintype] at houter_n
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) houter_n
    rw [Finset.sum_fin_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hlt : r < m + 1 := Finset.mem_range.mp hr
    simp only [hlt, ↓reduceDIte, natSigmaEquivProd, Equiv.coe_fn_mk, F]
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hlt)]
  refine ⟨hnorm_m, ?_⟩
  have htsum_F : (∑' p : ℕ × ℕ, F p) = (1 - q)⁻¹ * Complex.exp (x / (1 - q)) := by
    rw [hF_sum.tsum_prod' (fun r ↦ Summable.of_norm (hrow_norm r))]
    have hinner : ∀ r : ℕ, (∑' j : ℕ, F (r, j)) =
        (1 - q)⁻¹ * ((x / (1 - q)) ^ r / (r.factorial : ℂ)) := by
      intro r
      have hcongr : (fun j : ℕ ↦ F (r, j)) = fun j : ℕ ↦
          (x ^ r / (r.factorial : ℂ)) * (((r + j).choose r : ℂ) * q ^ j) := by
        ext j; dsimp only [F]; ring
      rw [hcongr, tsum_mul_left, (summable_and_hasSum_choose_mul_pow r hq).2.tsum_eq,
        pow_succ, div_pow]
      ring
    simp_rw [hinner]
    rw [tsum_mul_left, Complex.exp_eq_exp_ℂ,
      (NormedSpace.expSeries_div_hasSum_exp (x / (1 - q))).tsum_eq]
  have hre := natSigmaEquivProd.tsum_eq F
  rw [hsigma.tsum_sigma' (fun m ↦ (hasSum_fintype _).summable)] at hre
  simp_rw [tsum_fintype] at hre
  have hcongr_m : (fun m : ℕ ↦ ∑ r : Fin (m + 1), F (natSigmaEquivProd ⟨m, r⟩)) =
      fun m : ℕ ↦ ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * x ^ r / (r.factorial : ℂ) * q ^ (m - r) := by
    ext m
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt : r < m + 1 := Finset.mem_range.mp hr
    simp only [hlt, ↓reduceDIte, natSigmaEquivProd, Equiv.coe_fn_mk, F]
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hlt)]
  rw [hcongr_m, htsum_F] at hre
  rw [← hre]
  have houter := hsigma.sigma' fun m ↦ (hasSum_fintype _).summable
  simp_rw [tsum_fintype] at houter
  exact (houter.congr fun m ↦ congrFun hcongr_m m).hasSum

/-- Norm-summability and exact trace sum of the single-mode Weyl-contraction kernel on
$\Gamma_{\mathrm{sym}}(\mathbb{C})$ whenever $\|a b\| < 1$. -/
theorem hasSum_inner_singleModeKet_kernel (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : ‖a * b‖ < 1) (g₁ g₂ : ℂ) :
    Summable (fun m : ℕ ↦
      ‖⟪singleModeKet m,
          singleContraction a ha
            (weylOp (singleModeVec g₁)
              (singleContraction b hb
                (weylOp (singleModeVec g₂) (singleModeKet m))))⟫_ℂ‖) ∧
      HasSum (fun m : ℕ ↦
        ⟪singleModeKet m,
          singleContraction a ha
            (weylOp (singleModeVec g₁)
              (singleContraction b hb
                (weylOp (singleModeVec g₂) (singleModeKet m))))⟫_ℂ)
        (Complex.exp (-((‖g₁‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖g₂‖ ^ 2 : ℝ) : ℂ) / 2 - b * star g₁ * g₂) *
          ((1 - a * b)⁻¹ *
            Complex.exp
              (((a * (b * g₂ + g₁)) * (-(star g₂ + b * star g₁))) / (1 - a * b)))) := by
  let A : ℂ := -((‖g₁‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖g₂‖ ^ 2 : ℝ) : ℂ) / 2 - b * star g₁ * g₂
  let x : ℂ := (a * (b * g₂ + g₁)) * (-(star g₂ + b * star g₁))
  rcases hasSum_choose_exp_series x (a * b) hab with ⟨hnorm_s, hhas_s⟩
  refine ⟨?_, ?_⟩
  · refine (hnorm_s.mul_left ‖Complex.exp A‖).congr fun m ↦ ?_
    rw [inner_singleModeKet_kernel, norm_mul]
  · refine (hhas_s.mul_left (Complex.exp A)).congr_fun fun m ↦ ?_
    exact inner_singleModeKet_kernel a b ha hb g₁ g₂ m

end MasterKernel

/-! ### 2. Multi-Mode Fock Matrix-Element and Trace Product Factorization -/

section ProductFactorization

private lemma lp_norm_sq_summable {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun i : ι ↦ ‖f i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private def lpExtendZeroFun (k n₀ : ℕ)
    (f : lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2) : lp (fun _ : (Fin (k + 1) → ℕ) ↦ ℂ) 2 :=
  ⟨fun n ↦ if n 0 = n₀ then f (fun j ↦ n j.succ) else 0, by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← (finFunSuccEquiv k).symm.summable_iff]
    have hg_sum : Summable (fun m : ℕ ↦ if m = n₀ then (1 : ℝ) else 0) :=
      (hasSum_single (f := fun m : ℕ ↦ if m = n₀ then (1 : ℝ) else 0) n₀
        fun m hm ↦ by simp [hm]).summable
    have hprod := hg_sum.mul_of_nonneg (lp_norm_sq_summable f)
      (fun _ ↦ ite_nonneg zero_le_one le_rfl) (fun _ ↦ sq_nonneg _)
    refine hprod.congr fun ⟨m, n'⟩ ↦ ?_
    change _ = ‖if Fin.cons (α := fun _ ↦ ℕ) m n' (0 : Fin (k + 1)) = n₀ then
      f (fun j : Fin k ↦ Fin.cons (α := fun _ ↦ ℕ) m n' j.succ) else 0‖ ^ 2
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp⟩

private def lpExtendZero (k n₀ : ℕ) :
    lp (fun _ : (Fin k → ℕ) ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : (Fin (k + 1) → ℕ) ↦ ℂ) 2 where
  toFun := lpExtendZeroFun k n₀
  map_add' f g := by
    refine lp.ext (funext fun n ↦ ?_)
    simp only [lpExtendZeroFun, lp.coe_mk, FunLike.coe_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    refine lp.ext (funext fun n ↦ ?_)
    simp only [lpExtendZeroFun, lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' f := by
    change ‖lpExtendZeroFun k n₀ f‖ = ‖f‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two, ← Real.rpow_two,
      ← h2, lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have htsum_eq : (∑' n : Fin (k + 1) → ℕ, ‖lpExtendZeroFun k n₀ f n‖ ^ 2) =
        ∑' p : ℕ × (Fin k → ℕ), ‖lpExtendZeroFun k n₀ f ((finFunSuccEquiv k).symm p)‖ ^ 2 :=
      ((finFunSuccEquiv k).symm.tsum_eq (fun n ↦ ‖lpExtendZeroFun k n₀ f n‖ ^ 2)).symm
    rw [htsum_eq]
    have hg_sum : Summable (fun m : ℕ ↦ if m = n₀ then (1 : ℝ) else 0) :=
      (hasSum_single (f := fun m : ℕ ↦ if m = n₀ then (1 : ℝ) else 0) n₀
        fun m hm ↦ by simp [hm]).summable
    have hprod := hg_sum.mul_of_nonneg (lp_norm_sq_summable f)
      (fun _ ↦ ite_nonneg zero_le_one le_rfl) (fun _ ↦ sq_nonneg _)
    have hcongr : (fun p : ℕ × (Fin k → ℕ) ↦
        ‖lpExtendZeroFun k n₀ f ((finFunSuccEquiv k).symm p)‖ ^ 2) =
        fun p : ℕ × (Fin k → ℕ) ↦ (if p.1 = n₀ then (1 : ℝ) else 0) * ‖f p.2‖ ^ 2 := by
      ext ⟨m, n'⟩
      change ‖if Fin.cons (α := fun _ ↦ ℕ) m n' (0 : Fin (k + 1)) = n₀ then
        f (fun j : Fin k ↦ Fin.cons (α := fun _ ↦ ℕ) m n' j.succ) else 0‖ ^ 2 = _
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> simp
    rw [hcongr, hprod.tsum_prod' (fun m ↦ (lp_norm_sq_summable f).mul_left
      (if m = n₀ then (1 : ℝ) else 0))]
    have hrow_tsum : (fun m : ℕ ↦ ∑' n' : Fin k → ℕ,
        (if m = n₀ then (1 : ℝ) else 0) * ‖f n'‖ ^ 2) =
        fun m : ℕ ↦ (if m = n₀ then (1 : ℝ) else 0) * ∑' n' : Fin k → ℕ, ‖f n'‖ ^ 2 :=
      funext fun m ↦ tsum_mul_left
    rw [hrow_tsum, tsum_mul_right, tsum_ite_eq, one_mul]

private def modeEmbed (k n₀ : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin k)) →ₗᵢ[ℂ] SymFock (EuclideanSpace ℂ (Fin (k + 1))) :=
  (bargmannIsometry (k + 1)).symm.toLinearIsometry.comp
    ((lpExtendZero k n₀).comp (bargmannIsometry k).toLinearIsometry)

private lemma modeEmbed_basis (k n₀ : ℕ) (n' : Fin k → ℕ) :
    modeEmbed k n₀ (fockOccupationBasis k n') =
      fockOccupationBasis (k + 1) (Fin.cons n₀ n') := by
  classical
  have hb1 : fockOccupationBasis k n' = (bargmannIsometry k).symm (lp.single 2 n' 1) := by
    rw [← (fockOccupationBasis k).repr_symm_single n', fockOccupationBasis_repr]
  have hb2 : fockOccupationBasis (k + 1) (Fin.cons n₀ n') =
      (bargmannIsometry (k + 1)).symm (lp.single 2 (Fin.cons n₀ n') 1) := by
    rw [← (fockOccupationBasis (k + 1)).repr_symm_single (Fin.cons n₀ n'),
      fockOccupationBasis_repr]
  rw [hb1, hb2]
  change (bargmannIsometry (k + 1)).symm
      (lpExtendZero k n₀ (bargmannIsometry k ((bargmannIsometry k).symm (lp.single 2 n' 1)))) =
    (bargmannIsometry (k + 1)).symm (lp.single 2 (Fin.cons n₀ n') 1)
  rw [LinearIsometryEquiv.apply_symm_apply]
  congr 1
  refine lp.ext (funext fun n ↦ ?_)
  simp only [lpExtendZero, lpExtendZeroFun, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, lp.coe_mk, lp.coeFn_single, Pi.single_apply]
  by_cases h0 : n 0 = n₀
  · simp only [h0, ↓reduceIte]
    by_cases htail : (fun j : Fin k ↦ n j.succ) = n'
    · have heq : n = Fin.cons n₀ n' := by
        ext i; refine Fin.cases ?_ ?_ i
        · exact h0
        · intro j; exact congrFun htail j
      simp [heq]
    · have hne : n ≠ Fin.cons n₀ n' := fun h ↦ htail (funext fun j ↦ by
        simpa using congrFun h j.succ)
      simp [htail, hne]
  · have hne : n ≠ Fin.cons n₀ n' := fun h ↦ h0 (by simpa using congrFun h 0)
    simp [h0, hne]

/-- Real-coordinate amplitude embedding `(Fin k → ℝ) → EuclideanSpace ℂ (Fin k)`. -/
def realModeVec (k : ℕ) (s : Fin k → ℝ) : EuclideanSpace ℂ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ (s j : ℂ))

/-- Coordinate evaluation of `SymmetricFock.realModeVec`. -/
@[simp]
theorem realModeVec_ofLp (k : ℕ) (s : Fin k → ℝ) (j : Fin k) :
    (realModeVec k s).ofLp j = (s j : ℂ) := rfl

private def modeEmbedCLM (k n₀ : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin (k + 1))) :=
  (modeEmbed k n₀).toContinuousLinearMap

private def modeProjCLM (k n₀ : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin (k + 1))) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
  ContinuousLinearMap.adjoint (modeEmbedCLM k n₀)

private lemma inner_fockOccupationBasis_modeProjCLM (k n₀ : ℕ)
    (Φ : SymFock (EuclideanSpace ℂ (Fin (k + 1)))) (n' : Fin k → ℕ) :
    ⟪fockOccupationBasis k n', modeProjCLM k n₀ Φ⟫_ℂ =
      ⟪fockOccupationBasis (k + 1) (Fin.cons n₀ n'), Φ⟫_ℂ := by
  rw [modeProjCLM, adjoint_inner_right, modeEmbedCLM,
    LinearIsometry.coe_toContinuousLinearMap, modeEmbed_basis]

private lemma inner_expVec_modeProjCLM (k n₀ : ℕ) (s' : Fin k → ℝ)
    (Φ : SymFock (EuclideanSpace ℂ (Fin (k + 1)))) :
    ⟪expVec (realModeVec k s'), modeProjCLM k n₀ Φ⟫_ℂ =
      ∑' n' : Fin k → ℕ, bargmannCoeff k (realModeVec k s') n' *
        ⟪fockOccupationBasis (k + 1) (Fin.cons n₀ n'), Φ⟫_ℂ := by
  have hrepr := (fockOccupationBasis k).hasSum_repr (modeProjCLM k n₀ Φ)
  have hinner := (hrepr.mapL (innerSL ℂ (expVec (realModeVec k s')))).tsum_eq
  rw [← innerSL_apply_apply ℂ, ← hinner]
  refine tsum_congr fun n' ↦ ?_
  simp only [innerSL_apply_apply, inner_smul_right, (fockOccupationBasis k).repr_apply_apply,
    inner_expVec_fockOccupationBasis, inner_fockOccupationBasis_modeProjCLM]
  have hconj : star (bargmannCoeff k (realModeVec k s') n') =
      bargmannCoeff k (realModeVec k s') n' := by
    simp [bargmannCoeff_def]
  rw [hconj, mul_comm]

private lemma hasSum_modeProjCLM_expVec (k : ℕ) (s₀ : ℝ) (s' : Fin k → ℝ)
    (Φ : SymFock (EuclideanSpace ℂ (Fin (k + 1)))) :
    HasSum (fun n₀ : ℕ ↦
      (⟪expVec (realModeVec k s'), modeProjCLM k n₀ Φ⟫_ℂ /
        (Real.sqrt (n₀.factorial : ℝ) : ℂ)) * (s₀ : ℂ) ^ n₀)
      ⟪expVec (realModeVec (k + 1) (Fin.cons s₀ s')), Φ⟫_ℂ := by
  have hrepr := (fockOccupationBasis (k + 1)).hasSum_repr Φ
  have hinner := hrepr.mapL (innerSL ℂ (expVec (realModeVec (k + 1) (Fin.cons s₀ s'))))
  have hre := (finFunSuccEquiv k).symm.hasSum_iff.mpr hinner
  let g : ℕ × (Fin k → ℕ) → ℂ := fun p ↦
    ⟪fockOccupationBasis (k + 1) ((finFunSuccEquiv k).symm p), Φ⟫_ℂ *
      ⟪expVec (realModeVec (k + 1) (Fin.cons s₀ s')),
        fockOccupationBasis (k + 1) ((finFunSuccEquiv k).symm p)⟫_ℂ
  have hnorm0 : Summable (fun n : Fin (k + 1) → ℕ ↦
      ‖⟪fockOccupationBasis (k + 1) n, Φ⟫_ℂ *
        ⟪expVec (realModeVec (k + 1) (Fin.cons s₀ s')),
          fockOccupationBasis (k + 1) n⟫_ℂ‖) :=
    (lp.summable_inner (𝕜 := ℂ) ((fockOccupationBasis (k + 1)).repr Φ)
      ((fockOccupationBasis (k + 1)).repr
        (expVec (realModeVec (k + 1) (Fin.cons s₀ s'))))).norm.congr fun n ↦ by
      rw [(fockOccupationBasis (k + 1)).repr_apply_apply,
        (fockOccupationBasis (k + 1)).repr_apply_apply,
        inner_expVec_fockOccupationBasis, inner_fockOccupationBasis_expVec,
        RCLike.inner_apply, norm_mul, norm_mul, RCLike.norm_conj, norm_star, mul_comm]
  have hnorm : Summable (fun p : ℕ × (Fin k → ℕ) ↦ ‖g p‖) :=
    (finFunSuccEquiv k).symm.summable_iff.mpr hnorm0
  have hprod := Summable.of_norm hnorm
  have hrow : ∀ n₀ : ℕ, Summable (fun n' : Fin k → ℕ ↦ g (n₀, n')) :=
    fun n₀ ↦ Summable.of_norm (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm).1 n₀)
  have houter_sum : Summable (fun n₀ : ℕ ↦ ∑' n' : Fin k → ℕ, g (n₀, n')) :=
    Summable.of_norm_bounded (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm).2)
      fun n₀ ↦ norm_tsum_le_tsum_norm (hrow n₀).norm
  have houter : HasSum (fun n₀ : ℕ ↦ ∑' n' : Fin k → ℕ, g (n₀, n'))
      ⟪expVec (realModeVec (k + 1) (Fin.cons s₀ s')), Φ⟫_ℂ := by
    have hre_g : HasSum (fun p : ℕ × (Fin k → ℕ) ↦ g p)
        ⟪expVec (realModeVec (k + 1) (Fin.cons s₀ s')), Φ⟫_ℂ := by
      rw [← innerSL_apply_apply ℂ]
      refine hre.congr_fun fun p ↦ ?_
      dsimp only [Function.comp_apply, g]
      rw [innerSL_apply_apply, inner_smul_right, (fockOccupationBasis (k + 1)).repr_apply_apply]
    rw [← hre_g.tsum_eq, hprod.tsum_prod' hrow]
    exact houter_sum.hasSum
  refine houter.congr_fun fun n₀ ↦ ?_
  dsimp only [g]
  rw [inner_expVec_modeProjCLM, div_mul_eq_mul_div, div_eq_mul_inv,
    ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun n' ↦ ?_
  rw [inner_expVec_fockOccupationBasis]
  change _ = ⟪fockOccupationBasis (k + 1) (Fin.cons n₀ n'), Φ⟫_ℂ *
    star (bargmannCoeff (k + 1) (realModeVec (k + 1) (Fin.cons s₀ s')) (Fin.cons n₀ n'))
  have hconj : star (bargmannCoeff (k + 1) (realModeVec (k + 1) (Fin.cons s₀ s'))
      (Fin.cons n₀ n')) =
      bargmannCoeff (k + 1) (realModeVec (k + 1) (Fin.cons s₀ s')) (Fin.cons n₀ n') := by
    simp [bargmannCoeff_def]
  have htail : tailModeVec (realModeVec (k + 1) (Fin.cons s₀ s')) = realModeVec k s' :=
    PiLp.ext fun j ↦ by simp
  rw [hconj, bargmannCoeff_succ, htail]
  change (bargmannCoeff k (realModeVec k s') n' *
      ⟪fockOccupationBasis (k + 1) (Fin.cons n₀ n'), Φ⟫_ℂ) *
      (s₀ : ℂ) ^ n₀ * (Real.sqrt (n₀.factorial : ℝ) : ℂ)⁻¹ =
    ⟪fockOccupationBasis (k + 1) (Fin.cons n₀ n'), Φ⟫_ℂ *
      (((s₀ : ℂ) ^ n₀ / (Real.sqrt (n₀.factorial : ℝ) : ℂ)) *
        bargmannCoeff k (realModeVec k s') n')
  ring

private lemma modeProjCLM_step1 (k : ℕ)
    (T : SymFock (EuclideanSpace ℂ (Fin (k + 1))) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin (k + 1))))
    (Tj : Fin (k + 1) →
      (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))))
    (hker : ∀ s t : Fin (k + 1) → ℝ,
      ⟪expVec (realModeVec (k + 1) s), T (expVec (realModeVec (k + 1) t))⟫_ℂ =
        ∏ j : Fin (k + 1),
          ⟪expVec (singleModeVec (s j : ℂ)), Tj j (expVec (singleModeVec (t j : ℂ)))⟫_ℂ)
    (n₀ : ℕ) (s' t' : Fin k → ℝ) (t₀ : ℝ) :
    ⟪expVec (realModeVec k s'),
        modeProjCLM k n₀ (T (expVec (realModeVec (k + 1) (Fin.cons t₀ t'))))⟫_ℂ =
      ⟪singleModeKet n₀, Tj 0 (expVec (singleModeVec (t₀ : ℂ)))⟫_ℂ *
        ∏ j : Fin k, ⟪expVec (singleModeVec (s' j : ℂ)),
          Tj j.succ (expVec (singleModeVec (t' j : ℂ)))⟫_ℂ := by
  let Φ : SymFock (EuclideanSpace ℂ (Fin (k + 1))) :=
    T (expVec (realModeVec (k + 1) (Fin.cons t₀ t')))
  let P_tail : ℂ := ∏ j : Fin k, ⟪expVec (singleModeVec (s' j : ℂ)),
    Tj j.succ (expVec (singleModeVec (t' j : ℂ)))⟫_ℂ
  let Ψ₀ : SymFock (EuclideanSpace ℂ (Fin 1)) := Tj 0 (expVec (singleModeVec (t₀ : ℂ)))
  let lhs_c : ℕ → ℂ := fun r ↦
    ⟪expVec (realModeVec k s'), modeProjCLM k r Φ⟫_ℂ / (Real.sqrt (r.factorial : ℝ) : ℂ)
  let rhs_c : ℕ → ℂ := fun r ↦
    (⟪singleModeKet r, Ψ₀⟫_ℂ / (Real.sqrt (r.factorial : ℝ) : ℂ)) * P_tail
  have hlhs_sum : Summable (fun r : ℕ ↦ ‖lhs_c r‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (summable_inv_sqrt_factorial.mul_right (‖expVec (realModeVec k s')‖ * ‖Φ‖))
    dsimp only [lhs_c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hp_le : ‖modeProjCLM k r Φ‖ ≤ ‖Φ‖ := by
      dsimp only [modeProjCLM, modeEmbedCLM]
      calc ‖ContinuousLinearMap.adjoint (modeEmbed k r).toContinuousLinearMap Φ‖
          ≤ ‖ContinuousLinearMap.adjoint (modeEmbed k r).toContinuousLinearMap‖ * ‖Φ‖ :=
            le_opNorm _ _
        _ = ‖(modeEmbed k r).toContinuousLinearMap‖ * ‖Φ‖ := by rw [adjoint.norm_map]
        _ ≤ 1 * ‖Φ‖ := mul_le_mul_of_nonneg_right
            (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
        _ = ‖Φ‖ := one_mul _
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp_le (norm_nonneg _))
  have hrhs_sum : Summable (fun r : ℕ ↦ ‖rhs_c r‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (summable_inv_sqrt_factorial.mul_right (‖Ψ₀‖ * ‖P_tail‖))
    dsimp only [rhs_c]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [norm_singleModeKet] using norm_inner_le_norm (𝕜 := ℂ) (singleModeKet r) Ψ₀
  have hdiff : ∀ s₀ : ℝ, HasSum (fun r : ℕ ↦ (lhs_c r - rhs_c r) * (s₀ : ℂ) ^ r) 0 := by
    intro s₀
    have h1 := hasSum_modeProjCLM_expVec k s₀ s' Φ
    have h2 : HasSum (fun r : ℕ ↦ rhs_c r * (s₀ : ℂ) ^ r)
        ⟪expVec (realModeVec (k + 1) (Fin.cons s₀ s')), Φ⟫_ℂ := by
      rw [hker (Fin.cons s₀ s') (Fin.cons t₀ t'), Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine ((hasSum_inner_expVec_singleModeKet s₀ Ψ₀).mul_right P_tail).congr_fun fun r ↦ ?_
      dsimp only [rhs_c]
      ring
    simpa only [sub_mul, sub_self] using h1.sub h2
  have h0 := eq_zero_of_summable_norm_of_hasSum_real_pow
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ norm_sub_le _ _) (hlhs_sum.add hrhs_sum)) hdiff n₀
  have h0' := sub_eq_zero.mp h0
  dsimp only [lhs_c, rhs_c] at h0'
  have hne : (Real.sqrt (n₀.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n₀.factorial_pos)).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hne hne] at h0'
  exact mul_right_cancel₀ hne h0'

private lemma modeProjCLM_step2 (k : ℕ)
    (T : SymFock (EuclideanSpace ℂ (Fin (k + 1))) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin (k + 1))))
    (Tj : Fin (k + 1) →
      (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))))
    (hker : ∀ s t : Fin (k + 1) → ℝ,
      ⟪expVec (realModeVec (k + 1) s), T (expVec (realModeVec (k + 1) t))⟫_ℂ =
        ∏ j : Fin (k + 1),
          ⟪expVec (singleModeVec (s j : ℂ)), Tj j (expVec (singleModeVec (t j : ℂ)))⟫_ℂ)
    (n₀ m₀ : ℕ) (s' t' : Fin k → ℝ) :
    ⟪expVec (realModeVec k s'),
        (modeProjCLM k n₀ ∘L T ∘L modeEmbedCLM k m₀) (expVec (realModeVec k t'))⟫_ℂ =
      ⟪singleModeKet n₀, Tj 0 (singleModeKet m₀)⟫_ℂ *
        ∏ j : Fin k, ⟪expVec (singleModeVec (s' j : ℂ)),
          Tj j.succ (expVec (singleModeVec (t' j : ℂ)))⟫_ℂ := by
  let Φ' : SymFock (EuclideanSpace ℂ (Fin (k + 1))) :=
    ContinuousLinearMap.adjoint T (modeEmbedCLM k n₀ (expVec (realModeVec k s')))
  let P_tail : ℂ := ∏ j : Fin k, ⟪expVec (singleModeVec (s' j : ℂ)),
    Tj j.succ (expVec (singleModeVec (t' j : ℂ)))⟫_ℂ
  let Ψ₀' : SymFock (EuclideanSpace ℂ (Fin 1)) :=
    ContinuousLinearMap.adjoint (Tj 0) (singleModeKet n₀)
  let lhs_c : ℕ → ℂ := fun r ↦
    ⟪expVec (realModeVec k s'),
      (modeProjCLM k n₀ ∘L T ∘L modeEmbedCLM k r) (expVec (realModeVec k t'))⟫_ℂ /
      (Real.sqrt (r.factorial : ℝ) : ℂ)
  let rhs_c : ℕ → ℂ := fun r ↦
    (⟪singleModeKet n₀, Tj 0 (singleModeKet r)⟫_ℂ /
      (Real.sqrt (r.factorial : ℝ) : ℂ)) * P_tail
  have hlhs_sum : Summable (fun r : ℕ ↦ ‖lhs_c r‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (summable_inv_sqrt_factorial.mul_right (‖Φ'‖ * ‖expVec (realModeVec k t')‖))
    dsimp only [lhs_c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hip :
        ⟪expVec (realModeVec k s'),
          (modeProjCLM k n₀ ∘L T ∘L modeEmbedCLM k r) (expVec (realModeVec k t'))⟫_ℂ =
        ⟪Φ', modeEmbedCLM k r (expVec (realModeVec k t'))⟫_ℂ := by
      simp only [comp_apply, modeProjCLM, Φ', adjoint_inner_right, adjoint_inner_left]
    rw [hip]
    have he_le : ‖modeEmbedCLM k r (expVec (realModeVec k t'))‖ ≤ ‖expVec (realModeVec k t')‖ := by
      dsimp only [modeEmbedCLM]
      rw [LinearIsometry.coe_toContinuousLinearMap, (modeEmbed k r).norm_map]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he_le (norm_nonneg _))
  have hrhs_sum : Summable (fun r : ℕ ↦ ‖rhs_c r‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (summable_inv_sqrt_factorial.mul_right (‖Ψ₀'‖ * ‖P_tail‖))
    dsimp only [rhs_c]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← adjoint_inner_left]
    simpa [norm_singleModeKet] using norm_inner_le_norm (𝕜 := ℂ) Ψ₀' (singleModeKet r)
  have hdiff : ∀ t₀ : ℝ, HasSum (fun r : ℕ ↦ (lhs_c r - rhs_c r) * (t₀ : ℂ) ^ r) 0 := by
    intro t₀
    have h1 : HasSum (fun r : ℕ ↦ lhs_c r * (t₀ : ℂ) ^ r)
        ⟪expVec (realModeVec k s'),
          modeProjCLM k n₀ (T (expVec (realModeVec (k + 1) (Fin.cons t₀ t'))))⟫_ℂ := by
      have hstar := hasSum_conj (hasSum_modeProjCLM_expVec k t₀ t' Φ')
      have hlim : starRingEnd ℂ ⟪expVec (realModeVec (k + 1) (Fin.cons t₀ t')), Φ'⟫_ℂ =
          ⟪expVec (realModeVec k s'),
            modeProjCLM k n₀ (T (expVec (realModeVec (k + 1) (Fin.cons t₀ t'))))⟫_ℂ := by
        rw [inner_conj_symm]
        dsimp only [Φ', modeProjCLM]
        rw [adjoint_inner_left, adjoint_inner_right]
      rw [hlim] at hstar
      refine hstar.congr_fun fun r ↦ ?_
      rw [map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm]
      dsimp only [lhs_c, Φ', modeProjCLM]
      simp only [comp_apply, adjoint_inner_right, adjoint_inner_left]
    have h2 : HasSum (fun r : ℕ ↦ rhs_c r * (t₀ : ℂ) ^ r)
        ⟪expVec (realModeVec k s'),
          modeProjCLM k n₀ (T (expVec (realModeVec (k + 1) (Fin.cons t₀ t'))))⟫_ℂ := by
      rw [modeProjCLM_step1 k T Tj hker n₀ s' t' t₀]
      have hs := (hasSum_inner_singleModeKet_expVec t₀ Ψ₀').mul_right P_tail
      dsimp only [Ψ₀'] at hs
      rw [adjoint_inner_left] at hs
      refine hs.congr_fun fun r ↦ ?_
      dsimp only [rhs_c]
      rw [adjoint_inner_left]
      ring
    simpa only [sub_mul, sub_self] using h1.sub h2
  have h0 := eq_zero_of_summable_norm_of_hasSum_real_pow
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ norm_sub_le _ _) (hlhs_sum.add hrhs_sum)) hdiff m₀
  have h0' := sub_eq_zero.mp h0
  dsimp only [lhs_c, rhs_c] at h0'
  have hne : (Real.sqrt (m₀.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m₀.factorial_pos)).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hne hne] at h0'
  exact mul_right_cancel₀ hne h0'

/-- Multi-mode Fock matrix-element factorization from real exponential-vector kernels. -/
theorem eq_prod_inner_fockOccupationBasis_of_expVec (k : ℕ)
    (T : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)))
    (Tj : Fin k → (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))))
    (hker : ∀ s t : Fin k → ℝ,
      ⟪expVec (realModeVec k s), T (expVec (realModeVec k t))⟫_ℂ =
        ∏ j : Fin k, ⟪expVec (singleModeVec (s j : ℂ)), Tj j (expVec (singleModeVec (t j : ℂ)))⟫_ℂ)
    (n m : Fin k → ℕ) :
    ⟪fockOccupationBasis k n, T (fockOccupationBasis k m)⟫_ℂ =
      ∏ j : Fin k, ⟪singleModeKet (n j), Tj j (singleModeKet (m j))⟫_ℂ := by
  induction k with
  | zero =>
    have hn : n = 0 := funext fun i ↦ Fin.elim0 i
    have hm : m = 0 := funext fun i ↦ Fin.elim0 i
    subst hn hm
    have h0 := hker 0 0
    have hr0 : realModeVec 0 0 = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    rw [hr0, expVec_zero_vec, ← fockOccupationBasis_zero 0, Fin.prod_univ_zero] at h0
    rw [Fin.prod_univ_zero]
    exact h0
  | succ k ih =>
    have hn_cons : n = Fin.cons (n 0) (fun j : Fin k ↦ n j.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    have hm_cons : m = Fin.cons (m 0) (fun j : Fin k ↦ m j.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hn_cons, hm_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    let n₀ := n 0
    let m₀ := m 0
    let n' : Fin k → ℕ := fun j ↦ n j.succ
    let m' : Fin k → ℕ := fun j ↦ m j.succ
    let T' : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
      modeProjCLM k n₀ ∘L T ∘L modeEmbedCLM k m₀
    have hT'_basis : ⟪fockOccupationBasis k n', T' (fockOccupationBasis k m')⟫_ℂ =
        ⟪fockOccupationBasis (k + 1) (Fin.cons n₀ n'),
          T (fockOccupationBasis (k + 1) (Fin.cons m₀ m'))⟫_ℂ := by
      dsimp only [T']
      rw [comp_apply, comp_apply, inner_fockOccupationBasis_modeProjCLM]
      dsimp only [modeEmbedCLM]
      rw [LinearIsometry.coe_toContinuousLinearMap, modeEmbed_basis]
    rw [← hT'_basis]
    cases k with
    | zero =>
      have hn'0 : n' = 0 := funext fun i ↦ Fin.elim0 i
      have hm'0 : m' = 0 := funext fun i ↦ Fin.elim0 i
      rw [hn'0, hm'0, Fin.prod_univ_zero]
      have h0 := modeProjCLM_step2 0 T Tj hker n₀ m₀ 0 0
      have hr0 : realModeVec 0 0 = 0 := PiLp.ext fun i ↦ Fin.elim0 i
      rw [hr0, expVec_zero_vec, ← fockOccupationBasis_zero 0, Fin.prod_univ_zero] at h0
      exact h0
    | succ k' =>
      let c₀ : ℂ := ⟪singleModeKet n₀, Tj 0 (singleModeKet m₀)⟫_ℂ
      let Tj' : Fin (k' + 1) →
          (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))) :=
        Fin.cases (c₀ • Tj (0 : Fin (k' + 1)).succ) (fun j ↦ Tj j.succ.succ)
      have hker' : ∀ s' t' : Fin (k' + 1) → ℝ,
          ⟪expVec (realModeVec (k' + 1) s'), T' (expVec (realModeVec (k' + 1) t'))⟫_ℂ =
            ∏ j : Fin (k' + 1),
              ⟪expVec (singleModeVec (s' j : ℂ)), Tj' j (expVec (singleModeVec (t' j : ℂ)))⟫_ℂ := by
        intro s' t'
        rw [modeProjCLM_step2 (k' + 1) T Tj hker n₀ m₀ s' t',
          Fin.prod_univ_succ, Fin.prod_univ_succ]
        dsimp only [Tj', c₀]
        simp only [Fin.cases_zero, Fin.cases_succ, smul_apply, inner_smul_right, mul_assoc]
      rw [ih T' Tj' hker' n' m', Fin.prod_univ_succ, Fin.prod_univ_succ]
      dsimp only [Tj', n', m', c₀, n₀, m₀]
      simp only [Fin.cases_zero, Fin.cases_succ, smul_apply, inner_smul_right, mul_assoc]

private lemma hasSum_prod_fintype_fin (k : ℕ) (f : Fin k → ℕ → ℂ) (S : Fin k → ℂ)
    (hnorm : ∀ j : Fin k, Summable (fun m : ℕ ↦ ‖f j m‖))
    (hhas : ∀ j : Fin k, HasSum (f j) (S j)) :
    Summable (fun n : Fin k → ℕ ↦ ‖∏ j : Fin k, f j (n j)‖) ∧
      HasSum (fun n : Fin k → ℕ ↦ ∏ j : Fin k, f j (n j)) (∏ j : Fin k, S j) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact (hasSum_single (f := fun n : Fin 0 → ℕ ↦ ‖∏ j : Fin 0, f j (n j)‖)
        (0 : Fin 0 → ℕ) fun n hn ↦ False.elim (hn (funext fun i ↦ Fin.elim0 i))).summable
    · have h1 : HasSum (fun n : Fin 0 → ℕ ↦ ∏ j : Fin 0, f j (n j))
          (∏ j : Fin 0, f j ((0 : Fin 0 → ℕ) j)) :=
        hasSum_single (0 : Fin 0 → ℕ) fun n hn ↦ False.elim (hn (funext fun i ↦ Fin.elim0 i))
      simpa only [Fin.prod_univ_zero] using h1
  | succ k ih =>
    rcases ih (fun j ↦ f j.succ) (fun j ↦ S j.succ) (fun j ↦ hnorm j.succ)
      (fun j ↦ hhas j.succ) with ⟨hnorm_tail, hhas_tail⟩
    have hprod_norm : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        ‖f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)‖) :=
      (summable_mul_of_summable_norm (hnorm 0) hnorm_tail).norm
    have hnorm_succ : Summable (fun n : Fin (k + 1) → ℕ ↦ ‖∏ j : Fin (k + 1), f j (n j)‖) := by
      rw [← (finFunSuccEquiv k).symm.summable_iff]
      refine hprod_norm.congr fun ⟨m, n'⟩ ↦ ?_
      change ‖f 0 m * ∏ j : Fin k, f j.succ (n' j)‖ =
        ‖∏ j : Fin (k + 1), f j (Fin.cons (α := fun _ ↦ ℕ) m n' j)‖
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    refine ⟨hnorm_succ, ?_⟩
    have htsum_eq : (∑' n : Fin (k + 1) → ℕ, ∏ j : Fin (k + 1), f j (n j)) =
        ∏ j : Fin (k + 1), S j := by
      rw [← (finFunSuccEquiv k).symm.tsum_eq]
      have hcongr : (fun p : ℕ × (Fin k → ℕ) ↦
          ∏ j : Fin (k + 1), f j ((finFunSuccEquiv k).symm p j)) =
          fun p : ℕ × (Fin k → ℕ) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
        ext ⟨m, n'⟩
        change (∏ j : Fin (k + 1), f j (Fin.cons (α := fun _ ↦ ℕ) m n' j)) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hcongr, ← tsum_mul_tsum_of_summable_norm (hnorm 0) hnorm_tail,
        (hhas 0).tsum_eq, hhas_tail.tsum_eq, Fin.prod_univ_succ]
    rw [← htsum_eq]
    exact (Summable.of_norm hnorm_succ).hasSum

/-- Multi-mode diagonal Fock trace factorization for operators whose real exponential-vector
kernel factors across modes. -/
theorem hasSum_fockOccupationBasis_prod_of_expVec (k : ℕ)
    (T : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)))
    (Tj : Fin k → (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))))
    (hker : ∀ s t : Fin k → ℝ,
      ⟪expVec (realModeVec k s), T (expVec (realModeVec k t))⟫_ℂ =
        ∏ j : Fin k, ⟪expVec (singleModeVec (s j : ℂ)), Tj j (expVec (singleModeVec (t j : ℂ)))⟫_ℂ)
    (S : Fin k → ℂ)
    (hnorm : ∀ j : Fin k,
      Summable (fun m : ℕ ↦ ‖⟪singleModeKet m, Tj j (singleModeKet m)⟫_ℂ‖))
    (hhas : ∀ j : Fin k,
      HasSum (fun m : ℕ ↦ ⟪singleModeKet m, Tj j (singleModeKet m)⟫_ℂ) (S j)) :
    Summable (fun n : Fin k → ℕ ↦
        ‖⟪fockOccupationBasis k n, T (fockOccupationBasis k n)⟫_ℂ‖) ∧
      HasSum (fun n : Fin k → ℕ ↦ ⟪fockOccupationBasis k n, T (fockOccupationBasis k n)⟫_ℂ)
        (∏ j : Fin k, S j) := by
  have hdiag := eq_prod_inner_fockOccupationBasis_of_expVec k T Tj hker
  rcases hasSum_prod_fintype_fin k
      (fun j m ↦ ⟪singleModeKet m, Tj j (singleModeKet m)⟫_ℂ) S hnorm hhas with ⟨hn, hh⟩
  refine ⟨hn.congr fun n ↦ by rw [hdiag n n], hh.congr_fun fun n ↦ hdiag n n⟩

end ProductFactorization

end SymmetricFock

end
