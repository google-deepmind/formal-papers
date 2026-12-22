/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Normed

/-!
# Discrete-Time Hyperbolic Spectral Splitting for Complex Matrices

This module develops the discrete-time hyperbolic spectral decomposition for finite square complex
matrices `M : Matrix N N ℂ` annihilated by a polynomial without roots on the unit circle
`{μ : ℂ | ‖μ‖ = 1}` (in particular, hyperbolic matrices whose characteristic polynomial has no
unit-circle roots).

1. **Unit-circle polynomial factorization (`Polynomial`)**:
   `Polynomial.exists_isCoprime_mul_eq_of_norm_ne_one` and
   `Polynomial.Monic.exists_isCoprime_mul_eq_of_norm_ne_one` split any nonzero complex polynomial
   without unit-circle roots into a product `C p.leadingCoeff * (p_in * p_out)` of monic coprime
   factors with all roots strictly inside (`‖μ‖ < 1`) and strictly outside (`1 < ‖μ‖`) the unit
   circle, and `Polynomial.isCoprime_X_of_forall_isRoot_one_lt` records `IsCoprime X p_out`.
2. **Hyperbolic spectral splitting and exponential decay (`Matrix`)**:
   `Matrix.exists_hyperbolicSplitting_of_aeval_eq_zero` and its characteristic-polynomial
   specialization `Matrix.exists_hyperbolicSplitting` construct an idempotent spectral projection
   `P` onto the stable subspace and a complementary partial inverse `Q` on `1 - P` satisfying
   `Commute M P`, `Commute M Q`, `Q * P = 0 = P * Q`, `Q * (1 - P) = Q = (1 - P) * Q`,
   `M * Q = 1 - P = Q * M`, and uniform exponential decay `‖M ^ k * P‖ ≤ C * ρ ^ k` and
   `‖Q ^ k * (1 - P)‖ ≤ C * ρ ^ k` in the `L∞` operator norm (`Matrix.Norms.Operator`) for some
   `C > 0` and `ρ ∈ Set.Ioo 0 1`.
3. **Invertible identification and bounded-orbit uniqueness (`Matrix`)**:
   `Matrix.eq_mul_inv_of_hyperbolicSplitting` identifies `Q = M⁻¹ * (1 - P)` when `IsUnit M`, and
   `Matrix.hyperbolicSplitting_eq_zero_of_bdd_orbit` shows that every bounded two-sided orbit
   `v : ℤ → N → ℂ` with `v (k + 1) = M *ᵥ v k` vanishes identically.
4. **Concrete `2 × 2` witnesses**:
   `Matrix.hyperbolicSplitting_diagonal_half_two_witness` and
   `Matrix.hyperbolicSplitting_diagonal_one_two_counterexample` contrast `diagonal ![1 / 2, 2]`
   (hyperbolic, invertible, explicit splitting, trivial bounded orbits) against
   `diagonal ![1, 2]` (unit-circle eigenvalue obstruction, nontrivial bounded constant orbit, and
   nonexistence of a hyperbolic splitting).

## Main declarations

- `Polynomial.exists_isCoprime_mul_eq_of_norm_ne_one`,
  `Polynomial.Monic.exists_isCoprime_mul_eq_of_norm_ne_one`,
  `Polynomial.isCoprime_X_of_forall_isRoot_one_lt`.
- `Matrix.exists_hyperbolicSplitting_of_aeval_eq_zero`, `Matrix.exists_hyperbolicSplitting`,
  `Matrix.eq_mul_inv_of_hyperbolicSplitting`, `Matrix.hyperbolicSplitting_eq_zero_of_bdd_orbit`.
- `Matrix.hyperbolicSplitting_diagonal_half_two_witness`,
  `Matrix.hyperbolicSplitting_diagonal_one_two_counterexample`.

## References

* O. A. Veliev, *On the differential operators of odd order with PT-symmetric periodic matrix
  coefficients*, arXiv:2303.08703 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology

/-! ### 1. Polynomial Unit-Circle Factorization -/

namespace Polynomial

/-- A nonzero complex polynomial without roots on the unit circle factors as
`C p.leadingCoeff * (p_in * p_out)` with monic coprime factors whose roots lie strictly inside
(`‖μ‖ < 1`) and strictly outside (`1 < ‖μ‖`) the unit circle. -/
theorem exists_isCoprime_mul_eq_of_norm_ne_one (p : ℂ[X]) (hp : p ≠ 0)
    (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ ≠ 1) :
    ∃ p_in p_out : ℂ[X], p_in.Monic ∧ p_out.Monic ∧ IsCoprime p_in p_out ∧
      C p.leadingCoeff * (p_in * p_out) = p ∧
      (∀ μ : ℂ, p_in.IsRoot μ → ‖μ‖ < 1) ∧
      (∀ μ : ℂ, p_out.IsRoot μ → 1 < ‖μ‖) := by
  classical
  let r_in : Multiset ℂ := p.roots.filter (fun μ : ℂ ↦ ‖μ‖ < 1)
  let r_out : Multiset ℂ := p.roots.filter (fun μ : ℂ ↦ ¬ ‖μ‖ < 1)
  let p_in : ℂ[X] := (r_in.map (X - C ·)).prod
  let p_out : ℂ[X] := (r_out.map (X - C ·)).prod
  have h_in_monic : p_in.Monic :=
    monic_multiset_prod_of_monic _ _ fun μ _ ↦ monic_X_sub_C μ
  have h_out_monic : p_out.Monic :=
    monic_multiset_prod_of_monic _ _ fun μ _ ↦ monic_X_sub_C μ
  have h_in_roots : ∀ μ : ℂ, p_in.IsRoot μ → ‖μ‖ < 1 := fun μ hμ ↦ by
    rw [IsRoot.def, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hμ
    obtain ⟨μ', hμ'mem, hμ'⟩ := hμ
    have hμeq : μ = μ' := sub_eq_zero.mp (by simpa using hμ')
    subst hμeq
    exact (Multiset.mem_filter.mp hμ'mem).2
  have h_out_roots : ∀ μ : ℂ, p_out.IsRoot μ → 1 < ‖μ‖ := fun μ hμ ↦ by
    rw [IsRoot.def, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hμ
    obtain ⟨μ', hμ'mem, hμ'⟩ := hμ
    have hμeq : μ = μ' := sub_eq_zero.mp (by simpa using hμ')
    subst hμeq
    have hf := Multiset.mem_filter.mp hμ'mem
    have hroot : p.IsRoot μ := (mem_roots hp).mp hf.1
    exact lt_of_le_of_ne (not_lt.mp hf.2) (hroots μ hroot).symm
  have h_coprime : IsCoprime p_in p_out := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p_in p_out).mpr fun μ ↦ ?_
    by_cases hμ : aeval μ p_in = 0
    · refine .inr fun hμ' ↦ ?_
      have h1 : ‖μ‖ < 1 := h_in_roots μ (by simpa [IsRoot.def] using hμ)
      have h2 : 1 < ‖μ‖ := h_out_roots μ (by simpa [IsRoot.def] using hμ')
      linarith
    · exact .inl hμ
  have h_prod : p_in * p_out = (p.roots.map (X - C ·)).prod := by
    dsimp only [p_in, p_out]
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have h_eq : C p.leadingCoeff * (p_in * p_out) = p := by
    rw [h_prod]
    exact (IsAlgClosed.splits p).eq_prod_roots.symm
  exact ⟨p_in, p_out, h_in_monic, h_out_monic, h_coprime, h_eq, h_in_roots, h_out_roots⟩

/-- Monic specialization of `Polynomial.exists_isCoprime_mul_eq_of_norm_ne_one`: a monic complex
polynomial without unit-circle roots factors as `p_in * p_out` with monic coprime factors whose
roots lie inside and outside the unit circle respectively. -/
theorem Monic.exists_isCoprime_mul_eq_of_norm_ne_one {p : ℂ[X]} (hp : p.Monic)
    (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ ≠ 1) :
    ∃ p_in p_out : ℂ[X], p_in.Monic ∧ p_out.Monic ∧ IsCoprime p_in p_out ∧
      p_in * p_out = p ∧
      (∀ μ : ℂ, p_in.IsRoot μ → ‖μ‖ < 1) ∧
      (∀ μ : ℂ, p_out.IsRoot μ → 1 < ‖μ‖) := by
  obtain ⟨p_in, p_out, hm1, hm2, hcop, heq, hin, hout⟩ :=
    p.exists_isCoprime_mul_eq_of_norm_ne_one hp.ne_zero hroots
  rw [hp.leadingCoeff, C_1, one_mul] at heq
  exact ⟨p_in, p_out, hm1, hm2, hcop, heq, hin, hout⟩

/-- Every complex polynomial all of whose roots have modulus strictly greater than `1` is coprime
to `X`. -/
theorem isCoprime_X_of_forall_isRoot_one_lt (p : ℂ[X])
    (hroots : ∀ μ : ℂ, p.IsRoot μ → 1 < ‖μ‖) : IsCoprime X p := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ X p).mpr fun μ ↦ ?_
  by_cases hμ : μ = 0
  · refine .inr fun h ↦ ?_
    have hlt := hroots 0 (by simpa [IsRoot.def, hμ] using h)
    norm_num at hlt
  · exact .inl (by simpa using hμ)

end Polynomial

/-! ### 2. Hyperbolic Spectral Splitting for Complex Matrices -/

namespace Matrix

open Polynomial

private lemma mul_idempotent_pow {N : Type*} [Fintype N] [DecidableEq N]
    {M P : Matrix N N ℂ} (hP : P * P = P) (hMP : Commute M P) :
    ∀ n : ℕ, (M * P) ^ (n + 1) = M ^ (n + 1) * P
  | 0 => by simp
  | n + 1 => by
    calc (M * P) ^ (n + 2)
        = (M * P) ^ (n + 1) * (M * P) := pow_succ _ _
      _ = (M ^ (n + 1) * P) * (M * P) := by rw [mul_idempotent_pow hP hMP n]
      _ = M ^ (n + 1) * (P * M) * P := by simp only [mul_assoc]
      _ = M ^ (n + 1) * (M * P) * P := by rw [hMP.eq]
      _ = M ^ (n + 2) * (P * P) := by
          rw [pow_succ (M : Matrix N N ℂ) (n + 1)]
          simp only [mul_assoc]
      _ = M ^ (n + 2) * P := by rw [hP]

private lemma mul_aeval_mul_idempotent_eq {N : Type*} [Fintype N] [DecidableEq N]
    {M P : Matrix N N ℂ} (hP : P * P = P) (hMP : Commute M P) (f : ℂ[X]) :
    (M * P) * aeval (M * P) f = (M * P) * aeval M f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, mul_add, hf, hg]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]
    congr 1
    calc (M * P) * (M * P) ^ n
        = (M * P) ^ (n + 1) := (pow_succ' _ _).symm
      _ = M ^ (n + 1) * P := mul_idempotent_pow hP hMP n
      _ = (M * M ^ n) * P := by rw [pow_succ']
      _ = M * (M ^ n * P) := by simp only [mul_assoc]
      _ = M * (P * M ^ n) := by rw [(hMP.pow_left n).eq]
      _ = (M * P) * M ^ n := by simp only [mul_assoc]

private lemma reverse_eq_sum_range (p : ℂ[X]) :
    p.reverse = ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * X ^ (p.natDegree - j) := by
  ext k
  rw [coeff_reverse]
  conv_rhs => rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hk : k ≤ p.natDegree
  · rw [revAt_le hk, Finset.sum_eq_single (p.natDegree - k)]
    · exact (ite_eq_left (by omega)).symm
    · intro j hj hne
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · have hgt : p.natDegree < k := Nat.lt_of_not_ge hk
    rw [revAt_eq_self_of_lt hgt, coeff_eq_zero_of_natDegree_lt hgt]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right (by omega)

private lemma norm_lt_one_of_isRoot_reverse {p : ℂ[X]}
    (hroots : ∀ μ : ℂ, p.IsRoot μ → 1 < ‖μ‖) {z : ℂ} (hz : p.reverse.IsRoot z) :
    ‖z‖ < 1 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    have heq : eval₂ (RingHom.id ℂ) (⅟z⁻¹) p.reverse = 0 := by
      simpa only [invOf_eq_inv, inv_inv, eval₂_id] using hz.eq_zero
    have hpz : p.IsRoot z⁻¹ := by
      rw [IsRoot.def, ← eval₂_id]
      exact (eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ p).mp heq
    have h1 : 1 < ‖z⁻¹‖ := hroots z⁻¹ hpz
    rw [norm_inv] at h1
    simpa only [inv_inv] using inv_lt_one_of_one_lt₀ h1

private lemma mul_aeval_reverse_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    {M P Q : Matrix N N ℂ} {p_out : ℂ[X]} (hMQ_comm : Commute M Q)
    (hMQ : M * Q = 1 - P) (hQM : Q * M = 1 - P) (hQP_sub : (1 - P) * Q = Q)
    (hvanish : aeval M p_out * (1 - P) = 0) :
    Q * aeval Q p_out.reverse = 0 := by
  set d : ℕ := p_out.natDegree
  have h1PQ : ∀ m : ℕ, (1 - P) ^ m * Q = Q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hQP_sub, ih]
  have hMQpow : ∀ j : ℕ, j ≤ d → M ^ d * Q ^ (d - j + 1) = M ^ j * Q := by
    intro j hj
    calc M ^ d * Q ^ (d - j + 1)
        = (M ^ j * M ^ (d - j)) * (Q ^ (d - j) * Q) := by
          rw [← pow_add, Nat.add_sub_of_le hj, pow_succ]
      _ = M ^ j * ((M ^ (d - j) * Q ^ (d - j)) * Q) := by simp only [mul_assoc]
      _ = M ^ j * ((M * Q) ^ (d - j) * Q) := by rw [← hMQ_comm.mul_pow (d - j)]
      _ = M ^ j * ((1 - P) ^ (d - j) * Q) := by rw [hMQ]
      _ = M ^ j * Q := by rw [h1PQ]
  have hMd : M ^ d * (Q * aeval Q p_out.reverse) = 0 := by
    rw [reverse_eq_sum_range, map_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm]
    have hsum : ∑ j ∈ Finset.range (d + 1), p_out.coeff j • (M ^ d * (Q * Q ^ (d - j))) =
        ∑ j ∈ Finset.range (d + 1), (p_out.coeff j • M ^ j) * Q := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← pow_succ', hMQpow j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_mul_assoc]
    rw [hsum, ← Finset.sum_mul, ← aeval_eq_sum_range, ← hQP_sub, ← mul_assoc, hvanish, zero_mul]
  calc Q * aeval Q p_out.reverse
      = ((1 - P) ^ d * Q) * aeval Q p_out.reverse := by rw [h1PQ]
    _ = (Q * M) ^ d * (Q * aeval Q p_out.reverse) := by rw [hQM, mul_assoc]
    _ = (Q ^ d * M ^ d) * (Q * aeval Q p_out.reverse) := by
      rw [hMQ_comm.symm.mul_pow d]
    _ = Q ^ d * (M ^ d * (Q * aeval Q p_out.reverse)) := by rw [mul_assoc]
    _ = 0 := by rw [hMd, mul_zero]

section HyperbolicSplitting

open scoped Matrix.Norms.Operator

private lemma eq_zero_of_bdd_orbit_of_splitting {N : Type*} [Fintype N] [DecidableEq N]
    {M P Q : Matrix N N ℂ} {C ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hP : P * P = P) (hMP_comm : Commute M P)
    (hQP_sub : Q * (1 - P) = Q) (h1PQ_sub : (1 - P) * Q = Q) (hQM : Q * M = 1 - P)
    (hMP : ∀ k : ℕ, ‖M ^ k * P‖ ≤ C * ρ ^ k)
    (hQP : ∀ k : ℕ, ‖Q ^ k * (1 - P)‖ ≤ C * ρ ^ k)
    {v : ℤ → N → ℂ} (hv : ∀ k : ℤ, v (k + 1) = M *ᵥ v k)
    (hbdd : ∃ B : ℝ, ∀ k : ℤ, ‖v k‖ ≤ B) :
    v = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  have hv_fwd : ∀ (n : ℕ) (j : ℤ), v (j + n) = M ^ n *ᵥ v j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, hv, ih, mulVec_mulVec, ← pow_succ']
  have hv_bwd : ∀ (n : ℕ) (j : ℤ), (Q ^ n * (1 - P)) *ᵥ v (j + n) = (1 - P) *ᵥ v j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      have h1P2 : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hP]; abel
      have hassoc : Q ^ (n + 1) * (1 - P) = (Q ^ n * (1 - P)) * Q := by
        calc Q ^ (n + 1) * (1 - P) = Q ^ n * (Q * (1 - P)) := by rw [pow_succ, mul_assoc]
          _ = Q ^ n * Q := by rw [hQP_sub]
          _ = Q ^ n * ((1 - P) * Q) := by rw [h1PQ_sub]
          _ = (Q ^ n * (1 - P)) * Q := by rw [mul_assoc]
      calc (Q ^ (n + 1) * (1 - P)) *ᵥ v (j + (n + 1 : ℕ))
          = ((Q ^ n * (1 - P)) * Q) *ᵥ (M *ᵥ v (j + n)) := by
            rw [hassoc, show j + (n + 1 : ℕ) = (j + n) + 1 by push_cast; ring, hv]
        _ = ((Q ^ n * (1 - P)) * (Q * M)) *ᵥ v (j + n) := by
            rw [mulVec_mulVec, mul_assoc]
        _ = ((Q ^ n * (1 - P)) * (1 - P)) *ᵥ v (j + n) := by rw [hQM]
        _ = (Q ^ n * (1 - P)) *ᵥ v (j + n) := by rw [mul_assoc, h1P2]
        _ = (1 - P) *ᵥ v j := ih
  have hlim : Tendsto (fun n : ℕ ↦ C * B * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul (C * B)
  ext k i
  have hP_zero : P *ᵥ v k = 0 := by
    have hbound : ∀ n : ℕ, ‖P *ᵥ v k‖ ≤ C * B * ρ ^ n := fun n ↦ by
      have heq : P *ᵥ v k = (M ^ n * P) *ᵥ v (k - n) := by
        have hstep := hv_fwd n (k - n)
        rw [sub_add_cancel] at hstep
        conv_lhs => rw [hstep, mulVec_mulVec, ← (hMP_comm.pow_left n).eq]
      rw [heq]
      calc ‖(M ^ n * P) *ᵥ v (k - n)‖
          ≤ ‖M ^ n * P‖ * ‖v (k - n)‖ := linfty_opNorm_mulVec _ _
        _ ≤ (C * ρ ^ n) * B := by
            have h0 : 0 ≤ C * ρ ^ n := le_trans (norm_nonneg _) (hMP n)
            exact mul_le_mul (hMP n) (hB (k - n)) (norm_nonneg _) h0
        _ = C * B * ρ ^ n := by ring
    have hle : ‖P *ᵥ v k‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have h1P_zero : (1 - P) *ᵥ v k = 0 := by
    have hbound : ∀ n : ℕ, ‖(1 - P) *ᵥ v k‖ ≤ C * B * ρ ^ n := fun n ↦ by
      rw [← hv_bwd n k]
      calc ‖(Q ^ n * (1 - P)) *ᵥ v (k + n)‖
          ≤ ‖Q ^ n * (1 - P)‖ * ‖v (k + n)‖ := linfty_opNorm_mulVec _ _
        _ ≤ (C * ρ ^ n) * B := by
            have h0 : 0 ≤ C * ρ ^ n := le_trans (norm_nonneg _) (hQP n)
            exact mul_le_mul (hQP n) (hB (k + n)) (norm_nonneg _) h0
        _ = C * B * ρ ^ n := by ring
    have hle : ‖(1 - P) *ᵥ v k‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hsplit : v k = P *ᵥ v k + (1 - P) *ᵥ v k := by
    rw [← add_mulVec, add_sub_cancel, one_mulVec]
  rw [hsplit, hP_zero, h1P_zero, add_zero]
  rfl

/-- **Discrete-time hyperbolic spectral splitting** for any complex matrix `M` annihilated by a
nonzero complex polynomial `p` having no roots on the unit circle `‖μ‖ = 1`: produces an idempotent
projection `P` onto the stable subspace, a complementary partial inverse `Q` on `1 - P`, and
uniform exponential decay bounds `‖M ^ k * P‖ ≤ C * ρ ^ k` and `‖Q ^ k * (1 - P)‖ ≤ C * ρ ^ k`
in the `L∞` operator norm for some `C > 0` and `ρ ∈ Set.Ioo 0 1`. -/
theorem exists_hyperbolicSplitting_of_aeval_eq_zero
    {N : Type*} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ) {p : ℂ[X]}
    (hp0 : p ≠ 0) (hp : aeval M p = 0)
    (hroots : ∀ μ : ℂ, p.IsRoot μ → ‖μ‖ ≠ 1) :
    ∃ (P Q : Matrix N N ℂ) (C ρ : ℝ),
      0 < C ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ P * P = P ∧ Commute M P ∧ Commute M Q ∧
      Q * P = 0 ∧ P * Q = 0 ∧ Q * (1 - P) = Q ∧ (1 - P) * Q = Q ∧
      M * Q = 1 - P ∧ Q * M = 1 - P ∧
      (∀ k : ℕ, ‖M ^ k * P‖ ≤ C * ρ ^ k) ∧
      (∀ k : ℕ, ‖Q ^ k * (1 - P)‖ ≤ C * ρ ^ k) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨0, 0, 1, 1 / 2, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [Subsingleton.elim (1 : Matrix N N ℂ) 0, mul_zero, zero_mul, sub_zero, norm_zero,
      true_and]
    refine ⟨Commute.zero_right M, Commute.zero_right M, ?_⟩
    constructor <;> intro k <;> positivity
  · obtain ⟨p_in, p_out, _, _, hcop_io, hmul, hin, hout⟩ :=
      p.exists_isCoprime_mul_eq_of_norm_ne_one hp0 hroots
    have hp_io : aeval M (p_in * p_out) = 0 := by
      have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
      have h0 : aeval M (C p.leadingCoeff⁻¹) * aeval M (C p.leadingCoeff * (p_in * p_out)) = 0 := by
        rw [hmul, hp, mul_zero]
      rwa [← map_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul] at h0
    obtain ⟨a, b, hab⟩ := hcop_io
    obtain ⟨u, v, huv⟩ := p_out.isCoprime_X_of_forall_isRoot_one_lt hout
    set P : Matrix N N ℂ := aeval M (b * p_out)
    have hP1 : 1 - P = aeval M (a * p_in) := by
      rw [← map_one (aeval (R := ℂ) M), ← hab, map_add, add_sub_cancel_right]
    have hvanish : ∀ c : ℂ[X], aeval M (c * (p_in * p_out)) = 0 := fun c ↦ by
      rw [map_mul, hp_io, mul_zero]
    have hP1_mul : P * (1 - P) = 0 := by
      rw [hP1, ← map_mul, show b * p_out * (a * p_in) = a * b * (p_in * p_out) by ring, hvanish]
    have hP : P * P = P := by
      rw [mul_sub, mul_one, sub_eq_zero] at hP1_mul
      exact hP1_mul.symm
    have hMP_comm : Commute M P := by
      simpa only [aeval_X] using (Commute.all X (b * p_out)).map (aeval M)
    set Q : Matrix N N ℂ := aeval M u * (1 - P)
    have hQ_eq : Q = aeval M (u * (a * p_in)) := by
      rw [map_mul, ← hP1]
    have hMQ_comm : Commute M Q := by
      rw [hQ_eq]
      simpa only [aeval_X] using (Commute.all X (u * (a * p_in))).map (aeval M)
    have hPQ_comm : Commute P Q := by
      rw [hQ_eq]
      exact (Commute.all (b * p_out) (u * (a * p_in))).map (aeval M)
    have h1PP : (1 - P) * P = 0 := by
      rw [sub_mul, one_mul, hP, sub_self]
    have hQP : Q * P = 0 := by
      rw [mul_assoc, h1PP, mul_zero]
    have hPQ : P * Q = 0 := by
      rw [hPQ_comm.eq, hQP]
    have hQP_sub : Q * (1 - P) = Q := by
      rw [mul_sub, mul_one, hQP, sub_zero]
    have h1PQ_sub : (1 - P) * Q = Q := by
      rw [sub_mul, one_mul, hPQ, sub_zero]
    have hp_out_vanish : aeval M p_out * (1 - P) = 0 := by
      rw [hP1, ← map_mul, show p_out * (a * p_in) = a * (p_in * p_out) by ring, hvanish]
    have hp_in_vanish : aeval M p_in * P = 0 := by
      rw [← map_mul, show p_in * (b * p_out) = b * (p_in * p_out) by ring, hvanish]
    have hMQ : M * Q = 1 - P := by
      calc M * Q = (aeval M (X : ℂ[X]) * aeval M u) * (1 - P) := by rw [aeval_X, mul_assoc]
        _ = aeval M (u * X) * (1 - P) := by rw [← map_mul, mul_comm u X]
        _ = aeval M (1 - v * p_out) * (1 - P) := by
          rw [show u * X = 1 - v * p_out from eq_sub_of_add_eq huv]
        _ = (1 - aeval M v * aeval M p_out) * (1 - P) := by
          rw [map_sub, map_one, map_mul]
        _ = (1 - P) - aeval M v * (aeval M p_out * (1 - P)) := by
          rw [sub_mul, one_mul, mul_assoc]
        _ = 1 - P := by rw [hp_out_vanish, mul_zero, sub_zero]
    have hQM : Q * M = 1 - P := by
      rw [← hMQ_comm.eq, hMQ]
    have hBin_ann : aeval (M * P) (X * p_in) = 0 := by
      rw [map_mul, aeval_X, mul_aeval_mul_idempotent_eq hP hMP_comm p_in]
      have hcomm_in : Commute (aeval M p_in) P :=
        (Commute.all p_in (b * p_out)).map (aeval M)
      calc M * P * aeval M p_in
          = M * (P * aeval M p_in) := by rw [mul_assoc]
        _ = M * (aeval M p_in * P) := by rw [← hcomm_in.eq]
        _ = 0 := by rw [hp_in_vanish, mul_zero]
    have hQ_ann : aeval Q (X * p_out.reverse) = 0 := by
      rw [map_mul, aeval_X]
      exact mul_aeval_reverse_eq_zero hMQ_comm hMQ hQM h1PQ_sub hp_out_vanish
    have hspec_Bin : ∀ μ ∈ spectrum ℂ (M * P), ‖μ‖₊ < 1 := by
      intro μ hμ
      have hmem := spectrum.subset_polynomial_aeval (M * P) (X * p_in) ⟨μ, hμ, rfl⟩
      rw [hBin_ann, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
      simp only [eval_mul, eval_X, mul_eq_zero] at hmem
      rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      rcases hmem with rfl | hroot
      · simp
      · exact hin μ hroot
    have hspec_Q : ∀ μ ∈ spectrum ℂ Q, ‖μ‖₊ < 1 := by
      intro μ hμ
      have hmem := spectrum.subset_polynomial_aeval Q (X * p_out.reverse) ⟨μ, hμ, rfl⟩
      rw [hQ_ann, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
      simp only [eval_mul, eval_X, mul_eq_zero] at hmem
      rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      rcases hmem with rfl | hroot
      · simp
      · exact norm_lt_one_of_isRoot_reverse hout hroot
    have hρ_Bin : gelfandRadius (M * P) < 1 := by
      have hlt := spectrum.spectralRadius_lt_of_forall_lt (M * P) (r := 1) fun μ hμ ↦
        ENNReal.coe_lt_coe.mpr (hspec_Bin μ hμ)
      rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
      exact ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hρ_Q : gelfandRadius Q < 1 := by
      have hlt := spectrum.spectralRadius_lt_of_forall_lt Q (r := 1) fun μ hμ ↦
        ENNReal.coe_lt_coe.mpr (hspec_Q μ hμ)
      rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
      exact ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    let r : ℝ := max (gelfandRadius (M * P)) (gelfandRadius Q)
    have hr0 : 0 ≤ r := le_max_of_le_left (gelfandRadius_nonneg _)
    have hr1 : r < 1 := max_lt hρ_Bin hρ_Q
    let ρ : ℝ := (r + 1) / 2
    have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
    have hρ_Bin_lt : gelfandRadius (M * P) < ρ := by
      dsimp [ρ, r]
      linarith [le_max_left (gelfandRadius (M * P)) (gelfandRadius Q)]
    have hρ_Q_lt : gelfandRadius Q < ρ := by
      dsimp [ρ, r]
      linarith [le_max_right (gelfandRadius (M * P)) (gelfandRadius Q)]
    obtain ⟨C₁, hC₁, hpow₁⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (M * P) hρ_Bin_lt
    obtain ⟨C₂, hC₂, hpow₂⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Q hρ_Q_lt
    refine ⟨P, Q, max (max C₁ ‖P‖) (max C₂ ‖1 - P‖), ρ, by positivity, hρ_mem,
      hP, hMP_comm, hMQ_comm, hQP, hPQ, hQP_sub, h1PQ_sub, hMQ, hQM, ?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        simp only [pow_zero, one_mul, mul_one]
        exact (le_max_right C₁ ‖P‖).trans (le_max_left _ _)
      | succ m =>
        rw [← mul_idempotent_pow hP hMP_comm m]
        refine (hpow₁ (m + 1)).trans ?_
        exact mul_le_mul_of_nonneg_right
          ((le_max_left C₁ ‖P‖).trans (le_max_left _ _)) (pow_nonneg hρ_mem.1.le _)
    · intro k
      cases k with
      | zero =>
        simp only [pow_zero, one_mul, mul_one]
        exact (le_max_right C₂ ‖1 - P‖).trans (le_max_right _ _)
      | succ m =>
        rw [pow_succ, mul_assoc, hQP_sub, ← pow_succ]
        refine (hpow₂ (m + 1)).trans ?_
        exact mul_le_mul_of_nonneg_right
          ((le_max_left C₂ ‖1 - P‖).trans (le_max_right _ _)) (pow_nonneg hρ_mem.1.le _)

/-- **Discrete-time hyperbolic spectral splitting (characteristic-polynomial form)**:
if no complex root of `M.charpoly` lies on the unit circle, then `M` admits a hyperbolic spectral
splitting as in `Matrix.exists_hyperbolicSplitting_of_aeval_eq_zero`. -/
theorem exists_hyperbolicSplitting
    {N : Type*} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ)
    (hroots : ∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ ≠ 1) :
    ∃ (P Q : Matrix N N ℂ) (C ρ : ℝ),
      0 < C ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ P * P = P ∧ Commute M P ∧ Commute M Q ∧
      Q * P = 0 ∧ P * Q = 0 ∧ Q * (1 - P) = Q ∧ (1 - P) * Q = Q ∧
      M * Q = 1 - P ∧ Q * M = 1 - P ∧
      (∀ k : ℕ, ‖M ^ k * P‖ ≤ C * ρ ^ k) ∧
      (∀ k : ℕ, ‖Q ^ k * (1 - P)‖ ≤ C * ρ ^ k) :=
  exists_hyperbolicSplitting_of_aeval_eq_zero M (Matrix.charpoly_monic M).ne_zero
    (Matrix.aeval_self_charpoly M) hroots

end HyperbolicSplitting

/-- When `M` is invertible (`IsUnit M`), the complementary partial inverse `Q` in a hyperbolic
splitting satisfies `Q = M⁻¹ * (1 - P)`. -/
theorem eq_mul_inv_of_hyperbolicSplitting {N : Type*} [Fintype N] [DecidableEq N]
    {M P Q : Matrix N N ℂ} (hM : IsUnit M) (hMQ : M * Q = 1 - P) :
    Q = M⁻¹ * (1 - P) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc Q = (M⁻¹ * M) * Q := by rw [Matrix.nonsing_inv_mul M hdet, one_mul]
    _ = M⁻¹ * (M * Q) := by rw [mul_assoc]
    _ = M⁻¹ * (1 - P) := by rw [hMQ]

/-- **Bounded two-sided orbit uniqueness**: if `M` has no characteristic roots on the unit circle,
then any bounded two-sided orbit `v : ℤ → N → ℂ` solving `v (k + 1) = M *ᵥ v k` for all `k : ℤ`
vanishes identically. -/
theorem hyperbolicSplitting_eq_zero_of_bdd_orbit
    {N : Type*} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ)
    (hroots : ∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ ≠ 1)
    {v : ℤ → N → ℂ} (hv : ∀ k : ℤ, v (k + 1) = M *ᵥ v k)
    (hbdd : ∃ B : ℝ, ∀ k : ℤ, ‖v k‖ ≤ B) : v = 0 := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨P, Q, C, ρ, _, hρ, hP, hMP_comm, _, _, _, hQP_sub, h1PQ_sub, _, hQM, hMP, hQP⟩ :=
    M.exists_hyperbolicSplitting hroots
  exact eq_zero_of_bdd_orbit_of_splitting hρ hP hMP_comm hQP_sub h1PQ_sub hQM hMP hQP hv hbdd

/-! ### 3. Concrete `2 × 2` Witnesses and Sharpness -/

section Witnesses

open scoped Matrix.Norms.Operator

/-- **Positive `2 × 2` hyperbolic splitting witness**: `M = diagonal ![1 / 2, 2]` has no
unit-circle characteristic roots, is invertible, admits the explicit splitting
`P = diagonal ![1, 0]` and `Q = diagonal ![0, 1 / 2]` with `C = 1` and `ρ = 1 / 2`
(and `Q = M⁻¹ * (1 - P)`), and has only the zero bounded two-sided orbit. -/
theorem hyperbolicSplitting_diagonal_half_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 / 2 : ℂ), 2]
    let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(0 : ℂ), 1 / 2]
    (∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ ≠ 1) ∧
      IsUnit M ∧
      P * P = P ∧ Commute M P ∧ Commute M Q ∧
      Q * P = 0 ∧ P * Q = 0 ∧ Q * (1 - P) = Q ∧ (1 - P) * Q = Q ∧
      M * Q = 1 - P ∧ Q * M = 1 - P ∧ Q = M⁻¹ * (1 - P) ∧
      (∀ k : ℕ, ‖M ^ k * P‖ ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ k) ∧
      (∀ k : ℕ, ‖Q ^ k * (1 - P)‖ ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ k) ∧
      (∀ v : ℤ → Fin 2 → ℂ, (∀ k : ℤ, v (k + 1) = M *ᵥ v k) →
        (∃ B : ℝ, ∀ k : ℤ, ‖v k‖ ≤ B) → v = 0) := by
  intro M P Q
  have hroots : ∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ ≠ 1 := by
    intro μ hμ
    rw [IsRoot.def, charpoly_diagonal, eval_prod, Fin.prod_univ_two] at hμ
    simp only [eval_sub, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_eq_zero, sub_eq_zero] at hμ
    rcases hμ with rfl | rfl <;> norm_num
  have hdet : IsUnit M.det := by
    rw [det_diagonal, Fin.prod_univ_two]
    norm_num [M]
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  have hP : P * P = P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have hMP_comm : Commute M P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, P]
  have hMQ_comm : Commute M Q := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Q]
  have hQP : Q * P = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Q]
  have hPQ : P * Q = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Q]
  have hQP_sub : Q * (1 - P) = Q := by rw [mul_sub, mul_one, hQP, sub_zero]
  have h1PQ_sub : (1 - P) * Q = Q := by rw [sub_mul, one_mul, hPQ, sub_zero]
  have hMQ : M * Q = 1 - P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, P, Q]
  have hQM : Q * M = 1 - P := by rw [← hMQ_comm.eq, hMQ]
  have hQinv : Q = M⁻¹ * (1 - P) := eq_mul_inv_of_hyperbolicSplitting hM hMQ
  refine ⟨hroots, hM, hP, hMP_comm, hMQ_comm, hQP, hPQ, hQP_sub, h1PQ_sub, hMQ, hQM, hQinv,
    ?_, ?_, fun v hv hbdd ↦ M.hyperbolicSplitting_eq_zero_of_bdd_orbit hroots hv hbdd⟩
  · intro k
    have heq : M ^ k * P = diagonal ![(1 / 2 : ℂ) ^ k, 0] := by
      rw [show M = diagonal ![(1 / 2 : ℂ), 2] from rfl, diagonal_pow,
        show P = diagonal ![(1 : ℂ), 0] from rfl, diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp
    rw [heq, linfty_opNorm_diagonal, one_mul]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i <;> simp [norm_pow]
  · intro k
    have heq : Q ^ k * (1 - P) = diagonal ![(0 : ℂ), (1 / 2 : ℂ) ^ k] := by
      rw [show Q = diagonal ![(0 : ℂ), 1 / 2] from rfl, diagonal_pow,
        show (1 : Matrix (Fin 2) (Fin 2) ℂ) - P = diagonal ![(0 : ℂ), 1] from by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [P],
        diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp
    rw [heq, linfty_opNorm_diagonal, one_mul]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i <;> simp [norm_pow]

/-- **Sharpness `2 × 2` unit-circle obstruction counterexample**: `M = diagonal ![1, 2]` has
characteristic root `1` of modulus `1`, admits the nonzero bounded constant orbit `k ↦ ![1, 0]`,
and therefore admits no hyperbolic spectral splitting. -/
theorem hyperbolicSplitting_diagonal_one_two_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 2]
    let v : ℤ → Fin 2 → ℂ := fun _ ↦ ![(1 : ℂ), 0]
    (M.charpoly.IsRoot 1 ∧ ‖(1 : ℂ)‖ = 1) ∧
      ((∀ k : ℤ, v (k + 1) = M *ᵥ v k) ∧ (∀ k : ℤ, ‖v k‖ ≤ 1) ∧ v ≠ 0) ∧
      ¬ ∃ (P Q : Matrix (Fin 2) (Fin 2) ℂ) (C ρ : ℝ),
        0 < C ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ P * P = P ∧ Commute M P ∧ Commute M Q ∧
        Q * P = 0 ∧ P * Q = 0 ∧ Q * (1 - P) = Q ∧ (1 - P) * Q = Q ∧
        M * Q = 1 - P ∧ Q * M = 1 - P ∧
        (∀ k : ℕ, ‖M ^ k * P‖ ≤ C * ρ ^ k) ∧
        (∀ k : ℕ, ‖Q ^ k * (1 - P)‖ ≤ C * ρ ^ k) := by
  intro M v
  have hroot : M.charpoly.IsRoot 1 := by
    rw [IsRoot.def, charpoly_diagonal, eval_prod, Fin.prod_univ_two]
    simp
  have horbit : ∀ k : ℤ, v (k + 1) = M *ᵥ v k := fun k ↦ by
    ext i
    fin_cases i <;> simp [v, M, mulVec_diagonal]
  have hbdd : ∀ k : ℤ, ‖v k‖ ≤ 1 := fun k ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : v 0 0 = (0 : ℂ) := congrFun (congrFun h 0) 0
    norm_num [v] at h0
  refine ⟨⟨hroot, norm_one⟩, ⟨horbit, hbdd, hv_ne⟩, ?_⟩
  rintro ⟨P, Q, C, ρ, _, hρ, hP, hMP_comm, _, _, _, hQP_sub, h1PQ_sub, _, hQM, hMP, hQP⟩
  exact hv_ne (eq_zero_of_bdd_orbit_of_splitting hρ hP hMP_comm hQP_sub h1PQ_sub hQM hMP hQP
    horbit ⟨1, hbdd⟩)

end Witnesses

end Matrix
