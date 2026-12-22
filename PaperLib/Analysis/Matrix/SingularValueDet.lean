module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Singular-Value Determinant Inequalities and Low-Rank Hadamard Bounds

This module proves the multiplicative rearrangement inequality, the Li–Mathias / Bhatia
singular-value determinant inequality for sums of complex square matrices, a generalized
Hadamard inequality for low-rank Frobenius-bounded perturbations, and the classical Frobenius
and entrywise Hadamard determinant corollaries, together with concrete `Fin 2` equality and
strict-inequality witnesses.

## Main declarations

- `Matrix.prod_add_perm_le_prod_add_rev`: for antitone nonnegative sequences `a, b : Fin n → ℝ`
  and any permutation `π : Equiv.Perm (Fin n)`,
  `∏ i, (a i + b (π i)) ≤ ∏ i, (a i + b i.rev)`.
- `Matrix.norm_det_add_le_prod_singularValues_add_rev`: Li–Mathias / Bhatia determinant
  inequality `‖(A + B).det‖ ≤ ∏ i, (σ_i(A) + σ_{i.rev}(B))` for all
  `A, B : Matrix (Fin n) (Fin n) ℂ`.
- `Matrix.norm_det_add_le_of_frobenius_norm_le_of_rank_le`: generalized Hadamard bound for a
  sum `A + B` with `‖A‖ ≤ n`, `‖B‖ ≤ C * n` (Frobenius norm), and `B.rank ≤ ℓ ≤ n`.
- `Matrix.norm_det_le_frobenius_div_sqrt_pow`: Frobenius Hadamard inequality
  `‖A.det‖ ≤ (‖A‖ / √n) ^ n`.
- `Matrix.norm_det_le_rpow_mul_pow_of_norm_apply_le`: entrywise Hadamard inequality
  `‖A.det‖ ≤ n ^ (n / 2) * M ^ n` when `‖A i j‖ ≤ M` (`0 ≤ M`).
- `Matrix.exists_eq_norm_det_add_prod_singularValues_fin_two`,
  `Matrix.exists_strict_norm_det_add_prod_singularValues_fin_two`,
  `Matrix.exists_strict_norm_det_add_frobenius_rank_fin_two`: concrete `Fin 2` equality and
  strict-inequality witnesses.

## References

* Ankit Bisain, Alan Edelman, John Urschel, *A New Upper Bound For the Growth Factor in Gaussian
  Elimination with Complete Pivoting*, arXiv:2312.00994 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex
open scoped BigOperators

namespace Matrix

/-! ### Multiplicative Rearrangement Inequality -/

section Rearrangement

private def swapPair {n : ℕ} (i j : Fin n) (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1 < i ∧ (p.2 = i ∨ p.2 = j) then (p.1, Equiv.swap i j p.2)
  else if (p.1 = i ∨ p.1 = j) ∧ j < p.2 then (Equiv.swap i j p.1, p.2)
  else p

private lemma swapPair_involutive {n : ℕ} {i j : Fin n} (hij : i < j) :
    Function.Involutive (swapPair i j) := by
  intro ⟨u, v⟩; simp only [swapPair]
  by_cases h1 : u < i ∧ (v = i ∨ v = j)
  · have h1' : u < i ∧ (Equiv.swap i j v = i ∨ Equiv.swap i j v = j) := by
      rcases h1.2 with rfl | rfl <;> simp [h1.1]
    simp [h1, h1']
  · by_cases h2 : (u = i ∨ u = j) ∧ j < v
    · have h1' : ¬(Equiv.swap i j u < i ∧ (v = i ∨ v = j)) := fun h ↦ by
        rcases h.2 with rfl | rfl <;> omega
      have h2' : (Equiv.swap i j u = i ∨ Equiv.swap i j u = j) ∧ j < v := by
        rcases h2.1 with rfl | rfl <;> simp [h2.2]
      simp [h1, h2, h1', h2']
    · simp [h1, h2]

private lemma card_orderPreservingPairs_mul_swap_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hπij : π i < π j) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ (π * Equiv.swap i j) p.1 < (π * Equiv.swap i j) p.2).card <
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ π p.1 < π p.2).card := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ π p.1 < π p.2
  let S' := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ (π * Equiv.swap i j) p.1 < (π * Equiv.swap i j) p.2
  have hsub : S'.image (swapPair i j) ⊆ S.erase (i, j) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨u, v⟩, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨-, huv, hπ'uv⟩
    simp only [Equiv.Perm.mul_apply] at hπ'uv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · simp only [swapPair]; split_ifs with h1 h2
      · intro h; exact ne_of_lt h1.1 (congrArg Prod.fst h)
      · intro h; exact ne_of_gt h2.2 (congrArg Prod.snd h)
      · intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hπ'uv
        exact lt_asymm hπij hπ'uv
    · simp only [swapPair]; split_ifs with h1 h2
      · dsimp only
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt h1.1) (ne_of_lt (lt_trans h1.1 hij))] at hπ'uv
        rcases h1.2 with rfl | rfl
        · exact ⟨by simpa using lt_trans h1.1 hij, by simpa using hπ'uv⟩
        · exact ⟨by simpa using h1.1, by simpa using hπ'uv⟩
      · dsimp only
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hij h2.2)) (ne_of_gt h2.2)] at hπ'uv
        rcases h2.1 with rfl | rfl
        · exact ⟨by simpa using h2.2, by simpa using hπ'uv⟩
        · exact ⟨by simpa using lt_trans hij h2.2, by simpa using hπ'uv⟩
      · refine ⟨huv, ?_⟩
        by_cases hui : u = i
        · subst hui
          have hv_ne_j : v ≠ j := fun h ↦ by
            subst h; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hπ'uv
            exact lt_asymm hπij hπ'uv
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt huv) hv_ne_j] at hπ'uv
          exact lt_trans hπij hπ'uv
        · by_cases huj : u = j
          · subst huj; exact absurd ⟨Or.inr rfl, huv⟩ h2
          · by_cases hvi : v = i
            · subst hvi; exact absurd ⟨huv, Or.inl rfl⟩ h1
            · by_cases hvj : v = j
              · subst hvj
                rw [Equiv.swap_apply_of_ne_of_ne hui huj, Equiv.swap_apply_right] at hπ'uv
                exact lt_trans hπ'uv hπij
              · rwa [Equiv.swap_apply_of_ne_of_ne hui huj,
                  Equiv.swap_apply_of_ne_of_ne hvi hvj] at hπ'uv
  calc S'.card = (S'.image (swapPair i j)).card :=
        (Finset.card_image_of_injective S' (swapPair_involutive hij).injective).symm
    _ ≤ (S.erase (i, j)).card := Finset.card_le_card hsub
    _ < S.card := Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hπij⟩)

private lemma perm_eq_rev_of_strictAnti {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : StrictAnti π)
    (i : Fin n) : π i = i.rev := by
  let f : Equiv.Perm (Fin n) := π.trans Fin.revPerm
  have hf : StrictMono f := fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hπ hab)
  have hf_symm : StrictMono f.symm := fun _ _ hab ↦ by
    by_contra h; exact not_lt_of_ge (hf.monotone (not_lt.mp h)) (by simpa using hab)
  have hfi : f i = i := le_antisymm (by simpa using StrictMono.id_le hf_symm (f i))
    (StrictMono.id_le hf i)
  simpa [f] using congrArg Fin.rev hfi

/-- **Multiplicative rearrangement inequality**: for antitone nonnegative sequences
`a, b : Fin n → ℝ` and every permutation `π : Equiv.Perm (Fin n)`, the product
`∏ i, (a i + b (π i))` is maximized when `b` is paired in reverse order with `a`. -/
theorem prod_add_perm_le_prod_add_rev {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (π : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, (a i + b (π i)) ≤ ∏ i : Fin n, (a i + b i.rev) := by
  suffices h : ∀ k : ℕ, ∀ σ : Equiv.Perm (Fin n),
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ σ p.1 < σ p.2).card = k →
      ∏ i : Fin n, (a i + b (σ i)) ≤ ∏ i : Fin n, (a i + b i.rev) from h _ π rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro σ hk
    by_cases hex : ∃ i j : Fin n, i < j ∧ σ i < σ j
    · rcases hex with ⟨i, j, hij, hσij⟩
      let σ' : Equiv.Perm (Fin n) := σ * Equiv.swap i j
      have hcard : ((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p ↦ p.1 < p.2 ∧ σ' p.1 < σ' p.2).card < k :=
        hk ▸ card_orderPreservingPairs_mul_swap_lt σ hij hσij
      have hstep : ∏ x : Fin n, (a x + b (σ x)) ≤ ∏ x : Fin n, (a x + b (σ' x)) := by
        have hmem_j : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ a x + b (σ x)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun x ↦ a x + b (σ x)) hmem_j,
          ← Finset.mul_prod_erase Finset.univ (fun x ↦ a x + b (σ' x)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun x ↦ a x + b (σ' x)) hmem_j,
          ← mul_assoc, ← mul_assoc]
        have hrest : ∏ x ∈ (Finset.univ.erase i).erase j, (a x + b (σ x)) =
            ∏ x ∈ (Finset.univ.erase i).erase j, (a x + b (σ' x)) :=
          Finset.prod_congr rfl fun x hx ↦ by
            have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
            have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [σ', Equiv.swap_apply_of_ne_of_ne hxi hxj]
        rw [hrest]
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun x _ ↦ add_nonneg (ha0 x) (hb0 _))
        have hσ'i : σ' i = σ j := by simp [σ']
        have hσ'j : σ' j = σ i := by simp [σ']
        rw [hσ'i, hσ'j]
        have haij : a j ≤ a i := ha hij.le
        have hbij : b (σ j) ≤ b (σ i) := hb hσij.le
        nlinarith
      exact hstep.trans (ih _ hcard σ' rfl)
    · push Not at hex
      have hanti : StrictAnti σ := fun i j hij ↦
        lt_of_le_of_ne (hex i j hij) (fun h ↦ ne_of_lt hij (σ.injective h.symm))
      exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ by rw [perm_eq_rev_of_strictAnti hanti i])

end Rearrangement

/-! ### Unitary-Group Variational Optimality -/

section Calculus

open scoped Matrix.Norms.Operator

private lemma isHermitian_of_forall_isHermitian_re_I_mul_trace_eq_zero {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian → (I * (H * X).trace).re = 0) :
    X.IsHermitian := by
  let Z : Matrix (Fin n) (Fin n) ℂ := X - Xᴴ
  have hZ : Zᴴ = -Z := by simp [Z, conjTranspose_sub, conjTranspose_conjTranspose]
  have hH : (I • Z).IsHermitian := by
    change (I • Z)ᴴ = I • Z
    rw [conjTranspose_smul, hZ, star_def, conj_I, smul_neg, neg_smul, neg_neg]
  have hZX_re : (Z * X).trace.re = 0 := by
    have h0 := h (I • Z) hH
    have hmul : I * (I • Z * X).trace = -(Z * X).trace := by simp [trace_smul, ← mul_assoc]
    rw [hmul, Complex.neg_re, neg_eq_zero] at h0; exact h0
  have hZXH_re : (Z * Xᴴ).trace.re = 0 := by
    have htr : (Z * Xᴴ).trace = -(starRingEnd ℂ) (Z * X).trace := by
      calc (Z * Xᴴ).trace = ((X * Zᴴ)ᴴ).trace := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = (starRingEnd ℂ) (X * Zᴴ).trace := trace_conjTranspose _
        _ = (starRingEnd ℂ) (-(X * Z).trace) := by rw [hZ, Matrix.mul_neg, trace_neg]
        _ = -(starRingEnd ℂ) (Z * X).trace := by rw [map_neg, trace_mul_comm]
    rw [htr, Complex.neg_re, Complex.conj_re, hZX_re, neg_zero]
  have hZZ_re : (Zᴴ * Z).trace.re = 0 := by
    have heq : Zᴴ * Z = -(Z * X) + Z * Xᴴ := by
      rw [hZ, neg_mul, show Z * Z = Z * X - Z * Xᴴ by simp [Z, Matrix.mul_sub], neg_sub,
        sub_eq_add_neg, add_comm]
    rw [heq, trace_add, trace_neg, Complex.add_re, Complex.neg_re, hZX_re, hZXH_re]; ring
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖Z j i‖ ^ 2 = 0 := by
    have htr : (Zᴴ * Z).trace.re = ∑ i : Fin n, ∑ j : Fin n, ‖Z j i‖ ^ 2 := by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_def,
        Complex.conj_mul', Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hZ0 : Z = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖Z b a‖).mp hsum j (Finset.mem_univ j)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg ‖Z b j‖).mp hi i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  exact (sub_eq_zero.mp hZ0).symm

private lemma exp_ofReal_smul_I_smul_mem_unitaryGroup {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (I • H)) ∈ unitaryGroup (Fin n) ℂ := by
  have hskew : (t : ℂ) • (I • H) ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) := by
    rw [skewAdjoint.mem_iff, star_smul, star_def, Complex.conj_ofReal, star_smul, star_def,
      conj_I, star_eq_conjTranspose, hH.eq, neg_smul, smul_neg]
  exact @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (Matrix (Fin n) (Fin n) ℂ) _ _ _ _
    (Matrix.linftyOpContinuousStar (Fin n) ℂ) _ hskew

private lemma hasDerivAt_normSq_of_hasDerivAt {g : ℝ → ℂ} {w : ℂ} (hg : HasDerivAt g w 0) :
    HasDerivAt (fun t : ℝ ↦ Complex.normSq (g t)) (2 * ((starRingEnd ℂ) (g 0) * w).re) 0 := by
  have hre : HasDerivAt (fun t : ℝ ↦ (g t).re) w.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  have him : HasDerivAt (fun t : ℝ ↦ (g t).im) w.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  have hsq : HasDerivAt (fun t : ℝ ↦ (g t).re ^ 2 + (g t).im ^ 2)
      (2 * (g 0).re ^ (2 - 1) * w.re + 2 * (g 0).im ^ (2 - 1) * w.im) 0 :=
    (hre.pow 2).add (him.pow 2)
  have hfun : (fun t : ℝ ↦ (g t).re ^ 2 + (g t).im ^ 2) = (fun t ↦ Complex.normSq (g t)) := by
    funext t; simp [Complex.normSq_apply, sq]
  rw [hfun] at hsq
  convert hsq using 1
  simp only [Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma hasDerivAt_det_left_exp {n : ℕ} {D C H : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit (D + C).det) :
    HasDerivAt (fun t : ℝ ↦ (D + NormedSpace.exp ((t : ℂ) • (I • H)) * C).det)
      ((D + C).det * ((D + C)⁻¹ * ((I • H) * C)).trace) 0 := by
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (0 : ℂ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  have hcurve :=
    (((ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)).flip C).hasFDerivAt.comp_hasDerivAt
      (0 : ℂ) hexp).const_add D
  have hC := (Matrix.hasFDerivAt_det hM).comp_hasDerivAt_of_eq (0 : ℂ) hcurve (by simp)
  have hR := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt Complex.ofReal_zero
  exact hR.congr_deriv (by
    change (1 : ℂ) • ((D + C).det * ((D + C)⁻¹ * (I • H * C)).trace) = _
    exact one_smul _ _)

private lemma hasDerivAt_det_right_exp {n : ℕ} {D C H : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit (D + C).det) :
    HasDerivAt (fun t : ℝ ↦ (D + C * NormedSpace.exp ((t : ℂ) • (I • H))).det)
      ((D + C).det * ((D + C)⁻¹ * (C * (I • H))).trace) 0 := by
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (0 : ℂ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  have hcurve :=
    ((ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ) C).hasFDerivAt.comp_hasDerivAt
      (0 : ℂ) hexp).const_add D
  have hC := (Matrix.hasFDerivAt_det hM).comp_hasDerivAt_of_eq (0 : ℂ) hcurve (by simp)
  have hR := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt Complex.ofReal_zero
  exact hR.congr_deriv (by
    change (1 : ℂ) • ((D + C).det * ((D + C)⁻¹ * (C * (I • H))).trace) = _
    exact one_smul _ _)

private lemma re_eq_zero_of_isLocalMax_normSq {g : ℝ → ℂ} {tr : ℂ} (hg0 : g 0 ≠ 0)
    (hg : HasDerivAt g (g 0 * tr) 0)
    (hloc : IsLocalMax (fun t : ℝ ↦ Complex.normSq (g t)) 0) : tr.re = 0 := by
  have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_normSq_of_hasDerivAt hg)
  have hre : ((starRingEnd ℂ) (g 0) * (g 0 * tr)).re = 0 := by linarith
  rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
  exact (mul_eq_zero.mp hre).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0))

private lemma isHermitian_mul_inv_and_inv_mul_of_isMax {n : ℕ}
    {D_A D_B : Matrix (Fin n) (Fin n) ℂ} {U₀ V₀ : unitaryGroup (Fin n) ℂ}
    (hmax : ∀ U V : unitaryGroup (Fin n) ℂ,
      Complex.normSq (D_A + U.val * D_B * V.val).det ≤
        Complex.normSq (D_A + U₀.val * D_B * V₀.val).det)
    (hM : IsUnit (D_A + U₀.val * D_B * V₀.val).det) :
    let C := U₀.val * D_B * V₀.val
    let M := D_A + C
    (C * M⁻¹).IsHermitian ∧ (M⁻¹ * C).IsHermitian := by
  intro C M
  constructor
  · refine isHermitian_of_forall_isHermitian_re_I_mul_trace_eq_zero fun H hH ↦ ?_
    have htr : (M⁻¹ * ((I • H) * C)).trace = I * (H * (C * M⁻¹)).trace := by
      rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm M⁻¹,
        Matrix.mul_assoc]
    have hg : HasDerivAt (fun t : ℝ ↦ (D_A + NormedSpace.exp ((t : ℂ) • (I • H)) * C).det)
        (M.det * (I * (H * (C * M⁻¹)).trace)) 0 :=
      (hasDerivAt_det_left_exp (D := D_A) (C := C) (H := H) hM).congr_deriv (by rw [← htr])
    have hg0 : (D_A + NormedSpace.exp (((0 : ℝ) : ℂ) • (I • H)) * C).det = M.det := by simp [M]
    refine re_eq_zero_of_isLocalMax_normSq (hg0 ▸ hM.ne_zero) (hg0.symm ▸ hg)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    let E : unitaryGroup (Fin n) ℂ := ⟨NormedSpace.exp ((t : ℂ) • (I • H)),
      exp_ofReal_smul_I_smul_mem_unitaryGroup hH t⟩
    simpa [E, C, Matrix.mul_assoc] using hmax (E * U₀) V₀
  · refine isHermitian_of_forall_isHermitian_re_I_mul_trace_eq_zero fun H hH ↦ ?_
    have htr : (M⁻¹ * (C * (I • H))).trace = I * (H * (M⁻¹ * C)).trace := by
      rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
        trace_mul_comm]
    have hg : HasDerivAt (fun t : ℝ ↦ (D_A + C * NormedSpace.exp ((t : ℂ) • (I • H))).det)
        (M.det * (I * (H * (M⁻¹ * C)).trace)) 0 :=
      (hasDerivAt_det_right_exp (D := D_A) (C := C) (H := H) hM).congr_deriv (by rw [← htr])
    have hg0 : (D_A + C * NormedSpace.exp (((0 : ℝ) : ℂ) • (I • H))).det = M.det := by simp [M]
    refine re_eq_zero_of_isLocalMax_normSq (hg0 ▸ hM.ne_zero) (hg0.symm ▸ hg)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    let E : unitaryGroup (Fin n) ℂ := ⟨NormedSpace.exp ((t : ℂ) • (I • H)),
      exp_ofReal_smul_I_smul_mem_unitaryGroup hH t⟩
    simpa [E, C, Matrix.mul_assoc] using hmax U₀ (V₀ * E)

end Calculus

/-! ### Li–Mathias / Bhatia Singular-Value Determinant Inequality -/

section SingularValueDet

private lemma norm_det_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : ‖(U : Matrix ι ι ℂ).det‖ = 1 := by
  have h := Matrix.det_of_mem_unitary U.property
  rw [Unitary.mem_iff] at h
  have hsq : ‖(U : Matrix ι ι ℂ).det‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re h.1
    rw [star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h1
    exact h1
  nlinarith [norm_nonneg (U : Matrix ι ι ℂ).det]

private lemma exists_unitary_diag_block_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) :
    ∃ (P Q : unitaryGroup ι ℂ) (c : ι → ℝ),
      P.valᴴ * C * Q.val = diagonal (fun i ↦ (c i : ℂ)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let C' := C.submatrix e.symm e.symm
  obtain ⟨U, V, hUV⟩ := exists_unitary_mul_diagonal_mul_unitary C'
  let P : unitaryGroup ι ℂ := ⟨U.val.submatrix e e, submatrix_equiv_mem_unitary.mpr U.property⟩
  let Q : unitaryGroup ι ℂ :=
    ⟨(star V).val.submatrix e e, submatrix_equiv_mem_unitary.mpr (star V).property⟩
  refine ⟨P, Q, fun i ↦ (toEuclideanLin C').singularValues (e i), ?_⟩
  let D : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    diagonal fun k : Fin (Fintype.card ι) ↦ ((toEuclideanLin C').singularValues k : ℂ)
  have h1 : U.valᴴ * C' * V.valᴴ = D := by
    have hU : U.valᴴ * U.val = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    have hV : V.val * V.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
    calc U.valᴴ * C' * V.valᴴ = U.valᴴ * (U.val * D * V.val) * V.valᴴ := by rw [hUV]; rfl
      _ = (U.valᴴ * U.val) * D * (V.val * V.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have hC : C'.submatrix e e = C := by simp [C']
  calc P.valᴴ * C * Q.val
      = (U.valᴴ).submatrix e e * C'.submatrix e e * (V.valᴴ).submatrix e e := by rw [hC]; rfl
    _ = (U.valᴴ * C' * V.valᴴ).submatrix e e := by rw [submatrix_mul_equiv, submatrix_mul_equiv]
    _ = D.submatrix e e := by rw [h1]
    _ = diagonal (fun i ↦ ((toEuclideanLin C').singularValues (e i) : ℂ)) := by
        ext i j; by_cases h : i = j
        · subst h; simp [D]
        · simp [D, diagonal_apply_ne _ h, diagonal_apply_ne _ (e.injective.ne h)]

private lemma sum_eq_sum_subtype_level {n : ℕ} (a : Fin n → ℝ) (v : ℝ)
    (f : Fin n → ℂ) (hf : ∀ k, a k ≠ v → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : {k : Fin n // a k = v}, f k.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k ↦ a k = v) (fun _ ↦ by simp),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ a k = v),
    Finset.sum_eq_zero fun k hk ↦ hf k (Finset.mem_filter.mp hk).2, add_zero]

private def blockMatrix {n : ℕ} (a : Fin n → ℝ)
    (U : ∀ v : ℝ, unitaryGroup {i : Fin n // a i = v} ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if h : a i = a j then (U (a i)).val ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0

private lemma blockMatrix_apply_eq {n : ℕ} (a : Fin n → ℝ)
    (U : ∀ v : ℝ, unitaryGroup {i : Fin n // a i = v} ℂ) {v : ℝ}
    (i j : {k : Fin n // a k = v}) : blockMatrix a U i.val j.val = (U v).val i j := by
  rcases i with ⟨i, rfl⟩; rcases j with ⟨j, hj⟩; simp [blockMatrix, hj]

private lemma blockMatrix_apply_ne {n : ℕ} (a : Fin n → ℝ)
    (U : ∀ v : ℝ, unitaryGroup {i : Fin n // a i = v} ℂ) {i j : Fin n} (h : a i ≠ a j) :
    blockMatrix a U i j = 0 := by simp [blockMatrix, h]

private lemma blockMatrix_mem_unitaryGroup {n : ℕ} (a : Fin n → ℝ)
    (U : ∀ v : ℝ, unitaryGroup {i : Fin n // a i = v} ℂ) :
    blockMatrix a U ∈ unitaryGroup (Fin n) ℂ := by
  classical
  rw [mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply]
  by_cases hij : a i = a j
  · rw [sum_eq_sum_subtype_level a (a i) _ fun k hki ↦ by simp [blockMatrix_apply_ne a U hki]]
    have hcongr :
        ∑ k : {k : Fin n // a k = a i}, star (blockMatrix a U) i k.val * blockMatrix a U k.val j =
        ∑ k : {k : Fin n // a k = a i},
          star ((U (a i)).val k ⟨i, rfl⟩) * (U (a i)).val k ⟨j, hij.symm⟩ :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [star_eq_conjTranspose, conjTranspose_apply]
        rw [blockMatrix_apply_eq a U k ⟨i, rfl⟩, blockMatrix_apply_eq a U k ⟨j, hij.symm⟩]
    rw [hcongr]
    have hU := congrArg (fun X : Matrix _ _ ℂ ↦ X ⟨i, rfl⟩ ⟨j, hij.symm⟩)
      (mem_unitaryGroup_iff'.mp (U (a i)).property)
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply] at hU
    rw [hU]; by_cases h : i = j
    · subst h; simp
    · rw [one_apply_ne (fun h' ↦ h (congrArg Subtype.val h')), one_apply_ne h]
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : a k = a i
      · simp [blockMatrix_apply_ne a U (hki ▸ hij)]
      · simp [blockMatrix_apply_ne a U hki],
      one_apply_ne (fun h ↦ hij (congrArg a h))]

private lemma exists_unitary_preserve_diagonal_and_diag {n : ℕ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℂ}
    (hblock : ∀ i j, a i ≠ a j → C i j = 0)
    (hherm : ∀ i j, a i = a j → a i ≠ 0 → C i j = star (C j i)) :
    ∃ (P Q : unitaryGroup (Fin n) ℂ) (c : Fin n → ℝ),
      P.valᴴ * diagonal (fun i ↦ (a i : ℂ)) * Q.val = diagonal (fun i ↦ (a i : ℂ)) ∧
      P.valᴴ * C * Q.val = diagonal (fun i ↦ (c i : ℂ)) := by
  classical
  have hblk : ∀ v : ℝ,
      ∃ (Pv Qv : unitaryGroup {i : Fin n // a i = v} ℂ) (cv : {i : Fin n // a i = v} → ℝ),
        (v ≠ 0 → Pv = Qv) ∧
        Pv.valᴴ * C.submatrix Subtype.val Subtype.val * Qv.val = diagonal (fun x ↦ (cv x : ℂ)) := by
    intro v; by_cases hv : v = 0
    · obtain ⟨Pv, Qv, cv, hcv⟩ := exists_unitary_diag_block_of_zero
        (C.submatrix (Subtype.val : {i : Fin n // a i = v} → _) Subtype.val)
      exact ⟨Pv, Qv, cv, fun h ↦ absurd hv h, hcv⟩
    · have hCv :
          (C.submatrix (Subtype.val : {i : Fin n // a i = v} → _) Subtype.val).IsHermitian := by
        ext x y; simpa [conjTranspose_apply, submatrix_apply] using
          (hherm x.val y.val (x.property.trans y.property.symm) (x.property.symm ▸ hv)).symm
      refine ⟨hCv.eigenvectorUnitary, hCv.eigenvectorUnitary, hCv.eigenvalues, fun _ ↦ rfl, ?_⟩
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hCv.conjStarAlgAut_star_eigenvectorUnitary
  choose Pv Qv cv hPQ_eq hdiag using hblk
  refine ⟨⟨blockMatrix a Pv, blockMatrix_mem_unitaryGroup a Pv⟩,
    ⟨blockMatrix a Qv, blockMatrix_mem_unitaryGroup a Qv⟩, fun i ↦ cv (a i) ⟨i, rfl⟩, ?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply]; simp only [mul_diagonal, conjTranspose_apply]
    by_cases hij : a i = a j
    · by_cases hai : a i = 0
      · rw [Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : a k = a i
          · simp [hki, hai]
          · simp [blockMatrix_apply_ne a Pv hki]]
        by_cases h : i = j
        · subst h; simp [hai]
        · simp [h]
      · rw [sum_eq_sum_subtype_level a (a i) _ fun k hki ↦ by simp [blockMatrix_apply_ne a Pv hki]]
        have hcongr :
            ∑ k : {k : Fin n // a k = a i},
              star (blockMatrix a Pv k.val i) * (a k.val : ℂ) * blockMatrix a Qv k.val j =
            (a i : ℂ) * ∑ k : {k : Fin n // a k = a i},
              star ((Pv (a i)).val k ⟨i, rfl⟩) * (Pv (a i)).val k ⟨j, hij.symm⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [blockMatrix_apply_eq a Pv k ⟨i, rfl⟩, blockMatrix_apply_eq a Qv k ⟨j, hij.symm⟩,
            ← hPQ_eq (a i) hai, k.property]; ring
        rw [hcongr]
        have hU := congrArg (fun M : Matrix _ _ ℂ ↦ M ⟨i, rfl⟩ ⟨j, hij.symm⟩)
          (mem_unitaryGroup_iff'.mp (Pv (a i)).property)
        simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply] at hU
        rw [hU]; by_cases h : i = j
        · subst h; simp
        · rw [one_apply_ne (fun h' ↦ h (congrArg Subtype.val h')), mul_zero, diagonal_apply_ne _ h]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : a k = a i
        · simp [blockMatrix_apply_ne a Qv (hki ▸ hij)]
        · simp [blockMatrix_apply_ne a Pv hki],
        diagonal_apply_ne _ (fun h ↦ hij (congrArg a h))]
  · ext i j; simp only [Matrix.mul_apply, conjTranspose_apply]
    by_cases hij : a i = a j
    · rw [sum_eq_sum_subtype_level a (a i) _ fun l hli ↦ by
        simp [blockMatrix_apply_ne a Qv (hij ▸ hli)]]
      have hcongr :
          ∑ l : {l : Fin n // a l = a i},
            (∑ k : Fin n, star (blockMatrix a Pv k i) * C k l.val) * blockMatrix a Qv l.val j =
          ∑ l : {l : Fin n // a l = a i},
            (∑ k : {k : Fin n // a k = a i}, star ((Pv (a i)).val k ⟨i, rfl⟩) * C k.val l.val) *
              (Qv (a i)).val l ⟨j, hij.symm⟩ :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [sum_eq_sum_subtype_level a (a i) _ fun k hki ↦ by
            simp [blockMatrix_apply_ne a Pv hki], blockMatrix_apply_eq a Qv l ⟨j, hij.symm⟩]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [blockMatrix_apply_eq a Pv k ⟨i, rfl⟩]
      rw [hcongr]
      have hD := congrArg (fun M : Matrix _ _ ℂ ↦ M ⟨i, rfl⟩ ⟨j, hij.symm⟩) (hdiag (a i))
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, diagonal_apply,
        Subtype.mk.injEq] at hD
      simpa [diagonal_apply] using hD
    · rw [Finset.sum_eq_zero fun l _ ↦ by
        by_cases hlj : a l = a j
        · rw [Finset.sum_eq_zero fun k _ ↦ by
            by_cases hki : a k = a i
            · rw [hblock k l (hki.symm ▸ (hlj ▸ hij)), mul_zero]
            · simp [blockMatrix_apply_ne a Pv hki], zero_mul]
        · simp [blockMatrix_apply_ne a Qv hlj],
        diagonal_apply_ne _ (fun h ↦ hij (congrArg a h))]

private lemma block_and_hermitian_of_isHermitian_mul_inv {n : ℕ} {a : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) {C : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit (diagonal (fun i ↦ (a i : ℂ)) + C).det)
    (hCM : (C * (diagonal (fun i ↦ (a i : ℂ)) + C)⁻¹).IsHermitian)
    (hMC : ((diagonal (fun i ↦ (a i : ℂ)) + C)⁻¹ * C).IsHermitian) :
    (∀ i j, a i ≠ a j → C i j = 0) ∧
    (∀ i j, a i = a j → a i ≠ 0 → C i j = star (C j i)) := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (a i : ℂ))
  let M : Matrix (Fin n) (Fin n) ℂ := D + C
  have hD_herm : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, conjTranspose_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have hD_Minv : (D * M⁻¹).IsHermitian := by
    rw [show D * M⁻¹ = 1 - C * M⁻¹ by
      rw [show D = M - C from eq_sub_of_add_eq rfl, Matrix.sub_mul, mul_nonsing_inv M hM]]
    exact isHermitian_one.sub hCM
  have hMinv_D : (M⁻¹ * D).IsHermitian := by
    rw [show M⁻¹ * D = 1 - M⁻¹ * C by
      rw [show D = M - C from eq_sub_of_add_eq rfl, Matrix.mul_sub, nonsing_inv_mul M hM]]
    exact isHermitian_one.sub hMC
  have hMH : IsUnit Mᴴ.det := by
    rw [det_conjTranspose, isUnit_iff_ne_zero]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hM.ne_zero
  have hDM : D * M = Mᴴ * D := by
    have h1 := congrArg (fun X ↦ Mᴴ * X * M) hD_Minv.eq
    simp only [conjTranspose_mul, hD_herm.eq, conjTranspose_nonsing_inv] at h1
    calc D * M = (Mᴴ * (Mᴴ)⁻¹) * (D * M) := by rw [mul_nonsing_inv Mᴴ hMH, Matrix.one_mul]
      _ = Mᴴ * ((Mᴴ)⁻¹ * D) * M := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * (D * M⁻¹) * M := h1
      _ = Mᴴ * D * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * D := by rw [nonsing_inv_mul M hM, Matrix.mul_one]
  have hMD : M * D = D * Mᴴ := by
    have h1 := congrArg (fun X ↦ M * X * Mᴴ) hMinv_D.eq
    simp only [conjTranspose_mul, hD_herm.eq, conjTranspose_nonsing_inv] at h1
    calc M * D = M * D * ((Mᴴ)⁻¹ * Mᴴ) := by rw [nonsing_inv_mul Mᴴ hMH, Matrix.mul_one]
      _ = M * (D * (Mᴴ)⁻¹) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = M * (M⁻¹ * D) * Mᴴ := h1
      _ = (M * M⁻¹) * D * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = D * Mᴴ := by rw [mul_nonsing_inv M hM, Matrix.one_mul]
  have hD_sq : D * (D * M) = (M * D) * D := by rw [hDM, ← Matrix.mul_assoc, ← hMD]
  refine ⟨fun i j hij ↦ ?_, fun i j hij hai ↦ ?_⟩
  · have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) hD_sq
    simp only [D, diagonal_mul, mul_diagonal] at he
    have hdiff : ((a i : ℂ) * (a i : ℂ) - (a j : ℂ) * (a j : ℂ)) * M i j = 0 := by
      linear_combination he
    have hne : (a i : ℂ) * (a i : ℂ) - (a j : ℂ) * (a j : ℂ) ≠ 0 := fun h0 ↦ by
      have hreal : a i * a i = a j * a j := by exact_mod_cast sub_eq_zero.mp h0
      exact hij ((sq_eq_sq₀ (ha0 i) (ha0 j)).mp (by simpa [sq] using hreal))
    have hMij : M i j = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
    have hD_zero : D i j = 0 := diagonal_apply_ne _ (fun h ↦ hij (congrArg a h))
    have : D i j + C i j = 0 := hMij
    simpa [hD_zero] using this
  · have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) hDM
    simp only [D, diagonal_mul, mul_diagonal, conjTranspose_apply, hij] at he
    have hMij : M i j = star (M j i) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hij ▸ hai)) (by rw [he, mul_comm])
    have hDij : D i j = star (D j i) := by
      simpa [conjTranspose_apply] using congrArg (fun X : Matrix _ _ ℂ ↦ X i j) hD_herm.eq.symm
    have : D i j + C i j = star (D j i) + star (C j i) := by simpa [M, star_add] using hMij
    rw [hDij] at this; exact add_left_cancel this

private lemma exists_perm_abs_eq_singularValues_diagonal {n : ℕ} (c : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      |c i| = (toEuclideanLin (diagonal (fun k ↦ (c k : ℂ)))).singularValues (π i) := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort fun k ↦ |c k|)
  have hanti : Antitone (fun k ↦ ‖(c (σ k) : ℂ)‖) := fun _ _ hij ↦ by
    simp only [Complex.norm_real, Real.norm_eq_abs, σ, Equiv.trans_apply, Fin.revPerm_apply]
    exact Tuple.monotone_sort (fun k ↦ |c k|) (Fin.rev_le_rev.mpr hij)
  refine ⟨σ.symm, fun i ↦ ?_⟩
  have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ)
    (fun k ↦ (c k : ℂ)) σ hanti (σ.symm i)
  rw [← toEuclideanLin_eq_toLin_orthonormal] at h
  simpa [Complex.norm_real, Real.norm_eq_abs] using h.symm

private lemma norm_det_add_le_of_isMax {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    {U₀ V₀ : unitaryGroup (Fin n) ℂ}
    (hmax : ∀ U V : unitaryGroup (Fin n) ℂ,
      Complex.normSq (diagonal (fun i ↦ (a i : ℂ)) +
          U.val * diagonal (fun i ↦ (b i : ℂ)) * V.val).det ≤
        Complex.normSq (diagonal (fun i ↦ (a i : ℂ)) +
          U₀.val * diagonal (fun i ↦ (b i : ℂ)) * V₀.val).det) :
    ‖(diagonal (fun i ↦ (a i : ℂ)) + U₀.val * diagonal (fun i ↦ (b i : ℂ)) * V₀.val).det‖ ≤
      ∏ i : Fin n, (a i + b i.rev) := by
  let D_A : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (a i : ℂ))
  let D_B : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (b i : ℂ))
  let C : Matrix (Fin n) (Fin n) ℂ := U₀.val * D_B * V₀.val
  let M : Matrix (Fin n) (Fin n) ℂ := D_A + C
  by_cases hM_zero : M.det = 0
  · rw [show (D_A + C).det = 0 from hM_zero, norm_zero]
    exact Finset.prod_nonneg fun i _ ↦ add_nonneg (ha0 i) (hb0 i.rev)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_zero
  obtain ⟨hCM, hMC⟩ := isHermitian_mul_inv_and_inv_mul_of_isMax hmax hM
  obtain ⟨hblock, hherm⟩ := block_and_hermitian_of_isHermitian_mul_inv ha0 hM hCM hMC
  obtain ⟨P, Q, c, hPDQ, hPCQ⟩ := exists_unitary_preserve_diagonal_and_diag hblock hherm
  have hPMQ : P.valᴴ * M * Q.val = diagonal (fun i ↦ ((a i + c i : ℝ) : ℂ)) := by
    calc P.valᴴ * M * Q.val = P.valᴴ * D_A * Q.val + P.valᴴ * C * Q.val := by
          simp only [M, Matrix.mul_add, Matrix.add_mul]
      _ = diagonal (fun i ↦ (a i : ℂ)) + diagonal (fun i ↦ (c i : ℂ)) := by rw [hPDQ, hPCQ]
      _ = diagonal (fun i ↦ ((a i + c i : ℝ) : ℂ)) := by
          ext i j; by_cases h : i = j <;> simp [h]
  have hdetM : ‖M.det‖ = ∏ i : Fin n, |a i + c i| := by
    have h1 := congrArg (fun X ↦ ‖X.det‖) hPMQ
    rw [det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star,
      norm_det_of_mem_unitaryGroup P, norm_det_of_mem_unitaryGroup Q, one_mul, mul_one,
      det_diagonal, norm_prod] at h1
    exact h1.trans (Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs])
  have hsv_c : ∀ i : Fin n,
      (toEuclideanLin (diagonal (fun k ↦ (c k : ℂ)))).singularValues i = b i := by
    intro i
    have h1 : (toEuclideanLin (diagonal (fun k ↦ (c k : ℂ)))).singularValues =
        (toEuclideanLin D_B).singularValues := by
      have hPstar : P.valᴴ = ((star P : unitaryGroup (Fin n) ℂ) : Matrix _ _ ℂ) := rfl
      rw [← hPCQ, singularValues_toEuclideanLin_mul_unitary, hPstar,
        singularValues_toEuclideanLin_unitary_mul]
      change (toEuclideanLin ((U₀ : Matrix _ _ ℂ) * D_B * (V₀ : Matrix _ _ ℂ))).singularValues = _
      rw [singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]
    rw [h1]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary D_B b hb0 hb 1 1
      (by simp [D_B]) i
  obtain ⟨π, hπ⟩ := exists_perm_abs_eq_singularValues_diagonal c
  calc ‖M.det‖ = ∏ i : Fin n, |a i + c i| := hdetM
    _ ≤ ∏ i : Fin n, (a i + |c i|) := by
        gcongr with i; exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (ha0 i)])
    _ = ∏ i : Fin n, (a i + b (π i)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hπ i, hsv_c (π i)]
    _ ≤ ∏ i : Fin n, (a i + b i.rev) := prod_add_perm_le_prod_add_rev ha hb ha0 hb0 π

private lemma exists_isMax_normSq_det_add {n : ℕ} (D_A D_B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U₀ V₀ : unitaryGroup (Fin n) ℂ, ∀ U V : unitaryGroup (Fin n) ℂ,
      Complex.normSq (D_A + U.val * D_B * V.val).det ≤
        Complex.normSq (D_A + U₀.val * D_B * V₀.val).det := by
  let K : Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ×ˢ
      (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))
  have hK : IsCompact K :=
    TauCeti.Matrix.isCompact_unitaryGroup.prod TauCeti.Matrix.isCompact_unitaryGroup
  have hne : K.Nonempty := ⟨(1, 1), one_mem _, one_mem _⟩
  have hcont : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦
      Complex.normSq (D_A + p.1 * D_B * p.2).det) :=
    Complex.continuous_normSq.comp (Continuous.matrix_det
      (continuous_const.add
        ((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd)))
  obtain ⟨⟨U₀, V₀⟩, ⟨hU₀, hV₀⟩, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨⟨U₀, hU₀⟩, ⟨V₀, hV₀⟩, fun U V ↦ isMaxOn_iff.mp hmax (U.val, V.val) ⟨U.property,
    V.property⟩⟩

/-- **Li–Mathias / Bhatia singular-value determinant inequality**: for all complex `n × n`
matrices `A` and `B`,
`‖(A + B).det‖ ≤ ∏ i, (σ_i(A) + σ_{i.rev}(B))`,
where `σ_0 ≥ ⋯ ≥ σ_{n-1}` are the singular values in nonincreasing order. -/
theorem norm_det_add_le_prod_singularValues_add_rev {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(A + B).det‖ ≤
      ∏ i : Fin n,
        ((toEuclideanLin A).singularValues i + (toEuclideanLin B).singularValues i.rev) := by
  obtain ⟨U_A, V_A, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  obtain ⟨U_B, V_B, hB⟩ := exists_unitary_mul_diagonal_mul_unitary B
  let U₁ : unitaryGroup (Fin n) ℂ := star U_A * U_B
  let V₁ : unitaryGroup (Fin n) ℂ := V_B * star V_A
  have hU : U_A.val * (star U_A).val = 1 := by simp [Unitary.coe_star]
  have hV : (star V_A).val * V_A.val = 1 := by simp [Unitary.coe_star]
  have hfact : A + B = U_A.val *
      (diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) +
        U₁.val * diagonal (fun i : Fin n ↦ ((toEuclideanLin B).singularValues i : ℂ)) * V₁.val) *
      V_A.val := by
    calc A + B
        = U_A.val * diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) * V_A.val +
            U_B.val * diagonal (fun i : Fin n ↦ ((toEuclideanLin B).singularValues i : ℂ)) *
              V_B.val := by
          conv_lhs => rw [hA, hB]
          rfl
      _ = U_A.val * diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) * V_A.val +
            (U_A.val * (star U_A).val) * U_B.val *
              diagonal (fun i : Fin n ↦ ((toEuclideanLin B).singularValues i : ℂ)) *
              V_B.val * ((star V_A).val * V_A.val) := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
      _ = U_A.val * (diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) +
            U₁.val * diagonal (fun i : Fin n ↦
              ((toEuclideanLin B).singularValues i : ℂ)) * V₁.val) *
            V_A.val := by
          simp only [U₁, V₁, Submonoid.coe_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hfact, det_mul, det_mul, norm_mul, norm_mul, norm_det_of_mem_unitaryGroup U_A,
    norm_det_of_mem_unitaryGroup V_A, one_mul, mul_one]
  obtain ⟨U₀, V₀, hmax⟩ := exists_isMax_normSq_det_add
    (diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)))
    (diagonal (fun i : Fin n ↦ ((toEuclideanLin B).singularValues i : ℂ)))
  have hle : ‖(diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) +
      U₁.val * diagonal (fun i : Fin n ↦ ((toEuclideanLin B).singularValues i : ℂ)) * V₁.val).det‖ ≤
      ‖(diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) +
        U₀.val * diagonal (fun i : Fin n ↦ ((toEuclideanLin B).singularValues i : ℂ)) *
          V₀.val).det‖ := by
    have h1 := hmax U₁ V₁
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  exact hle.trans (norm_det_add_le_of_isMax
    (fun _ _ h ↦ (toEuclideanLin A).singularValues_antitone h)
    (fun _ _ h ↦ (toEuclideanLin B).singularValues_antitone h)
    (fun i ↦ (toEuclideanLin A).singularValues_nonneg i)
    (fun i ↦ (toEuclideanLin B).singularValues_nonneg i) hmax)

end SingularValueDet

/-! ### Generalized Hadamard Bounds for Low-Rank Perturbations -/

section LowRankHadamard

open scoped Matrix.Norms.Frobenius

private lemma sq_frobenius_norm_eq_sum_sq_singularValues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, (toEuclideanLin A).singularValues i ^ 2 := by
  have hfn : ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ _ _ (toEuclideanLin A) := by
    have h := LinearMap.frobenius_norm_toMatrix (toEuclideanLin A)
      (EuclideanSpace.basisFun (Fin n) ℂ) (EuclideanSpace.basisFun (Fin n) ℂ)
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at h; exact h
  rw [hfn, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  exact Fintype.sum_equiv (finCongr (finrank_euclideanSpace_fin (𝕜 := ℂ))) _ _ fun _ ↦ by simp

private lemma prod_le_rpow_sum_sq_div_card {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i ^ 2) / s.card) ^ ((s.card : ℝ) / 2) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hamgm : ∏ i ∈ s, (f i ^ 2) ^ ((s.card : ℝ)⁻¹) ≤ ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i ^ 2 :=
    Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) (fun i ↦ f i ^ 2)
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun i _ ↦ sq_nonneg (f i))
  have hlhs : (∏ i ∈ s, (f i ^ 2) ^ ((s.card : ℝ)⁻¹)) ^ ((s.card : ℝ) / 2) = ∏ i ∈ s, f i := by
    rw [← Real.finsetProd_rpow _ _ (fun i _ ↦ Real.rpow_nonneg (sq_nonneg (f i)) _)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (sq_nonneg (f i)), ← Real.rpow_natCast (f i) 2, ← Real.rpow_mul (hf i hi)]
    have hexp : (2 : ℝ) * ((s.card : ℝ)⁻¹ * ((s.card : ℝ) / 2)) = 1 := by
      field_simp [hcard_pos.ne']
    rw [Nat.cast_ofNat, hexp, Real.rpow_one]
  rw [← hlhs]
  refine Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sq_nonneg _) _) ?_
    (by positivity)
  simpa [← Finset.mul_sum, div_eq_inv_mul] using hamgm

private lemma prod_add_le_pow_sqrt_sum_sq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∏ i ∈ s, (f i + g i) ≤
      ((√(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2)) / √(s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hamgm : ∏ i ∈ s, (f i + g i) ^ ((s.card : ℝ)⁻¹) ≤
      ∑ i ∈ s, (s.card : ℝ)⁻¹ * (f i + g i) :=
    Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) (fun i ↦ f i + g i)
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun i hi ↦ add_nonneg (hf i hi) (hg i hi))
  have hlhs : (∏ i ∈ s, (f i + g i) ^ ((s.card : ℝ)⁻¹)) ^ s.card = ∏ i ∈ s, (f i + g i) := by
    rw [← Real.rpow_natCast, ← Real.finsetProd_rpow _ _
      (fun i hi ↦ Real.rpow_nonneg (add_nonneg (hf i hi) (hg i hi)) _)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (add_nonneg (hf i hi) (hg i hi)), inv_mul_cancel₀ hcard_pos.ne',
      Real.rpow_one]
  have hcs_f : ∑ i ∈ s, f i ≤ √(s.card : ℝ) * √(∑ i ∈ s, f i ^ 2) := by
    rw [← Real.sqrt_mul hcard_pos.le]; exact Real.le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq
  have hcs_g : ∑ i ∈ s, g i ≤ √(s.card : ℝ) * √(∑ i ∈ s, g i ^ 2) := by
    rw [← Real.sqrt_mul hcard_pos.le]; exact Real.le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq
  have hbase : ∑ i ∈ s, (s.card : ℝ)⁻¹ * (f i + g i) ≤
      (√(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2)) / √(s.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hsqrt_pos : 0 < √(s.card : ℝ) := Real.sqrt_pos.mpr hcard_pos
    calc (s.card : ℝ)⁻¹ * (∑ i ∈ s, f i + ∑ i ∈ s, g i)
        ≤ (s.card : ℝ)⁻¹ * (√(s.card : ℝ) * √(∑ i ∈ s, f i ^ 2) +
            √(s.card : ℝ) * √(∑ i ∈ s, g i ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hcs_f hcs_g) (inv_nonneg.mpr hcard_pos.le)
      _ = (√(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2)) / √(s.card : ℝ) := by
          rw [← mul_add, ← div_eq_inv_mul]
          have hsq : √(s.card : ℝ) ^ 2 = (s.card : ℝ) := Real.sq_sqrt hcard_pos.le
          field_simp [hsqrt_pos.ne', hcard_pos.ne']; rw [hsq, mul_comm]
  rw [← hlhs]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i hi ↦
    Real.rpow_nonneg (add_nonneg (hf i hi) (hg i hi)) _) (hamgm.trans hbase) s.card

private lemma rpow_half_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (√x) ^ k = x ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

/-- **Generalized Hadamard inequality for low-rank perturbations**: if `A, B ∈ M_n(ℂ)` satisfy
`‖A‖ ≤ n`, `‖B‖ ≤ C * n` (Frobenius norm), and `B.rank ≤ ℓ` with `ℓ ≤ n`, then
`‖(A + B).det‖ ≤ n^n / ((n - ℓ)^((n - ℓ)/2) * ℓ^(ℓ/2)) * (1 + C)^ℓ` (with `0^0 = 1`). -/
theorem norm_det_add_le_of_frobenius_norm_le_of_rank_le {n ℓ : ℕ} (hℓ : ℓ ≤ n) {C : ℝ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : ‖A‖ ≤ (n : ℝ)) (hB : ‖B‖ ≤ C * (n : ℝ)) (hrank : B.rank ≤ ℓ) :
    ‖(A + B).det‖ ≤
      (n : ℝ) ^ n /
        (((n - ℓ : ℕ) : ℝ) ^ (((n - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
        (1 + C) ^ ℓ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hℓ0 : ℓ = 0 := Nat.le_zero.mp hℓ; subst hℓ0; simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg B).trans hB) hn_pos
  set a : Fin n → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  set b : Fin n → ℝ := fun i ↦ (toEuclideanLin B).singularValues i
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (toEuclideanLin A).singularValues_nonneg i
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ (toEuclideanLin B).singularValues_nonneg i
  have hsumA : ∑ i : Fin n, a i ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [← sq_frobenius_norm_eq_sum_sq_singularValues A]
    exact pow_le_pow_left₀ (norm_nonneg A) hA 2
  have hsumB : ∑ i : Fin n, b i.rev ^ 2 ≤ (C * (n : ℝ)) ^ 2 := by
    have hrev : ∑ i : Fin n, b i.rev ^ 2 = ∑ i : Fin n, b i ^ 2 :=
      Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    rw [hrev, ← sq_frobenius_norm_eq_sum_sq_singularValues B]
    exact pow_le_pow_left₀ (norm_nonneg B) hB 2
  refine (norm_det_add_le_prod_singularValues_add_rev A B).trans ?_
  set m : ℕ := n - ℓ
  set s₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ (i : ℕ) < m
  set s₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬(i : ℕ) < m
  have hs₁_card : s₁.card = m := by
    have hbij : s₁ = (Finset.range m).attach.image
        (fun x ↦ ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) (Nat.sub_le n ℓ)⟩) := by
      ext i
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨_, hk, h⟩ ↦ h ▸ hk⟩
    rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)]; simp
  have hs₂_card : s₂.card = ℓ := by
    have hdisj : s₁.card + s₂.card = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hsplit : ∏ i : Fin n, (a i + b i.rev) = (∏ i ∈ s₁, a i) * ∏ i ∈ s₂, (a i + b i.rev) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m)]
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
    have hbi : b i.rev = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin B]
      have hrev_val : (i.rev : ℕ) = n - (i : ℕ) - 1 := Fin.val_rev i; omega
    rw [hbi, add_zero]
  rw [hsplit]
  have hbound₁ : ∏ i ∈ s₁, a i ≤ (n : ℝ) ^ m / (m : ℝ) ^ ((m : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [Finset.card_eq_zero.mp (hs₁_card.trans hm), hm]
    · have h1 := prod_le_rpow_sum_sq_div_card (Finset.card_pos.mp (hs₁_card ▸ hm))
        (fun i _ ↦ ha0 i)
      rw [hs₁_card] at h1
      have hsub : ∑ i ∈ s₁, a i ^ 2 ≤ (n : ℝ) ^ 2 :=
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (a i)).trans hsumA
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      calc ∏ i ∈ s₁, a i ≤ ((∑ i ∈ s₁, a i ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) := h1
        _ ≤ ((n : ℝ) ^ 2 / (m : ℝ)) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm_pos.le)
              (div_le_div_of_nonneg_right hsub hm_pos.le) (by positivity)
        _ = (n : ℝ) ^ m / (m : ℝ) ^ ((m : ℝ) / 2) := by
            rw [Real.div_rpow (sq_nonneg _) hm_pos.le, ← Real.rpow_natCast (n : ℝ) 2,
              ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) m]
            congr 2; push_cast; ring
  have hbound₂ : ∏ i ∈ s₂, (a i + b i.rev) ≤
      (n : ℝ) ^ ℓ / (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) * (1 + C) ^ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ_pos
    · simp [Finset.card_eq_zero.mp (hs₂_card.trans hℓ0), hℓ0]
    · have h2 := prod_add_le_pow_sqrt_sum_sq (Finset.card_pos.mp (hs₂_card ▸ hℓ_pos))
        (fun i _ ↦ ha0 i) (fun i _ ↦ hb0 i.rev)
      rw [hs₂_card] at h2
      have hA₂ : √(∑ i ∈ s₂, a i ^ 2) ≤ (n : ℝ) := by
        rw [← Real.sqrt_sq hn_pos.le]
        exact Real.sqrt_le_sqrt
          ((Finset.sum_le_univ_sum_of_nonneg fun i : Fin n ↦ sq_nonneg (a i)).trans hsumA)
      have hB₂ : √(∑ i ∈ s₂, b i.rev ^ 2) ≤ C * (n : ℝ) := by
        rw [← Real.sqrt_sq (mul_nonneg hC hn_pos.le)]
        exact Real.sqrt_le_sqrt
          ((Finset.sum_le_univ_sum_of_nonneg fun i : Fin n ↦ sq_nonneg (b i.rev)).trans hsumB)
      have hℓ_rpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_pos
      calc ∏ i ∈ s₂, (a i + b i.rev)
          ≤ ((√(∑ i ∈ s₂, a i ^ 2) + √(∑ i ∈ s₂, b i.rev ^ 2)) / √(ℓ : ℝ)) ^ ℓ := h2
        _ ≤ (((n : ℝ) + C * (n : ℝ)) / √(ℓ : ℝ)) ^ ℓ :=
            pow_le_pow_left₀ (div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _))
              (div_le_div_of_nonneg_right (add_le_add hA₂ hB₂) (Real.sqrt_nonneg _)) ℓ
        _ = (n : ℝ) ^ ℓ / (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) * (1 + C) ^ ℓ := by
            rw [show (n : ℝ) + C * (n : ℝ) = (n : ℝ) * (1 + C) by ring, mul_div_right_comm,
              mul_pow, div_pow, rpow_half_pow_eq hℓ_rpos.le ℓ]
  have hmul := mul_le_mul hbound₁ hbound₂
    (Finset.prod_nonneg fun i _ ↦ add_nonneg (ha0 i) (hb0 i.rev))
    (div_nonneg (pow_nonneg hn_pos.le m) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  exact hmul.trans_eq (by rw [← mul_assoc, div_mul_div_comm, ← pow_add, Nat.sub_add_cancel hℓ])

/-- **Hadamard Frobenius determinant inequality**: for every `A : Matrix (Fin n) (Fin n) ℂ`,
`‖A.det‖ ≤ (‖A‖ / √n) ^ n`, where `‖A‖` is the Frobenius norm. -/
theorem norm_det_le_frobenius_div_sqrt_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ (‖A‖ / √(n : ℝ)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_det_eq_prod_singularValues]
  rw [Fintype.prod_equiv (finCongr (Fintype.card_fin n)) _
    (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) (fun _ ↦ by simp)]
  have h1 := prod_le_rpow_sum_sq_div_card (s := (Finset.univ : Finset (Fin n)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i _ ↦ (toEuclideanLin A).singularValues_nonneg i)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  rw [← sq_frobenius_norm_eq_sum_sq_singularValues A] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.div_rpow (sq_nonneg ‖A‖) hn_pos.le, div_pow, rpow_half_pow_eq hn_pos.le n]
  congr 1
  rw [← Real.rpow_natCast ‖A‖ 2, ← Real.rpow_mul (norm_nonneg A), ← Real.rpow_natCast ‖A‖ n]
  congr 1; push_cast; ring

/-- **Entrywise Hadamard determinant inequality**: if `A : Matrix (Fin n) (Fin n) ℂ` has all
entries bounded in modulus by `M ≥ 0`, then `‖A.det‖ ≤ n ^ (n / 2) * M ^ n`. -/
theorem norm_det_le_rpow_mul_pow_of_norm_apply_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hF : ‖A‖ ≤ (n : ℝ) * M := by
    have hsq : ‖A‖ ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_normSq]
      calc ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j)
          = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by simp [Complex.normSq_eq_norm_sq]
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
        _ = ((n : ℝ) * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact (sq_le_sq₀ (norm_nonneg A) (mul_nonneg hn_pos.le hM)).mp hsq
  calc ‖A.det‖ ≤ (‖A‖ / √(n : ℝ)) ^ n := norm_det_le_frobenius_div_sqrt_pow A
    _ ≤ (((n : ℝ) * M) / √(n : ℝ)) ^ n :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg A) (Real.sqrt_nonneg _))
          (div_le_div_of_nonneg_right hF (Real.sqrt_nonneg _)) n
    _ = (√(n : ℝ) * M) ^ n := by
        congr 1; field_simp [Real.sqrt_ne_zero'.mpr hn_pos]
        rw [Real.sq_sqrt hn_pos.le, mul_comm]
    _ = (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n := by rw [mul_pow, rpow_half_pow_eq hn_pos.le n]

end LowRankHadamard

/-! ### Concrete `Fin 2` Equality and Strict-Inequality Witnesses -/

section Witnesses

private lemma singularValues_diagonal_fin_two_antitone {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (i : Fin 2) :
    (toEuclideanLin (diagonal fun j : Fin 2 ↦
        if j = 0 then (x : ℂ) else (y : ℂ))).singularValues i =
      if i = 0 then x else y :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary _
    (fun j : Fin 2 ↦ if j = 0 then x else y)
    (fun j ↦ by fin_cases j <;> simp <;> linarith)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    1 1 (by
      simp only [Submonoid.coe_one, Matrix.one_mul, Matrix.mul_one]
      ext u v; fin_cases u <;> fin_cases v <;> simp) i

/-- Equality witness on `Fin 2` for `norm_det_add_le_prod_singularValues_add_rev`:
`A = diag(2, 1)` and `B = diag(1, 3)` satisfy
`‖(A + B).det‖ = ∏ i, (σ_i(A) + σ_{i.rev}(B)) = 12`. -/
theorem exists_eq_norm_det_add_prod_singularValues_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ‖(A + B).det‖ =
        ∏ i : Fin 2,
          ((toEuclideanLin A).singularValues i + (toEuclideanLin B).singularValues i.rev) ∧
      ‖(A + B).det‖ = 12 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 3
  have hσA (i : Fin 2) : (toEuclideanLin A).singularValues i = if i = 0 then 2 else 1 := by
    simpa [A] using singularValues_diagonal_fin_two_antitone (x := 2) (y := 1) (by norm_num)
      (by norm_num) i
  have hσB (i : Fin 2) : (toEuclideanLin B).singularValues i = if i = 0 then 3 else 1 := by
    have hanti : Antitone fun k : Fin 2 ↦
        ‖(fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 3) (Fin.revPerm k)‖ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℂ)
      (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 3) Fin.revPerm hanti i
    rw [← toEuclideanLin_eq_toLin_orthonormal] at h; fin_cases i <;> simpa [B] using h
  have hdet : ‖(A + B).det‖ = 12 := by
    have hadd : A + B = diagonal fun i : Fin 2 ↦ if i = 0 then (3 : ℂ) else 4 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hadd, det_diagonal, Fin.prod_univ_two]; norm_num
  refine ⟨A, B, ?_, hdet⟩
  rw [hdet, Fin.prod_univ_two, hσA 0, hσA 1, hσB (0 : Fin 2).rev, hσB (1 : Fin 2).rev]; norm_num

/-- Strict-inequality witness on `Fin 2` for `norm_det_add_le_prod_singularValues_add_rev`:
`A = diag(2, 1)` and `B = diag(3, 1)` satisfy
`‖(A + B).det‖ = 10 < 12 = ∏ i, (σ_i(A) + σ_{i.rev}(B))`. -/
theorem exists_strict_norm_det_add_prod_singularValues_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ‖(A + B).det‖ <
        ∏ i : Fin 2,
          ((toEuclideanLin A).singularValues i + (toEuclideanLin B).singularValues i.rev) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 ↦ if i = 0 then (3 : ℂ) else 1
  have hσA (i : Fin 2) : (toEuclideanLin A).singularValues i = if i = 0 then 2 else 1 := by
    simpa [A] using singularValues_diagonal_fin_two_antitone (x := 2) (y := 1) (by norm_num)
      (by norm_num) i
  have hσB (i : Fin 2) : (toEuclideanLin B).singularValues i = if i = 0 then 3 else 1 := by
    simpa [B] using singularValues_diagonal_fin_two_antitone (x := 3) (y := 1) (by norm_num)
      (by norm_num) i
  have hdet : ‖(A + B).det‖ = 10 := by
    have hadd : A + B = diagonal fun i : Fin 2 ↦ if i = 0 then (5 : ℂ) else 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hadd, det_diagonal, Fin.prod_univ_two]; norm_num
  refine ⟨A, B, ?_⟩
  rw [hdet, Fin.prod_univ_two, hσA 0, hσA 1, hσB (0 : Fin 2).rev, hσB (1 : Fin 2).rev]; norm_num

open scoped Matrix.Norms.Frobenius in
/-- Non-vacuity and strict-inequality witness on `Fin 2` (`ℓ = 1`, `C = 1`) for
`norm_det_add_le_of_frobenius_norm_le_of_rank_le`: `A = 1` and `B = e₀₀` satisfy
`‖A‖ ≤ 2`, `‖B‖ ≤ 2`, `B.rank = 1`, and `‖(A + B).det‖ = 2 < 8`. -/
theorem exists_strict_norm_det_add_frobenius_rank_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ‖A‖ ≤ (2 : ℝ) ∧ ‖B‖ ≤ (1 : ℝ) * (2 : ℝ) ∧ B.rank = 1 ∧
      ‖(A + B).det‖ <
        (2 : ℝ) ^ 2 /
          (((2 - 1 : ℕ) : ℝ) ^ (((2 - 1 : ℕ) : ℝ) / 2) * (1 : ℝ) ^ ((1 : ℝ) / 2)) *
          (1 + (1 : ℝ)) ^ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0
  have hA : ‖A‖ ≤ (2 : ℝ) := (sq_le_sq₀ (norm_nonneg A) (by norm_num)).mp <| by
    rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]; norm_num
  have hB : ‖B‖ ≤ (1 : ℝ) * (2 : ℝ) := (sq_le_sq₀ (norm_nonneg B) (by norm_num)).mp <| by
    rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [B]
  have hrank : B.rank = 1 := by
    have hrange : LinearMap.range B.mulVecLin =
        Submodule.span ℂ {Pi.single (0 : Fin 2) (1 : ℂ)} := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [Submodule.mem_span_singleton]
        exact ⟨v 0, by ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨Pi.single (0 : Fin 2) (1 : ℂ),
          by ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]⟩
    rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_singleton]
    intro h0; have := congrFun h0 0; simp at this
  have hdet : ‖(A + B).det‖ = 2 := by
    have hadd : A + B = diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num
    rw [hadd, det_diagonal, Fin.prod_univ_two]; norm_num
  refine ⟨A, B, hA, hB, hrank, ?_⟩
  rw [hdet]; norm_num

end Witnesses

end Matrix
