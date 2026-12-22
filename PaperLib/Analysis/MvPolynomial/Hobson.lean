module

public import PaperLib.Analysis.MvPolynomial.MultiIndexDeriv
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# Hobson's Differentiation Theorem and Spherical-Harmonic Radial Kernel

This module develops Hobson's differentiation theorem for constant-coefficient polynomial
differential operators acting on radial powers `x ↦ ‖x‖ ^ p` on `EuclideanSpace ℝ σ \ {0}` and
characterizes the homogeneous polynomials annihilating Riesz kernels `‖x‖ ^ (λ - |σ|)`:

1. **Iterated Laplacians of radial powers**:
   `MvPolynomial.iteratedLaplacian_norm_rpow_of_ne`,
   and `MvPolynomial.diffFunOp_normSq_pow_norm_rpow_of_ne`.
2. **Hobson's differentiation theorem and harmonic decomposition**:
   exact expansion `MvPolynomial.hobson_isHomogeneous_norm_rpow_of_ne` of `P(∂)(‖·‖ ^ p)` in terms
   of iterated Laplacians `Δ^[j] P`, harmonic specialization
   `MvPolynomial.hobson_harmonic_norm_rpow_of_ne`, product formula
   `MvPolynomial.diffFunOp_normSq_pow_mul_harmonic_norm_rpow_of_ne`, and fundamental-solution
   annihilation `MvPolynomial.diffFunOp_mul_normSq_pow_norm_rpow_eq_zero`.
3. **Spherical-harmonic kernel characterization**:
   the generic vanishing theorem `MvPolynomial.hobson_eq_zero_of_diffFunOp_norm_rpow_eq_zero`
   (`λ ∉ 2ℤ₊`), and the even-exponent characterization
   `MvPolynomial.hobson_eq_zero_of_lt_of_diffFunOp_norm_rpow_eq_zero` and
   `MvPolynomial.hobson_exists_mul_normSq_pow_of_diffFunOp_norm_rpow_eq_zero` (`λ = 2m`).

## Main declarations

* `MvPolynomial.hobson_isHomogeneous_norm_rpow_of_ne`,
  `MvPolynomial.hobson_harmonic_norm_rpow_of_ne`
* `MvPolynomial.iteratedLaplacian_norm_rpow_of_ne`,
  `MvPolynomial.diffFunOp_normSq_pow_norm_rpow_of_ne`,
  `MvPolynomial.diffFunOp_normSq_pow_mul_harmonic_norm_rpow_of_ne`,
  `MvPolynomial.diffFunOp_mul_normSq_pow_norm_rpow_eq_zero`
* `MvPolynomial.hobson_eq_zero_of_diffFunOp_norm_rpow_eq_zero`,
  `MvPolynomial.hobson_eq_zero_of_lt_of_diffFunOp_norm_rpow_eq_zero`,
  `MvPolynomial.hobson_exists_mul_normSq_pow_of_diffFunOp_norm_rpow_eq_zero`
* `MvPolynomial.diffFunOp_harmonic_fin_three_witness`,
  `MvPolynomial.diffFunOp_normSq_fin_three_eq_zero_witness`

## References

* Wen Qi Zhang, *Revisiting Positive Exponent power weighted Stein-Weiss inequalities in $L^1$*,
  arXiv:2610.11048 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory TauCeti TauCeti.Probability
open scoped ContDiff Laplacian Topology

namespace MvPolynomial

section Hobson

variable {σ : Type*} [Fintype σ]

private lemma contDiffOn_norm_rpow_compl_zero (p : ℝ) :
    ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) {0}ᶜ := fun _ hx ↦
  (TauCeti.contDiffAt_norm_rpow_of_ne p hx).contDiffWithinAt

private lemma laplacian_iterate_zero (j : ℕ) :
    laplacian^[j] (0 : MvPolynomial σ ℝ) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma laplacian_iterate_smul (j : ℕ) (c : ℝ) (P : MvPolynomial σ ℝ) :
    laplacian^[j] (c • P) = c • laplacian^[j] P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

private lemma pderiv_laplacian (i : σ) (Q : MvPolynomial σ ℝ) :
    pderiv i (laplacian Q) = laplacian (pderiv i Q) := by
  rw [laplacian_apply, laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_comm i j, pderiv_comm i j]

private lemma pderiv_laplacian_iterate (i : σ) (m : ℕ) (Q : MvPolynomial σ ℝ) :
    pderiv i (laplacian^[m] Q) = laplacian^[m] (pderiv i Q) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', pderiv_laplacian, ih, Function.iterate_succ_apply']

private lemma laplacian_X_mul (i : σ) (Q : MvPolynomial σ ℝ) :
    laplacian (X i * Q) = X i * laplacian Q + 2 * pderiv i Q := by
  classical
  rw [laplacian_mul, laplacian_X, zero_mul, zero_add]
  have hsum : ∑ j : σ, pderiv j (X i : MvPolynomial σ ℝ) * pderiv j Q = pderiv i Q := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [pderiv_X_of_ne hj.symm, zero_mul])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), pderiv_X_self, one_mul]
  rw [hsum]
  ring

private lemma laplacian_iterate_X_mul (i : σ) (j : ℕ) (P : MvPolynomial σ ℝ) :
    laplacian^[j] (X i * P) =
      X i * laplacian^[j] P + ((2 * j : ℕ) : ℝ) • laplacian^[j - 1] (pderiv i P) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_add, laplacian_X_mul, map_smul]
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, Function.iterate_zero, id_eq,
        Nat.succ_sub_succ_eq_sub, tsub_zero]
      rw [show laplacian^[0 + 1] P = laplacian P from rfl,
        show ((2 * (0 + 1) : ℕ) : ℝ) • pderiv i P = (2 : MvPolynomial σ ℝ) * pderiv i P by
          rw [Nat.mul_one, Nat.cast_ofNat, smul_eq_C_mul, map_ofNat]]
    | succ k =>
      have hcomm : laplacian (laplacian^[k] (pderiv i P)) = laplacian^[k + 1] (pderiv i P) :=
        (Function.iterate_succ_apply' laplacian k (pderiv i P)).symm
      rw [Nat.succ_sub_succ_eq_sub, tsub_zero, hcomm, pderiv_laplacian_iterate]
      have hcomb : (2 : MvPolynomial σ ℝ) * laplacian^[k + 1] (pderiv i P) +
          ((2 * (k + 1) : ℕ) : ℝ) • laplacian^[k + 1] (pderiv i P) =
          ((2 * (k + 2) : ℕ) : ℝ) • laplacian^[k + 1] (pderiv i P) := by
        rw [show (2 : MvPolynomial σ ℝ) * laplacian^[k + 1] (pderiv i P) =
            (2 : ℝ) • laplacian^[k + 1] (pderiv i P) by rw [smul_eq_C_mul, map_ofNat],
          ← add_smul]
        congr 1
        push_cast
        ring
      rw [add_assoc, ← Function.iterate_succ_apply' laplacian (k + 1) P, hcomb]
      rfl

private lemma laplacian_iterate_isHomogeneous {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (j : ℕ) :
    (laplacian^[j] P).IsHomogeneous (d - 2 * j) := by
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    rw [Function.iterate_succ_apply', show d - 2 * (j + 1) = (d - 2 * j) - 2 by omega]
    exact ih.laplacian

private lemma laplacian_iterate_eq_zero_of_two_mul_gt {P : MvPolynomial σ ℝ} {d j : ℕ}
    (hP : P.IsHomogeneous d) (hj : d < 2 * j) : laplacian^[j] P = 0 := by
  have hj0 : d / 2 + 1 ≤ j := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj0
  have hmid : (laplacian^[d / 2] P).IsHomogeneous (d - 2 * (d / 2)) :=
    laplacian_iterate_isHomogeneous hP (d / 2)
  have h1 : laplacian (laplacian^[d / 2] P) = 0 := hmid.laplacian_eq_zero_of_le_one (by omega)
  have hsucc : laplacian^[d / 2 + 1] P = 0 := by
    rw [Function.iterate_succ_apply', h1]
  rw [Function.iterate_add_apply, hsucc, laplacian_iterate_zero]

private lemma diffFunOp_X_norm_rpow_of_ne (i : σ) (p : ℝ)
    {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    diffFunOp (X i) (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      p * (x i * ‖x‖ ^ (p - 2)) := by
  classical
  rw [diffFunOp_X, TauCeti.fderiv_norm_rpow_of_ne p hx, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial, smul_eq_mul]
  ring

private lemma isHomogeneous_monomial_of_mem_multiIndexDegEq {d : ℕ} {α : σ →₀ ℕ}
    (hα : α ∈ multiIndexDegEqFinset σ d) :
    (monomial α (1 : ℝ)).IsHomogeneous d :=
  isHomogeneous_monomial 1 (mem_multiIndexDegEqFinset_sum.mp hα)

private lemma hobson_prod_step (p : ℝ) (m : ℕ) :
    p * ∏ r ∈ Finset.range m, ((p - 2) - 2 * (r : ℝ)) =
      ∏ r ∈ Finset.range (m + 1), (p - 2 * (r : ℝ)) := by
  rw [Finset.prod_range_succ', mul_comm p]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  push_cast
  ring

private lemma hobson_monomial_norm_rpow_of_ne (d : ℕ) (α : σ →₀ ℕ) (hα : ∑ j, α j = d)
    (p : ℝ) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    diffFunOp (monomial α (1 : ℝ)) (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      ∑ j ∈ Finset.range (d / 2 + 1),
        ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
          (∏ r ∈ Finset.range (d - j), (p - 2 * (r : ℝ))) *
            eval (fun i ↦ x i) (laplacian^[j] (monomial α (1 : ℝ))) *
              ‖x‖ ^ (p - 2 * ((d - j : ℕ) : ℝ)) := by
  classical
  induction d using Nat.strong_induction_on generalizing α p with
  | _ d ih =>
    rcases d with _ | d
    · have hα0 : α = 0 := by
        ext j
        have hle := Finset.single_le_sum (f := fun r ↦ α r) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
        simp only [FunLike.coe_zero, Pi.zero_apply]
        omega
      subst hα0
      simp
    · rcases exists_add_single_of_mem_multiIndexDegEqFinset
        (mem_multiIndexDegEqFinset.mpr hα) with ⟨i, α', hα'_mem, hα_eq⟩
      have hα'_sum := mem_multiIndexDegEqFinset.mp hα'_mem
      have hmon : monomial α (1 : ℝ) = monomial α' (1 : ℝ) * X i := by
        rw [X, monomial_mul_monomial, mul_one, hα_eq]
      have hX_congr : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ σ)),
          diffFunOp (X i) (fun z : EuclideanSpace ℝ σ ↦ ‖z‖ ^ p) y =
            p * (y i * ‖y‖ ^ (p - 2)) := fun y hy ↦ diffFunOp_X_norm_rpow_of_ne i p hy
      have hfun_mul_cd : ContDiffOn ℝ ⊤
          (fun y : EuclideanSpace ℝ σ ↦ y i • ‖y‖ ^ (p - 2)) {0}ᶜ :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ).contDiff.contDiffOn.of_le le_top).smul
          (contDiffOn_norm_rpow_compl_zero (p - 2))
      rw [hmon, diffFunOp_mul_of_isOpen (monomial α' 1) (X i) (contDiffOn_norm_rpow_compl_zero p)
          isOpen_compl_singleton le_top hx,
        diffFunOp_congr_of_isOpen (monomial α' 1) isOpen_compl_singleton hX_congr hx,
        show (fun y : EuclideanSpace ℝ σ ↦ p * (y i * ‖y‖ ^ (p - 2))) =
            p • (fun y : EuclideanSpace ℝ σ ↦ y i • ‖y‖ ^ (p - 2)) from rfl,
        diffFunOp_smul_fun_of_isOpen (monomial α' 1) p hfun_mul_cd isOpen_compl_singleton le_top hx,
        diffFunOp_coord_smul_of_isOpen (monomial α' 1) i (contDiffOn_norm_rpow_compl_zero (p - 2))
          isOpen_compl_singleton le_top hx,
        smul_eq_mul, smul_eq_mul, mul_add]
      have h1 := ih d (Nat.lt_succ_self d) α' hα'_sum (p - 2)
      have hmon'_hom := isHomogeneous_monomial_of_mem_multiIndexDegEq hα'_mem
      have hterm1 : p * (x i * diffFunOp (monomial α' (1 : ℝ)) (fun y ↦ ‖y‖ ^ (p - 2)) x) =
          ∑ j ∈ Finset.range ((d + 1) / 2 + 1),
            ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
              (∏ r ∈ Finset.range (d + 1 - j), (p - 2 * (r : ℝ))) *
                eval (fun k ↦ x k) (X i * laplacian^[j] (monomial α' (1 : ℝ))) *
                  ‖x‖ ^ (p - 2 * ((d + 1 - j : ℕ) : ℝ)) := by
        rw [h1, Finset.mul_sum, Finset.mul_sum]
        have hpad : ∀ j ∈ Finset.range ((d + 1) / 2 + 1), j ∉ Finset.range (d / 2 + 1) →
            ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
              (∏ r ∈ Finset.range (d + 1 - j), (p - 2 * (r : ℝ))) *
                eval (fun k ↦ x k) (X i * laplacian^[j] (monomial α' (1 : ℝ))) *
                  ‖x‖ ^ (p - 2 * ((d + 1 - j : ℕ) : ℝ)) = 0 := by
          intro j _ hj_not
          have hj_gt : d < 2 * j := by rw [Finset.mem_range] at hj_not; omega
          rw [laplacian_iterate_eq_zero_of_two_mul_gt hmon'_hom hj_gt, mul_zero, map_zero,
            mul_zero, zero_mul]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : d / 2 + 1 ≤ (d + 1) / 2 + 1)) hpad]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub1 : d + 1 - j = (d - j) + 1 := by omega
        have hexp : p - 2 - 2 * ((d - j : ℕ) : ℝ) = p - 2 * ((d + 1 - j : ℕ) : ℝ) := by
          rw [hsub1]; push_cast; ring
        rw [map_mul, eval_X, ← hexp, hsub1, ← hobson_prod_step p (d - j)]
        ring
      by_cases hα'i : α' i = 0
      · have hpder0 : pderiv i (monomial α' (1 : ℝ)) = 0 := by
          rw [MvPolynomial.pderiv_monomial, hα'i, Nat.cast_zero, mul_zero, monomial_zero]
        rw [hpder0, diffFunOp_zero, mul_zero, add_zero, hterm1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (monomial α' 1) (X i), laplacian_iterate_X_mul, hpder0,
          laplacian_iterate_zero, smul_zero, add_zero]
      · have hdpos : 1 ≤ d := by
          have hle := Finset.single_le_sum (f := fun j ↦ α' j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
          omega
        let α'' : σ →₀ ℕ := α' - Finsupp.single i 1
        have hα''_add : α'' + Finsupp.single i 1 = α' := by
          ext k
          simp only [α'', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hk <;> [subst hk; skip] <;> omega
        have hα''_sum : ∑ k, α'' k = d - 1 := by
          have h := congrArg (fun γ : σ →₀ ℕ ↦ ∑ k, γ k) hα''_add
          have hs1 : ∑ k : σ, Finsupp.single i 1 k = 1 := by simp [Finsupp.single_apply]
          simp only [add_apply, Finset.sum_add_distrib, hs1, hα'_sum] at h
          omega
        have hpder_eq : pderiv i (monomial α' (1 : ℝ)) = (α' i : ℝ) • monomial α'' (1 : ℝ) := by
          rw [MvPolynomial.pderiv_monomial, one_mul, smul_monomial, smul_eq_mul, mul_one]
        have h2 := ih (d - 1) (by omega) α'' hα''_sum (p - 2)
        have hα''_hom := isHomogeneous_monomial_of_mem_multiIndexDegEq
          (mem_multiIndexDegEqFinset.mpr hα''_sum)
        have hterm2 :
            p * diffFunOp (pderiv i (monomial α' (1 : ℝ))) (fun y ↦ ‖y‖ ^ (p - 2)) x =
              ∑ j ∈ Finset.range ((d + 1) / 2 + 1),
                ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
                  (∏ r ∈ Finset.range (d + 1 - j), (p - 2 * (r : ℝ))) *
                    eval (fun k ↦ x k) (((2 * j : ℕ) : ℝ) • laplacian^[j - 1]
                      (pderiv i (monomial α' (1 : ℝ)))) *
                      ‖x‖ ^ (p - 2 * ((d + 1 - j : ℕ) : ℝ)) := by
          rw [hpder_eq, diffFunOp_smul, h2, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
          have hsplit : ∑ j ∈ Finset.range ((d + 1) / 2 + 1),
              ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
                (∏ r ∈ Finset.range (d + 1 - j), (p - 2 * (r : ℝ))) *
                  eval (fun k ↦ x k) (((2 * j : ℕ) : ℝ) • laplacian^[j - 1]
                    ((α' i : ℝ) • monomial α'' (1 : ℝ))) *
                    ‖x‖ ^ (p - 2 * ((d + 1 - j : ℕ) : ℝ)) =
              ∑ j ∈ Finset.range ((d + 1) / 2),
                ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))⁻¹ *
                  (∏ r ∈ Finset.range (d + 1 - (j + 1)), (p - 2 * (r : ℝ))) *
                    eval (fun k ↦ x k) (((2 * (j + 1) : ℕ) : ℝ) • laplacian^[j]
                      ((α' i : ℝ) • monomial α'' (1 : ℝ))) *
                      ‖x‖ ^ (p - 2 * ((d + 1 - (j + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, mul_zero, zero_smul, map_zero, zero_mul, add_zero,
              Nat.succ_sub_succ_eq_sub, tsub_zero]
          rw [hsplit]
          have hpad : ∀ j ∈ Finset.range ((d + 1) / 2), j ∉ Finset.range ((d - 1) / 2 + 1) →
              ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))⁻¹ *
                (∏ r ∈ Finset.range (d + 1 - (j + 1)), (p - 2 * (r : ℝ))) *
                  eval (fun k ↦ x k) (((2 * (j + 1) : ℕ) : ℝ) • laplacian^[j]
                    ((α' i : ℝ) • monomial α'' (1 : ℝ))) *
                    ‖x‖ ^ (p - 2 * ((d + 1 - (j + 1) : ℕ) : ℝ)) = 0 := by
            intro j _ hj_not
            have hj_gt : d - 1 < 2 * j := by rw [Finset.mem_range] at hj_not; omega
            rw [laplacian_iterate_smul,
              laplacian_iterate_eq_zero_of_two_mul_gt hα''_hom hj_gt, smul_zero,
              smul_zero, map_zero, mul_zero, zero_mul]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : (d - 1) / 2 + 1 ≤ (d + 1) / 2))
            hpad]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjd1 : j ≤ (d - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub2 : d + 1 - (j + 1) = (d - 1 - j) + 1 := by omega
          have hexp2 : p - 2 - 2 * ((d - 1 - j : ℕ) : ℝ) = p - 2 * ((d + 1 - (j + 1) : ℕ) : ℝ) := by
            rw [hsub2]; push_cast; ring
          have hcoeff :
              ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))⁻¹ * ((2 * (j + 1) : ℕ) : ℝ) =
                ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
            push_cast
            have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
            have hfne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
            field_simp
          rw [laplacian_iterate_smul, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, eval_C,
            eval_C, ← hexp2, hsub2, ← hobson_prod_step p (d - 1 - j)]
          calc p * ((α' i : ℝ) * (((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
                (∏ r ∈ Finset.range (d - 1 - j), ((p - 2) - 2 * (r : ℝ))) *
                  eval (fun k ↦ x k) (laplacian^[j] (monomial α'' (1 : ℝ))) *
                    ‖x‖ ^ (p - 2 - 2 * ((d - 1 - j : ℕ) : ℝ))))
              = ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
                  (p * ∏ r ∈ Finset.range (d - 1 - j), ((p - 2) - 2 * (r : ℝ))) *
                    ((α' i : ℝ) * eval (fun k ↦ x k) (laplacian^[j] (monomial α'' (1 : ℝ)))) *
                      ‖x‖ ^ (p - 2 - 2 * ((d - 1 - j : ℕ) : ℝ)) := by ring
            _ = (((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))⁻¹ * ((2 * (j + 1) : ℕ) : ℝ)) *
                  (p * ∏ r ∈ Finset.range (d - 1 - j), ((p - 2) - 2 * (r : ℝ))) *
                    ((α' i : ℝ) * eval (fun k ↦ x k) (laplacian^[j] (monomial α'' (1 : ℝ)))) *
                      ‖x‖ ^ (p - 2 - 2 * ((d - 1 - j : ℕ) : ℝ)) := by rw [hcoeff]
            _ = _ := by ring
        rw [hterm1, hterm2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (monomial α' 1) (X i), laplacian_iterate_X_mul, map_add]
        ring

/-- **Hobson's differentiation theorem**: for every homogeneous polynomial `P` of degree `d`, real
exponent `p`, and nonzero `x : EuclideanSpace ℝ σ`, `P(∂)(‖·‖ ^ p)(x)` expands explicitly in terms
of the iterated Laplacians `Δ^[j] P`. -/
theorem hobson_isHomogeneous_norm_rpow_of_ne {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (p : ℝ) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    diffFunOp P (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      ∑ j ∈ Finset.range (d / 2 + 1),
        ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
          (∏ r ∈ Finset.range (d - j), (p - 2 * (r : ℝ))) *
            eval (fun i ↦ x i) (laplacian^[j] P) *
              ‖x‖ ^ (p - 2 * ((d - j : ℕ) : ℝ)) := by
  have hP_sum : P = ∑ α ∈ P.support, P.coeff α • monomial α (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hP_sum]
  rw [diffFunOp_sum]
  have hterm : ∀ α ∈ P.support,
      diffFunOp (P.coeff α • monomial α (1 : ℝ)) (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
        ∑ j ∈ Finset.range (d / 2 + 1),
          ((2 : ℝ) ^ j * (j.factorial : ℝ))⁻¹ *
            (∏ r ∈ Finset.range (d - j), (p - 2 * (r : ℝ))) *
              eval (fun i ↦ x i) (laplacian^[j] (P.coeff α • monomial α (1 : ℝ))) *
                ‖x‖ ^ (p - 2 * ((d - j : ℕ) : ℝ)) := by
    intro α hα
    have hαdeg : ∑ i, α i = d :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm.trans (hP.degree_eq_sum_deg_support hα).symm
    rw [diffFunOp_smul, hobson_monomial_norm_rpow_of_ne d α hαdeg p hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [laplacian_iterate_smul, smul_eq_C_mul, map_mul, eval_C]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlin : (∑ α ∈ P.support,
        eval (fun i ↦ x i) (laplacian^[j] (P.coeff α • monomial α (1 : ℝ)))) =
      eval (fun i ↦ x i) (laplacian^[j] P) := by
    rw [← map_sum]
    have hiter_sum : ∀ m : ℕ, laplacian^[m] P =
        ∑ α ∈ P.support, laplacian^[m] (P.coeff α • monomial α (1 : ℝ)) := by
      intro m
      conv_lhs => rw [hP_sum]
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_sum]
        simp_rw [Function.iterate_succ_apply']
    rw [hiter_sum j]
  rw [← hlin, Finset.mul_sum, Finset.sum_mul]

/-- **Harmonic Hobson formula**: when `h` is harmonic homogeneous of degree `d`, only the `j = 0`
term survives in Hobson's expansion. -/
theorem hobson_harmonic_norm_rpow_of_ne {h : MvPolynomial σ ℝ} {d : ℕ}
    (hh : h ∈ harmonicSubmodule σ ℝ d) (p : ℝ) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    diffFunOp h (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      (∏ r ∈ Finset.range d, (p - 2 * (r : ℝ))) *
        eval (fun i ↦ x i) h * ‖x‖ ^ (p - 2 * (d : ℝ)) := by
  obtain ⟨hhom, hΔ⟩ := mem_harmonicSubmodule_iff.mp hh
  rw [hobson_isHomogeneous_norm_rpow_of_ne hhom p hx, Finset.sum_range_succ']
  have htail : ∀ j ∈ Finset.range (d / 2),
      ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))⁻¹ *
        (∏ r ∈ Finset.range (d - (j + 1)), (p - 2 * (r : ℝ))) *
          eval (fun i ↦ x i) (laplacian^[j + 1] h) *
            ‖x‖ ^ (p - 2 * ((d - (j + 1) : ℕ) : ℝ)) = 0 := by
    intro j _
    have hzero : laplacian^[j + 1] h = 0 := by
      rw [Function.iterate_succ_apply, hΔ, laplacian_iterate_zero]
    rw [hzero, map_zero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero htail, zero_add]
  simp

/-- **Iterated Laplacian of a radial power**: on `EuclideanSpace ℝ σ \ {0}`,
`Δ^[k] (‖·‖ ^ p)(x) = (∏ j < k, (p - 2j)(p + |σ| - 2 - 2j)) ‖x‖ ^ (p - 2k)`. -/
theorem iteratedLaplacian_norm_rpow_of_ne (k : ℕ) (p : ℝ) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    iteratedLaplacian k (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      (∏ j ∈ Finset.range k,
          (p - 2 * (j : ℝ)) * (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) *
        ‖x‖ ^ (p - 2 * (k : ℝ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hev : iteratedLaplacian k (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) =ᶠ[𝓝 x]
        fun y ↦ (∏ j ∈ Finset.range k,
            (p - 2 * (j : ℝ)) * (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) *
          ‖y‖ ^ (p - 2 * (k : ℝ)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact ih hy
    let c := ∏ j ∈ Finset.range k,
      (p - 2 * (j : ℝ)) * (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))
    have hsmul_lap : Δ (c • fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ (p - 2 * (k : ℝ))) x =
        c • Δ (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ (p - 2 * (k : ℝ))) x := by
      let f_rpow : EuclideanSpace ℝ σ → ℝ := fun y ↦ ‖y‖ ^ (p - 2 * (k : ℝ))
      rw [← diffFunOp_normSq_of_isOpen (f := c • f_rpow)
          ((contDiffOn_norm_rpow_compl_zero _).const_smul c) isOpen_compl_singleton le_top hx,
        diffFunOp_smul_fun_of_isOpen (normSq σ ℝ) c (contDiffOn_norm_rpow_compl_zero _)
          isOpen_compl_singleton le_top hx,
        diffFunOp_normSq_of_isOpen (contDiffOn_norm_rpow_compl_zero _)
          isOpen_compl_singleton le_top hx]
    rw [iteratedLaplacian_succ, (laplacian_congr_nhds hev).eq_of_nhds]
    change Δ (c • fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ (p - 2 * (k : ℝ))) x = _
    rw [hsmul_lap, smul_eq_mul, TauCeti.laplacian_norm_rpow_of_ne (p - 2 * (k : ℝ)) hx,
      finrank_euclideanSpace, Finset.prod_range_succ]
    have h1 : p - 2 * (k : ℝ) + (Fintype.card σ : ℝ) - 2 =
        p + (Fintype.card σ : ℝ) - 2 - 2 * (k : ℝ) := by ring
    have h2 : p - 2 * (k : ℝ) - 2 = p - 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2]
    ring

/-- Evaluation of `(‖·‖²)^k(∂)` on `‖y‖ ^ p` away from `0`. -/
theorem diffFunOp_normSq_pow_norm_rpow_of_ne (k : ℕ) (p : ℝ) {x : EuclideanSpace ℝ σ}
    (hx : x ≠ 0) :
    diffFunOp (normSq σ ℝ ^ k) (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      (∏ j ∈ Finset.range k,
          (p - 2 * (j : ℝ)) * (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) *
        ‖x‖ ^ (p - 2 * (k : ℝ)) := by
  rw [diffFunOp_normSq_pow_of_isOpen k (contDiffOn_norm_rpow_compl_zero p)
      isOpen_compl_singleton le_top hx,
    iteratedLaplacian_norm_rpow_of_ne k p hx]

/-- Exact action of `(normSq σ ℝ ^ k) * h` (`h` harmonic of degree `d`) on `‖·‖ ^ p`. -/
theorem diffFunOp_normSq_pow_mul_harmonic_norm_rpow_of_ne (k : ℕ) {h : MvPolynomial σ ℝ} {d : ℕ}
    (hh : h ∈ harmonicSubmodule σ ℝ d) (p : ℝ) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    diffFunOp (normSq σ ℝ ^ k * h) (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x =
      (∏ j ∈ Finset.range (k + d), (p - 2 * (j : ℝ))) *
        (∏ j ∈ Finset.range k, (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) *
          eval (fun i ↦ x i) h * ‖x‖ ^ (p - 2 * ((k + d : ℕ) : ℝ)) := by
  let Ck := ∏ j ∈ Finset.range k,
    (p - 2 * (j : ℝ)) * (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))
  have hcongr : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ σ)),
      diffFunOp (normSq σ ℝ ^ k) (fun z : EuclideanSpace ℝ σ ↦ ‖z‖ ^ p) y =
        Ck * ‖y‖ ^ (p - 2 * (k : ℝ)) := fun y hy ↦
    diffFunOp_normSq_pow_norm_rpow_of_ne k p hy
  rw [mul_comm, diffFunOp_mul_of_isOpen h (normSq σ ℝ ^ k) (contDiffOn_norm_rpow_compl_zero p)
      isOpen_compl_singleton le_top hx,
    diffFunOp_congr_of_isOpen h isOpen_compl_singleton hcongr hx,
    show (fun y : EuclideanSpace ℝ σ ↦ Ck * ‖y‖ ^ (p - 2 * (k : ℝ))) =
        Ck • (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ (p - 2 * (k : ℝ))) from rfl,
    diffFunOp_smul_fun_of_isOpen h Ck (contDiffOn_norm_rpow_compl_zero _) isOpen_compl_singleton
      le_top hx,
    hobson_harmonic_norm_rpow_of_ne hh (p - 2 * (k : ℝ)) hx, smul_eq_mul]
  have hprod_split : Ck = (∏ j ∈ Finset.range k, (p - 2 * (j : ℝ))) *
      (∏ j ∈ Finset.range k, (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) :=
    Finset.prod_mul_distrib
  have hprod_add : (∏ j ∈ Finset.range k, (p - 2 * (j : ℝ))) *
      (∏ r ∈ Finset.range d, (p - 2 * (k : ℝ) - 2 * (r : ℝ))) =
      ∏ j ∈ Finset.range (k + d), (p - 2 * (j : ℝ)) := by
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    push_cast
    ring
  have hexp : p - 2 * (k : ℝ) - 2 * (d : ℝ) = p - 2 * ((k + d : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hprod_split, hexp]
  calc ((∏ j ∈ Finset.range k, (p - 2 * (j : ℝ))) *
          (∏ j ∈ Finset.range k, (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ)))) *
          ((∏ r ∈ Finset.range d, (p - 2 * (k : ℝ) - 2 * (r : ℝ))) *
            eval (fun i ↦ x i) h * ‖x‖ ^ (p - 2 * ((k + d : ℕ) : ℝ)))
      = ((∏ j ∈ Finset.range k, (p - 2 * (j : ℝ))) *
          (∏ r ∈ Finset.range d, (p - 2 * (k : ℝ) - 2 * (r : ℝ)))) *
            (∏ j ∈ Finset.range k, (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) *
              eval (fun i ↦ x i) h * ‖x‖ ^ (p - 2 * ((k + d : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hprod_add]

/-- **Fundamental-solution annihilation**: for any integer `m ≥ 1` and any polynomial
`W : MvPolynomial σ ℝ`, the operator `(W * (normSq σ ℝ ^ m))(∂)` annihilates
`‖x‖ ^ (2m - |σ|)` away from the origin. -/
theorem diffFunOp_mul_normSq_pow_norm_rpow_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (W : MvPolynomial σ ℝ) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    diffFunOp (W * normSq σ ℝ ^ m)
        (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ ((2 * m : ℝ) - Fintype.card σ)) x = 0 := by
  have hvanish : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ σ)),
      diffFunOp (normSq σ ℝ ^ m)
        (fun z : EuclideanSpace ℝ σ ↦ ‖z‖ ^ ((2 * m : ℝ) - Fintype.card σ)) y = 0 := by
    intro y hy
    rw [diffFunOp_normSq_pow_norm_rpow_of_ne m _ hy]
    have hfactor : (∏ j ∈ Finset.range m, (((2 * m : ℝ) - Fintype.card σ) - 2 * (j : ℝ)) *
        (((2 * m : ℝ) - Fintype.card σ) + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < m)) ?_
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm1]
      ring
    rw [hfactor, zero_mul]
  rw [diffFunOp_mul_of_isOpen W (normSq σ ℝ ^ m) (contDiffOn_norm_rpow_compl_zero _)
      isOpen_compl_singleton le_top hx,
    diffFunOp_congr_of_isOpen W isOpen_compl_singleton hvanish hx]
  exact diffFunOp_zero_fun W x

private lemma harmonic_coeff_eq_zero_of_sum_normSq_norm_rpow_eq_zero [Nonempty σ] {ℓ : ℕ}
    (h : ∀ k : Fin (ℓ / 2 + 1), harmonicSubmodule σ ℝ (ℓ - 2 * k.val))
    {p : ℝ} (hzero : ∀ x : EuclideanSpace ℝ σ, x ≠ 0 →
      diffFunOp (∑ k : Fin (ℓ / 2 + 1), normSq σ ℝ ^ k.val * (h k : MvPolynomial σ ℝ))
        (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ p) x = 0)
    (k₀ : Fin (ℓ / 2 + 1))
    (hC₀ : (∏ j ∈ Finset.range (ℓ - k₀.val), (p - 2 * (j : ℝ))) *
      (∏ j ∈ Finset.range k₀.val, (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) ≠ 0) :
    (h k₀ : MvPolynomial σ ℝ) = 0 := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ σ)
  let C : Fin (ℓ / 2 + 1) → ℝ := fun k ↦
    (∏ j ∈ Finset.range (ℓ - k.val), (p - 2 * (j : ℝ))) *
      (∏ j ∈ Finset.range k.val, (p + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ)))
  have hS : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1,
      ∑ k : Fin (ℓ / 2 + 1), C k * sphereEval (h k : MvPolynomial σ ℝ) u = 0 := by
    intro u
    have hu : (u : EuclideanSpace ℝ σ) ≠ 0 := by
      intro h0
      have hn : ‖(u : EuclideanSpace ℝ σ)‖ = 1 := norm_eq_of_mem_sphere u
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hval := hzero (u : EuclideanSpace ℝ σ) hu
    rw [diffFunOp_sum] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.val ≤ ℓ / 2 := Nat.lt_succ_iff.mp k.isLt
    rw [diffFunOp_normSq_pow_mul_harmonic_norm_rpow_of_ne k.val (h k).property p hu,
      norm_eq_of_mem_sphere u, Real.one_rpow, mul_one,
      show k.val + (ℓ - 2 * k.val) = ℓ - k.val by omega, sphereEval_apply]
    simp only [C, Algebra.algebraMap_self, RingHom.id_apply]
  have hint_zero : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1,
      ∑ k : Fin (ℓ / 2 + 1),
        (C k * sphereEval (h k : MvPolynomial σ ℝ) u) *
          sphereEval (h k₀ : MvPolynomial σ ℝ) u ∂μ = 0 := by
    have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1 ↦
        ∑ k : Fin (ℓ / 2 + 1),
          (C k * sphereEval (h k : MvPolynomial σ ℝ) u) *
            sphereEval (h k₀ : MvPolynomial σ ℝ) u) = fun _ ↦ 0 := by
      ext u
      rw [← Finset.sum_mul, hS u, zero_mul]
    rw [hfun, integral_zero]
  have hint_sum : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1,
      ∑ k : Fin (ℓ / 2 + 1),
        (C k * sphereEval (h k : MvPolynomial σ ℝ) u) *
          sphereEval (h k₀ : MvPolynomial σ ℝ) u ∂μ =
      ∑ k : Fin (ℓ / 2 + 1), C k * ∫ u,
        sphereEval (h k : MvPolynomial σ ℝ) u * sphereEval (h k₀ : MvPolynomial σ ℝ) u ∂μ := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_assoc, integral_const_mul]
    · intro k _
      exact ((continuous_const.mul (sphereEval (h k : MvPolynomial σ ℝ)).continuous).mul
        (sphereEval (h k₀ : MvPolynomial σ ℝ)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [hint_sum] at hint_zero
  have hsingle : C k₀ * ∫ u, sphereEval (h k₀ : MvPolynomial σ ℝ) u *
      sphereEval (h k₀ : MvPolynomial σ ℝ) u ∂μ = 0 := by
    rw [← hint_zero, Finset.sum_eq_single k₀]
    · intro k _ hne
      have hk_le : k.val ≤ ℓ / 2 := Nat.lt_succ_iff.mp k.isLt
      have hk₀_le : k₀.val ≤ ℓ / 2 := Nat.lt_succ_iff.mp k₀.isLt
      have hdeg_ne : ℓ - 2 * k.val ≠ ℓ - 2 * k₀.val := by
        have : k.val ≠ k₀.val := fun hval ↦ hne (Fin.ext hval)
        omega
      rw [integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne (h k).property (h k₀).property
        hdeg_ne, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ k₀)).elim
  have hint_sq : ∫ u, sphereEval (h k₀ : MvPolynomial σ ℝ) u *
      sphereEval (h k₀ : MvPolynomial σ ℝ) u ∂μ = 0 :=
    (mul_eq_zero.mp hsingle).resolve_left hC₀
  have hae : (fun u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1 ↦
      sphereEval (h k₀ : MvPolynomial σ ℝ) u * sphereEval (h k₀ : MvPolynomial σ ℝ) u) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun u ↦ mul_self_nonneg _) ?_).mp hint_sq
    exact ((sphereEval (h k₀ : MvPolynomial σ ℝ)).continuous.mul
      (sphereEval (h k₀ : MvPolynomial σ ℝ)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hev : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1,
      sphereEval (h k₀ : MvPolynomial σ ℝ) u * sphereEval (h k₀ : MvPolynomial σ ℝ) u = 0 := by
    intro u
    have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ σ) 1 ↦
        sphereEval (h k₀ : MvPolynomial σ ℝ) v * sphereEval (h k₀ : MvPolynomial σ ℝ) v) := by
      fun_prop
    exact congrFun ((hcont.ae_eq_iff_eq μ continuous_zero).mp hae) u
  have hsphere : sphereEval (h k₀ : MvPolynomial σ ℝ) = 0 := by
    ext u
    simpa using mul_self_eq_zero.mp (hev u)
  exact (mem_harmonicSubmodule_iff.mp (h k₀).property).1.eq_zero_of_sphereEval_eq_zero hsphere

private lemma hobson_even_factor_ne_zero {ℓ m k : ℕ} (hm : 1 ≤ m)
    (hmn : (2 * m : ℝ) < Fintype.card σ) (hkm : k < m) :
    (∏ j ∈ Finset.range (ℓ - k), (((2 * m : ℝ) - Fintype.card σ) - 2 * (j : ℝ))) *
      (∏ j ∈ Finset.range k,
        (((2 * m : ℝ) - Fintype.card σ) + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  · have hj_lt : j < m - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hj_cast : (j : ℝ) < (m : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hm]
      exact_mod_cast hj_lt
    linarith

/-- **Generic Hobson kernel theorem**: when `λ < |σ|` and `λ` is not a positive even integer,
any homogeneous polynomial `P` satisfying `P(∂)(‖x‖ ^ (λ - |σ|)) = 0` on `{0}ᶜ` is identically
zero. -/
theorem hobson_eq_zero_of_diffFunOp_norm_rpow_eq_zero [Nonempty σ] {ℓ : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous ℓ) {lam : ℝ}
    (hlamn : lam < Fintype.card σ) (heven : ∀ m : ℕ, 1 ≤ m → lam ≠ 2 * (m : ℝ))
    (hzero : ∀ x : EuclideanSpace ℝ σ, x ≠ 0 →
      diffFunOp P (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ (lam - Fintype.card σ)) x = 0) :
    P = 0 := by
  obtain ⟨h, rfl, -⟩ := existsUnique_sum_normSq_pow_mul_eq hP
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hC : (∏ j ∈ Finset.range (ℓ - k.val), ((lam - Fintype.card σ) - 2 * (j : ℝ))) *
      (∏ j ∈ Finset.range k.val,
        ((lam - Fintype.card σ) + (Fintype.card σ : ℝ) - 2 - 2 * (j : ℝ))) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    · linarith [Nat.cast_nonneg (α := ℝ) j]
    · have hne := heven (j + 1) (by omega)
      intro heq
      apply hne
      push_cast
      linarith
  rw [harmonic_coeff_eq_zero_of_sum_normSq_norm_rpow_eq_zero h hzero k hC, mul_zero]

/-- **Even-exponent Hobson kernel theorem (low-degree vanishing)**: if `λ = 2m` with `1 ≤ m` and
`2m < |σ|`, and `P` is homogeneous of degree `ℓ < 2m` annihilating `‖x‖ ^ (2m - |σ|)` on `{0}ᶜ`,
then `P = 0`. -/
theorem hobson_eq_zero_of_lt_of_diffFunOp_norm_rpow_eq_zero [Nonempty σ] {ℓ m : ℕ}
    (hm : 1 ≤ m) (hmn : (2 * m : ℝ) < Fintype.card σ) (hℓ : ℓ < 2 * m)
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous ℓ)
    (hzero : ∀ x : EuclideanSpace ℝ σ, x ≠ 0 →
      diffFunOp P (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ ((2 * m : ℝ) - Fintype.card σ)) x = 0) :
    P = 0 := by
  obtain ⟨h, rfl, -⟩ := existsUnique_sum_normSq_pow_mul_eq hP
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hC := hobson_even_factor_ne_zero (σ := σ) (ℓ := ℓ) hm hmn (by omega : k.val < m)
  rw [harmonic_coeff_eq_zero_of_sum_normSq_norm_rpow_eq_zero h hzero k hC, mul_zero]

/-- **Even-exponent Hobson kernel theorem (divisibility by `|ξ|^{2m}`)**: if `λ = 2m` with `1 ≤ m`
and `2m < |σ|`, and `P` is homogeneous of degree `ℓ ≥ 2m` annihilating `‖x‖ ^ (2m - |σ|)` on
`{0}ᶜ`, then `P = W * normSq σ ℝ ^ m` for some homogeneous polynomial `W` of degree `ℓ - 2m`. -/
theorem hobson_exists_mul_normSq_pow_of_diffFunOp_norm_rpow_eq_zero [Nonempty σ] {ℓ m : ℕ}
    (hm : 1 ≤ m) (hmn : (2 * m : ℝ) < Fintype.card σ) (hℓ : 2 * m ≤ ℓ)
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous ℓ)
    (hzero : ∀ x : EuclideanSpace ℝ σ, x ≠ 0 →
      diffFunOp P (fun y : EuclideanSpace ℝ σ ↦ ‖y‖ ^ ((2 * m : ℝ) - Fintype.card σ)) x = 0) :
    ∃ W : MvPolynomial σ ℝ, W.IsHomogeneous (ℓ - 2 * m) ∧ P = W * normSq σ ℝ ^ m := by
  obtain ⟨h, hP_eq, -⟩ := existsUnique_sum_normSq_pow_mul_eq hP
  have hlow : ∀ k : Fin (ℓ / 2 + 1), k.val < m → (h k : MvPolynomial σ ℝ) = 0 := fun k hkm ↦
    harmonic_coeff_eq_zero_of_sum_normSq_norm_rpow_eq_zero h
      (fun x hx ↦ hP_eq.symm ▸ hzero x hx) k
      (hobson_even_factor_ne_zero (σ := σ) (ℓ := ℓ) hm hmn hkm)
  let W : MvPolynomial σ ℝ :=
    ∑ r : Fin (ℓ / 2 + 1 - m),
      normSq σ ℝ ^ r.val * (h ⟨r.val + m, by omega⟩ : MvPolynomial σ ℝ)
  refine ⟨W, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
    have h_hom := (mem_harmonicSubmodule_iff.mp (h ⟨r.val + m, by omega⟩).property).1
    have hr_pow := ((isHomogeneous_normSq σ ℝ).pow r.val).mul h_hom
    simpa [show 2 * r.val + (ℓ - 2 * (r.val + m)) = ℓ - 2 * m by omega] using hr_pow
  · rw [← hP_eq, Finset.sum_mul,
      ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter (fun k : Fin (ℓ / 2 + 1) ↦ m ≤ k.val)))]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.val - m, by have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext <| by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have := congrArg Fin.val heq
          dsimp only at this; omega)
        (fun r _ ↦ ⟨⟨r.val + m, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun k hk ↦ ?_)
      have hmk : m ≤ k.val := (Finset.mem_filter.mp hk).2
      have hk_eq : (⟨k.val - m + m, by omega⟩ : Fin (ℓ / 2 + 1)) = k :=
        Fin.ext (by dsimp only; omega)
      rw [hk_eq, mul_right_comm, ← pow_add, Nat.sub_add_cancel hmk]
    · intro k _ hk
      have hlt : k.val < m := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
        exact hk
      rw [hlow k hlt, mul_zero]

/-- Concrete non-vacuity witness in `ℝ³`: `diffFunOp (X 0 ^ 2 - X 1 ^ 2)` evaluated on `‖x‖⁻¹`
gives `3 * (x 0 ^ 2 - x 1 ^ 2) * ‖x‖ ^ (-5 : ℝ)`. -/
theorem diffFunOp_harmonic_fin_three_witness {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    diffFunOp (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℝ)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-1 : ℝ)) x =
      3 * (x 0 ^ 2 - x 1 ^ 2) * ‖x‖ ^ (-5 : ℝ) := by
  have hh : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) ∈ harmonicSubmodule (Fin 3) ℝ 2 := by
    refine mem_harmonicSubmodule_iff.mpr
      ⟨((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).sub ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2), ?_⟩
    rw [map_sub, laplacian_apply, laplacian_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    have h2 (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
      simpa using (pderiv i).map_natCast 2
    have hp0 : pderiv (0 : Fin 3) (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 * X 0 := by simp [sq]; ring
    have hp1 : pderiv (1 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 * X 1 := by simp [sq]; ring
    rw [hp0, hp1, show pderiv (1 : Fin 3) (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq],
      show pderiv (2 : Fin 3) (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq],
      show pderiv (0 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq],
      show pderiv (2 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq]]
    simp [h2]
  rw [hobson_harmonic_norm_rpow_of_ne hh (-1 : ℝ) hx, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num [map_sub, map_pow, eval_X]

/-- Concrete non-vacuity witness for the even-exponent kernel in `ℝ³`:
`diffFunOp (normSq (Fin 3) ℝ)` annihilates the Newtonian kernel `‖x‖⁻¹` away from the origin. -/
theorem diffFunOp_normSq_fin_three_eq_zero_witness {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    diffFunOp (normSq (Fin 3) ℝ) (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-1 : ℝ)) x = 0 := by
  have h := diffFunOp_mul_normSq_pow_norm_rpow_eq_zero (σ := Fin 3) (m := 1) le_rfl 1 hx
  rw [one_mul, pow_one] at h
  have hexp : ((2 * (1 : ℕ) : ℝ) - Fintype.card (Fin 3)) = -1 := by norm_num
  rwa [hexp] at h

end Hobson

end MvPolynomial
