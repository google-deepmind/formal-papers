module

public import PaperLib.Probability.RandomMatrixUniversality.TridiagonalMomentMap
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Spectral Moment Map, Confluent Vandermonde Jacobian, and Cholesky Bijection

This module proves the spectral side of the Dumitriu--Edelman change of variables:

* `ProbabilityTheory.specMomentMap`: the spectral moment map `(λ, w') ↦ (∑ w_i λ_i^{k+1})`, its
  global differentiability, injectivity on `ProbabilityTheory.specDomain`, and confluent
  Vandermonde Jacobian determinant `(∏ i, w i) * (tmVdmProd λ) ^ 4`.
* `ProbabilityTheory.triEigenvalues`, `ProbabilityTheory.exists_specDomain_of_triDomain`,
  `ProbabilityTheory.exists_triDomain_of_specDomain`, and
  `ProbabilityTheory.image_triMomentMap_eq_image_specMomentMap`: exact bijective identification of
  the images of `triMomentMap` and `specMomentMap`, together with the Krylov--Hankel determinant
  identity and Frobenius trace-squared identity.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Section 4: Spectral Moment Map, Confluent Vandermonde Jacobian, and Injectivity -/

/-- The spectral moment map `(λ, w') ↦ (∑ i, w_i * λ_i^{k+1})`. -/
def specMomentMap (m : ℕ) (u : Fin (2 * m + 1) → ℝ) : Fin (2 * m + 1) → ℝ :=
  fun k ↦ ∑ i : Fin (m + 1),
    fullWeights ((packSpec m).symm u).2 i * ((packSpec m).symm u).1 i ^ (k.val + 1)

/-- `specMomentMap m` is globally differentiable on `Fin (2 * m + 1) → ℝ`. -/
theorem differentiable_specMomentMap (m : ℕ) : Differentiable ℝ (specMomentMap m) := by
  refine differentiable_pi.mpr fun k ↦ Differentiable.fun_sum fun i _ ↦ ?_
  have hw : Differentiable ℝ (fun u : Fin (2 * m + 1) → ℝ ↦
      fullWeights ((packSpec m).symm u).2 i) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [fullWeights_last, packSpec_symm_snd]
      exact (differentiable_const 1).sub
        (Differentiable.fun_sum fun j _ ↦ differentiable_apply _)
    · simp only [fullWeights_castSucc, packSpec_symm_snd]
      exact differentiable_apply _
  have hlam : Differentiable ℝ (fun u : Fin (2 * m + 1) → ℝ ↦
      ((packSpec m).symm u).1 i ^ (k.val + 1)) := by
    simp only [packSpec_symm_fst]
    exact (differentiable_apply _).pow (k.val + 1)
  exact hw.mul hlam

private lemma strictAnti_eq_of_image_eq {n : ℕ} {f g : Fin n → ℝ} (hf : StrictAnti f)
    (hg : StrictAnti g) (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    have hndf : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf.injective
    have hndg : (List.ofFn g).Nodup := List.nodup_ofFn.mpr hg.injective
    refine (List.perm_ext_iff_of_nodup hndf hndg).mpr fun x ↦ ?_
    have hmem : x ∈ Finset.univ.image f ↔ x ∈ Finset.univ.image g := by rw [himg]
    simpa [List.mem_ofFn] using hmem
  have hsf : (List.ofFn f).Pairwise (· ≥ ·) := hf.antitone.sortedGE_ofFn.pairwise
  have hsg : (List.ofFn g).Pairwise (· ≥ ·) := hg.antitone.sortedGE_ofFn.pairwise
  exact List.ofFn_inj.mp (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hsf hsg)

/-- `specMomentMap m` is injective on `specDomain m`. -/
theorem injOn_specMomentMap (m : ℕ) : Set.InjOn (specMomentMap m) (specDomain m) := by
  intro u hu u' hu' heq
  have hus := mem_specDomain.mp hu
  have hu's := mem_specDomain.mp hu'
  let lam := ((packSpec m).symm u).1
  let w' := ((packSpec m).symm u).2
  let mu := ((packSpec m).symm u').1
  let v' := ((packSpec m).symm u').2
  let w := fullWeights w'
  let v := fullWeights v'
  have hmom : ∀ d ≤ 2 * m + 1, ∑ i : Fin (m + 1), w i * lam i ^ d =
      ∑ i : Fin (m + 1), v i * mu i ^ d := by
    intro d hd
    cases d with
    | zero => simp [w, v, sum_fullWeights]
    | succ d => exact congrFun heq ⟨d, by omega⟩
  have hpoly : ∀ p : ℝ[X], p.natDegree ≤ 2 * m + 1 →
      ∑ i : Fin (m + 1), w i * p.eval (lam i) = ∑ i : Fin (m + 1), v i * p.eval (mu i) := by
    intro p hp
    have heval (x : ℝ) : p.eval x = ∑ d ∈ Finset.range (2 * m + 2), p.coeff d * x ^ d := by
      rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < 2 * m + 2)]
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hl : ∑ i : Fin (m + 1), w i * (p.coeff d * lam i ^ d) =
        p.coeff d * ∑ i : Fin (m + 1), w i * lam i ^ d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hr : ∑ i : Fin (m + 1), v i * (p.coeff d * mu i ^ d) =
        p.coeff d * ∑ i : Fin (m + 1), v i * mu i ^ d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hl, hr, hmom d hd_le]
  have hsub : Finset.univ.image lam ⊆ Finset.univ.image mu := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    let p : ℝ[X] := (∏ j : Fin (m + 1), (X - C (mu j))) *
      (∏ j ∈ Finset.univ.erase r, (X - C (lam j)))
    have hdeg1 : (∏ j : Fin (m + 1), (X - C (mu j))).natDegree ≤ m + 1 := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    have hdeg2 : (∏ j ∈ Finset.univ.erase r, (X - C (lam j))).natDegree ≤ m := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    have hdeg : p.natDegree ≤ 2 * m + 1 :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have hrhs : ∑ i : Fin (m + 1), v i * p.eval (mu i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : p.eval (mu i) = 0 := by
        simp only [p, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul]
      rw [h0, mul_zero]
    have hlhs : ∑ i : Fin (m + 1), w i * p.eval (lam i) = w r * p.eval (lam r) := by
      refine Finset.sum_eq_single r (fun i _ hir ↦ ?_) (by simp)
      have h0 : p.eval (lam i) = 0 := by
        simp only [p, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩) (sub_self _),
          mul_zero]
      rw [h0, mul_zero]
    have hwr : 0 < w r := fullWeights_pos hus.2 r
    have hpr : p.eval (lam r) = 0 := by
      have h := hpoly p hdeg; rw [hlhs, hrhs] at h
      exact (mul_eq_zero.mp h).resolve_left hwr.ne'
    simp only [p, eval_mul, eval_prod, eval_sub, eval_X, eval_C] at hpr
    have hlam_ne : ∏ j ∈ Finset.univ.erase r, (lam r - lam j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (hus.1.injective.ne (Finset.mem_erase.mp hj).1.symm)
    have hmu0 : ∏ j : Fin (m + 1), (lam r - mu j) = 0 := (mul_eq_zero.mp hpr).resolve_right hlam_ne
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hmu0
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (sub_eq_zero.mp hj).symm⟩
  have himg : Finset.univ.image lam = Finset.univ.image mu := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hus.1.injective,
      Finset.card_image_of_injective _ hu's.1.injective]
  have hlam_eq : lam = mu := strictAnti_eq_of_image_eq hus.1 hu's.1 himg
  have hdiff : ∀ k : Fin (m + 1), ∑ i : Fin (m + 1), (w i - v i) * lam i ^ k.val = 0 := fun k ↦ by
    have hm := hmom k.val (by omega)
    rw [hlam_eq] at hm ⊢
    simp_rw [sub_mul, Finset.sum_sub_distrib, hm, sub_self]
  have hwv : (fun i ↦ w i - v i) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hus.1.injective hdiff
  have hw_eq : w' = v' := by
    ext j
    have hj := congrFun hwv j.castSucc
    simp only [w, v, fullWeights_castSucc, Pi.zero_apply, sub_eq_zero] at hj
    exact hj
  exact (packSpec m).symm.injective (Prod.ext hlam_eq hw_eq)

/-- Confluent Vandermonde deformation matrix `C_t` of size `(2m + 2) × (2m + 2)`. -/
private def confluentMat (m : ℕ) (lam : Fin (m + 1) → ℝ) (t : ℝ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
  Matrix.of fun r c ↦
    if h : c.val < m + 1 then
      ∑ s ∈ Finset.range r.val, (lam ⟨c.val, h⟩ + t) ^ s * (lam ⟨c.val, h⟩) ^ (r.val - 1 - s)
    else
      (lam ⟨c.val - (m + 1), by omega⟩) ^ r.val

private lemma geom_sum_shift (x t : ℝ) :
    ∀ r : ℕ, t * ∑ s ∈ Finset.range r, (x + t) ^ s * x ^ (r - 1 - s) = (x + t) ^ r - x ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add]
    simp only [Nat.add_sub_cancel]
    have hstep : ∀ s ∈ Finset.range r, (x + t) ^ s * x ^ (r - s) =
        ((x + t) ^ s * x ^ (r - 1 - s)) * x := by
      intro s hs
      have hsr : s < r := Finset.mem_range.mp hs
      rw [mul_assoc, ← pow_succ, show r - 1 - s + 1 = r - s by omega]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← mul_assoc, ih]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring

private lemma confluentMat_zero_apply (m : ℕ) (lam : Fin (m + 1) → ℝ) (r c : Fin (2 * m + 2)) :
    confluentMat m lam 0 r c =
      if h : c.val < m + 1 then (r.val : ℝ) * (lam ⟨c.val, h⟩) ^ (r.val - 1)
      else (lam ⟨c.val - (m + 1), by omega⟩) ^ r.val := by
  simp only [confluentMat, of_apply, add_zero]
  split_ifs with h
  · have hterm : ∀ s ∈ Finset.range r.val,
        lam ⟨c.val, h⟩ ^ s * lam ⟨c.val, h⟩ ^ (r.val - 1 - s) = lam ⟨c.val, h⟩ ^ (r.val - 1) := by
      intro s hs
      have hsr : s < r.val := Finset.mem_range.mp hs
      rw [← pow_add, show s + (r.val - 1 - s) = r.val - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rfl

private lemma det_confluentMat_of_ne_zero (m : ℕ) (lam : Fin (m + 1) → ℝ) {t : ℝ} (ht : t ≠ 0) :
    (confluentMat m lam t).det =
      (-1 : ℝ) ^ (m + 1) * (Matrix.vandermonde lam).det ^ 2 *
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2),
          (lam p.2 - lam p.1 - t) := by
  let x : Fin (2 * m + 2) → ℝ := fun c ↦
    if h : c.val < m + 1 then lam ⟨c.val, h⟩ + t else lam ⟨c.val - (m + 1), by omega⟩
  let V : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ := (Matrix.vandermonde x)ᵀ
  let E : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
    Matrix.of fun r c ↦
      if r = c then 1 else if c.val < m + 1 ∧ r.val = c.val + (m + 1) then -1 else 0
  have hE_low : E.IsLowerTriangular := by
    intro r c hrc
    have hne : r ≠ c := ne_of_lt hrc
    have hlt : r.val < c.val := hrc
    simp only [E, of_apply, hne, ↓reduceIte]
    rw [ite_eq_right]; omega
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_low]
    exact Finset.prod_eq_one fun i _ ↦ by simp [E]
  let D : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
    Matrix.diagonal fun c ↦ if c.val < m + 1 then t else 1
  have hVE : V * E = confluentMat m lam t * D := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal]
    by_cases hc : c.val < m + 1
    · let c' : Fin (2 * m + 2) := ⟨c.val + (m + 1), by omega⟩
      have hcc' : c' ≠ c := by intro h; have := congrArg Fin.val h; dsimp [c'] at this; omega
      have hsum : ∑ k : Fin (2 * m + 2), V r k * E k c = V r c - V r c' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hcc', Finset.mem_univ c'⟩),
          Finset.sum_eq_zero]
        · have hEcc : E c c = 1 := by simp [E]
          have hEc'c : E c' c = -1 := by
            simp only [E, of_apply, hcc', ↓reduceIte, hc, true_and]
            exact ite_eq_left rfl
          rw [hEcc, hEc'c]; ring
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hne2 : ¬ (c.val < m + 1 ∧ k.val = c.val + (m + 1)) := by
            rintro ⟨_, h⟩; apply hk.1; exact Fin.ext h
          have hEkc : E k c = 0 := by simp only [E, of_apply, hk.2, hne2, ↓reduceIte]
          rw [hEkc, mul_zero]
      rw [hsum]
      simp only [V, transpose_apply, vandermonde_apply, x, hc, ↓reduceDIte, ↓reduceIte, c',
        show ¬ (c.val + (m + 1) < m + 1) by omega, Nat.add_sub_cancel, confluentMat, of_apply]
      rw [mul_comm _ t, geom_sum_shift]
    · have hsum : ∑ k : Fin (2 * m + 2), V r k * E k c = V r c := by
        rw [Finset.sum_eq_single c]
        · simp [E]
        · intro k _ hkc
          have hEkc : E k c = 0 := by simp only [E, of_apply, hkc, hc, false_and, ↓reduceIte]
          rw [hEkc, mul_zero]
        · simp
      rw [hsum]
      simp only [V, transpose_apply, vandermonde_apply, x, hc, ↓reduceDIte, ↓reduceIte,
        confluentMat, of_apply, mul_one]
  have hD_det : D.det = t ^ (m + 1) := by
    rw [Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun c : Fin (2 * m + 2) ↦ c.val < m + 1)]
    have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin (2 * m + 2) ↦ c.val < m + 1),
        (if c.val < m + 1 then t else 1) = t ^ (m + 1) := by
      have hcongr : ∀ c ∈ Finset.univ.filter (fun c : Fin (2 * m + 2) ↦ c.val < m + 1),
          (if c.val < m + 1 then t else 1) = t := fun c hc ↦ ite_eq_left (Finset.mem_filter.mp hc).2
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      congr 1
      let g : Fin (m + 1) → Fin (2 * m + 2) := fun i ↦ ⟨i.val, by omega⟩
      have hginj : Function.Injective g :=
        fun a b h ↦ Fin.ext (congrArg (Fin.val (n := 2 * m + 2)) h)
      have hbij : Finset.univ.filter (fun c : Fin (2 * m + 2) ↦ c.val < m + 1) =
          Finset.univ.image g := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        exact ⟨fun h ↦ ⟨⟨c.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by subst hi; exact i.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin (2 * m + 2) ↦ ¬ c.val < m + 1),
        (if c.val < m + 1 then t else 1) = 1 :=
      Finset.prod_eq_one fun c hc ↦ ite_eq_right (Finset.mem_filter.mp hc).2
    rw [h1, h2, mul_one]
  have hdet_mul : V.det = (confluentMat m lam t).det * t ^ (m + 1) := by
    have h := congrArg Matrix.det hVE
    rw [Matrix.det_mul, hE_det, mul_one, Matrix.det_mul, hD_det] at h
    exact h
  have hV_det : V.det =
      (-1 : ℝ) ^ (m + 1) * t ^ (m + 1) * (Matrix.vandermonde lam).det ^ 2 *
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2),
          (lam p.2 - lam p.1 - t) := by
    rw [show V.det = (Matrix.vandermonde x).det from Matrix.det_transpose _,
      Matrix.det_vandermonde]
    let embL : Fin (m + 1) ↪ Fin (2 * m + 2) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 2 * m + 2)) h)⟩
    let embR : Fin (m + 1) ↪ Fin (2 * m + 2) :=
      ⟨fun i ↦ ⟨i.val + (m + 1), by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congrArg (Fin.val (n := 2 * m + 2)) h; dsimp at this; omega)⟩
    have hembL (i : Fin (m + 1)) : (embL i).val = i.val := rfl
    have hembR (i : Fin (m + 1)) : (embR i).val = i.val + (m + 1) := rfl
    have hxL (i : Fin (m + 1)) : x (embL i) = lam i + t := by
      simp only [x, hembL, i.isLt, ↓reduceDIte]
    have hxR (i : Fin (m + 1)) : x (embR i) = lam i := by
      have hnot : ¬ (embR i).val < m + 1 := by rw [hembR]; omega
      simp only [x, hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; rw [hembR]; omega
    have hpart : (Finset.univ : Finset (Fin (2 * m + 2))) =
        Finset.univ.map embL ∪ Finset.univ.map embR := by
      ext c; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      by_cases h : c.val < m + 1
      · exact Or.inl ⟨⟨c.val, h⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨c.val - (m + 1), by omega⟩, Fin.ext (by rw [hembR]; dsimp; omega)⟩
    have hdisj : Disjoint (Finset.univ.map embL) (Finset.univ.map embR) := by
      rw [Finset.disjoint_left]
      intro c hL hR
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hL
      obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hR
      have := congrArg Fin.val hj; rw [hembL, hembR] at this; omega
    rw [hpart, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    have hright : ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi (embR i), (x j - x (embR i)) =
        (Matrix.vandermonde lam).det := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hIoi : Finset.Ioi (embR i) = (Finset.Ioi i).map embR := by
        ext c; simp only [Finset.mem_Ioi, Finset.mem_map, Fin.lt_def, hembR]
        constructor
        · intro hc
          exact ⟨⟨c.val - (m +
              1), by omega⟩, by dsimp; omega, Fin.ext (by rw [hembR]; dsimp; omega)⟩
        · rintro ⟨j, hj, rfl⟩; rw [hembR]; omega
      rw [hIoi, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [hxR, hxR]
    have hleft : ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi (embL i), (x j - x (embL i)) =
        (Matrix.vandermonde lam).det *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (lam j - lam i - t) := by
      have hsplit (i : Fin (m + 1)) :
          ∏ j ∈ Finset.Ioi (embL i), (x j - x (embL i)) =
            (∏ j ∈ Finset.Ioi i, (lam j - lam i)) * ∏ j : Fin (m + 1), (lam j - lam i - t) := by
        have hIoi : Finset.Ioi (embL i) = (Finset.Ioi i).map embL ∪ Finset.univ.map embR := by
          ext c
          simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
            Fin.lt_def, hembL]
          constructor
          · intro hc
            by_cases h : c.val < m + 1
            · exact Or.inl ⟨⟨c.val, h⟩, hc, Fin.ext rfl⟩
            · exact Or.inr ⟨⟨c.val - (m + 1), by omega⟩, Fin.ext (by rw [hembR]; dsimp; omega)⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨j, rfl⟩)
            · rw [hembL]; exact hj
            · rw [hembR]; omega
        have hd : Disjoint ((Finset.Ioi i).map embL) (Finset.univ.map embR) :=
          Disjoint.mono_left (Finset.map_subset_map.mpr (Finset.subset_univ _)) hdisj
        rw [hIoi, Finset.prod_union hd, Finset.prod_map, Finset.prod_map]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ by rw [hxL, hxL]; ring
        · refine Finset.prod_congr rfl fun j _ ↦ by rw [hxR, hxL]; ring
      simp_rw [hsplit, Finset.prod_mul_distrib, Matrix.det_vandermonde]
    rw [hleft, hright]
    have hcross : ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (lam j - lam i - t) =
        (-1 : ℝ) ^ (m + 1) * t ^ (m + 1) *
          ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2),
            (lam p.2 - lam p.1 - t) := by
      rw [← Finset.prod_product',
        ← Finset.prod_filter_mul_prod_filter_not (Finset.univ ×ˢ Finset.univ)
          (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2)]
      have hdiag : ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2), (lam p.2 - lam p.1 - t) =
          (-1 : ℝ) ^ (m + 1) * t ^ (m + 1) := by
        have hbij : (Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2) =
            Finset.univ.image (fun i : Fin (m + 1) ↦ (i, i)) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_self, true_and, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun h ↦ ⟨a, rfl, h⟩, by rintro ⟨i, rfl, rfl⟩; rfl⟩
        rw [hbij, Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
        simp only [sub_self, zero_sub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← mul_pow, neg_one_mul]
      rw [hdiag]
    rw [hcross]; ring
  have htpow : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ht
  refine mul_right_cancel₀ htpow ?_
  rw [← hdet_mul, hV_det]; ring

private lemma abs_det_confluentMat_zero (m : ℕ) (lam : Fin (m + 1) → ℝ) :
    |(confluentMat m lam 0).det| = (tmVdmProd lam) ^ 4 := by
  let lhs : ℝ → ℝ := fun t ↦ (confluentMat m lam t).det
  let rhs : ℝ → ℝ := fun t ↦
    (-1 : ℝ) ^ (m + 1) * (Matrix.vandermonde lam).det ^ 2 *
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2),
        (lam p.2 - lam p.1 - t)
  have hcont_l : Continuous lhs := by
    refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
    simp only [confluentMat, of_apply]
    split_ifs <;> fun_prop
  have hcont_r : Continuous rhs := by
    unfold rhs
    fun_prop
  have heq_ne : ∀ t ∈ ({(0 : ℝ)}ᶜ : Set ℝ), lhs t = rhs t := fun t ht ↦
    det_confluentMat_of_ne_zero m lam ht
  have h0 : lhs 0 = rhs 0 := by
    have ht1 : Tendsto lhs (𝓝[≠] 0) (𝓝 (lhs 0)) :=
      hcont_l.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto rhs (𝓝[≠] 0) (𝓝 (rhs 0)) :=
      hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2' : Tendsto lhs (𝓝[≠] 0) (𝓝 (rhs 0)) :=
      ht2.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (heq_ne t ht).symm)
    exact tendsto_nhds_unique ht1 ht2'
  have hcross0 : |∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2), (lam p.2 - lam p.1 - 0)| =
      (tmVdmProd lam) ^ 2 := by
    simp only [sub_zero]
    let offDiag := (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2)
    rw [← Finset.prod_filter_mul_prod_filter_not offDiag
      (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2)]
    have hlt : ∏ p ∈ offDiag.filter (fun p ↦ p.1 < p.2), (lam p.2 - lam p.1) =
        (Matrix.vandermonde lam).det := by
      rw [Matrix.det_vandermonde, Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_sigma, Finset.mem_Ioi] at hp ⊢; exact hp.2
      · intro a _ b _ h; cases a; cases b; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hij
        exact ⟨(i, j), by simp [offDiag, hij, ne_of_lt hij], rfl⟩
      · intro _ _; rfl
    have hgt : ∏ p ∈ offDiag.filter (fun p ↦ ¬ p.1 < p.2), (lam p.2 - lam p.1) =
        tmVdmProd lam := by
      rw [vandermondeProd_eq_prod_Ioi, Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_sigma, Finset.mem_Ioi] at hp ⊢
        exact lt_of_le_of_ne (le_of_not_gt hp.2) hp.1.symm
      · intro a _ b _ h; cases a; cases b; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hij
        refine ⟨(j, i), ?_, rfl⟩
        simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨ne_of_gt hij, not_lt_of_gt hij⟩
      · intro _ _; rfl
    rw [hlt, hgt, abs_mul, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs,
      ← vandermondeProd_sq_eq_det_vandermonde_sq, ← Real.sqrt_mul (sq_nonneg _), ← sq,
      Real.sqrt_sq (sq_nonneg _)]
  change |lhs 0| = _
  rw [h0]
  simp only [rhs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hcross0, sq_abs,
    ← vandermondeProd_sq_eq_det_vandermonde_sq]
  ring

/-- **Exact Jacobian determinant of `specMomentMap m`**: on `specDomain m`,
`|(fderiv ℝ (specMomentMap m) u).det| = (∏ i, fullWeights w' i) * (tmVdmProd λ) ^ 4`. -/
theorem abs_det_fderiv_specMomentMap (m : ℕ) {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
    |(fderiv ℝ (specMomentMap m) u).det| =
      (∏ i : Fin (m + 1), fullWeights ((packSpec m).symm u).2 i) *
        (tmVdmProd ((packSpec m).symm u).1) ^ 4 := by
  let lam := ((packSpec m).symm u).1
  let w' := ((packSpec m).symm u).2
  let w := fullWeights w'
  let J := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (2 * m + 1)))
    (Pi.basisFun ℝ (Fin (2 * m + 1))) (fderiv ℝ (specMomentMap m) u).toLinearMap
  have hJ_apply (p q : Fin (2 * m + 1)) :
      J p q = deriv (fun t : ℝ ↦ specMomentMap m (Function.update u q t) p) (u q) :=
    toMatrix_fderiv_pi_apply (differentiable_specMomentMap m u) p q
  have hJ_lam (k : Fin (2 * m + 1)) (i : Fin (m + 1)) :
      J k ⟨i.val, by omega⟩ = w i * (k.val + 1 : ℝ) * lam i ^ k.val := by
    rw [hJ_apply]
    let q : Fin (2 * m + 1) := ⟨i.val, by omega⟩
    have hd : HasDerivAt (fun t : ℝ ↦ specMomentMap m (Function.update u q t) k)
        (w i * ((k.val + 1 : ℕ) : ℝ) * lam i ^ k.val) (u q) := by
      have hfun : (fun t : ℝ ↦ specMomentMap m (Function.update u q t) k) =
          fun t ↦ ∑ r : Fin (m + 1), w r * (if r = i then t else lam r) ^ (k.val + 1) := by
        funext t
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hwr : fullWeights ((packSpec m).symm (Function.update u q t)).2 r = w r := by
          have hw' : ((packSpec m).symm (Function.update u q t)).2 = w' := by
            ext j
            have hne : (⟨m + 1 + j.val, by omega⟩ : Fin (2 * m + 1)) ≠ q := by
              intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
            simp [w', Function.update_of_ne hne]
          simp [w, hw']
        have hlamr : ((packSpec m).symm (Function.update u q t)).1 r =
            if r = i then t else lam r := by
          simp only [packSpec_symm_fst]
          by_cases hri : r = i
          · subst hri; simp [q]
          · have hne : (⟨r.val, by omega⟩ : Fin (2 * m + 1)) ≠ q := by
              intro h; apply hri; exact Fin.ext (congrArg (Fin.val (n := 2 * m + 1)) h)
            simp [hri, lam, Function.update_of_ne hne]
        rw [hwr, hlamr]
      rw [hfun]
      have hterm (r : Fin (m + 1)) :
          HasDerivAt (fun t : ℝ ↦ w r * (if r = i then t else lam r) ^ (k.val + 1))
            (if r = i then w i * ((k.val + 1 : ℕ) : ℝ) * lam i ^ k.val else 0) (u q) := by
        by_cases hri : r = i
        · subst hri
          simp only [↓reduceIte]
          have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (k.val + 1))
              (((k.val + 1 : ℕ) : ℝ) * (u q) ^ k.val) (u q) := by
            simpa using hasDerivAt_pow (k.val + 1) (u q)
          simpa [lam, q, mul_assoc] using hpow.const_mul (w r)
        · simp only [hri, ↓reduceIte]; exact hasDerivAt_const _ _
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r
    simpa [Nat.cast_add, Nat.cast_one] using hd.deriv
  have hJ_w (k : Fin (2 * m + 1)) (j : Fin m) :
      J k ⟨m + 1 + j.val, by omega⟩ =
          lam j.castSucc ^ (k.val + 1) - lam (Fin.last m) ^ (k.val + 1) := by
    rw [hJ_apply]
    let q : Fin (2 * m + 1) := ⟨m + 1 + j.val, by omega⟩
    have hfun : (fun t : ℝ ↦ specMomentMap m (Function.update u q t) k) =
        fun t ↦ ∑ r : Fin (m + 1),
          fullWeights (Function.update w' j t) r * lam r ^ (k.val + 1) := by
      funext t
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hlamr : ((packSpec m).symm (Function.update u q t)).1 r = lam r := by
        have hne : (⟨r.val, by omega⟩ : Fin (2 * m + 1)) ≠ q := by
          intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
        simp [lam, Function.update_of_ne hne]
      have hw' : ((packSpec m).symm (Function.update u q t)).2 = Function.update w' j t := by
        ext l
        by_cases hlj : l = j
        · subst hlj; simp [q]
        · have hne : (⟨m + 1 + l.val, by omega⟩ : Fin (2 * m + 1)) ≠ q := by
            intro h; apply hlj
            exact Fin.ext (by have := congrArg Fin.val h; dsimp [q] at this; omega)
          simp [w', hlj, Function.update_of_ne hne]
      rw [hlamr, hw']
    rw [hfun]
    have hsplit (t : ℝ) :
        ∑ r : Fin (m + 1), fullWeights (Function.update w' j t) r * lam r ^ (k.val + 1) =
          (∑ l : Fin m, Function.update w' j t l * lam l.castSucc ^ (k.val + 1)) +
          (1 - ∑ l : Fin m, Function.update w' j t l) * lam (Fin.last m) ^ (k.val + 1) := by
      rw [Fin.sum_univ_castSucc]; simp
    simp_rw [hsplit]
    have hsum1 :
        HasDerivAt (fun t : ℝ ↦ ∑ l : Fin m, Function.update w' j t l * lam l.castSucc ^
            (k.val + 1))
          (lam j.castSucc ^ (k.val + 1)) (u q) := by
      have hterm (l : Fin m) :
          HasDerivAt (fun t : ℝ ↦ Function.update w' j t l * lam l.castSucc ^ (k.val + 1))
            (if l = j then lam j.castSucc ^ (k.val + 1) else 0) (u q) := by
        by_cases hlj : l = j
        · subst hlj; simpa using (hasDerivAt_id' (u q)).mul_const (lam l.castSucc ^ (k.val + 1))
        · simp [hlj, hasDerivAt_const]
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm l
    have hsum2 : HasDerivAt (fun t : ℝ ↦ ∑ l : Fin m, Function.update w' j t l) 1 (u q) := by
      have hterm (l : Fin m) : HasDerivAt (fun t : ℝ ↦ Function.update w' j t l)
          (if l = j then 1 else 0) (u q) := by
        by_cases hlj : l = j
        · subst hlj; simpa using hasDerivAt_id' (u q)
        · simp [hlj, hasDerivAt_const]
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm l
    have htot := hsum1.fun_add ((hsum2.const_sub 1).mul_const (lam (Fin.last m) ^ (k.val + 1)))
    simpa [q, sub_eq_add_neg, neg_one_mul] using htot.deriv
  -- Lift `J` to `(2m + 2) × (2m + 2)` via `confluentMat m lam 0 * D_w * U`.
  let Dw : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
    Matrix.diagonal fun c ↦ if h : c.val < m + 1 then w ⟨c.val, h⟩ else 1
  let U : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
    Matrix.of fun r c ↦
      if r = c then 1
      else if r = Fin.last (2 * m + 1) ∧ m + 1 ≤ c.val ∧ c.val < 2 * m + 1 then -1
      else 0
  have hU_low : U.IsLowerTriangular := by
    intro r c hrc
    have hne : r ≠ c := ne_of_lt hrc
    have hlast : r ≠ Fin.last (2 * m + 1) := fun h ↦ by
      have hlt : r.val < c.val := hrc
      rw [h] at hlt; simp at hlt; omega
    simp [U, hne, hlast]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_low]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  have hDw_det : Dw.det = ∏ i : Fin (m + 1), w i := by
    rw [Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun c : Fin (2 * m + 2) ↦ c.val < m + 1)]
    have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin (2 * m + 2) ↦ c.val < m + 1),
        (if h : c.val < m + 1 then w ⟨c.val, h⟩ else 1) = ∏ i : Fin (m + 1), w i := by
      refine Finset.prod_bij (fun c hc ↦ ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := m + 1)) h))
        (fun i _ ↦ ⟨⟨i.val, by omega⟩,
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt), Fin.ext rfl⟩)
        (fun c hc ↦ by simp only [(Finset.mem_filter.mp hc).2, ↓reduceDIte])
    have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin (2 * m + 2) ↦ ¬ c.val < m + 1),
        (if h : c.val < m + 1 then w ⟨c.val, h⟩ else 1) = 1 :=
      Finset.prod_eq_one fun c hc ↦ dite_eq_right (Finset.mem_filter.mp hc).2
    rw [h1, h2, mul_one]
  let M := confluentMat m lam 0 * Dw * U
  have hM_row0 (c : Fin (2 * m + 2)) :
      M 0 c = if c = Fin.last (2 * m + 1) then 1 else 0 := by
    have hCD (k : Fin (2 * m + 2)) :
        (confluentMat m lam 0 * Dw) 0 k = if k.val < m + 1 then 0 else 1 := by
      simp only [Dw, Matrix.mul_diagonal, confluentMat_zero_apply, Fin.val_zero, Nat.cast_zero,
        zero_mul, pow_zero]
      by_cases hk : k.val < m + 1 <;> simp [hk]
    have hM0 : M 0 c = ∑ k : Fin (2 * m + 2), (if k.val < m + 1 then 0 else 1) * U k c := by
      simp only [M, Matrix.mul_apply, hCD]
    rw [hM0]
    by_cases hc : c = Fin.last (2 * m + 1)
    · subst hc
      rw [ite_eq_left rfl, Finset.sum_eq_single (Fin.last (2 * m + 1))]
      · have hnot : ¬ (Fin.last (2 * m + 1)).val < m + 1 := by simp; omega
        simp only [hnot, ↓reduceIte, one_mul, U, of_apply]
      · intro k _ hk
        have hUk : U k (Fin.last (2 * m + 1)) = 0 := by
          simp only [U, of_apply, hk, ↓reduceIte, Fin.val_last, lt_irrefl, and_false]
        rw [hUk, mul_zero]
      · simp
    · rw [ite_eq_right hc]
      by_cases hleft : c.val < m + 1
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkc : k = c
        · subst hkc; simp only [hleft, ↓reduceIte, zero_mul]
        · have hcond : ¬ (k = Fin.last (2 * m + 1) ∧ m + 1 ≤ c.val ∧ c.val < 2 * m + 1) := by omega
          have hUk : U k c = 0 := by simp only [U, of_apply, hkc, hcond, ↓reduceIte]
          rw [hUk, mul_zero]
      · have hclt : c.val < 2 * m + 1 := by
          have : c.val ≠ 2 * m + 1 := fun h ↦ hc (Fin.ext h)
          omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hc, Finset.mem_univ _⟩),
          Finset.sum_eq_zero]
        · have hnotL : ¬ (Fin.last (2 * m + 1)).val < m + 1 := by simp; omega
          have hUcc : U c c = 1 := by simp [U]
          have hULc : U (Fin.last (2 * m + 1)) c = -1 := by
            simp only [U, of_apply, Ne.symm hc, ↓reduceIte, le_of_not_gt hleft, hclt, and_self]
          simp only [hleft, hnotL, ↓reduceIte, hUcc, hULc]; ring
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hUk : U k c = 0 := by simp only [U, of_apply, hk.1, hk.2, false_and, ↓reduceIte]
          rw [hUk, mul_zero]
  have hM_sub : M.submatrix Fin.succ (Fin.last (2 * m + 1)).succAbove = J := by
    ext k c
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    have hMkc : M k.succ c.castSucc =
        if h : c.val < m + 1 then w ⟨c.val, h⟩ * (k.val + 1 : ℝ) * lam ⟨c.val, h⟩ ^ k.val
        else lam ⟨c.val - (m + 1), by omega⟩ ^ (k.val + 1) - lam (Fin.last m) ^ (k.val + 1) := by
      have hCD (r : Fin (2 * m + 2)) :
          (confluentMat m lam 0 * Dw) k.succ r =
            if h : r.val < m + 1 then ((k.val + 1 : ℝ) * lam ⟨r.val, h⟩ ^ k.val) * w ⟨r.val, h⟩
            else lam ⟨r.val - (m + 1), by omega⟩ ^ (k.val + 1) := by
        simp only [Dw, Matrix.mul_diagonal, confluentMat_zero_apply]
        split_ifs with hr
        · simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        · simp only [Fin.val_succ, mul_one]
      have hMs : M k.succ c.castSucc =
          ∑ r : Fin (2 * m + 2), (confluentMat m lam 0 * Dw) k.succ r * U r c.castSucc :=
        Matrix.mul_apply
      rw [hMs]
      by_cases hleft : c.val < m + 1
      · rw [Finset.sum_eq_single c.castSucc]
        · have hUcc : U c.castSucc c.castSucc = 1 := by simp [U]
          rw [hCD, hUcc, mul_one, dite_eq_left (by simpa using hleft), dite_eq_left hleft]
          simp only [Fin.val_castSucc]; ring
        · intro r _ hrc
          have hcond : ¬ (r = Fin.last (2 * m + 1) ∧ m + 1 ≤ c.castSucc.val ∧
              c.castSucc.val < 2 * m + 1) := by simp; omega
          have hUr : U r c.castSucc = 0 := by simp only [U, of_apply, hrc, hcond, ↓reduceIte]
          rw [hUr, mul_zero]
        · simp
      · have hne_last : c.castSucc ≠ Fin.last (2 * m + 1) := Fin.castSucc_ne_last c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.castSucc),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_last.symm, Finset.mem_univ _⟩),
          Finset.sum_eq_zero]
        · have hlast_idx : (⟨(Fin.last (2 * m + 1)).val - (m + 1), by simp; omega⟩ : Fin (m + 1)) =
              Fin.last m := Fin.ext (by simp; omega)
          have hnotL : ¬ (Fin.last (2 * m + 1)).val < m + 1 := by simp; omega
          have hnotc : ¬ c.castSucc.val < m + 1 := by simpa using hleft
          have hUcc : U c.castSucc c.castSucc = 1 := by simp [U]
          have hULc : U (Fin.last (2 * m + 1)) c.castSucc = -1 := by
            simp only [U, of_apply, hne_last.symm, ↓reduceIte, Fin.val_castSucc,
              le_of_not_gt hleft, c.isLt, and_self]
          rw [hCD, hCD, dite_eq_right hnotc, dite_eq_right hnotL, dite_eq_right hleft,
            hUcc, hULc, hlast_idx]
          simp only [Fin.val_castSucc]; ring
        · intro r hr
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
          have hUr : U r c.castSucc = 0 := by
            simp only [U, of_apply, hr.1, hr.2, false_and, ↓reduceIte]
          rw [hUr, mul_zero]
    rw [hMkc]
    by_cases hleft : c.val < m + 1
    · rw [dite_eq_left hleft]
      have hce : c = ⟨(⟨c.val, hleft⟩ : Fin (m + 1)).val, by omega⟩ := Fin.ext rfl
      conv_rhs => rw [hce]
      exact (hJ_lam k ⟨c.val, hleft⟩).symm
    · rw [dite_eq_right hleft]
      let j : Fin m := ⟨c.val - (m + 1), by omega⟩
      have hce : c = ⟨m + 1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      conv_rhs => rw [hce]
      rw [hJ_w k j]
      rfl
  have hM_det : M.det = (-1 : ℝ) ^ (2 * m + 1) * J.det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (Fin.last (2 * m + 1))]
    · rw [hM_row0 (Fin.last (2 * m + 1)), ite_eq_left rfl, mul_one, hM_sub]; simp
    · intro c _ hc; rw [hM_row0 c, ite_eq_right hc]; simp
    · simp
  have hJ_abs : |J.det| = |(confluentMat m lam 0).det| * (∏ i : Fin (m + 1), w i) := by
    have hdetM : M.det = (confluentMat m lam 0).det * (∏ i : Fin (m + 1), w i) := by
      simp only [M, Matrix.det_mul, hDw_det, hU_det, mul_one]
    have habs : |M.det| = |J.det| := by
      rw [hM_det, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, hdetM, abs_mul,
      abs_of_pos (Finset.prod_pos fun i _ ↦ fullWeights_pos (mem_specDomain.mp hu).2 i)]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (2 * m + 1)))]
  change |J.det| = _
  rw [hJ_abs, abs_det_confluentMat_zero, mul_comm]

/-! ### Section 5: Krylov--Hankel Identity, Spectral/Cholesky Bijection, and Trace Identity -/

/-- Ordered real eigenvalues of `triMat m v` indexed by `Fin (m + 1)`. -/
def triEigenvalues (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ (isHermitian_triMat m v).eigenvalues₀
    (finCongr (Fintype.card_fin (m + 1)).symm i)

/-- Pointwise evaluation of `triEigenvalues`. -/
@[simp]
theorem triEigenvalues_apply (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (i : Fin (m + 1)) :
    triEigenvalues m v i =
      (isHermitian_triMat m v).eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm i) := by
  rfl

/-- **Forward map `triDomain m → specDomain m`**: every positive-subdiagonal tridiagonal matrix
maps to a unique `(λ, w') ∈ specDomain m` with the same moments, `λ = triEigenvalues m v`,
the Krylov--Hankel determinant identity, and the Frobenius trace-squared identity. -/
theorem exists_specDomain_of_triDomain (m : ℕ) {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ triDomain m) :
    let a := ((packTri m).symm v).1
    let b := ((packTri m).symm v).2
    let lam := triEigenvalues m v
    ∃ w' : Fin m → ℝ,
      packSpec m (lam, w') ∈ specDomain m ∧
      specMomentMap m (packSpec m (lam, w')) = triMomentMap m v ∧
      (∏ j : Fin m, b j ^ (2 * (m - j.val))) =
        (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2 ∧
      (∑ i : Fin (m + 1), a i ^ 2 + 2 * ∑ j : Fin m, b j ^ 2) =
        ∑ r : Fin (m + 1), lam r ^ 2 := by
  intro a b lam
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := triMat m v
  have hT : T.IsHermitian := isHermitian_triMat m v
  let e_ev : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
    Fintype.equivOfCardEq (by simp)
  let e_fin : Fin (m + 1) ≃ Fin (Fintype.card (Fin (m + 1))) :=
    finCongr (Fintype.card_fin (m + 1)).symm
  let perm : Fin (m + 1) ≃ Fin (m + 1) := e_fin.trans e_ev
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U.submatrix id perm
  have hU_mul : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hQ_mul : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Q, transpose_apply, submatrix_apply, id_eq]
    rw [perm.sum_comp (fun r ↦ U i r * U j r)]
    simpa [Matrix.mul_apply] using congrFun (congrFun hU_mul i) j
  have hQ_mul' : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Q, transpose_apply, submatrix_apply, id_eq]
    have h := congrFun (congrFun hU_mul' (perm i)) (perm j)
    simpa [Matrix.mul_apply, Matrix.one_apply, perm.injective.eq_iff] using h
  have hlam_eq (r : Fin (m + 1)) : hT.eigenvalues (perm r) = lam r := by
    simp [Matrix.IsHermitian.eigenvalues, perm, lam, e_ev, e_fin, T]
  have hT_spec : T = Q * Matrix.diagonal lam * Qᵀ := by
    have hs := hT.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    ext i j
    have hij := congrFun (congrFun hs i) j
    rw [Matrix.mul_apply] at hij ⊢
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_apply, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq] at hij ⊢
    rw [hij, ← perm.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Q, submatrix_apply, id_eq, hlam_eq r]; rfl
  have hT_pow (k : ℕ) : T ^ k = Q * Matrix.diagonal (fun r ↦ lam r ^ k) * Qᵀ := by
    induction k with
    | zero => simp [hQ_mul]
    | succ k ih =>
      rw [pow_succ, ih, hT_spec]
      calc Q * Matrix.diagonal (fun r ↦ lam r ^ k) * Qᵀ * (Q * Matrix.diagonal lam * Qᵀ)
          = Q * Matrix.diagonal (fun r ↦ lam r ^ k) * (Qᵀ * Q) * Matrix.diagonal lam * Qᵀ := by
              simp [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal (fun r ↦ lam r ^ k) * Matrix.diagonal lam) * Qᵀ := by
              rw [hQ_mul', Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal (fun r ↦ lam r ^ (k + 1)) * Qᵀ := by
              have hdiag : (fun r ↦ lam r ^ k * lam r) = fun r ↦ lam r ^ (k + 1) :=
                funext fun r ↦ (pow_succ (lam r) k).symm
              rw [Matrix.diagonal_mul_diagonal, hdiag]
  let q : Fin (m + 1) → ℝ := fun r ↦ Q 0 r
  let w : Fin (m + 1) → ℝ := fun r ↦ q r ^ 2
  have hw_sum : ∑ r : Fin (m + 1), w r = 1 := by
    have h00 := congrFun (congrFun hQ_mul 0) 0
    simpa [Matrix.mul_apply, w, q, sq] using h00
  let w' : Fin m → ℝ := fun j ↦ w j.castSucc
  have hfw : fullWeights w' = w := by
    ext r
    refine Fin.lastCases ?_ (fun j ↦ by simp [w']) r
    rw [fullWeights_last]
    have hs := hw_sum
    rw [Fin.sum_univ_castSucc] at hs
    simp only [w']; linarith
  -- Krylov matrix `K i k = (T^k) i 0`.
  let K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i k ↦ (T ^ k.val) i 0
  have hT_symm (k : ℕ) : (T ^ k)ᵀ = T ^ k := by
    have hT1 : Tᵀ = T := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq
    induction k with
    | zero => simp
    | succ k ih => nth_rw 1 [pow_succ]; rw [Matrix.transpose_mul, ih, hT1, ← pow_succ']
  have hK_entry (i k : Fin (m + 1)) : K i k = (triMat m v ^ k.val) 0 i := by
    have hs := congrFun (congrFun (hT_symm k.val) 0) i
    simpa [K, T] using hs
  have hK_upper : K.IsUpperTriangular := by
    intro i k hik
    rw [hK_entry]
    exact triMat_pow_apply_eq_zero_of_lt m v (Fin.lt_def.mp hik)
  have hK_det : K.det = ∏ j : Fin m, b j ^ (m - j.val) := by
    rw [Matrix.det_of_isUpperTriangular hK_upper]
    have hdiag (i : Fin (m + 1)) :
        K i i = ∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < i.val), b l := by
      rw [hK_entry, triMat_pow_apply_diag m v i]
    simp_rw [hdiag, Finset.prod_filter]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ j.val < i.val) =
        Finset.Ioi (⟨j.val, by omega⟩ : Fin (m + 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
    rw [hfilt, Fin.card_Ioi]; dsimp
  have hK_fac : K = Q * Matrix.diagonal q * Matrix.vandermonde lam := by
    ext i k
    simp only [K, of_apply, hT_pow k.val]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.vandermonde_apply, transpose_apply, q]
    ring
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ_mul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  have hkrylov : (∏ j : Fin m, b j ^ (2 * (m - j.val))) =
      (∏ r : Fin (m + 1), w r) * (tmVdmProd lam) ^ 2 := by
    have hdet := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M.det ^ 2) hK_fac
    rw [hK_det, Matrix.det_mul, Matrix.det_mul, mul_pow, mul_pow, hQ_det_sq, one_mul,
      Matrix.det_diagonal, ← Finset.prod_pow, ← vandermondeProd_sq_eq_det_vandermonde_sq] at hdet
    rw [← Finset.prod_pow] at hdet
    convert hdet using 1
    · refine Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
  have hkrylov_pos : 0 < (∏ r : Fin (m + 1), w r) * (tmVdmProd lam) ^ 2 := by
    rw [← hkrylov]
    exact Finset.prod_pos fun j _ ↦ pow_pos (mem_triDomain.mp hv j) _
  have hw_pos : ∀ r : Fin (m + 1), 0 < w r := fun r ↦ by
    have hne : ∏ i : Fin (m + 1), w i ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hkrylov_pos; exact lt_irrefl 0 hkrylov_pos
    exact lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (Finset.prod_ne_zero_iff.mp hne r (Finset.mem_univ r)))
  have hw'_mem : w' ∈ openSimplex m := by
    refine mem_openSimplex.mpr ⟨fun j ↦ hw_pos j.castSucc, ?_⟩
    have hlast : 0 < w (Fin.last m) := hw_pos (Fin.last m)
    have hs := hw_sum
    rw [Fin.sum_univ_castSucc] at hs
    simp only [w']; linarith
  have hlam_anti : StrictAnti lam := by
    have hvand_ne : tmVdmProd lam ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hkrylov_pos
      exact lt_irrefl 0 hkrylov_pos
    have hinj : Function.Injective lam := vandermondeProd_ne_zero_iff.mp hvand_ne
    have hmono : Antitone lam := fun i j hij ↦
      hT.eigenvalues₀_antitone (show (e_fin i : Fin _).val ≤ (e_fin j : Fin _).val from hij)
    exact hmono.strictAnti_of_injective hinj
  have hmom : specMomentMap m (packSpec m (lam, w')) = triMomentMap m v := by
    ext k
    simp only [specMomentMap, triMomentMap_apply, MeasurableEquiv.symm_apply_apply, hfw]
    change ∑ i, w i * lam i ^ (k.val + 1) = (T ^ (k.val + 1)) 0 0
    rw [hT_pow (k.val + 1), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_diagonal, transpose_apply, w, q]
    ring
  have htrace : ∑ i : Fin (m + 1), a i ^ 2 + 2 * ∑ j : Fin m, b j ^ 2 =
      ∑ r : Fin (m + 1), lam r ^ 2 := by
    have htr_spec : (T ^ 2).trace = ∑ r : Fin (m + 1), lam r ^ 2 := by
      rw [hT_pow 2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ_mul', Matrix.one_mul,
        Matrix.trace_diagonal]
    have htr_entry : (T ^ 2).trace = ∑ i : Fin (m + 1), a i ^ 2 + 2 * ∑ j : Fin m, b j ^ 2 := by
      rw [sq, Matrix.trace]
      have hrow (i : Fin (m + 1)) :
          (T * T) i i = a i ^ 2 +
            (if h0 : 0 < i.val then b ⟨i.val - 1, by omega⟩ ^ 2 else 0) +
            (if hm : i.val < m then b ⟨i.val, hm⟩ ^ 2 else 0) := by
        rw [Matrix.mul_apply]
        have hsq (j : Fin (m + 1)) : T i j * T j i = T i j ^ 2 := by
          have hsym := congrFun (congrFun (hT_symm 1) i) j
          simp only [pow_one, transpose_apply] at hsym
          rw [hsym, sq]
        simp_rw [hsq]
        have hzero (j : Fin (m + 1)) (hji : j ≠ i) (h1 : i.val + 1 ≠ j.val) (h2 : j.val +
            1 ≠ i.val) :
            T i j ^ 2 = 0 := by
          have hne' : i ≠ j := hji.symm
          simp [T, triMat_apply, hne', h1, h2]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag_t : T i i ^ 2 = a i ^ 2 := by simp [T, a]
        rw [hdiag_t]
        by_cases h0 : 0 < i.val
        · have hp_mem : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr
              ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hp_mem]
          have hp_val : T i ⟨i.val - 1, by omega⟩ ^ 2 = b ⟨i.val - 1, by omega⟩ ^ 2 := by
            have hne : i ≠ ⟨i.val - 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h1 : ¬ i.val + 1 = i.val - 1 := by omega
            have h2 : (i.val - 1) + 1 = i.val := by omega
            simp [T, b, hne, h1, h2]
          by_cases hm : i.val < m
          · have hn_mem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈
                (Finset.univ.erase i).erase ⟨i.val - 1, by omega⟩ :=
              Finset.mem_erase.mpr
                ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                 Finset.mem_erase.mpr
                  ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
            rw [← Finset.add_sum_erase _ _ hn_mem, Finset.sum_eq_zero]
            · have hn_val : T i ⟨i.val + 1, by omega⟩ ^ 2 = b ⟨i.val, hm⟩ ^ 2 := by
                have hne : i ≠ ⟨i.val + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp [T, b, hne]
              simp [h0, hm, hp_val, hn_val]; ring
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              exact hzero j hj.2.2 (by intro h; apply hj.1; ext; dsimp; omega)
                (by intro h; apply hj.2.1; ext; dsimp; omega)
          · rw [Finset.sum_eq_zero]
            · simp [h0, hm, hp_val]
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              exact hzero j hj.2 (by omega) (by intro h; apply hj.1; ext; dsimp; omega)
        · by_cases hm : i.val < m
          · have hn_mem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr
                ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hn_mem, Finset.sum_eq_zero]
            · have hn_val : T i ⟨i.val + 1, by omega⟩ ^ 2 = b ⟨i.val, hm⟩ ^ 2 := by
                have hne : i ≠ ⟨i.val + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp [T, b, hne]
              simp [h0, hm, hn_val]
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              exact hzero j hj.2 (by intro h; apply hj.1; ext; dsimp; omega) (by omega)
          · rw [Finset.sum_eq_zero]
            · simp [h0, hm]
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              exact hzero j hj (by omega) (by omega)
      simp only [Matrix.diag_apply, hrow, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin (m + 1), (if h0 : 0 < i.val then b ⟨i.val - 1, by omega⟩ ^ 2 else 0) =
          ∑ j : Fin m, b j ^ 2 := by
        rw [Fin.sum_univ_succ]; simp
      have hs2 : ∑ i : Fin (m + 1), (if hm : i.val < m then b ⟨i.val, hm⟩ ^ 2 else 0) =
          ∑ j : Fin m, b j ^ 2 := by
        rw [Fin.sum_univ_castSucc]; simp
      rw [hs1, hs2]; ring
    rw [← htr_entry, htr_spec]
  exact ⟨w', mem_specDomain.mpr ⟨by simpa using hlam_anti, by simpa using hw'_mem⟩,
    hmom, hfw ▸ hkrylov, htrace⟩

/-- **Backward map `specDomain m → triDomain m`** via `TauCeti.cholesky`: every spectral
parameter tuple `(λ, w') ∈ specDomain m` is realized by a positive-subdiagonal real symmetric
tridiagonal matrix with the exact same moments. -/
theorem exists_triDomain_of_specDomain (m : ℕ) {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
    ∃ v ∈ triDomain m, triMomentMap m v = specMomentMap m u := by
  have hus := mem_specDomain.mp hu
  let lam := ((packSpec m).symm u).1
  let w' := ((packSpec m).symm u).2
  let w := fullWeights w'
  have hw_pos : ∀ i : Fin (m + 1), 0 < w i := fullWeights_pos hus.2
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Matrix.vandermonde lam
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hw_pos i)).ne')
      (Matrix.det_vandermonde_ne_zero_iff.mpr hus.1.injective)
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Aᵀ * A
  have hH_symm : H.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_self A
    simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hH_pos : H.PosDef := by
    have hvec : Function.Injective Aᵀ.vecMul :=
      Matrix.vecMul_injective_of_isUnit (by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr hA_det)
    have h := Matrix.PosDef.mul_conjTranspose_self Aᵀ hvec
    simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let L := TauCeti.cholesky ⟨⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH_symm⟩, hH_pos⟩
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := L.valᵀ
  have hR_upper : R.IsUpperTriangular := by
    intro i j hij
    exact L.property.1 hij
  have hR_diag_pos : ∀ i : Fin (m + 1), 0 < R i i := L.property.2
  have hR_det_unit : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_upper, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR_diag_pos i).ne'
  have hRR : Rᵀ * R = Aᵀ * A := by
    change (L.valᵀ)ᵀ * L.valᵀ = H
    rw [Matrix.transpose_transpose]
    exact TauCeti.cholesky_mul_transpose
      ⟨⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH_symm⟩, hH_pos⟩
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det_unit
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A * R⁻¹
  have hQ_orth : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = (R⁻¹)ᵀ * (Aᵀ * A) * R⁻¹ := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (R⁻¹)ᵀ * (Rᵀ * R) * R⁻¹ := by rw [hRR]
      _ = (R * R⁻¹)ᵀ * (R * R⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR_mul_inv]; simp
  have hQ_orth' : Q * Qᵀ = 1 := by
    have hQ_unit : IsUnit Q.det := by
      have h := congrArg Matrix.det hQ_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at h; exact zero_ne_one h
    have hQ_inv : Q⁻¹ = Qᵀ := by
      rw [← Matrix.one_mul Q⁻¹, ← hQ_orth, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ_unit,
        Matrix.mul_one]
    rw [← hQ_inv, Matrix.mul_nonsing_inv Q hQ_unit]
  have hQR : Q * R = A := by rw [Matrix.mul_assoc, hRinv_mul, Matrix.mul_one]
  -- `R⁻¹` is upper-triangular with diagonal `(R i i)⁻¹`.
  have hRinv_upper : R⁻¹.IsUpperTriangular := by
    have _ : Invertible R := (Matrix.isUnit_iff_isUnit_det R |>.mpr hR_det_unit).invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hR_upper
  have hRinv_diag (i : Fin (m + 1)) : R⁻¹ i i = (R i i)⁻¹ := by
    have h := congrFun (congrFun hRinv_mul i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at h
    · exact eq_inv_of_mul_eq_one_left h
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have h0 : R⁻¹ i k = 0 := hRinv_upper hlt
        rw [h0, zero_mul]
      · have h0 : R k i = 0 := hR_upper hgt
        rw [h0, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  -- Entry `(0, 0)` of `R` is `1`, so column `0` of `Q` is `√w`.
  have hR00 : R 0 0 = 1 := by
    have h00 := congrFun (congrFun hRR 0) 0
    have hlhs : (Rᵀ * R) 0 0 = R 0 0 ^ 2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [sq]
      · intro k _ hk0
        have h0k : (0 : Fin (m + 1)) < k := Fin.pos_of_ne_zero hk0
        simp [hR_upper h0k]
      · simp
    have hrhs : (Aᵀ * A) 0 0 = 1 := by
      rw [Matrix.mul_apply]
      have hterm (r : Fin (m + 1)) : Aᵀ 0 r * A r 0 = w r := by
        simp only [transpose_apply, A, Matrix.diagonal_mul, Matrix.vandermonde_apply, Fin.val_zero,
          pow_zero, mul_one]
        exact Real.mul_self_sqrt (hw_pos r).le
      simp_rw [hterm]; exact sum_fullWeights w'
    rw [hlhs, hrhs] at h00
    nlinarith [hR_diag_pos 0]
  have hQ_col0 (r : Fin (m + 1)) : Q r 0 = Real.sqrt (w r) := by
    simp only [Q, Matrix.mul_apply]
    rw [Finset.sum_eq_single 0]
    · simp [A, Matrix.diagonal_mul, Matrix.vandermonde_apply, hRinv_diag 0, hR00]
    · intro k _ hk0
      have h0k : (0 : Fin (m + 1)) < k := Fin.pos_of_ne_zero hk0
      simp [hRinv_upper h0k]
    · simp
  -- Define symmetric matrix `T := Qᵀ * diagonal lam * Q`.
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Qᵀ * Matrix.diagonal lam * Q
  have hT_symm : Tᵀ = T := by
    simp [T, Matrix.transpose_mul, Matrix.mul_assoc]
  -- Key shift relation: `(T * R) i j.castSucc = R i j.succ`.
  have hTR_shift (i : Fin (m + 1)) (j : Fin m) : (T * R) i j.castSucc = R i j.succ := by
    have hshift : ∀ r : Fin (m + 1), (Matrix.diagonal lam * A) r j.castSucc = A r j.succ := by
      intro r
      simp only [Matrix.diagonal_mul, A, Matrix.vandermonde_apply, Fin.val_castSucc, Fin.val_succ,
        pow_succ']
      ring
    calc (T * R) i j.castSucc
        = (Qᵀ * (Matrix.diagonal lam * A)) i j.castSucc := by
            simp only [T, Matrix.mul_assoc, hQR]
      _ = ∑ r : Fin (m + 1), Qᵀ i r * (Matrix.diagonal lam * A) r j.castSucc := by
            rw [Matrix.mul_apply]
      _ = ∑ r : Fin (m + 1), Qᵀ i r * A r j.succ := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [hshift r]
      _ = (Qᵀ * A) i j.succ := Matrix.mul_apply.symm
      _ = R i j.succ := by rw [← hQR, ← Matrix.mul_assoc, hQ_orth, Matrix.one_mul]
  -- `T` vanishes strictly below the first subdiagonal.
  have hT_zero_below (i j : Fin (m + 1)) (hij : j.val + 1 < i.val) : T i j = 0 := by
    have hjm : j.val < m := by omega
    calc T i j = ((T * R) * R⁻¹) i j := by rw [Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
      _ = ∑ k : Fin (m + 1), (T * R) i k * R⁻¹ k j := Matrix.mul_apply
      _ = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkj : j < k
        · rw [hRinv_upper hkj, mul_zero]
        · have hkm : k.val < m := by have : k.val ≤ j.val := le_of_not_gt hkj; omega
          have hke : k = (⟨k.val, hkm⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hke, hTR_shift i ⟨k.val, hkm⟩]
          have hlt : (⟨k.val, hkm⟩ : Fin m).succ < i := by
            change k.val + 1 < i.val
            have : k.val ≤ j.val := le_of_not_gt hkj; omega
          have h0 : R i (⟨k.val, hkm⟩ : Fin m).succ = 0 := hR_upper hlt
          rw [h0, zero_mul]
  -- Subdiagonal entries of `T` are `R j.succ j.succ / R j.castSucc j.castSucc > 0`.
  have hT_subdiag (j : Fin m) :
      T j.succ j.castSucc = R j.succ j.succ * (R j.castSucc j.castSucc)⁻¹ := by
    calc T j.succ j.castSucc
        = ((T * R) * R⁻¹) j.succ j.castSucc := by rw [Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
      _ = ∑ k : Fin (m + 1), (T * R) j.succ k * R⁻¹ k j.castSucc := Matrix.mul_apply
      _ = (T * R) j.succ j.castSucc * R⁻¹ j.castSucc j.castSucc := by
          refine Finset.sum_eq_single j.castSucc (fun k _ hkj ↦ ?_)
            (fun h ↦ (h (Finset.mem_univ _)).elim)
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hkm : k.val < m := by have : k.val < j.val := hlt; omega
            have hke : k = (⟨k.val, hkm⟩ : Fin m).castSucc := Fin.ext rfl
            rw [hke, hTR_shift j.succ ⟨k.val, hkm⟩]
            have hlt' : (⟨k.val, hkm⟩ : Fin m).succ < j.succ := by
              change k.val + 1 < j.val + 1; exact Nat.succ_lt_succ hlt
            have h0 : R j.succ (⟨k.val, hkm⟩ : Fin m).succ = 0 := hR_upper hlt'
            rw [h0, zero_mul]
          · have h0 : R⁻¹ k j.castSucc = 0 := hRinv_upper hgt
            rw [h0, mul_zero]
      _ = R j.succ j.succ * (R j.castSucc j.castSucc)⁻¹ := by
          rw [hTR_shift, hRinv_diag]
  let a : Fin (m + 1) → ℝ := fun i ↦ T i i
  let b : Fin m → ℝ := fun j ↦ T j.succ j.castSucc
  have hb_pos : ∀ j : Fin m, 0 < b j := fun j ↦ by
    simp only [b, hT_subdiag]
    exact mul_pos (hR_diag_pos j.succ) (inv_pos.mpr (hR_diag_pos j.castSucc))
  have hT_eq : triMat m (packTri m (a, b)) = T := by
    ext i j
    rw [triMat_apply]
    by_cases hij : i = j
    · subst hij
      have hval : packTri m (a, b) ⟨2 * i.val, by omega⟩ = a i := by
        rw [← packTri_symm_fst m (packTri m (a, b)) i, MeasurableEquiv.symm_apply_apply]
      simp [hval, a]
    · rw [ite_eq_right hij]
      by_cases h1 : i.val + 1 = j.val
      · rw [dite_eq_left h1]
        have hval : packTri m (a, b) ⟨2 * i.val + 1, by omega⟩ = b ⟨i.val, by omega⟩ := by
          rw [← packTri_symm_snd m (packTri m (a, b)) ⟨i.val, by omega⟩,
            MeasurableEquiv.symm_apply_apply]
        rw [hval]
        have hsym : T j i = T i j := congrFun (congrFun hT_symm i) j
        have hi_eq : (⟨i.val, by omega⟩ : Fin m).castSucc = i := Fin.ext rfl
        have hj_eq : (⟨i.val, by omega⟩ : Fin m).succ = j := Fin.ext h1
        simp only [b, hi_eq, hj_eq]
        exact hsym
      · rw [dite_eq_right h1]
        by_cases h2 : j.val + 1 = i.val
        · rw [dite_eq_left h2]
          have hval : packTri m (a, b) ⟨2 * j.val + 1, by omega⟩ = b ⟨j.val, by omega⟩ := by
            rw [← packTri_symm_snd m (packTri m (a, b)) ⟨j.val, by omega⟩,
              MeasurableEquiv.symm_apply_apply]
          rw [hval]
          have hi_eq : (⟨j.val, by omega⟩ : Fin m).succ = i := Fin.ext h2
          have hj_eq : (⟨j.val, by omega⟩ : Fin m).castSucc = j := Fin.ext rfl
          simp only [b, hi_eq, hj_eq]
        · rw [dite_eq_right h2]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hsym : T j i = T i j := congrFun (congrFun hT_symm i) j
            rw [← hsym, hT_zero_below j i (by have : i.val < j.val := hlt; omega)]
          · exact (hT_zero_below i j (by have : j.val < i.val := hgt; omega)).symm
  have hT_pow (k : ℕ) : T ^ k = Qᵀ * Matrix.diagonal (fun r ↦ lam r ^ k) * Q := by
    induction k with
    | zero => simp [hQ_orth]
    | succ k ih =>
      rw [pow_succ, ih]
      change (Qᵀ * Matrix.diagonal (fun r ↦ lam r ^ k) * Q) * (Qᵀ * Matrix.diagonal lam * Q) = _
      calc Qᵀ * Matrix.diagonal (fun r ↦ lam r ^ k) * Q * (Qᵀ * Matrix.diagonal lam * Q)
          = Qᵀ * Matrix.diagonal (fun r ↦ lam r ^ k) * (Q * Qᵀ) * Matrix.diagonal lam * Q := by
              simp [Matrix.mul_assoc]
        _ = Qᵀ * (Matrix.diagonal (fun r ↦ lam r ^ k) * Matrix.diagonal lam) * Q := by
              rw [hQ_orth', Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Qᵀ * Matrix.diagonal (fun r ↦ lam r ^ (k + 1)) * Q := by
              have hdiag : (fun r ↦ lam r ^ k * lam r) = fun r ↦ lam r ^ (k + 1) :=
                funext fun r ↦ (pow_succ (lam r) k).symm
              rw [Matrix.diagonal_mul_diagonal, hdiag]
  refine ⟨packTri m (a, b), mem_triDomain.mpr (by simpa using hb_pos), ?_⟩
  ext k
  simp only [triMomentMap_apply, hT_eq, hT_pow (k.val + 1), specMomentMap]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mul_diagonal, transpose_apply, hQ_col0]
  calc Real.sqrt (w r) * lam r ^ (k.val + 1) * Real.sqrt (w r)
      = (Real.sqrt (w r) * Real.sqrt (w r)) * lam r ^ (k.val + 1) := by ring
    _ = w r * lam r ^ (k.val + 1) := by rw [Real.mul_self_sqrt (hw_pos r).le]

/-- **Bijective image equality** between the tridiagonal and spectral moment maps. -/
theorem image_triMomentMap_eq_image_specMomentMap (m : ℕ) :
    triMomentMap m '' triDomain m = specMomentMap m '' specDomain m := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w', hu, hmom, -, -⟩ := exists_specDomain_of_triDomain m hv
    exact ⟨packSpec m (triEigenvalues m v, w'), hu, hmom⟩
  · rintro ⟨u, hu, rfl⟩
    exact exists_triDomain_of_specDomain m hu

end ProbabilityTheory

end
