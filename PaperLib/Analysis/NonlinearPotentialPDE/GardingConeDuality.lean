/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NewtonMatrixAlgebra
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Gårding Hyperbolicity and Dual-Cone Characterization of $\overline{\Gamma}_k$

This file proves Gårding's hyperbolicity theorem for the elementary symmetric operators
$S_k$, mixed-trace positivity $\mathrm{tr}(T_{k-1}(B) A) \ge 0$ on $\overline{\Gamma}_k$,
the dual-cone characterization of $\overline{\Gamma}_k$, positive semidefiniteness of $T_m(A)$
for $A \in \overline{\Gamma}_k$ ($m < k$), convexity of $\overline{\Gamma}_k$, monotonicity
of $S_j$ on $\overline{\Gamma}_k$, and trace-norm bounds for real symmetric positive
semidefinite matrices.

## Main declarations

* `TauCeti.PDE.elemSymmMatrixC`, `TauCeti.PDE.elemSymmMatrixC_def`,
  `TauCeti.PDE.elemSymmMatrixC_ofReal`, `TauCeti.PDE.elemSymmMatrixC_add_smul_one`,
  `TauCeti.PDE.pencilPolyC`, `TauCeti.PDE.pencilPolyC_def`,
  `TauCeti.PDE.eval_pencilPolyC`, `TauCeti.PDE.pencilPolyC_natDegree_le`,
  `TauCeti.PDE.pencilPolyC_coeff_sub_one`.
* `TauCeti.PDE.garding_hyperbolicity`, `TauCeti.PDE.trace_newtonMatrix_mul_pos`,
  `TauCeti.PDE.trace_newtonMatrix_mul_nonneg`,
  `TauCeti.PDE.isKAdmissibleMatrix_iff_forall_trace_nonneg`.
* `TauCeti.PDE.IsKAdmissibleMatrix.mono_order`, `TauCeti.PDE.isKAdmissibleMatrix_of_posSemidef`,
  `TauCeti.PDE.isKAdmissibleMatrix_vecMulVec_self`, `TauCeti.PDE.newtonMatrix_posSemidef`,
  `TauCeti.PDE.IsKAdmissibleMatrix.add`, `TauCeti.PDE.IsKAdmissibleMatrix.smul`,
  `TauCeti.PDE.elemSymmMatrix_le_add`.
* `TauCeti.PDE.abs_dotProduct_mulVec_le_of_posSemidef`,
  `TauCeti.PDE.dotProduct_mulVec_le_trace_mul_dotProduct_of_posSemidef`,
  `TauCeti.PDE.abs_apply_le_trace_of_posSemidef`,
  `TauCeti.PDE.abs_trace_mul_le_of_posSemidef`.
* `TauCeti.PDE.isKAdmissibleMatrix_two_one`, `TauCeti.PDE.elemSymmMatrixC_two_one`,
  `TauCeti.PDE.not_isKAdmissibleMatrix_two_diag_one_neg_one`.
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped BigOperators Matrix

namespace TauCeti.PDE

section GardingConeDuality

variable {N : ℕ}

private lemma tendsto_finset_sum_aux {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma continuous_map_ofReal :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A.map Complex.ofReal) := by
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun A ↦ A.map Complex.ofReal
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun r A ↦ by ext i j; simp }
  exact L.continuous_of_finiteDimensional

private lemma charpoly_coeff_fin_eq_one (M : Matrix (Fin N) (Fin N) ℂ) :
    M.charpoly.coeff N = 1 := by
  have hdeg : M.charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h := (Matrix.charpoly_monic M).leadingCoeff
  rwa [Polynomial.leadingCoeff, hdeg] at h

/-- Complex extension of `elemSymmMatrix` to `Matrix (Fin N) (Fin N) ℂ`. -/
noncomputable def elemSymmMatrixC (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if k ≤ N then (-1 : ℂ) ^ k * M.charpoly.coeff (N - k) else 0

/-- Unfolding equation for `elemSymmMatrixC`. -/
theorem elemSymmMatrixC_def (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    elemSymmMatrixC k M =
      if k ≤ N then (-1 : ℂ) ^ k * M.charpoly.coeff (N - k) else 0 := by rfl

/-- The complex extension `elemSymmMatrixC` agrees with `elemSymmMatrix` on real matrices. -/
theorem elemSymmMatrixC_ofReal (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrixC k (A.map Complex.ofReal) = (elemSymmMatrix k A : ℂ) := by
  by_cases hkN : k ≤ N
  · simp only [elemSymmMatrixC, hkN, ↓reduceIte, elemSymmMatrix_of_le hkN]
    have hmap := Matrix.charpoly_map A Complex.ofRealHom
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - k)) hmap
    rw [Polynomial.coeff_map] at hc
    change (-1 : ℂ) ^ k * (A.map Complex.ofRealHom).charpoly.coeff (N - k) = _
    rw [hc]
    push_cast
    rfl
  · simp only [elemSymmMatrixC, hkN, ↓reduceIte, elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN),
      Complex.ofReal_zero]

/-- For $k \le N$, evaluating `elemSymmMatrixC k` at $A + z I$ agrees with evaluating the
complexified `shiftSymmPoly k A` at $z$. -/
theorem elemSymmMatrixC_add_smul_one {k : ℕ} (hkN : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) :
    elemSymmMatrixC k (A.map Complex.ofReal + z • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      ((shiftSymmPoly k A).map Complex.ofRealHom).eval z := by
  let M : Matrix (Fin N) (Fin N) (Polynomial ℂ) :=
    Matrix.of fun a b ↦ Polynomial.C (A a b : ℂ) +
      Polynomial.X * Polynomial.C ((1 : Matrix (Fin N) (Fin N) ℂ) a b)
  let pL : Polynomial ℂ := Polynomial.C ((-1 : ℂ) ^ k) * M.charpoly.coeff (N - k)
  let pR : Polynomial ℂ := (shiftSymmPoly k A).map Complex.ofRealHom
  have hpL : ∀ w : ℂ, pL.eval w =
      elemSymmMatrixC k (A.map Complex.ofReal + w • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    intro w
    have hM : M.map (Polynomial.evalRingHom w) =
        A.map Complex.ofReal + w • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext a b
      simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
    have hch := Matrix.charpoly_map M (Polynomial.evalRingHom w)
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - k)) hch
    rw [hM, Polynomial.coeff_map] at hc
    simp only [pL, elemSymmMatrixC, hkN, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C]
    exact congrArg ((-1 : ℂ) ^ k * ·) hc.symm
  rw [← hpL z]
  suffices h : pL = pR by rw [h]
  have hreal : ∀ t : ℝ, (pL - pR).eval (t : ℂ) = 0 := by
    intro t
    have hmat : A.map Complex.ofReal + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)).map Complex.ofReal := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [Polynomial.eval_sub, hpL, hmat, elemSymmMatrixC_ofReal]
    have hshift : (shiftSymmPoly k A).eval t = elemSymmMatrix k (A + t • 1) :=
      eval_shiftSymmPoly hkN A t
    rw [← hshift]
    have hpR : pR.eval (t : ℂ) = (((shiftSymmPoly k A).eval t : ℝ) : ℂ) := by
      rw [show pR = (shiftSymmPoly k A).map Complex.ofRealHom from rfl, Polynomial.eval_map]
      exact Polynomial.eval₂_hom Complex.ofRealHom t
    rw [hpR, sub_self]
  by_contra hne
  have hinf : Set.Infinite {w : ℂ | (pL - pR).eval w = 0} :=
    (Set.infinite_range_of_injective Complex.ofReal_injective).mono fun w hw ↦ by
      obtain ⟨t, rfl⟩ := hw; exact hreal t
  have hfin : {w : ℂ | (pL - pR).eval w = 0}.Finite :=
    (pL - pR).roots.toFinset.finite_toSet.subset fun w hw ↦ by
      simpa [Polynomial.mem_roots (sub_ne_zero.mpr hne)] using hw
  exact hinf hfin

/-- The complex polynomial $z \mapsto S_k^{\mathbb{C}}(z B + A)$ as an element of `ℂ[X]`. -/
noncomputable def pencilPolyC (k : ℕ) (B A : Matrix (Fin N) (Fin N) ℂ) : Polynomial ℂ :=
  if k ≤ N then
    Polynomial.C ((-1 : ℂ) ^ k) *
      (Matrix.of fun a b ↦
        Polynomial.X * Polynomial.C (B a b) + Polynomial.C (A a b)).charpoly.coeff (N - k)
  else 0

/-- Unfolding equation for `pencilPolyC`. -/
theorem pencilPolyC_def (k : ℕ) (B A : Matrix (Fin N) (Fin N) ℂ) :
    pencilPolyC k B A =
      if k ≤ N then
        Polynomial.C ((-1 : ℂ) ^ k) *
          (Matrix.of fun a b ↦
            Polynomial.X * Polynomial.C (B a b) + Polynomial.C (A a b)).charpoly.coeff (N - k)
      else 0 := by rfl

/-- Evaluating `pencilPolyC k B A` at $z \in \mathbb{C}$ yields $S_k^{\mathbb{C}}(z B + A)$
for $k \le N$. -/
theorem eval_pencilPolyC {k : ℕ} (hkN : k ≤ N) (B A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (pencilPolyC k B A).eval z = elemSymmMatrixC k (z • B + A) := by
  let M : Matrix (Fin N) (Fin N) (Polynomial ℂ) :=
    Matrix.of fun a b ↦ Polynomial.X * Polynomial.C (B a b) + Polynomial.C (A a b)
  have hM : M.map (Polynomial.evalRingHom z) = z • B + A := by
    ext a b
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  have hch := Matrix.charpoly_map M (Polynomial.evalRingHom z)
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - k)) hch
  rw [hM, Polynomial.coeff_map] at hc
  simp only [pencilPolyC, elemSymmMatrixC, hkN, ↓reduceIte, Polynomial.eval_mul,
    Polynomial.eval_C]
  exact congrArg ((-1 : ℂ) ^ k * ·) hc.symm

private lemma det_one_add_smulC (M : Matrix (Fin N) (Fin N) ℂ) (s : ℂ) :
    (1 + s • M).det = ∑ m ∈ Finset.range (N + 1), s ^ m * elemSymmMatrixC m M := by
  by_cases hs : s = 0
  · subst hs
    rw [zero_smul, add_zero, Matrix.det_one, Finset.sum_range_succ']
    simp [elemSymmMatrixC, charpoly_coeff_fin_eq_one]
  · have h1 : (1 + s • M) = (-s) • (Matrix.scalar (Fin N) (-s⁻¹) - M) := by
      ext i j
      by_cases hij : i = j <;>
        simp only [hij, Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, smul_eq_mul,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true]
      · field_simp [hs]; ring
      · ring
    rw [h1, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly]
    rw [Polynomial.eval_eq_sum_range' (n := N + 1)
      (by simp [Matrix.charpoly_natDegree_eq_dim]), Finset.mul_sum]
    have hbij : ∑ x ∈ Finset.range (N + 1), (-s) ^ N * (M.charpoly.coeff x * (-s⁻¹) ^ x) =
        ∑ m ∈ Finset.range (N + 1),
          (-s) ^ N * (M.charpoly.coeff (N - m) * (-s⁻¹) ^ (N - m)) := by
      refine Finset.sum_bij (fun x _ ↦ N - x) ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
      · intro x₁ hx₁ x₂ hx₂ h
        have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega
      · intro m hm
        exact ⟨N - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
          Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩
      · intro x hx
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
    rw [hbij]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [elemSymmMatrixC, hmN, ↓reduceIte]
    have hpow : (-s) ^ N * (-s⁻¹) ^ (N - m) = (-1 : ℂ) ^ m * s ^ m := by
      rw [neg_eq_neg_one_mul s, neg_eq_neg_one_mul s⁻¹, mul_pow, mul_pow, inv_pow]
      have hsn : s ^ N * (s ^ (N - m))⁻¹ = s ^ m := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hs), ← pow_add, Nat.add_sub_of_le hmN]
      have hneg : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N - m) = (-1 : ℂ) ^ m := by
        rw [← pow_add, show N + (N - m) = 2 * (N - m) + m by omega, pow_add, pow_mul]
        norm_num
      calc (-1 : ℂ) ^ N * s ^ N * ((-1 : ℂ) ^ (N - m) * (s ^ (N - m))⁻¹)
          = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ (N - m)) * (s ^ N * (s ^ (N - m))⁻¹) := by ring
        _ = (-1 : ℂ) ^ m * s ^ m := by rw [hneg, hsn]
    calc (-s) ^ N * (M.charpoly.coeff (N - m) * (-s⁻¹) ^ (N - m))
        = ((-s) ^ N * (-s⁻¹) ^ (N - m)) * M.charpoly.coeff (N - m) := by ring
      _ = s ^ m * ((-1 : ℂ) ^ m * M.charpoly.coeff (N - m)) := by rw [hpow]; ring

private lemma continuous_elemSymmMatrixC (k : ℕ) :
    Continuous (elemSymmMatrixC (N := N) k) := by
  by_cases hkN : k ≤ N
  · let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.vandermonde fun a : Fin (N + 1) ↦ (a : ℂ)
    have hdetV : IsUnit V.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
    have hmul : ∀ M : Matrix (Fin N) (Fin N) ℂ,
        V *ᵥ (fun m : Fin (N + 1) ↦ elemSymmMatrixC m M) =
          fun a : Fin (N + 1) ↦ (1 + (a : ℂ) • M).det := by
      intro M; ext a
      simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, det_one_add_smulC]
      exact Fin.sum_univ_eq_sum_range (fun m ↦ (a : ℂ) ^ m * elemSymmMatrixC m M) (N + 1)
    have heq : elemSymmMatrixC (N := N) k = fun M ↦
        (V⁻¹ *ᵥ fun a : Fin (N + 1) ↦ (1 + (a : ℂ) • M).det) ⟨k, by omega⟩ := by
      funext M
      have hinv := congrArg
        (fun U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
          (U *ᵥ fun m : Fin (N + 1) ↦ elemSymmMatrixC m M) ⟨k, by omega⟩)
        (Matrix.nonsing_inv_mul V hdetV)
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hmul M] at hinv
      exact hinv.symm
    rw [heq]
    simp only [Matrix.mulVec, dotProduct]
    have hdet_cont : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) :=
      Matrix.differentiable_det.continuous
    fun_prop
  · rw [show elemSymmMatrixC (N := N) k = fun _ ↦ 0 from
      funext fun M ↦ by simp [elemSymmMatrixC, hkN]]
    exact continuous_const

/-- For $k \le N$, `pencilPolyC k B A` has degree at most $k$ and $k$-th coefficient
$S_k^{\mathbb{C}}(B)$. -/
theorem pencilPolyC_natDegree_le {k : ℕ} (hkN : k ≤ N) (B A : Matrix (Fin N) (Fin N) ℂ) :
    (pencilPolyC k B A).natDegree ≤ k ∧ (pencilPolyC k B A).coeff k = elemSymmMatrixC k B := by
  have hhom : ∀ (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      elemSymmMatrixC k (c • M) = c ^ k * elemSymmMatrixC k M := by
    intro c M
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [elemSymmMatrixC, charpoly_coeff_fin_eq_one]
      · simp only [elemSymmMatrixC, hkN, ↓reduceIte, Matrix.charpoly_zero, Fintype.card_fin,
          Polynomial.coeff_X_pow, show N - k ≠ N by omega, zero_pow hk1.ne', mul_zero, zero_mul]
    · have hch : ∀ w : ℂ, (c • M).charpoly.eval (c * w) = c ^ N * M.charpoly.eval w := by
        intro w
        rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
        have h1 : Matrix.scalar (Fin N) (c * w) - c • M =
            c • (Matrix.scalar (Fin N) w - M) := by
          ext a b
          by_cases hab : a = b <;> simp [hab, Matrix.scalar_apply, mul_sub]
        rw [h1, Matrix.det_smul, Fintype.card_fin]
      let p1 : Polynomial ℂ := (c • M).charpoly.comp (Polynomial.C c * Polynomial.X)
      let p2 : Polynomial ℂ := Polynomial.C (c ^ N) * M.charpoly
      have hp : p1 = p2 := Polynomial.funext fun w ↦ by
        simp [p1, p2, Polynomial.eval_comp, hch w]
      have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - k)) hp
      have hcomp_coeff : p1.coeff (N - k) = c ^ (N - k) * (c • M).charpoly.coeff (N - k) := by
        simp only [p1]
        rw [Polynomial.comp_C_mul_X_coeff]
        ring
      rw [hcomp_coeff, Polynomial.coeff_C_mul] at hcoeff
      have hmul : c ^ (N - k) * (c • M).charpoly.coeff (N - k) =
          c ^ (N - k) * (c ^ k * M.charpoly.coeff (N - k)) := by
        rw [hcoeff, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkN]
      have hfin := mul_left_cancel₀ (pow_ne_zero (N - k) hc) hmul
      simp only [elemSymmMatrixC, hkN, ↓reduceIte, hfin]
      ring
  have hcontC : Continuous (elemSymmMatrixC (N := N) k) := continuous_elemSymmMatrixC k
  have ht0_inv : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ (t : ℂ)⁻¹) = Complex.ofReal ∘ fun t : ℝ ↦ t⁻¹ :=
      funext fun t ↦ by simp
    rw [heq]
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have htend : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ k)⁻¹ * (pencilPolyC k B A).eval (t : ℂ))
      atTop (𝓝 (elemSymmMatrixC k B)) := by
    have hev : ∀ᶠ t : ℝ in atTop,
        ((t : ℂ) ^ k)⁻¹ * (pencilPolyC k B A).eval (t : ℂ) =
          elemSymmMatrixC k (B + (t : ℂ)⁻¹ • A) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hmat : (t : ℂ) • B + A = (t : ℂ) • (B + (t : ℂ)⁻¹ • A) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ htc, one_smul]
      rw [eval_pencilPolyC hkN, hmat, hhom, inv_mul_cancel_left₀ (pow_ne_zero k htc)]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hinv : Tendsto (fun t : ℝ ↦ B + (t : ℂ)⁻¹ • A) atTop
        (𝓝 (B + (0 : ℂ) • A)) :=
      tendsto_const_nhds.add (ht0_inv.smul tendsto_const_nhds)
    exact (hcontC.tendsto B).comp (by simpa only [zero_smul, add_zero] using hinv)
  set p := pencilPolyC k B A
  have hle : p.natDegree ≤ k := by
    by_contra hgt
    push Not at hgt
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    have hd : k < p.natDegree := hgt
    have hnorm :
        Tendsto (fun t : ℝ ↦ ‖((t : ℂ) ^ k)⁻¹ * p.eval (t : ℂ)‖) atTop atTop := by
      have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hsplit : ∀ᶠ t : ℝ in atTop,
          ‖((t : ℂ) ^ k)⁻¹ * p.eval (t : ℂ)‖ =
            t ^ (p.natDegree - k) * ‖((t : ℂ) ^ p.natDegree)⁻¹ * p.eval (t : ℂ)‖ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht.le, ← mul_assoc]
        congr 1
        rw [eq_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ ht.ne'), eq_comm,
          inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ht.ne'), ← pow_add,
          Nat.add_sub_of_le hd.le]
      have hlim : Tendsto (fun t : ℝ ↦ ‖((t : ℂ) ^ p.natDegree)⁻¹ * p.eval (t : ℂ)‖)
          atTop (𝓝 ‖p.leadingCoeff‖) := by
        refine (continuous_norm.tendsto _).comp ?_
        have hsum : ∀ᶠ t : ℝ in atTop,
            ((t : ℂ) ^ p.natDegree)⁻¹ * p.eval (t : ℂ) =
              ∑ j ∈ Finset.range (p.natDegree + 1),
                p.coeff j * ((t : ℂ)⁻¹) ^ (p.natDegree - j) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
          rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjd : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [inv_pow]
          have hpow : ((t : ℂ) ^ p.natDegree)⁻¹ * (t : ℂ) ^ j =
              ((t : ℂ) ^ (p.natDegree - j))⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ htc), eq_comm,
              mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ htc), ← pow_add, Nat.add_sub_of_le hjd]
          calc ((t : ℂ) ^ p.natDegree)⁻¹ * (p.coeff j * (t : ℂ) ^ j)
              = p.coeff j * (((t : ℂ) ^ p.natDegree)⁻¹ * (t : ℂ) ^ j) := by ring
            _ = p.coeff j * ((t : ℂ) ^ (p.natDegree - j))⁻¹ := by rw [hpow]
        refine Tendsto.congr' (hsum.mono fun _ h ↦ h.symm) ?_
        have hlim_sum : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff j * ((t : ℂ)⁻¹) ^ (p.natDegree - j)) atTop
            (𝓝 (∑ j ∈ Finset.range (p.natDegree + 1),
              p.coeff j * (0 : ℂ) ^ (p.natDegree - j))) :=
          tendsto_finset_sum_aux fun j _ ↦ tendsto_const_nhds.mul (ht0_inv.pow _)
        convert hlim_sum using 1
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hrest :
            ∑ j ∈ Finset.range p.natDegree, p.coeff j * (0 : ℂ) ^ (p.natDegree - j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have := Finset.mem_range.mp hj
            rw [zero_pow (by omega), mul_zero]
        rw [hrest, zero_add, Polynomial.leadingCoeff]
      refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
      exact (tendsto_pow_atTop (by omega : p.natDegree - k ≠ 0)).atTop_mul_pos
        (norm_pos_iff.mpr hlead) hlim
    exact not_tendsto_atTop_of_tendsto_nhds ((continuous_norm.tendsto _).comp htend) hnorm
  refine ⟨hle, ?_⟩
  have hlim2 : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ k)⁻¹ * p.eval (t : ℂ))
      atTop (𝓝 (p.coeff k)) := by
    have hsum : ∀ᶠ t : ℝ in atTop,
        ((t : ℂ) ^ k)⁻¹ * p.eval (t : ℂ) =
          ∑ j ∈ Finset.range (k + 1), p.coeff j * ((t : ℂ)⁻¹) ^ (k - j) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hle), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inv_pow]
      have : ((t : ℂ) ^ k)⁻¹ * (t : ℂ) ^ j = ((t : ℂ) ^ (k - j))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ htc), eq_comm,
          mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ htc), ← pow_add, Nat.add_sub_of_le hjk]
      calc ((t : ℂ) ^ k)⁻¹ * (p.coeff j * (t : ℂ) ^ j)
          = p.coeff j * (((t : ℂ) ^ k)⁻¹ * (t : ℂ) ^ j) := by ring
        _ = p.coeff j * ((t : ℂ) ^ (k - j))⁻¹ := by rw [this]
    refine Tendsto.congr' (hsum.mono fun _ h ↦ h.symm) ?_
    have hlim_sum := tendsto_finset_sum_aux (s := Finset.range (k + 1)) fun j _ ↦
      (tendsto_const_nhds (x := p.coeff j)).mul (ht0_inv.pow (k - j))
    convert hlim_sum using 1
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hrest : ∑ j ∈ Finset.range k, p.coeff j * (0 : ℂ) ^ (k - j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [zero_pow (by omega), mul_zero]
    rw [hrest, zero_add]
  exact tendsto_nhds_unique hlim2 htend

/-- For $1 \le k \le N$ and real matrices $B, A$, the $z^{k-1}$-coefficient of
`pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)` equals
`((newtonMatrix (k - 1) B * A).trace : ℂ)`. -/
theorem pencilPolyC_coeff_sub_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (B A : Matrix (Fin N) (Fin N) ℝ) :
    (pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)).coeff (k - 1) =
      (((newtonMatrix (k - 1) B * A).trace : ℝ) : ℂ) := by
  set p := pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)
  have hle : p.natDegree ≤ k := (pencilPolyC_natDegree_le hkN _ _).1
  have hderiv_R : HasDerivAt (fun t : ℝ ↦ elemSymmMatrix k (B + t • A))
      ((newtonMatrix (k - 1) B * A).trace) 0 := by
    have h := hasDerivAt_elemSymmMatrix_add_smul (k - 1) (by omega) B A
    rwa [Nat.sub_add_cancel hk1] at h
  have hderiv_C : HasDerivAt (fun t : ℝ ↦ ((elemSymmMatrix k (B + t • A) : ℝ) : ℂ))
      (((newtonMatrix (k - 1) B * A).trace : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv_R
  have heq_t : ∀ t : ℝ, ((elemSymmMatrix k (B + t • A) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (k + 1), p.coeff (k - j) * (t : ℂ) ^ j := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Finset.sum_range_succ']
      simp only [Complex.ofReal_zero, pow_zero, mul_one, Nat.sub_zero,
        zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add]
      rw [(pencilPolyC_natDegree_le hkN _ _).2, elemSymmMatrixC_ofReal]
    · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have h1 : ((elemSymmMatrix k (B + t • A) : ℝ) : ℂ) =
          (t : ℂ) ^ k * p.eval ((t : ℂ)⁻¹) := by
        rw [eval_pencilPolyC hkN]
        have hmat : (t : ℂ)⁻¹ • B.map Complex.ofReal + A.map Complex.ofReal =
            (t⁻¹ • (B + t • A)).map Complex.ofReal := by
          ext a b
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add]
          field_simp [htc]
        rw [hmat, elemSymmMatrixC_ofReal, elemSymmMatrix_smul]
        push_cast
        rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero k htc)]
      rw [h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hle), Finset.mul_sum]
      have hbij :
          ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ k * (p.coeff j * ((t : ℂ)⁻¹) ^ j) =
          ∑ j ∈ Finset.range (k + 1),
            (t : ℂ) ^ k * (p.coeff (k - j) * ((t : ℂ)⁻¹) ^ (k - j)) := by
        refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
        · intro j hj
          exact ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
            Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
        · intro j hj
          rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hbij]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inv_pow]
      have hpow : (t : ℂ) ^ k * ((t : ℂ) ^ (k - j))⁻¹ = (t : ℂ) ^ j := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ htc), ← pow_add, Nat.add_sub_of_le hjk]
      calc (t : ℂ) ^ k * (p.coeff (k - j) * ((t : ℂ) ^ (k - j))⁻¹)
          = p.coeff (k - j) * ((t : ℂ) ^ k * ((t : ℂ) ^ (k - j))⁻¹) := by ring
        _ = p.coeff (k - j) * (t : ℂ) ^ j := by rw [hpow]
  have hderiv_poly : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
      p.coeff (k - j) * (t : ℂ) ^ j) (p.coeff (k - 1)) 0 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        p.coeff (k - j) * (t : ℂ) ^ j)
        (∑ j ∈ Finset.range (k + 1),
          p.coeff (k - j) * ((j : ℂ) * (0 : ℂ) ^ (j - 1))) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hpow := (hasDerivAt_pow j (0 : ℂ)).comp_ofReal
        exact hpow.const_mul (p.coeff (k - j))
    convert hsum using 1
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj1
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · rw [zero_pow (by omega), mul_zero, mul_zero]
    · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
  rw [show (fun t : ℝ ↦ ((elemSymmMatrix k (B + t • A) : ℝ) : ℂ)) =
    fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1), p.coeff (k - j) * (t : ℂ) ^ j from
    funext heq_t] at hderiv_C
  exact hderiv_poly.unique hderiv_C

private lemma pencilPolyC_degree_eq {k : ℕ} (hkN : k ≤ N) {B A : Matrix (Fin N) (Fin N) ℂ}
    (hB : elemSymmMatrixC k B ≠ 0) :
    (pencilPolyC k B A).degree = k := by
  have hle := pencilPolyC_natDegree_le hkN B A
  have hlead : (pencilPolyC k B A).coeff k ≠ 0 := by rwa [hle.2]
  have hnat : (pencilPolyC k B A).natDegree = k :=
    le_antisymm hle.1 (Polynomial.le_natDegree_of_ne_zero hlead)
  have hne : pencilPolyC k B A ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hlead; exact hlead rfl
  rw [Polynomial.degree_eq_natDegree hne, hnat]

/-- Continuity of coefficients of `pencilPolyC k (B s) (A s)` when `B`, `A` vary continuously. -/
private lemma continuous_coeff_pencilPolyC {k : ℕ} (hkN : k ≤ N)
    {B A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hB : Continuous B) (hA : Continuous A) (j : ℕ) :
    Continuous fun s : ℝ ↦ (pencilPolyC k (B s) (A s)).coeff j := by
  by_cases hj : j ≤ k
  · let V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      Matrix.vandermonde fun a : Fin (k + 1) ↦ (a : ℂ)
    have hdetV : IsUnit V.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
    have hmul : ∀ s, V *ᵥ (fun r : Fin (k + 1) ↦ (pencilPolyC k (B s) (A s)).coeff r) =
        fun a : Fin (k + 1) ↦ elemSymmMatrixC k ((a : ℂ) • B s + A s) := by
      intro s; ext a
      simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, ← eval_pencilPolyC hkN]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (pencilPolyC_natDegree_le hkN _ _).1),
        Fin.sum_univ_eq_sum_range (fun r ↦ (a : ℂ) ^ r * (pencilPolyC k (B s) (A s)).coeff r)]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have heq : (fun s ↦ (pencilPolyC k (B s) (A s)).coeff j) = fun s ↦
        (V⁻¹ *ᵥ fun a : Fin (k + 1) ↦ elemSymmMatrixC k ((a : ℂ) • B s + A s))
          ⟨j, by omega⟩ := by
      funext s
      have hinv := congrArg
        (fun U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦
          (U *ᵥ fun r : Fin (k + 1) ↦ (pencilPolyC k (B s) (A s)).coeff r) ⟨j, by omega⟩)
        (Matrix.nonsing_inv_mul V hdetV)
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hmul s] at hinv
      exact hinv.symm
    rw [heq]
    simp only [Matrix.mulVec, dotProduct]
    have hcontE : Continuous (elemSymmMatrixC (N := N) k) := continuous_elemSymmMatrixC k
    fun_prop
  · have h0 : ∀ s, (pencilPolyC k (B s) (A s)).coeff j = 0 := fun s ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (pencilPolyC_natDegree_le hkN _ _).1 (Nat.lt_of_not_ge hj))
    rw [show (fun s ↦ (pencilPolyC k (B s) (A s)).coeff j) = fun _ ↦ 0 from funext h0]
    exact continuous_const

/-- Clopen continuation lemma for a continuous family of degree-$k$ complex polynomials on $[0, 1]$:
if no polynomial has a root in a closed boundary `∂U` (specifically here: either `z.im = 0`, or
`z = 0` with all roots real), then the property "all roots lie in an open set `U`" propagates from
`s = 0` to `s = 1`. -/
private lemma forall_roots_mem_of_path {F : ℝ → Polynomial ℂ} {k : ℕ} {U : Set ℂ}
    (hU_open : IsOpen U) (hF_cont : ∀ i ≤ k, Continuous fun s ↦ (F s).coeff i)
    (hF_deg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).degree = k)
    (hF_no_bdry : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ (F s).roots, z ∉ frontier U)
    (hF_0 : ∀ z ∈ (F 0).roots, z ∈ U) :
    ∀ z ∈ (F 1).roots, z ∈ U := by
  let T : Set (Set.Icc (0 : ℝ) 1) := {t | ∀ z ∈ (F t.val).roots, z ∈ U}
  have h0T : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ T := hF_0
  let G : Set.Icc (0 : ℝ) 1 → Polynomial ℂ := fun t ↦ F t.val
  have hGne : ∀ t : Set.Icc (0 : ℝ) 1, G t ≠ 0 := fun t h0 ↦ by
    have h := hF_deg t.val t.property
    rw [show F t.val = G t from rfl, h0, Polynomial.degree_zero] at h
    exact absurd h (by simp)
  have hT_open : ∀ t₀ : Set.Icc (0 : ℝ) 1,
      (t₀ ∈ T → ∀ᶠ t in 𝓝 t₀, t ∈ T) ∧
        (t₀ ∉ T → ∀ᶠ t in 𝓝 t₀, t ∉ T) := by
    intro t₀
    have hG_cont : ∀ i ≤ k, ContinuousAt (fun t : Set.Icc (0 : ℝ) 1 ↦ (G t).coeff i) t₀ :=
      fun i hi ↦ ((hF_cont i hi).comp continuous_subtypeVal).continuousAt
    have hG_deg : ∀ᶠ t in 𝓝 t₀, (G t).degree = k :=
      Eventually.of_forall fun t ↦ hF_deg t.val t.property
    constructor
    · intro ht₀T
      have hex : ∃ ε > 0, ∀ z ∈ (G t₀).roots, Metric.ball z ε ⊆ U := by
        by_cases hemp : (G t₀).roots.toFinset.Nonempty
        · have hrad : ∀ z ∈ (G t₀).roots.toFinset, ∃ r > 0, Metric.ball z r ⊆ U :=
            fun z hz ↦
              Metric.isOpen_iff.mp hU_open z (ht₀T z (Multiset.mem_toFinset.mp hz))
          choose r hr_pos hr_sub using hrad
          let ε := (G t₀).roots.toFinset.inf' hemp fun z ↦
            if hz : z ∈ (G t₀).roots.toFinset then r z hz else 1
          have hε : 0 < ε := (Finset.lt_inf'_iff hemp).mpr fun z hz ↦ by
            simp only [hz, ↓reduceDIte]; exact hr_pos z hz
          refine ⟨ε, hε, fun z hz ↦ ?_⟩
          have hz' := Multiset.mem_toFinset.mpr hz
          have hle : ε ≤ r z hz' := by
            have := Finset.inf'_le
              (f := fun w ↦ if hw : w ∈ (G t₀).roots.toFinset then r w hw else 1) hz'
            simpa only [hz', ↓reduceDIte] using this
          exact (Metric.ball_subset_ball hle).trans (hr_sub z hz')
        · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
          exfalso; exact hemp ⟨z, Multiset.mem_toFinset.mpr hz⟩
      obtain ⟨ε, hε, hball⟩ := hex
      have hev := Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hG_cont hG_deg hε
      filter_upwards [hev] with t ht z hz
      obtain ⟨a, b, ha, hb, hab⟩ := ht
      have hGt0 : G t ≠ 0 := hGne t
      have hlead : (G t).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGt0
      have hprod0 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (b i))).eval z = 0 := by
        have hz0 : (G t).eval z = 0 := (Polynomial.mem_roots hGt0).mp hz
        rw [hb, Polynomial.eval_mul, Polynomial.eval_C] at hz0
        exact (mul_eq_zero.mp hz0).resolve_left hlead
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨i, _, hi⟩ := hprod0
      have hzb : z = b i := sub_eq_zero.mp (by simpa using hi)
      have hai_root : a i ∈ (G t₀).roots := by
        rw [Polynomial.mem_roots (hGne t₀), Polynomial.IsRoot, ha, Polynomial.eval_mul,
          Polynomial.eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
      have hdist : z ∈ Metric.ball (a i) ε := by
        rw [Metric.mem_ball, dist_eq_norm, hzb, norm_sub_rev]
        exact hab i
      exact hball (a i) hai_root hdist
    · intro ht₀nT
      have hex : ∃ z₀ ∈ (G t₀).roots, z₀ ∉ U := by
        by_contra hall; push Not at hall; exact ht₀nT hall
      obtain ⟨z₀, hz₀_root, hz₀_notU⟩ := hex
      have hz₀_notCl : z₀ ∉ closure U := fun hcl ↦
        hF_no_bdry t₀.val t₀.property z₀ hz₀_root ⟨hcl, by rwa [hU_open.interior_eq]⟩
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z₀ hz₀_notCl
      have hev := Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hG_cont hG_deg hε
      filter_upwards [hev] with t ht htT
      obtain ⟨a, b, ha, hb, hab⟩ := ht
      have hGt₀0 : G t₀ ≠ 0 := hGne t₀
      have hprod0 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (a i))).eval z₀ = 0 := by
        have hz0 : (G t₀).eval z₀ = 0 := (Polynomial.mem_roots hGt₀0).mp hz₀_root
        rw [ha, Polynomial.eval_mul, Polynomial.eval_C] at hz0
        exact (mul_eq_zero.mp hz0).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hGt₀0)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨i, _, hi⟩ := hprod0
      have hz₀a : z₀ = a i := sub_eq_zero.mp (by simpa using hi)
      have hbi_root : b i ∈ (G t).roots := by
        rw [Polynomial.mem_roots (hGne t), Polynomial.IsRoot, hb, Polynomial.eval_mul,
          Polynomial.eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
      have hbi_U : b i ∈ U := htT (b i) hbi_root
      have hbi_ball : b i ∈ Metric.ball z₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, hz₀a, norm_sub_rev]
        exact hab i
      exact hball hbi_ball (subset_closure hbi_U)
  -- Connectedness of `[0, 1]` implies `⟨1, _⟩ ∈ T`.
  have hclopen : IsClopen T := by
    refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
    · rw [isOpen_iff_mem_nhds]; exact fun t ht ↦ (hT_open t).2 ht
    · rw [isOpen_iff_mem_nhds]; exact fun t ht ↦ (hT_open t).1 ht
  have heq := (@isClopen_iff _ _ (Subtype.preconnectedSpace isPreconnected_Icc) _).mp hclopen
  rcases heq with hemp | huniv
  · exfalso
    have : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈
        (∅ : Set (Set.Icc (0 : ℝ) 1)) := hemp ▸ h0T
    exact this
  · have h1T : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ T :=
      huniv.symm ▸ trivial
    exact h1T

/-- **Gårding's Hyperbolicity Theorem for $S_k$**: if $B \in \Gamma_k$ and $A$ is real Hermitian,
then every complex root of $z \mapsto S_k^{\mathbb{C}}(z B + A)$ is real (`z.im = 0`). -/
theorem garding_hyperbolicity {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {B A : Matrix (Fin N) (Fin N) ℝ} (hB : IsStrictKAdmissibleMatrix k B) (hA : A.IsHermitian) :
    ∀ z ∈ (pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)).roots, z.im = 0 := by
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_adm⟩ := exists_path_in_strictKAdmissible hk1 hkN hB
  -- Perturb `A` by `i * ε • 1` for every `ε > 0`; all roots stay in `{z : ℂ | z.im < 0}`.
  have hpert : ∀ ε : ℝ, 0 < ε →
      ∀ z ∈ (pencilPolyC k (B.map Complex.ofReal)
        (A.map Complex.ofReal + (Complex.I * ε) • (1 : Matrix (Fin N) (Fin N) ℂ))).roots,
        z.im < 0 := by
    intro ε hε
    let F : ℝ → Polynomial ℂ := fun s ↦
      pencilPolyC k ((γ s).map Complex.ofReal)
        (A.map Complex.ofReal + (Complex.I * ε) • (1 : Matrix (Fin N) (Fin N) ℂ))
    have hγC : Continuous fun s ↦ (γ s).map Complex.ofReal :=
      continuous_map_ofReal.comp hγ_cont
    have hF_deg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).degree = k := fun s hs ↦
      pencilPolyC_degree_eq hkN <| by
        rw [elemSymmMatrixC_ofReal]
        exact Complex.ofReal_ne_zero.mpr ((hγ_adm s hs).2 k hk1 le_rfl).ne'
    have hF_no_real : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ z ∈ (F s).roots, z ∉ frontier {w : ℂ | w.im < 0} := by
      intro s hs z hz hfr
      have hzim : z.im = 0 := by
        have hcl : z.im ≤ 0 := by
          have : closure {w : ℂ | w.im < 0} ⊆ {w : ℂ | w.im ≤ 0} :=
            closure_minimal (fun w (hw : w.im < 0) ↦ le_of_lt hw)
              (isClosed_le Complex.continuous_im continuous_const)
          exact this hfr.1
        have hnotlt : ¬ z.im < 0 := by
          have hopen : IsOpen {w : ℂ | w.im < 0} :=
            isOpen_lt Complex.continuous_im continuous_const
          have hnotint := hfr.2
          rw [hopen.interior_eq] at hnotint
          exact hnotint
        linarith
      let r : ℝ := z.re
      have hzr : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
      have hFs0 : F s ≠ 0 := fun h0 ↦ by
        have := hF_deg s hs; rw [h0, Polynomial.degree_zero] at this; exact absurd this (by simp)
      have hev : (F s).eval (r : ℂ) = 0 := by
        rw [← hzr]; exact (Polynomial.mem_roots hFs0).mp hz
      rw [show F s = pencilPolyC k ((γ s).map Complex.ofReal)
        (A.map Complex.ofReal + (Complex.I * ε) • 1) from rfl, eval_pencilPolyC hkN] at hev
      have hM : (r : ℂ) • (γ s).map Complex.ofReal +
          (A.map Complex.ofReal + (Complex.I * ε) • 1) =
          (r • γ s + A).map Complex.ofReal + (Complex.I * ε) • 1 := by
        ext a b; simp [add_assoc]
      rw [hM, elemSymmMatrixC_add_smul_one hkN] at hev
      have hH : (r • γ s + A).IsHermitian :=
        ((hγ_adm s hs).1.smul (IsSelfAdjoint.all r)).add hA
      have hfac := shiftSymmPoly_eq_C_mul_prod_roots hkN hH
      have hfacC := congrArg (Polynomial.map Complex.ofRealHom) hfac
      rw [hfacC, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C] at hev
      have hch0 : ((Nat.choose N k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')
      have hprod0 := (mul_eq_zero.mp hev).resolve_left hch0
      rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hprod0
      simp only [Multiset.mem_map] at hprod0
      obtain ⟨q, ⟨p, ⟨x, _, rfl⟩, rfl⟩, hq⟩ := hprod0
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq
      have him := congrArg Complex.im hq
      simp at him
      linarith
    have hF_0 : ∀ z ∈ (F 0).roots, z ∈ {w : ℂ | w.im < 0} := by
      intro z hz
      have hF0ne : F 0 ≠ 0 := fun h0 ↦ by
        have := hF_deg 0 ⟨le_rfl, zero_le_one⟩; rw [h0, Polynomial.degree_zero] at this
        exact absurd this (by simp)
      have hev : (F 0).eval z = 0 := (Polynomial.mem_roots hF0ne).mp hz
      rw [show F 0 = pencilPolyC k ((1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal)
        (A.map Complex.ofReal + (Complex.I * ε) • 1) by simp [F, hγ0],
        eval_pencilPolyC hkN] at hev
      have hM : z • (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal +
          (A.map Complex.ofReal + (Complex.I * ε) • 1) =
          A.map Complex.ofReal + (z + Complex.I * ε) • 1 := by
        ext a b; by_cases hab : a = b <;> simp [hab]; ring
      rw [hM, elemSymmMatrixC_add_smul_one hkN] at hev
      have hfac :=
        congrArg (Polynomial.map Complex.ofRealHom) (shiftSymmPoly_eq_C_mul_prod_roots hkN hA)
      rw [hfac, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hev
      have hch0 : ((Nat.choose N k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')
      have hprod0 := (mul_eq_zero.mp hev).resolve_left hch0
      rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hprod0
      simp only [Multiset.mem_map] at hprod0
      obtain ⟨_, ⟨_, ⟨x, _, rfl⟩, rfl⟩, hq⟩ := hprod0
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq
      have him := congrArg Complex.im hq
      simp at him
      change z.im < 0
      linarith
    have h1 := forall_roots_mem_of_path
      (isOpen_lt Complex.continuous_im continuous_const)
      (fun i _ ↦ continuous_coeff_pencilPolyC hkN hγC continuous_const i)
      hF_deg hF_no_real hF_0
    simpa [F, hγ1] using h1
  -- Let `ε → 0⁺` via continuity of roots: every root of `pencilPolyC k B A` has `z.im ≤ 0`.
  have hBne : elemSymmMatrixC k (B.map Complex.ofReal) ≠ 0 := by
    rw [elemSymmMatrixC_ofReal]
    exact Complex.ofReal_ne_zero.mpr (hB.2 k hk1 le_rfl).ne'
  have hle0 : ∀ z ∈ (pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)).roots,
      z.im ≤ 0 := by
    let P : ℝ → Polynomial ℂ := fun ε ↦
      pencilPolyC k (B.map Complex.ofReal)
        (A.map Complex.ofReal + (Complex.I * ε) • (1 : Matrix (Fin N) (Fin N) ℂ))
    have hP_cont : ∀ i ≤ k, ContinuousAt (fun ε ↦ (P ε).coeff i) 0 := fun i _ ↦
      (continuous_coeff_pencilPolyC hkN continuous_const
        (continuous_const.add
          ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)) i).continuousAt
    have hP_deg : ∀ᶠ ε in 𝓝 (0 : ℝ), (P ε).degree = k :=
      Eventually.of_forall fun ε ↦ pencilPolyC_degree_eq hkN hBne
    have hPne : ∀ ε : ℝ, P ε ≠ 0 := fun ε h0 ↦ by
      have h := pencilPolyC_degree_eq (A := A.map Complex.ofReal + (Complex.I * ε) • 1) hkN hBne
      rw [show pencilPolyC k (B.map Complex.ofReal)
        (A.map Complex.ofReal + (Complex.I * ε) • 1) = P ε from rfl, h0,
        Polynomial.degree_zero] at h
      exact absurd h (by simp)
    intro z hz
    by_contra hpos
    push Not at hpos
    have hev := Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hP_cont hP_deg hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith
    obtain ⟨a, b, ha, hb, hab⟩ := hball hdist
    have hP0_eq : P 0 = pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal) := by
      simp [P]
    have hP0ne : P 0 ≠ 0 := hPne 0
    have hprod0 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (a i))).eval z = 0 := by
      have hz0 : (P 0).eval z = 0 := (Polynomial.mem_roots hP0ne).mp (hP0_eq ▸ hz)
      rw [ha, Polynomial.eval_mul, Polynomial.eval_C] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hP0ne)
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨i, _, hi⟩ := hprod0
    have hza : z = a i := sub_eq_zero.mp (by simpa using hi)
    have hbi_root : b i ∈ (P (δ / 2)).roots := by
      rw [Polynomial.mem_roots (hPne (δ / 2)), Polynomial.IsRoot, hb, Polynomial.eval_mul,
        Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    have hbi_neg : (b i).im < 0 := hpert (δ / 2) hε (b i) hbi_root
    have hdiff : |(a i - b i).im| ≤ ‖a i - b i‖ := Complex.abs_im_le_norm _
    rw [← hza, Complex.sub_im] at hdiff
    have hab' : ‖z - b i‖ < z.im := by simpa [hza] using hab i
    linarith [le_abs_self (z.im - (b i).im)]
  -- Also `pencilPolyC k B A` has real coefficients, so conjugate of a root is a root.
  intro z hz
  have hconj : starRingEnd ℂ z ∈
      (pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)).roots := by
    have hne : pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal) ≠ 0 := fun h0 ↦ by
      have h := pencilPolyC_degree_eq (A := A.map Complex.ofReal) hkN hBne
      rw [h0, Polynomial.degree_zero] at h
      exact absurd h (by simp)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, eval_pencilPolyC hkN]
    have hz0 : elemSymmMatrixC k (z • B.map Complex.ofReal + A.map Complex.ofReal) = 0 := by
      rw [← eval_pencilPolyC hkN]; exact (Polynomial.mem_roots hne).mp hz
    have hmap_conj : (z • B.map Complex.ofReal + A.map Complex.ofReal).map (starRingEnd ℂ) =
        (starRingEnd ℂ z) • B.map Complex.ofReal + A.map Complex.ofReal := by
      ext a b; simp
    rw [← hmap_conj]
    simp only [elemSymmMatrixC, hkN, ↓reduceIte] at hz0 ⊢
    have hch := Matrix.charpoly_map
      (z • B.map Complex.ofReal + A.map Complex.ofReal) (starRingEnd ℂ)
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - k)) hch
    rw [Polynomial.coeff_map] at hc
    rw [hc]
    have hconj0 := congrArg (starRingEnd ℂ) hz0
    simpa [map_mul, map_pow] using hconj0
  have h1 := hle0 z hz
  have h2 := hle0 (starRingEnd ℂ z) hconj
  simp only [Complex.conj_im] at h2
  linarith

/-- **Gårding Mixed-Trace Positivity**: if $B \in \Gamma_k$ and $A \in \Gamma_k$, then all roots
of $S_k^{\mathbb{C}}(z B + A)$ are real and strictly negative, so
$\mathrm{tr}(T_{k-1}(B) A) > 0$. -/
theorem trace_newtonMatrix_mul_pos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {B A : Matrix (Fin N) (Fin N) ℝ} (hB : IsStrictKAdmissibleMatrix k B)
    (hA : IsStrictKAdmissibleMatrix k A) :
    0 < (newtonMatrix (k - 1) B * A).trace := by
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_adm⟩ := exists_path_in_strictKAdmissible hk1 hkN hA
  let F : ℝ → Polynomial ℂ := fun s ↦
    pencilPolyC k (B.map Complex.ofReal) ((γ s).map Complex.ofReal)
  have hγC : Continuous fun s ↦ (γ s).map Complex.ofReal :=
    continuous_map_ofReal.comp hγ_cont
  have hF_deg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).degree = k := fun _ _ ↦
    pencilPolyC_degree_eq hkN <| by
      rw [elemSymmMatrixC_ofReal]
      exact Complex.ofReal_ne_zero.mpr (hB.2 k hk1 le_rfl).ne'
  have hF_no_bdry : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ z ∈ (F s).roots, z ∉ frontier {w : ℂ | w.re < 0} := by
    intro s hs z hz hfr
    have hzim : z.im = 0 := garding_hyperbolicity hk1 hkN hB (hγ_adm s hs).1 z hz
    have hzre : z.re = 0 := by
      have hcl : z.re ≤ 0 :=
        Set.mem_ofPred.mp <| closure_minimal (s := {w : ℂ | w.re < 0})
          (t := {w : ℂ | w.re ≤ 0})
          (fun w hw ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hw)))
          (isClosed_le Complex.continuous_re continuous_const) hfr.1
      have hnotlt : ¬ z.re < 0 := by
        have hopen : IsOpen {w : ℂ | w.re < 0} :=
          isOpen_lt Complex.continuous_re continuous_const
        have hnotint := hfr.2
        rw [hopen.interior_eq] at hnotint
        exact hnotint
      linarith
    have hz0 : z = 0 := Complex.ext hzre hzim
    have hFs0 : F s ≠ 0 := fun h0 ↦ by
      have := hF_deg s hs; rw [h0, Polynomial.degree_zero] at this; exact absurd this (by simp)
    have hev : (F s).eval 0 = 0 := by
      conv_lhs => rw [← hz0]
      exact (Polynomial.mem_roots hFs0).mp hz
    rw [show F s = _ from rfl, eval_pencilPolyC hkN, zero_smul, zero_add,
      elemSymmMatrixC_ofReal] at hev
    exact ((hγ_adm s hs).2 k hk1 le_rfl).ne' (Complex.ofReal_eq_zero.mp hev)
  have hF_0 : ∀ z ∈ (F 0).roots, z ∈ {w : ℂ | w.re < 0} := by
    intro z hz
    have hzim : z.im = 0 :=
      garding_hyperbolicity hk1 hkN hB Matrix.isHermitian_one z (by simpa [F, hγ0] using hz)
    have hF0ne : F 0 ≠ 0 := fun h0 ↦ by
      have := hF_deg 0 ⟨le_rfl, zero_le_one⟩; rw [h0, Polynomial.degree_zero] at this
      exact absurd this (by simp)
    have hev : elemSymmMatrixC k
        (z • B.map Complex.ofReal + (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal) = 0 := by
      have h0 : (F 0).eval z = 0 := (Polynomial.mem_roots hF0ne).mp hz
      simpa [F, hγ0, eval_pencilPolyC hkN] using h0
    let r : ℝ := z.re
    have hzr : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
    rw [hzr] at hev
    have hreal : elemSymmMatrix k (r • B + 1) = 0 := by
      have hmap : (r : ℂ) • B.map Complex.ofReal +
          (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal =
          (r • B + 1).map Complex.ofReal := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hmap, elemSymmMatrixC_ofReal] at hev
      exact Complex.ofReal_eq_zero.mp hev
    change r < 0
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hr0 | hrpos
    · rw [← hr0, zero_smul, zero_add, elemSymmMatrix_one_matrix] at hreal
      exact (Nat.cast_pos.mpr (Nat.choose_pos hkN)).ne' hreal
    · have hpos : 0 < elemSymmMatrix k (r • B + 1) := by
        have hmat : r • B + 1 = r • (B + r⁻¹ • 1) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        rw [hmat, elemSymmMatrix_smul]
        exact mul_pos (pow_pos hrpos k)
          ((hB.isKAdmissible.add_pos_smul_one hk1 hkN (inv_pos.mpr hrpos)).2 k hk1 le_rfl)
      linarith
  have hroots_neg : ∀ z ∈ (pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)).roots,
      z.im = 0 ∧ z.re < 0 := by
    have hre := forall_roots_mem_of_path
      (isOpen_lt Complex.continuous_re continuous_const)
      (fun i _ ↦ continuous_coeff_pencilPolyC hkN continuous_const hγC i)
      hF_deg hF_no_bdry hF_0
    intro z hz
    have hz' : z ∈ (F 1).roots := by simpa [F, hγ1] using hz
    exact ⟨garding_hyperbolicity hk1 hkN hB hA.1 z hz, hre z hz'⟩
  -- Compare coeff of `z^(k-1)` in `pencilPolyC k B A` with `trace (newtonMatrix (k - 1) B * A)`.
  set p := pencilPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)
  have hdeg : p.natDegree = k := by
    have hle := pencilPolyC_natDegree_le hkN (B.map Complex.ofReal) (A.map Complex.ofReal)
    have hlead : p.coeff k ≠ 0 := by
      rw [hle.2, elemSymmMatrixC_ofReal]
      exact Complex.ofReal_ne_zero.mpr (hB.2 k hk1 le_rfl).ne'
    exact le_antisymm hle.1 (Polynomial.le_natDegree_of_ne_zero hlead)
  have hp_fac : p = Polynomial.C ((elemSymmMatrix k B : ℝ) : ℂ) *
      (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    have hlead : p.leadingCoeff = ((elemSymmMatrix k B : ℝ) : ℂ) := by
      rw [Polynomial.leadingCoeff, hdeg, (pencilPolyC_natDegree_le hkN _ _).2,
        elemSymmMatrixC_ofReal]
    rw [hlead] at h
    exact h.symm
  -- The `(k - 1)`-th coefficient of `p` equals `S_k(B) * ∑_{r ∈ roots} (-r) > 0`.
  have hcoeff_km1 : p.coeff (k - 1) =
      ((elemSymmMatrix k B : ℝ) : ℂ) * (p.roots.map fun r ↦ -r).sum := by
    have hnext : ∀ (s : Multiset ℂ),
        ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff (s.card - 1) =
          if s.card = 0 then 1 else (s.map fun r ↦ -r).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
          sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_ne s.card 0 with hs0 | hsne
        · have hs_emp : s = 0 := Multiset.card_eq_zero.mp hs0
          subst hs_emp; simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hXcoeff :
              (Polynomial.X * (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff s.card =
                ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff (s.card - 1) := by
            cases hsc : s.card with
            | zero => exact absurd hsc hsne
            | succ d => rw [Polynomial.coeff_X_mul, Nat.add_sub_cancel]
          rw [hXcoeff]
          have hmon : ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).Monic :=
            Polynomial.monic_multiset_prod_of_monic s (fun r ↦ Polynomial.X - Polynomial.C r)
              (fun r _ ↦ Polynomial.monic_X_sub_C r)
          have hdeg_s :
              ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).natDegree = s.card := by
            rw [Polynomial.natDegree_multiset_prod_of_monic
              (s.map fun r ↦ Polynomial.X - Polynomial.C r) (by simp [Polynomial.monic_X_sub_C]),
              Multiset.map_map]
            have h1 :
                s.map (Polynomial.natDegree ∘ fun r : ℂ ↦ Polynomial.X - Polynomial.C r) =
                s.map fun _ ↦ 1 :=
              Multiset.map_congr rfl fun r _ ↦ Polynomial.natDegree_X_sub_C r
            rw [h1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hlead_s :
              ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff s.card = 1 := by
            rw [← hdeg_s]; exact hmon.leadingCoeff
          rw [ih, hlead_s, mul_one, Multiset.map_cons, Multiset.sum_cons]
          simp only [hsne, ↓reduceIte]
          ring
    have hcard : p.roots.card = k := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
    conv_lhs => rw [hp_fac]
    rw [Polynomial.coeff_C_mul, ← hcard, hnext p.roots]
    simp [hcard, show k ≠ 0 by omega]
  have hcoeff_tr : p.coeff (k - 1) = (((newtonMatrix (k - 1) B * A).trace : ℝ) : ℂ) :=
    pencilPolyC_coeff_sub_one hk1 hkN B A
  have hre : (newtonMatrix (k - 1) B * A).trace =
      elemSymmMatrix k B * (p.roots.map fun r ↦ -r.re).sum := by
    have h := congrArg Complex.re (hcoeff_tr.symm.trans hcoeff_km1)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    rw [h]
    congr 1
    have hsum_re : ∀ s : Multiset ℂ,
        (s.map fun r ↦ -r).sum.re = (s.map fun r ↦ -r.re).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    exact hsum_re p.roots
  rw [hre]
  have hsum_pos : 0 < (p.roots.map fun r ↦ -r.re).sum := by
    have hcard : 0 < p.roots.card := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]; omega
    obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    have hmem : -r₀.re ∈ p.roots.map fun r ↦ -r.re := Multiset.mem_map_of_mem _ hr₀
    have hall : ∀ x ∈ p.roots.map fun r ↦ -r.re, 0 ≤ x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      linarith [(hroots_neg r hr).2]
    have hpos0 : 0 < -r₀.re := by linarith [(hroots_neg r₀ hr₀).2]
    exact lt_of_lt_of_le hpos0 (Multiset.single_le_sum hall _ hmem)
  exact mul_pos (hB.2 k hk1 le_rfl) hsum_pos

/-- **Gårding Mixed-Trace Nonnegativity**: for all $B \in \overline{\Gamma}_k$ and
$A \in \overline{\Gamma}_k$, $\mathrm{tr}(T_{k-1}(B) A) \ge 0$. -/
theorem trace_newtonMatrix_mul_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {B A : Matrix (Fin N) (Fin N) ℝ} (hB : IsKAdmissibleMatrix k B)
    (hA : IsKAdmissibleMatrix k A) :
    0 ≤ (newtonMatrix (k - 1) B * A).trace := by
  have htend : Tendsto (fun δ : ℝ ↦
      (newtonMatrix (k - 1) (B + δ • 1) * (A + δ • 1)).trace)
      (𝓝[>] 0) (𝓝 ((newtonMatrix (k - 1) B * A).trace)) := by
    have hcont : Continuous fun δ : ℝ ↦
        (newtonMatrix (k - 1) (B + δ • 1) * (A + δ • 1)).trace :=
      continuous_id.matrix_trace.comp
        (((continuous_newtonMatrix (k - 1)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).mul
          (continuous_const.add (continuous_id.smul continuous_const)))
    have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [zero_smul, add_zero] using h0
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦
    (trace_newtonMatrix_mul_pos hk1 hkN
      (hB.add_pos_smul_one hk1 hkN hδ) (hA.add_pos_smul_one hk1 hkN hδ)).le)

/-- **Dual-Cone Characterization of $\overline{\Gamma}_k$**:
a symmetric matrix $A$ lies in $\overline{\Gamma}_k$ if and only if
$\mathrm{tr}(T_{k-1}(B) A) \ge 0$ for every $B \in \Gamma_k$. -/
theorem isKAdmissibleMatrix_iff_forall_trace_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    IsKAdmissibleMatrix k A ↔
      ∀ B : Matrix (Fin N) (Fin N) ℝ, IsStrictKAdmissibleMatrix k B →
        0 ≤ (newtonMatrix (k - 1) B * A).trace := by
  constructor
  · intro hAdm B hB
    exact trace_newtonMatrix_mul_nonneg hk1 hkN hB.isKAdmissible hAdm
  · intro hdual
    by_contra hnot
    obtain ⟨tstar, htpos, hadm, ht0, htle⟩ :=
      exists_shift_on_boundary_of_not_isKAdmissible hk1 hkN hA hnot
    let ε : ℝ := tstar / (k : ℝ)
    have hε : 0 < ε := div_pos htpos (Nat.cast_pos.mpr (by omega))
    let B : Matrix (Fin N) (Fin N) ℝ := A + (tstar + ε) • 1
    have hB : IsStrictKAdmissibleMatrix k B := by
      have hEq : B = (A + tstar • 1) + ε • 1 := by simp [B, add_smul, add_assoc]
      rw [hEq]
      exact hadm.add_pos_smul_one hk1 hkN hε
    have hge := hdual B hB
    have hA_eq : A = B - (tstar + ε) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      simp only [B, add_sub_cancel_right]
    have htr_id : (newtonMatrix (k - 1) B * A).trace =
        (k : ℝ) * (shiftSymmPoly k A).eval (tstar + ε) -
          (tstar + ε) * (shiftSymmPoly k A).derivative.eval (tstar + ε) := by
      rw [hA_eq, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, trace_newtonMatrix_mul, Nat.sub_add_cancel hk1,
        trace_newtonMatrix (by omega), derivative_shiftSymmPoly hk1 hkN,
        Polynomial.eval_mul, Polynomial.eval_C, eval_shiftSymmPoly hkN,
        eval_shiftSymmPoly (by omega)]
      have hN : N - (k - 1) = N - k + 1 := by omega
      rw [hN, sub_add_cancel]
    -- Use `p(t) = C(N, k) * ∏ (t - r_j)` to bound `p'(tstar + ε) ≥ ε⁻¹ * p(tstar + ε)`.
    have hp_pos : 0 < (shiftSymmPoly k A).eval (tstar + ε) := by
      rw [eval_shiftSymmPoly hkN]; exact hB.2 k hk1 le_rfl
    have hder_ge : ε⁻¹ * (shiftSymmPoly k A).eval (tstar + ε) ≤
        (shiftSymmPoly k A).derivative.eval (tstar + ε) := by
      have hfac := shiftSymmPoly_eq_C_mul_prod_roots hkN hA
      have hder_prod : ∀ (s : Multiset ℝ) (t : ℝ), (∀ r ∈ s, r < t) →
          ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).derivative.eval t =
            ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval t *
              (s.map fun r ↦ (t - r)⁻¹).sum := by
        intro s t hlt
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have ha : a < t := hlt a (Multiset.mem_cons_self a s)
          have hs' : ∀ r ∈ s, r < t := fun r hr ↦ hlt r (Multiset.mem_cons_of_mem hr)
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
            Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            ih hs', Multiset.map_cons, Multiset.sum_cons]
          have hta : t - a ≠ 0 := sub_ne_zero.mpr ha.ne'
          field_simp [hta]
      have hlt_all : ∀ r ∈ (shiftSymmPoly k A).roots, r < tstar + ε := fun r hr ↦ by
        linarith [htle r hr]
      have hder_eval : (shiftSymmPoly k A).derivative.eval (tstar + ε) =
          (shiftSymmPoly k A).eval (tstar + ε) *
            ((shiftSymmPoly k A).roots.map fun r ↦ (tstar + ε - r)⁻¹).sum := by
        conv_lhs => rw [hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          hder_prod _ _ hlt_all]
        conv_rhs => arg 1; rw [hfac, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      rw [hder_eval, mul_comm (ε⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
      have hp_ne : shiftSymmPoly k A ≠ 0 := fun h0 ↦ by
        have hlc := leadingCoeff_shiftSymmPoly hkN A
        rw [h0, Polynomial.leadingCoeff_zero] at hlc
        exact (Nat.cast_pos.mpr (Nat.choose_pos hkN)).ne hlc
      have htmem : tstar ∈ (shiftSymmPoly k A).roots := by
        rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot, eval_shiftSymmPoly hkN]
        exact ht0
      have hmem : ε⁻¹ ∈ (shiftSymmPoly k A).roots.map fun r ↦ (tstar + ε - r)⁻¹ := by
        have h : (tstar + ε - tstar)⁻¹ = ε⁻¹ := by ring_nf
        rw [← h]
        exact Multiset.mem_map_of_mem _ htmem
      have hall : ∀ x ∈ (shiftSymmPoly k A).roots.map fun r ↦ (tstar + ε - r)⁻¹,
          0 ≤ x := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact inv_nonneg.mpr (by linarith [hlt_all r hr])
      exact Multiset.single_le_sum hall _ hmem
    have htr_neg : (newtonMatrix (k - 1) B * A).trace < 0 := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hratio : (tstar + ε) * ε⁻¹ = (k : ℝ) + 1 := by
        simp only [ε]
        field_simp [hk_ne, htpos.ne']
      have hmul := mul_le_mul_of_nonneg_left hder_ge (by linarith : (0 : ℝ) ≤ tstar + ε)
      have hcalc : (tstar + ε) * (ε⁻¹ * (shiftSymmPoly k A).eval (tstar + ε)) =
          ((k : ℝ) + 1) * (shiftSymmPoly k A).eval (tstar + ε) := by
        rw [← mul_assoc, hratio]
      rw [htr_id]
      linarith
    linarith

/-! ### Corollaries: Order Monotonicity, PSD Inclusion, PSD of $T_m$, Convexity, Monotonicity -/

/-- Order monotonicity of closed Gårding cones: $\overline{\Gamma}_k \subseteq \overline{\Gamma}_j$
for $j \le k$. -/
theorem IsKAdmissibleMatrix.mono_order {j k : ℕ} (hjk : j ≤ k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) : IsKAdmissibleMatrix j A := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  exact (isKAdmissibleMatrix_iff j A).mpr ⟨hA'.1, fun i hi1 hij ↦ hA'.2 i hi1 (hij.trans hjk)⟩

/-- Every real positive semidefinite matrix belongs to $\overline{\Gamma}_k$ for $1 \le k \le N$. -/
theorem isKAdmissibleMatrix_of_posSemidef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) : IsKAdmissibleMatrix k A := by
  have hN1 : 1 ≤ N := hk1.trans hkN
  have hAdmN : IsKAdmissibleMatrix N A := by
    rw [isKAdmissibleMatrix_iff_roots_nonpos hN1 le_rfl hA.isHermitian]
    intro r hr
    by_contra hpos
    push Not at hpos
    have hp_ne : shiftSymmPoly N A ≠ 0 := fun h0 ↦ by
      have hlc := leadingCoeff_shiftSymmPoly le_rfl A
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact (Nat.cast_pos.mpr (Nat.choose_pos le_rfl)).ne hlc
    have h0 : elemSymmMatrix N (A + r • 1) = 0 := by
      rw [← eval_shiftSymmPoly le_rfl]; exact (Polynomial.mem_roots hp_ne).mp hr
    have hpd : (A + r • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hA.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r)),
        fun x hx ↦ ?_⟩
      have hAx : 0 ≤ star x ⬝ᵥ (A *ᵥ x) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
      have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (f := fun j ↦ x j * x j) (fun j _ ↦ mul_self_nonneg _)
            (Finset.mem_univ i))
      have h1 : star x ⬝ᵥ ((A + r • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) =
          star x ⬝ᵥ (A *ᵥ x) + r * (x ⬝ᵥ x) := by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, star_trivial]
      rw [h1]
      nlinarith
    have hdet_pos : 0 < (A + r • (1 : Matrix (Fin N) (Fin N) ℝ)).det := hpd.det_pos
    rw [elemSymmMatrix_self] at h0
    linarith
  exact hAdmN.mono_order hkN

/-- Every symmetric rank-1 positive semidefinite matrix $v v^T$ belongs to $\overline{\Gamma}_k$. -/
theorem isKAdmissibleMatrix_vecMulVec_self {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (v : Fin N → ℝ) :
    IsKAdmissibleMatrix k (Matrix.vecMulVec v v) := by
  refine isKAdmissibleMatrix_of_posSemidef hk1 hkN ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      calc ∑ i : Fin N, x i * ∑ j : Fin N, v i * v j * x j
          = ∑ i : Fin N, (x i * v i) * ∑ j : Fin N, v j * x j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin N, v i * x i) * ∑ j : Fin N, v j * x j := by
              rw [← Finset.sum_mul]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [this]
    exact sq_nonneg _

/-- **Positive Semidefiniteness of Newton Matrices**: if $A \in \overline{\Gamma}_k$ and $m < k$,
then $T_m(A)$ is symmetric positive semidefinite. -/
theorem newtonMatrix_posSemidef {k m : ℕ} (hmk : m < k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) :
    (newtonMatrix m A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨newtonMatrix_isHermitian m ((isKAdmissibleMatrix_iff k A).mp hA).1, fun v ↦ ?_⟩
  have htr : star v ⬝ᵥ (newtonMatrix m A *ᵥ v) =
      (newtonMatrix m A * Matrix.vecMulVec v v).trace := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr]
  have hAdm := hA.mono_order (Nat.succ_le_of_lt hmk)
  have hrank1 := isKAdmissibleMatrix_vecMulVec_self (Nat.succ_pos m) (by omega) v
  have h := trace_newtonMatrix_mul_nonneg (Nat.succ_pos m) (by omega) hAdm hrank1
  simpa using h

/-- **Convex Cone Property (Addition)**: $\overline{\Gamma}_k$ is closed under matrix addition. -/
theorem IsKAdmissibleMatrix.add {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hB : IsKAdmissibleMatrix k B) : IsKAdmissibleMatrix k (A + B) := by
  have hAB_herm : (A + B).IsHermitian :=
    ((isKAdmissibleMatrix_iff k A).mp hA).1.add ((isKAdmissibleMatrix_iff k B).mp hB).1
  rw [isKAdmissibleMatrix_iff_forall_trace_nonneg hk1 hkN hAB_herm]
  intro C hC
  rw [mul_add, Matrix.trace_add]
  exact add_nonneg (trace_newtonMatrix_mul_nonneg hk1 hkN hC.isKAdmissible hA)
    (trace_newtonMatrix_mul_nonneg hk1 hkN hC.isKAdmissible hB)

/-- **Convex Cone Property (Nonnegative Scaling)**: $\overline{\Gamma}_k$ is closed under
multiplication by nonnegative scalars. -/
theorem IsKAdmissibleMatrix.smul {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) : IsKAdmissibleMatrix k (c • A) := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  refine (isKAdmissibleMatrix_iff k (c • A)).mpr
    ⟨hA'.1.smul (IsSelfAdjoint.all c), fun j hj1 hjk ↦ ?_⟩
  rw [elemSymmMatrix_smul]
  exact mul_nonneg (pow_nonneg hc j) (hA'.2 j hj1 hjk)

/-- **Monotonicity of $S_j$ on $\overline{\Gamma}_k$**: for $A, B \in \overline{\Gamma}_k$ and
$1 \le j \le k$, $S_j(A) \le S_j(A + B)$. -/
theorem elemSymmMatrix_le_add {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix j A ≤ elemSymmMatrix j (A + B) := by
  let f : ℝ → ℝ := fun t ↦ elemSymmMatrix j (A + t • B)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((newtonMatrix (j - 1) (A + t • B) * B).trace) t := by
    intro t _
    have h := hasDerivAt_elemSymmMatrix_add_smul (j - 1) (by omega) (A + t • B) B
    rw [Nat.sub_add_cancel hj1] at h
    have hcomp := (h.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm).congr_deriv
      (mul_one _)
    convert hcomp using 1
    funext s
    change elemSymmMatrix j (A + s • B) = elemSymmMatrix j (A + t • B + (s - t) • B)
    congr 1
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hf_deriv t htIcc).deriv]
    have hAtB : IsKAdmissibleMatrix j (A + t • B) :=
      (hA.mono_order hjk).add hj1 (hjk.trans hkN) ((hB.mono_order hjk).smul htIcc.1)
    exact trace_newtonMatrix_mul_nonneg hj1 (hjk.trans hkN) hAtB (hB.mono_order hjk)
  have h01 := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa [f] using h01

private lemma dotProduct_single_mulVec (T : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (T *ᵥ Pi.single j (1 : ℝ)) = T i j := by
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Cauchy–Schwarz inequality for a real symmetric positive semidefinite matrix $T$:
$|u^T T v| \le \sqrt{u^T T u} \cdot \sqrt{v^T T v}$. -/
theorem abs_dotProduct_mulVec_le_of_posSemidef {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (u v : Fin N → ℝ) :
    |u ⬝ᵥ (T *ᵥ v)| ≤
      Real.sqrt (u ⬝ᵥ (T *ᵥ u)) * Real.sqrt (v ⬝ᵥ (T *ᵥ v)) := by
  have hsym : ∀ x y : Fin N → ℝ, x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
    intro x y
    have hTtr : Tᵀ = T := by
      have h := hT.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    calc x ⬝ᵥ (T *ᵥ y) = (x ᵥ* T) ⬝ᵥ y := Matrix.dotProduct_mulVec x T y
      _ = (Tᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (T *ᵥ x) := by rw [hTtr, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ (u ⬝ᵥ (T *ᵥ u)) * t ^ 2 + 2 * (u ⬝ᵥ (T *ᵥ v)) * t +
      (v ⬝ᵥ (T *ᵥ v)) := by
    intro t
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 (t • u + v)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym v u] at h0
    linarith
  have hu0 : 0 ≤ u ⬝ᵥ (T *ᵥ u) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 u
  have hv0 : 0 ≤ v ⬝ᵥ (T *ᵥ v) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 v
  have hsq : (u ⬝ᵥ (T *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (T *ᵥ u)) * (v ⬝ᵥ (T *ᵥ v)) := by
    set a := u ⬝ᵥ (T *ᵥ u)
    set b := u ⬝ᵥ (T *ᵥ v)
    set c := v ⬝ᵥ (T *ᵥ v)
    rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * b * t + c := fun t ↦ by
        have := hquad t; rw [← hu_eq, zero_mul, zero_add] at this; exact this
      by_contra hlt
      push Not at hlt
      rw [← hu_eq, zero_mul] at hlt
      have hne : b ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hlt; exact lt_irrefl 0 hlt
      have hbad := hlin (-(c + 1) / (2 * b))
      have hcancel : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp [hne]
      linarith
    · have hmin := hquad (-b / a)
      have hcalc : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
        field_simp [hu_pos.ne']; ring
      rw [hcalc] at hmin
      have hnum := (div_nonneg_iff.mp hmin).resolve_right (fun h ↦ by linarith)
      linarith
  rw [← Real.sqrt_mul hu0, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Quadratic-form trace bound for a real symmetric positive semidefinite matrix $T$:
$v^T T v \le \mathrm{tr}(T) \cdot (v \cdot v)$. -/
theorem dotProduct_mulVec_le_trace_mul_dotProduct_of_posSemidef {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (v : Fin N → ℝ) :
    v ⬝ᵥ (T *ᵥ v) ≤ T.trace * (v ⬝ᵥ v) := by
  have hdiag : ∀ i : Fin N, 0 ≤ T i i := fun i ↦ by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 (Pi.single i 1)
    rwa [star_trivial, dotProduct_single_mulVec] at h
  have hentry : ∀ i j : Fin N, |T i j| ≤ Real.sqrt (T i i) * Real.sqrt (T j j) := fun i j ↦ by
    have h := abs_dotProduct_mulVec_le_of_posSemidef hT (Pi.single i 1) (Pi.single j 1)
    rwa [dotProduct_single_mulVec, dotProduct_single_mulVec, dotProduct_single_mulVec] at h
  set S : ℝ :=
    ∑ i : Fin N, ∑ j : Fin N, |v i| * (Real.sqrt (T i i) * Real.sqrt (T j j)) * |v j|
  have hle : v ⬝ᵥ (T *ᵥ v) ≤ S := by
    simp only [S, dotProduct, Matrix.mulVec]
    calc ∑ i : Fin N, v i * ∑ j : Fin N, T i j * v j
        = ∑ i : Fin N, ∑ j : Fin N, v i * T i j * v j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, |v i| * |T i j| * |v j| := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := le_abs_self (v i * T i j * v j)
            rwa [abs_mul, abs_mul] at h1
      _ ≤ S := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)) (abs_nonneg _)
  have hfac : S = (∑ i : Fin N, Real.sqrt (T i i) * |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : (∑ i : Fin N, Real.sqrt (T i i) * |v i|) ^ 2 ≤
      (∑ i : Fin N, (Real.sqrt (T i i)) ^ 2) * ∑ i : Fin N, |v i| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ Real.sqrt (T i i)) (fun i ↦ |v i|)
  have hsumT : ∑ i : Fin N, (Real.sqrt (T i i)) ^ 2 = T.trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hdiag i)
  have hsumv : ∑ i : Fin N, |v i| ^ 2 = v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq]
  calc v ⬝ᵥ (T *ᵥ v)
      ≤ S := hle
    _ = (∑ i : Fin N, Real.sqrt (T i i) * |v i|) ^ 2 := hfac
    _ ≤ (∑ i : Fin N, (Real.sqrt (T i i)) ^ 2) * ∑ i : Fin N, |v i| ^ 2 := hcs
    _ = T.trace * (v ⬝ᵥ v) := by rw [hsumT, hsumv]

/-- Entrywise bound for a real symmetric positive semidefinite matrix $T$:
$|T_{ij}| \le \mathrm{tr}(T)$. -/
theorem abs_apply_le_trace_of_posSemidef {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (i j : Fin N) : |T i j| ≤ T.trace := by
  have hdiag : ∀ l : Fin N, 0 ≤ T l l := fun l ↦ by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 (Pi.single l 1)
    rwa [star_trivial, dotProduct_single_mulVec] at h
  have hle_tr : ∀ l : Fin N, T l l ≤ T.trace := fun l ↦
    Finset.single_le_sum (fun m _ ↦ hdiag m) (Finset.mem_univ l)
  have h := abs_dotProduct_mulVec_le_of_posSemidef hT (Pi.single i 1) (Pi.single j 1)
  have hij : |T i j| ≤ Real.sqrt (T i i) * Real.sqrt (T j j) := by
    rwa [dotProduct_single_mulVec, dotProduct_single_mulVec, dotProduct_single_mulVec] at h
  have h1 : Real.sqrt (T i i) ≤ Real.sqrt T.trace := Real.sqrt_le_sqrt (hle_tr i)
  have h2 : Real.sqrt (T j j) ≤ Real.sqrt T.trace := Real.sqrt_le_sqrt (hle_tr j)
  have htr0 : 0 ≤ T.trace := Finset.sum_nonneg fun l _ ↦ hdiag l
  calc |T i j| ≤ Real.sqrt (T i i) * Real.sqrt (T j j) := hij
    _ ≤ Real.sqrt T.trace * Real.sqrt T.trace :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = T.trace := Real.mul_self_sqrt htr0

/-- Trace-product bound for a real symmetric positive semidefinite matrix $T$ and any matrix $M$:
$|\mathrm{tr}(T M)| \le \mathrm{tr}(T) \cdot \sum_{i,j} |M_{ij}|$. -/
theorem abs_trace_mul_le_of_posSemidef {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (M : Matrix (Fin N) (Fin N) ℝ) :
    |(T * M).trace| ≤ T.trace * ∑ i : Fin N, ∑ j : Fin N, |M i j| := by
  calc |(T * M).trace|
      = |∑ i : Fin N, ∑ j : Fin N, T i j * M j i| := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ ≤ ∑ i : Fin N, |∑ j : Fin N, T i j * M j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, |T i j * M j i| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, T.trace * |M j i| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_trace_of_posSemidef hT i j) (abs_nonneg _)
    _ = T.trace * ∑ i : Fin N, ∑ j : Fin N, |M j i| := by
        simp only [← Finset.mul_sum]
    _ = T.trace * ∑ i : Fin N, ∑ j : Fin N, |M i j| := by
        rw [Finset.sum_comm]

end GardingConeDuality

section Witnesses

/-- Non-vacuity witness: the $2 \times 2$ identity matrix lies in $\overline{\Gamma}_2$. -/
theorem isKAdmissibleMatrix_two_one :
    IsKAdmissibleMatrix 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  isKAdmissibleMatrix_one_matrix 2

/-- Complex elementary symmetric invariant of the $2 \times 2$ identity matrix:
$S_2^{\mathbb{C}}(I_2) = 1$. -/
theorem elemSymmMatrixC_two_one :
    elemSymmMatrixC 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1, elemSymmMatrixC_ofReal, elemSymmMatrix_one_matrix]
  norm_num

/-- Non-tautology witness: $\mathrm{diag}(1, -1)$ has determinant $-1 < 0$ and therefore does not
lie in $\overline{\Gamma}_2$. -/
theorem not_isKAdmissibleMatrix_two_diag_one_neg_one :
    ¬ IsKAdmissibleMatrix 2
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) := by
  intro h
  have h2 := ((isKAdmissibleMatrix_iff 2 _).mp h).2 2 (by norm_num) le_rfl
  rw [elemSymmMatrix_self, Matrix.det_diagonal, Fin.prod_univ_two] at h2
  norm_num at h2

end Witnesses

end TauCeti.PDE
