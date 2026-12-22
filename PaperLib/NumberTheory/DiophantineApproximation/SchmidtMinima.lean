/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Rank
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
public import TauCeti.NumberTheory.Height.Subspace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.LinearForm
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Successive Minima, Minkowski's Second Theorem, and Cofactor Duals

This file develops the geometry of numbers for approximation domains
`TauCeti.NumberField.approxDomain S₀ L c Q` over a number field `K`:

1. `exists_realizing_basis`, `minkowski_prod_successiveMinimum_bounds`, and
   `successiveMinimum_poly_bounds`: uniform two-sided Minkowski bounds on the product of successive
   minima and polynomial bounds on each individual minimum.
2. `augMat`, `cofactorVec`, and their matrix-transformed cofactor identities: the canonical normal
   vector `M₀` of the first `n - 1` vectors of a realizing basis and its local dual coordinates.
-/

public section

namespace NumberField.SchmidtMinima

open Finset MeasureTheory Module NumberField NumberField.mixedEmbedding Real
open TauCeti.NumberField
open scoped Matrix Pointwise

/-! ### Section 1: Realizing Bases and Uniform Minkowski Bounds -/

section Minkowski

variable {K : Type*} [Field K] [NumberField K]

/-- Package `approxBody L c Q` as a `ConvexBody` when `L` is linearly independent at all infinite
places and `0 < Q`. -/
private noncomputable def approxConvexBody {n : ℕ}
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ConvexBody (Fin n → mixedSpace K) :=
  ⟨approxBody L c Q, convex_approxBody L c Q, isCompact_approxBody hLinf c Q,
    ⟨0, mem_of_mem_nhds (approxBody_mem_nhds_zero L c hQ)⟩⟩

private lemma coe_approxConvexBody {n : ℕ}
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    (approxConvexBody hLinf c hQ : Set (Fin n → mixedSpace K)) = approxBody L c Q :=
  ConvexBody.coe_mk _ _ _ _

private lemma zero_mem_interior_approxConvexBody {n : ℕ}
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    (0 : Fin n → mixedSpace K) ∈
      interior (approxConvexBody hLinf c hQ : Set (Fin n → mixedSpace K)) := by
  rw [coe_approxConvexBody]
  exact mem_interior_iff_mem_nhds.mpr (approxBody_mem_nhds_zero L c hQ)

omit [NumberField K] in
/-- Membership of a coordinatewise mixed embedding in a positive dilate `t • approxBody L c Q`
unfolds directly to `v (L v i x) ≤ t * Q ^ c v i` at every infinite place `v`. -/
theorem mixedEmbedding_mem_smul_approxBody_iff {n : ℕ}
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    {c : AbsoluteValue K ℝ → Fin n → ℝ} {Q t : ℝ} (ht : 0 < t) {x : Fin n → K} :
    (fun j ↦ mixedEmbedding K (x j)) ∈ t • approxBody L c Q ↔
      ∀ (v : InfinitePlace K) (i : Fin n), v (L v.val i x) ≤ t * Q ^ c v.val i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_approxBody]
  refine forall₂_congr fun v i ↦ ?_
  have hsum :
      ∑ j : Fin n, mixedEmbedding K (L v.val i (Pi.basisFun K (Fin n) j)) *
        (t⁻¹ • fun k ↦ mixedEmbedding K (x k)) j =
      t⁻¹ • mixedEmbedding K (L v.val i x) := by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum,
      sum_mixedEmbedding_mul_mixedEmbedding]
  rw [hsum, normAtPlace_smul, abs_of_pos (inv_pos.mpr ht),
    normAtPlace_apply, inv_mul_le_iff₀ ht]

/-- Existence of a `K`-basis `x : Fin n → Fin n → K` realizing all `n` successive minima of
`(approxModule S₀ L c Q, approxBody L c Q)`. -/
theorem exists_realizing_basis {n : ℕ}
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ∃ x : Fin n → Fin n → K,
      LinearIndependent K x ∧
      (∀ l, x l ∈ approxModule S₀ L c Q) ∧
      ∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q := by
  classical
  let _ := discreteTopology_mixedImage_approxModule hLfin c Q
  let _ := isZLattice_mixedImage_approxModule hLfin c hQ.ne'
  set B := approxConvexBody hLinf c hQ
  obtain ⟨x, hx, hxB⟩ := Submodule.exists_linearIndependent_mem_smul_successiveMinimum
    (Λ := approxModule S₀ L c Q) (zero_mem_interior_approxConvexBody hLinf c hQ)
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  refine ⟨x ∘ e, hx.comp e e.injective, fun l ↦ (hxB (e l)).1, fun l ↦ ?_⟩
  have hval : ((e l : Fin (Fintype.card (Fin n))) : ℕ) = (l : ℕ) := rfl
  simpa only [Function.comp_apply, coe_approxConvexBody, hval] using (hxB (e l)).2

/-- Positivity of the `l`-th successive minimum for `l < n`. -/
theorem successiveMinimum_approx_pos {n : ℕ}
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) {l : ℕ} (hl : l < n) :
    0 < (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l := by
  classical
  let _ := discreteTopology_mixedImage_approxModule hLfin c Q
  let _ := isZLattice_mixedImage_approxModule hLfin c hQ.ne'
  have hpos := Submodule.successiveMinimum_pos (Λ := approxModule S₀ L c Q)
    (zero_mem_interior_approxConvexBody hLinf c hQ) (by simpa using hl)
  simpa only [coe_approxConvexBody] using hpos

/-- Monotonicity of successive minima below `n`. -/
theorem successiveMinimum_approx_mono {n : ℕ}
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) :
    (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) i ≤
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) j := by
  classical
  let _ := discreteTopology_mixedImage_approxModule hLfin c Q
  let _ := isZLattice_mixedImage_approxModule hLfin c hQ.ne'
  have hmono := Submodule.monotoneOn_successiveMinimum (Λ := approxModule S₀ L c Q)
    (zero_mem_interior_approxConvexBody hLinf c hQ)
  have hi : i ∈ Set.Iio (Fintype.card (Fin n)) := by simp; omega
  have hj' : j ∈ Set.Iio (Fintype.card (Fin n)) := by simp; omega
  simpa only [coe_approxConvexBody] using hmono hi hj' hij

/-- **Uniform Minkowski's Second Theorem for approximation domains**.
There exist positive constants `A₁, A₂` depending only on `K, n, S₀, L` (independent of both `c`
and `Q`) such that for every exponent family `c` and every `Q > 0`:
`A₁ * Q ^ (-approxWeight S₀ c) ≤ (∏ l : Fin n, μ(Q, l)) ^ [K : ℚ] ≤ A₂ * Q ^ (-approxWeight S₀ c)`.
-/
theorem minkowski_prod_successiveMinimum_bounds {n : ℕ}
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧
      ∀ (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ}, 0 < Q →
        A₁ * Q ^ (-approxWeight S₀ c) ≤
          (∏ l : Fin n, (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l) ^
            finrank ℚ K ∧
        (∏ l : Fin n, (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l) ^
            finrank ℚ K ≤
          A₂ * Q ^ (-approxWeight S₀ c) := by
  classical
  let D : ℕ := finrank ℚ K
  -- Constant for the lower bound (from Leibniz determinant expansion + product formula).
  let C_inf : InfinitePlace K → ℝ := fun v ↦
    (n.factorial : ℝ) / v (LinearMap.det (LinearMap.pi (L v.val)))
  let C_fin : FinitePlace K → ℝ := fun v ↦
    (v (LinearMap.det (LinearMap.pi (L v.val))))⁻¹
  have hC_inf_pos (v : InfinitePlace K) : 0 < C_inf v :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (InfinitePlace.pos_iff.mpr (hLinf v).det_pi_ne_zero)
  have hC_fin_pos (v : FinitePlace K) (hv : v ∈ S₀) : 0 < C_fin v :=
    inv_pos.mpr (FinitePlace.pos_iff.mpr (hLfin v hv).det_pi_ne_zero)
  let C_lo : ℝ := (∏ v : InfinitePlace K, C_inf v ^ v.mult) * ∏ v ∈ S₀, C_fin v
  have hC_lo_pos : 0 < C_lo :=
    mul_pos (prod_pos fun v _ ↦ pow_pos (hC_inf_pos v) _) (prod_pos hC_fin_pos)
  let A₁ : ℝ := C_lo⁻¹
  -- Constant for the upper bound (from Minkowski's 2nd theorem + `le_volume_div_covolume`).
  let N_S₀ : ℝ := ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ n
  have hN_S₀_pos : 0 < N_S₀ := prod_pos fun v _ ↦ pow_pos
    (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos) n
  let A₂ : ℝ := (2 : ℝ) ^ (D * n) * N_S₀ / approxConst S₀ L
  have hA₂_pos : 0 < A₂ := div_pos (mul_pos (by positivity) hN_S₀_pos)
    (approxConst_pos hLinf hLfin)
  refine ⟨A₁, A₂, inv_pos.mpr hC_lo_pos, hA₂_pos, fun c Q hQ ↦ ⟨?_, ?_⟩⟩
  · -- Lower bound via realizing basis determinant and fundamental inequality.
    set μ : Fin n → ℝ := fun l ↦
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l
    have hμ_pos (l : Fin n) : 0 < μ l := successiveMinimum_approx_pos hLinf hLfin c hQ l.isLt
    obtain ⟨x, hx_li, hx_mod, hx_body⟩ := exists_realizing_basis hLinf hLfin c hQ
    have hdet_ne : (Matrix.of x).det ≠ 0 := by
      rw [← Pi.basisFun_det_apply]
      exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
        ⟨hx_li, hx_li.span_eq_top_of_card_eq_finrank'
          (Module.finrank_fintype_fun_eq_card K).symm⟩).ne_zero
    have hdet_out (v : FinitePlace K) (hv : v ∉ S₀) : v (Matrix.of x).det ≤ 1 := by
      have h := Matrix.abv_det_le_prod_of_le (Matrix.of x) v.add_le
        (b := fun _ ↦ (1 : ℝ)) fun k j ↦ (mem_approxModule.mp (hx_mod k)).2 v hv j
      simp only [prod_const_one] at h
      exact h
    have hone := NumberField.one_le_prod_apply_of_forall_le_one S₀ hdet_ne hdet_out
    have hinf_det (v : InfinitePlace K) :
        v (Matrix.of x).det ≤ C_inf v * (∏ l : Fin n, μ l) * ∏ i : Fin n, Q ^ c v.val i := by
      have hdv : 0 < v (LinearMap.det (LinearMap.pi (L v.val))) :=
        InfinitePlace.pos_iff.mpr (hLinf v).det_pi_ne_zero
      dsimp only [C_inf]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hdv,
        ← map_mul, ← Matrix.det_of_apply_eq_det_mul_det_pi]
      have hperm (σ : Equiv.Perm (Fin n)) :
          ∏ k : Fin n, v (L v.val k (x (σ k))) ≤
            (∏ l : Fin n, μ l) * ∏ i : Fin n, Q ^ c v.val i := by
        calc ∏ k : Fin n, v (L v.val k (x (σ k)))
            ≤ ∏ k : Fin n, μ (σ k) * Q ^ c v.val k := by
              refine prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun k _ ↦ ?_
              exact (mixedEmbedding_mem_smul_approxBody_iff (hμ_pos (σ k))).mp (hx_body (σ k)) v k
          _ = (∏ k : Fin n, μ (σ k)) * ∏ k : Fin n, Q ^ c v.val k := prod_mul_distrib
          _ = (∏ l : Fin n, μ l) * ∏ i : Fin n, Q ^ c v.val i := by
              rw [Equiv.prod_comp σ μ]
      have hle := Matrix.abv_det_le_factorial_mul_of_forall_perm
        (Matrix.of fun k i ↦ L v.val i (x k)) v.val hperm
      rw [Fintype.card_fin, ← mul_assoc] at hle
      exact hle
    have hfin_det (v : FinitePlace K) (hv : v ∈ S₀) :
        v (Matrix.of x).det ≤ C_fin v * ∏ i : Fin n, Q ^ c v.val i := by
      have hdv : 0 < v (LinearMap.det (LinearMap.pi (L v.val))) :=
        FinitePlace.pos_iff.mpr (hLfin v hv).det_pi_ne_zero
      dsimp only [C_fin]
      rw [← mul_le_mul_iff_left₀ hdv, mul_right_comm, inv_mul_cancel₀ hdv.ne', one_mul,
        ← map_mul, ← Matrix.det_of_apply_eq_det_mul_det_pi]
      refine Matrix.abv_det_le_prod_of_le' _ v.add_le fun k i ↦ ?_
      have h := (mem_approxModule.mp (hx_mod k)).1 v hv i
      rwa [abs_of_pos hQ] at h
    have hprod_le :
        (∏ v : InfinitePlace K, v (Matrix.of x).det ^ v.mult) * ∏ v ∈ S₀, v (Matrix.of x).det ≤
          C_lo * (∏ l : Fin n, μ l) ^ D * Q ^ approxWeight S₀ c := by
      have h1 : ∏ v : InfinitePlace K, v (Matrix.of x).det ^ v.mult ≤
          ∏ v : InfinitePlace K,
            (C_inf v * (∏ l : Fin n, μ l) * ∏ i : Fin n, Q ^ c v.val i) ^ v.mult :=
        prod_le_prod₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
          fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (hinf_det v) _
      have h2 : ∏ v ∈ S₀, v (Matrix.of x).det ≤
          ∏ v ∈ S₀, (C_fin v * ∏ i : Fin n, Q ^ c v.val i) :=
        prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun v hv ↦ hfin_det v hv
      have hrhs_nn : 0 ≤ ∏ v : InfinitePlace K,
          (C_inf v * (∏ l : Fin n, μ l) * ∏ i : Fin n, Q ^ c v.val i) ^ v.mult :=
        prod_nonneg fun v _ ↦ pow_nonneg
          (mul_nonneg (mul_nonneg (hC_inf_pos v).le (prod_nonneg fun l _ ↦ (hμ_pos l).le))
            (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ _).le)) _
      calc (∏ v : InfinitePlace K, v (Matrix.of x).det ^ v.mult) *
              ∏ v ∈ S₀, v (Matrix.of x).det
          ≤ (∏ v : InfinitePlace K,
                (C_inf v * (∏ l : Fin n, μ l) * ∏ i : Fin n, Q ^ c v.val i) ^ v.mult) *
              ∏ v ∈ S₀, (C_fin v * ∏ i : Fin n, Q ^ c v.val i) :=
            mul_le_mul h1 h2 (prod_nonneg fun _ _ ↦ apply_nonneg _ _) hrhs_nn
        _ = C_lo * (∏ l : Fin n, μ l) ^ D * Q ^ approxWeight S₀ c := by
            rw [rpow_approxWeight S₀ c hQ]
            simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              C_lo, D]
            ring
    have hQpos : 0 < Q ^ approxWeight S₀ c := Real.rpow_pos_of_pos hQ _
    have hstep : 1 ≤ C_lo * (∏ l : Fin n, μ l) ^ D * Q ^ approxWeight S₀ c := hone.trans hprod_le
    dsimp only [A₁]
    rw [Real.rpow_neg hQ.le]
    have hmul : (C_lo * Q ^ approxWeight S₀ c)⁻¹ ≤ (∏ l : Fin n, μ l) ^ D := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos hC_lo_pos hQpos)]
      linarith
    calc C_lo⁻¹ * (Q ^ approxWeight S₀ c)⁻¹
        = (C_lo * Q ^ approxWeight S₀ c)⁻¹ := (mul_inv C_lo _).symm
      _ ≤ (∏ l : Fin n, μ l) ^ D := hmul
  · -- Upper bound via Minkowski's second theorem on `mixedImage` and `le_volume_div_covolume`.
    set Λ := approxModule S₀ L c Q
    set B := approxConvexBody hLinf c hQ
    let _ := discreteTopology_mixedImage_approxModule hLfin c Q
    let _ := isZLattice_mixedImage_approxModule hLfin c hQ.ne'
    have hB0 : (0 : Fin n → mixedSpace K) ∈ interior (B : Set (Fin n → mixedSpace K)) :=
      zero_mem_interior_approxConvexBody hLinf c hQ
    have hBs : ∀ z ∈ B, -z ∈ B := fun z hz ↦ by
      rw [← SetLike.mem_coe, coe_approxConvexBody] at hz ⊢
      exact neg_mem_approxBody hz
    have hdim : finrank ℝ (Fin n → mixedSpace K) = D * n := by
      rw [mixedEmbedding.finrank_pi, Fintype.card_fin]
    -- Compare `(∏ l, μ l) ^ D` with `∏ j : Fin (D * n), λ_j`.
    let e : Fin n × Fin D ≃ Fin (finrank ℝ (Fin n → mixedSpace K)) :=
      finProdFinEquiv.trans (finCongr (by rw [hdim, mul_comm]))
    have hprod_le_real :
        (∏ l : Fin n, Λ.successiveMinimum (approxBody L c Q) l) ^ D ≤
          ∏ j : Fin (finrank ℝ (Fin n → mixedSpace K)),
            ZLattice.successiveMin Λ.mixedImage B j := by
      calc (∏ l : Fin n, Λ.successiveMinimum (approxBody L c Q) l) ^ D
          = ∏ l : Fin n, ∏ _r : Fin D, Λ.successiveMinimum (approxBody L c Q) l := by
            rw [← prod_pow]
            exact prod_congr rfl fun _ _ ↦ by simp
        _ = ∏ p : Fin n × Fin D, Λ.successiveMinimum (approxBody L c Q) p.1 :=
            (Fintype.prod_prod_type
              (fun p : Fin n × Fin D ↦ Λ.successiveMinimum (approxBody L c Q) p.1)).symm
        _ ≤ ∏ p : Fin n × Fin D, ZLattice.successiveMin Λ.mixedImage B (e p) := by
            refine prod_le_prod₀
              (fun p _ ↦ Submodule.successiveMinimum_nonneg Λ _ p.1) fun ⟨l, r⟩ _ ↦ ?_
            have h1 := Submodule.successiveMinimum_le_successiveMin_mixedImage
              (Λ := Λ) hB0 (l := l.val) (by simp)
            rw [coe_approxConvexBody] at h1
            have hdl : D * l.val < finrank ℝ (Fin n → mixedSpace K) := by
              rw [hdim]; exact Nat.mul_lt_mul_of_pos_left l.isLt finrank_pos
            rw [ZLattice.successiveMinNat_of_lt _ _ hdl] at h1
            refine h1.trans (ZLattice.monotone_successiveMin Λ.mixedImage hB0 (Fin.le_def.mpr ?_))
            have heval : (e (l, r)).val = r.val + D * l.val := by
              simp [e, finProdFinEquiv]
            change D * l.val ≤ (e (l, r)).val
            rw [heval]
            exact Nat.le_add_left _ _
        _ = ∏ j : Fin (finrank ℝ (Fin n → mixedSpace K)),
              ZLattice.successiveMin Λ.mixedImage B j :=
            Equiv.prod_comp e _
    have hMink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
      Λ.mixedImage volume hBs
    have h2pow : (2 : ℝ) ^ finrank ℝ (Fin n → mixedSpace K) = (2 : ℝ) ^ (D * n) := by rw [hdim]
    rw [coe_approxConvexBody, h2pow] at hMink
    have hcov_pos : 0 < ZLattice.covolume Λ.mixedImage := ZLattice.covolume_pos Λ.mixedImage volume
    have hvol_div := le_volume_div_covolume (S₀ := S₀) hLinf hLfin c hQ
    simp only [Fintype.card_fin] at hvol_div
    have hvol_pos : 0 < volume.real (approxBody L c Q) := by
      have hpos : 0 < approxConst S₀ L / N_S₀ * Q ^ approxWeight S₀ c :=
        mul_pos (div_pos (approxConst_pos hLinf hLfin) hN_S₀_pos) (Real.rpow_pos_of_pos hQ _)
      exact (div_pos_iff_of_pos_right hcov_pos).mp (hpos.trans_le hvol_div)
    have hreal_le :
        ∏ j : Fin (finrank ℝ (Fin n → mixedSpace K)), ZLattice.successiveMin Λ.mixedImage B j ≤
          A₂ * Q ^ (-approxWeight S₀ c) := by
      have hdiv_le :
          (∏ j : Fin (finrank ℝ (Fin n → mixedSpace K)), ZLattice.successiveMin Λ.mixedImage B j) ≤
            (2 : ℝ) ^ (D * n) /
              (volume.real (approxBody L c Q) / ZLattice.covolume Λ.mixedImage) := by
        rw [le_div_iff₀ (div_pos hvol_pos hcov_pos), mul_div_assoc', div_le_iff₀ hcov_pos]
        exact hMink
      refine hdiv_le.trans ?_
      have hpos : 0 < approxConst S₀ L / N_S₀ * Q ^ approxWeight S₀ c :=
        mul_pos (div_pos (approxConst_pos hLinf hLfin) hN_S₀_pos) (Real.rpow_pos_of_pos hQ _)
      calc (2 : ℝ) ^ (D * n) / (volume.real (approxBody L c Q) / ZLattice.covolume Λ.mixedImage)
          ≤ (2 : ℝ) ^ (D * n) / (approxConst S₀ L / N_S₀ * Q ^ approxWeight S₀ c) :=
            div_le_div_of_nonneg_left (by positivity) hpos hvol_div
        _ = A₂ * Q ^ (-approxWeight S₀ c) := by
            dsimp only [A₂]
            rw [Real.rpow_neg hQ.le]
            field_simp [hN_S₀_pos.ne', (approxConst_pos hLinf hLfin).ne',
              (Real.rpow_pos_of_pos hQ _).ne']
    exact hprod_le_real.trans hreal_le

/-- **Uniform polynomial bounds on every successive minimum** for `Q ≥ 1`.
There exist positive constants `c_lo, c_hi` depending only on `K, n, S₀, L` (independent of `c`
and `Q`) such that for every `c`, every `Q ≥ 1`, and every `l : Fin n`:
`c_lo * Q ^ (-approxAbsWeight S₀ c / D) ≤ μ(Q, l) ≤ c_hi * Q ^ (n * approxAbsWeight S₀ c / D)`.
-/
theorem successiveMinimum_poly_bounds {n : ℕ} (hn : 1 ≤ n)
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ (c : AbsoluteValue K ℝ → Fin n → ℝ) {Q : ℝ}, 1 ≤ Q → ∀ l : Fin n,
        c_lo * Q ^ (-approxAbsWeight S₀ c / finrank ℚ K) ≤
          (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l ∧
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l ≤
          c_hi * Q ^ ((n : ℝ) * approxAbsWeight S₀ c / finrank ℚ K) := by
  classical
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  -- Dual reconstruction coefficients for each place.
  choose aInf haInf using fun v : InfinitePlace K ↦ (hLinf v).exists_sum_smul_eq_proj
  choose aFin haFin using fun v : {v : FinitePlace K // v ∈ S₀} ↦
    (hLfin v.val v.property).exists_sum_smul_eq_proj
  let B_inf : InfinitePlace K → ℝ := fun v ↦
    max 1 (∑ j : Fin n, ∑ i : Fin n, v (aInf v j i))
  let B_fin : {v : FinitePlace K // v ∈ S₀} → ℝ := fun v ↦
    max 1 (∑ j : Fin n, ∑ i : Fin n, v.val (aFin v j i))
  have hB_inf_pos (v : InfinitePlace K) : 0 < B_inf v := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB_fin_pos (v : {v : FinitePlace K // v ∈ S₀}) : 0 < B_fin v :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  let C₀ : ℝ := (∏ v : InfinitePlace K, B_inf v ^ v.mult) *
    ∏ v : {v : FinitePlace K // v ∈ S₀}, B_fin v
  have hC₀_pos : 0 < C₀ :=
    mul_pos (prod_pos fun v _ ↦ pow_pos (hB_inf_pos v) _) (prod_pos fun v _ ↦ hB_fin_pos v)
  let c_lo : ℝ := C₀ ^ (-(1 : ℝ) / D)
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos hC₀_pos _
  obtain ⟨A₁, A₂, _, hA₂_pos, hMink⟩ := minkowski_prod_successiveMinimum_bounds S₀ hLinf hLfin
  let c_hi : ℝ := A₂ ^ ((1 : ℝ) / D) / c_lo ^ (n - 1)
  have hc_hi_pos : 0 < c_hi := div_pos (Real.rpow_pos_of_pos hA₂_pos _) (pow_pos hc_lo_pos _)
  refine ⟨c_lo, c_hi, hc_lo_pos, hc_hi_pos, fun c Q hQ1 l ↦ ?_⟩
  have hQ : 0 < Q := lt_of_lt_of_le one_pos hQ1
  set μ : Fin n → ℝ := fun k ↦
    (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k
  have hμ_pos (k : Fin n) : 0 < μ k := successiveMinimum_approx_pos hLinf hLfin c hQ k.isLt
  have hμ0_le (k : Fin n) : μ ⟨0, by omega⟩ ≤ μ k :=
    successiveMinimum_approx_mono hLinf hLfin c hQ (Nat.zero_le k.val) k.isLt
  -- Step 1: Lower bound on `μ 0`.
  have hlow0 : c_lo * Q ^ (-approxAbsWeight S₀ c / D) ≤ μ ⟨0, by omega⟩ := by
    obtain ⟨x, hx_li, hx_mod, hx_body⟩ := exists_realizing_basis hLinf hLfin c hQ
    have hx0_ne : x ⟨0, by omega⟩ ≠ 0 := hx_li.ne_zero ⟨0, by omega⟩
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0_ne
    have hout (v : FinitePlace K) (hv : v ∉ S₀) : v (x ⟨0, by omega⟩ j₀) ≤ 1 :=
      (mem_approxModule.mp (hx_mod ⟨0, by omega⟩)).2 v hv j₀
    have hone := NumberField.one_le_prod_apply_of_forall_le_one S₀ hj₀ hout
    have hinf_j (v : InfinitePlace K) :
        v (x ⟨0, by omega⟩ j₀) ≤ B_inf v * μ ⟨0, by omega⟩ * Q ^ (∑ i : Fin n, |c v.val i|) := by
      have hxj : x ⟨0, by omega⟩ j₀ = ∑ i : Fin n, aInf v j₀ i * L v.val i (x ⟨0, by omega⟩) := by
        simpa using (LinearMap.congr_fun (haInf v j₀) (x ⟨0, by omega⟩)).symm
      rw [hxj]
      calc v (∑ i : Fin n, aInf v j₀ i * L v.val i (x ⟨0, by omega⟩))
          ≤ ∑ i : Fin n, v (aInf v j₀ i) * v (L v.val i (x ⟨0, by omega⟩)) := by
            refine (v.val.sum_le _ _).trans_eq ?_
            exact sum_congr rfl fun i _ ↦ map_mul v _ _
        _ ≤ ∑ i : Fin n, v (aInf v j₀ i) * (μ ⟨0, by omega⟩ * Q ^ (∑ k : Fin n, |c v.val k|)) := by
            refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
            have h1 := (mixedEmbedding_mem_smul_approxBody_iff (hμ_pos ⟨0, by omega⟩)).mp
              (hx_body ⟨0, by omega⟩) v i
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hμ_pos _).le)
            refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
            exact (le_abs_self _).trans
              (single_le_sum (f := fun k ↦ |c v.val k|) (fun _ _ ↦ abs_nonneg _) (mem_univ i))
        _ = (∑ i : Fin n, v (aInf v j₀ i)) * (μ ⟨0, by omega⟩ * Q ^ (∑ k : Fin n,
          |c v.val k|)) := by
            rw [← sum_mul]
        _ ≤ B_inf v * (μ ⟨0, by omega⟩ * Q ^ (∑ k : Fin n, |c v.val k|)) := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (hμ_pos _).le (Real.rpow_pos_of_pos hQ _).le)
            exact (single_le_sum (f := fun j ↦ ∑ i, v (aInf v j i))
              (fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mem_univ j₀)).trans
              (le_max_right _ _)
        _ = B_inf v * μ ⟨0, by omega⟩ * Q ^ (∑ i : Fin n, |c v.val i|) := by ring
    have hfin_j (v : {v : FinitePlace K // v ∈ S₀}) :
        v.val (x ⟨0, by omega⟩ j₀) ≤ B_fin v * Q ^ (∑ i : Fin n, |c v.val.val i|) := by
      have hxj : x ⟨0, by omega⟩ j₀ =
        ∑ i : Fin n, aFin v j₀ i * L v.val.val i (x ⟨0, by omega⟩) := by
        simpa using (LinearMap.congr_fun (haFin v j₀) (x ⟨0, by omega⟩)).symm
      rw [hxj]
      calc v.val (∑ i : Fin n, aFin v j₀ i * L v.val.val i (x ⟨0, by omega⟩))
          ≤ ∑ i : Fin n, v.val (aFin v j₀ i) * v.val (L v.val.val i (x ⟨0, by omega⟩)) := by
            refine (v.val.val.sum_le _ _).trans_eq ?_
            exact sum_congr rfl fun i _ ↦ map_mul v.val _ _
        _ ≤ ∑ i : Fin n, v.val (aFin v j₀ i) * Q ^ (∑ k : Fin n, |c v.val.val k|) := by
            refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
            have h1 := (mem_approxModule.mp (hx_mod ⟨0, by omega⟩)).1 v.val v.property i
            rw [abs_of_pos hQ] at h1
            refine h1.trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_)
            exact (le_abs_self _).trans
              (single_le_sum (f := fun k ↦ |c v.val.val k|) (fun _ _ ↦ abs_nonneg _) (mem_univ i))
        _ = (∑ i : Fin n, v.val (aFin v j₀ i)) * Q ^ (∑ k : Fin n, |c v.val.val k|) := by
            rw [← sum_mul]
        _ ≤ B_fin v * Q ^ (∑ k : Fin n, |c v.val.val k|) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hQ _).le
            exact (single_le_sum (f := fun j ↦ ∑ i, v.val (aFin v j i))
              (fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mem_univ j₀)).trans
              (le_max_right _ _)
    have hpow : 1 ≤ C₀ * μ ⟨0, by omega⟩ ^ D * Q ^ approxAbsWeight S₀ c := by
      have h1 : ∏ v : InfinitePlace K, v (x ⟨0, by omega⟩ j₀) ^ v.mult ≤
          ∏ v : InfinitePlace K,
            (B_inf v * μ ⟨0, by omega⟩ * Q ^ (∑ i : Fin n, |c v.val i|)) ^ v.mult :=
        prod_le_prod₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
          fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (hinf_j v) _
      have h2 : ∏ v ∈ S₀, v (x ⟨0, by omega⟩ j₀) ≤
          ∏ v : {v : FinitePlace K // v ∈ S₀}, (B_fin v * Q ^ (∑ i : Fin n, |c v.val.val i|)) := by
        rw [← Finset.prod_coe_sort S₀]
        exact prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun v _ ↦ hfin_j v
      have hrhs_nn : 0 ≤ ∏ v : InfinitePlace K,
          (B_inf v * μ ⟨0, by omega⟩ * Q ^ (∑ i : Fin n, |c v.val i|)) ^ v.mult :=
        prod_nonneg fun v _ ↦ pow_nonneg
          (mul_nonneg (mul_nonneg (hB_inf_pos v).le (hμ_pos _).le)
            (Real.rpow_pos_of_pos hQ _).le) _
      refine hone.trans ((mul_le_mul h1 h2 (prod_nonneg fun _ _ ↦ apply_nonneg _ _)
        hrhs_nn).trans_eq ?_)
      have hrpow_abs :
          (∏ v : InfinitePlace K, (Q ^ (∑ i : Fin n, |c v.val i|)) ^ v.mult) *
            ∏ v : {v : FinitePlace K // v ∈ S₀}, Q ^ (∑ i : Fin n, |c v.val.val i|) =
          Q ^ approxAbsWeight S₀ c := by
        rw [approxAbsWeight_eq_approxWeight_abs, rpow_approxWeight S₀ _ hQ,
          ← Finset.prod_coe_sort S₀]
        congr 1
        · exact prod_congr rfl fun v _ ↦ by rw [Real.rpow_sum_of_pos hQ]
        · exact prod_congr rfl fun v _ ↦ by rw [Real.rpow_sum_of_pos hQ]
      simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, C₀, D]
      calc (∏ v : InfinitePlace K, B_inf v ^ v.mult) * μ ⟨0, by omega⟩ ^ finrank ℚ K *
              (∏ v : InfinitePlace K, (Q ^ ∑ i : Fin n, |c v.val i|) ^ v.mult) *
              ((∏ v : {v // v ∈ S₀}, B_fin v) *
                ∏ v : {v // v ∈ S₀}, Q ^ ∑ i : Fin n, |c v.val.val i|)
          = ((∏ v : InfinitePlace K, B_inf v ^ v.mult) * ∏ v : {v // v ∈ S₀}, B_fin v) *
              μ ⟨0, by omega⟩ ^ finrank ℚ K *
              ((∏ v : InfinitePlace K, (Q ^ ∑ i : Fin n, |c v.val i|) ^ v.mult) *
                ∏ v : {v // v ∈ S₀}, Q ^ ∑ i : Fin n, |c v.val.val i|) := by ring
        _ = _ := by rw [hrpow_abs]
    have hDle : (c_lo * Q ^ (-approxAbsWeight S₀ c / D)) ^ D ≤ μ ⟨0, by omega⟩ ^ D := by
      rw [mul_pow, ← Real.rpow_natCast c_lo D, ← Real.rpow_mul hC₀_pos.le,
        ← Real.rpow_natCast (Q ^ _) D, ← Real.rpow_mul hQ.le]
      have h1 : -(1 : ℝ) / D * D = -1 := by field_simp [hD_pos.ne']
      have h2 : -approxAbsWeight S₀ c / D * D = -approxAbsWeight S₀ c := by
        field_simp [hD_pos.ne']
      rw [h1, h2, Real.rpow_neg_one, Real.rpow_neg hQ.le]
      have hpos : 0 < C₀ * Q ^ approxAbsWeight S₀ c := mul_pos hC₀_pos (Real.rpow_pos_of_pos hQ _)
      rw [← mul_inv, inv_le_iff_one_le_mul₀ hpos]
      linarith
    exact le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (hμ_pos _).le hDle
  refine ⟨hlow0.trans (hμ0_le l), ?_⟩
  -- Step 2: Upper bound on `μ l` from Minkowski upper bound + `hlow0`.
  have hup := (hMink c hQ).2
  have hprod_ge : μ ⟨0, by omega⟩ ^ (n - 1) * μ l ≤ ∏ k : Fin n, μ k := by
    rw [← Finset.mul_prod_erase univ μ (mem_univ l), mul_comm (μ ⟨0, by omega⟩ ^ (n - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (hμ_pos l).le
    calc μ ⟨0, by omega⟩ ^ (n - 1)
        = ∏ _k ∈ univ.erase l, μ ⟨0, by omega⟩ := by
          rw [prod_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
      _ ≤ ∏ k ∈ univ.erase l, μ k :=
          prod_le_prod₀ (fun _ _ ↦ (hμ_pos _).le) fun k _ ↦ hμ0_le k
  have hprod_le_rpow : ∏ k : Fin n, μ k ≤ A₂ ^ ((1 : ℝ) / D) * Q ^ (approxAbsWeight S₀ c / D) := by
    have hDle : (∏ k : Fin n, μ k) ^ D ≤
        (A₂ ^ ((1 : ℝ) / D) * Q ^ (approxAbsWeight S₀ c / D)) ^ D := by
      rw [mul_pow, ← Real.rpow_natCast (A₂ ^ _) D, ← Real.rpow_mul hA₂_pos.le,
        ← Real.rpow_natCast (Q ^ _) D, ← Real.rpow_mul hQ.le]
      have h1 : (1 : ℝ) / D * D = 1 := by field_simp [hD_pos.ne']
      have h2 : approxAbsWeight S₀ c / D * D = approxAbsWeight S₀ c := by
        field_simp [hD_pos.ne']
      rw [h1, h2, Real.rpow_one]
      refine hup.trans (mul_le_mul_of_nonneg_left ?_ hA₂_pos.le)
      exact Real.rpow_le_rpow_of_exponent_le hQ1
        (neg_le.mp (abs_le.mp (abs_approxWeight_le_approxAbsWeight S₀ c)).1)
    exact le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (by positivity) hDle
  have hμ0_pow : (c_lo * Q ^ (-approxAbsWeight S₀ c / D)) ^ (n - 1) ≤ μ ⟨0, by omega⟩ ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) hlow0 (n - 1)
  have hden_pos : 0 < (c_lo * Q ^ (-approxAbsWeight S₀ c / D)) ^ (n - 1) := by positivity
  calc μ l ≤ (∏ k : Fin n, μ k) / μ ⟨0, by omega⟩ ^ (n - 1) := by
        rw [le_div_iff₀ (pow_pos (hμ_pos _) _), mul_comm]
        exact hprod_ge
    _ ≤ (A₂ ^ ((1 : ℝ) / D) * Q ^ (approxAbsWeight S₀ c / D)) /
          (c_lo * Q ^ (-approxAbsWeight S₀ c / D)) ^ (n - 1) :=
        div_le_div₀ (by positivity) hprod_le_rpow hden_pos hμ0_pow
    _ = c_hi * Q ^ ((n : ℝ) * approxAbsWeight S₀ c / D) := by
        dsimp only [c_hi]
        rw [mul_pow, ← Real.rpow_natCast (Q ^ _) (n - 1), ← Real.rpow_mul hQ.le]
        have hexp :
            approxAbsWeight S₀ c / D - (-approxAbsWeight S₀ c / D) * ((n - 1 : ℕ) : ℝ) =
              (n : ℝ) * approxAbsWeight S₀ c / D := by
          rw [Nat.cast_sub hn, Nat.cast_one]
          ring
        rw [mul_div_mul_comm, ← Real.rpow_sub hQ, hexp]

end Minkowski

/-! ### Section 2: Cofactor Normal Vector and Local Dual Coordinates -/

section Cofactor

variable {K : Type*} [Field K]

/-- Augment `n - 1` row vectors `Y` by a final row `z` to form an `n × n` matrix. -/
@[expose] def augMat {n : ℕ} (Y : Fin (n - 1) → Fin n → K) (z : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r ↦ if hr : r.val < n - 1 then Y ⟨r.val, hr⟩ else z

omit [Field K] in
@[simp] theorem augMat_apply_lt {n : ℕ} (Y : Fin (n - 1) → Fin n → K) (z : Fin n → K)
    {r : Fin n} (hr : r.val < n - 1) (j : Fin n) :
    augMat Y z r j = Y ⟨r.val, hr⟩ j := by
  simp [augMat, hr]

omit [Field K] in
@[simp] theorem augMat_apply_of_not_lt {n : ℕ} (Y : Fin (n - 1) → Fin n → K) (z : Fin n → K)
    {r : Fin n} (hr : ¬ r.val < n - 1) (j : Fin n) :
    augMat Y z r j = z j := by
  simp [augMat, hr]

omit [Field K] in
theorem augMat_apply {n : ℕ} (Y : Fin (n - 1) → Fin n → K) (z : Fin n → K)
    (r j : Fin n) :
    augMat Y z r j = if hr : r.val < n - 1 then Y ⟨r.val, hr⟩ j else z j := by
  by_cases hr : r.val < n - 1
  · simp [augMat, hr]
  · simp [augMat, hr]

/-- The canonical cofactor normal vector orthogonal to the `n - 1` rows of `Y`:
`cofactorVec Y j = det (augMat Y (Pi.single j 1))`. -/
@[expose] def cofactorVec {n : ℕ} (Y : Fin (n - 1) → Fin n → K) : Fin n → K :=
  fun j ↦ (augMat Y (Pi.single j 1)).det

/-- `cofactorVec Y ⬝ᵥ z = det (augMat Y z)` by linearity in the last row. -/
theorem cofactorVec_dotProduct {n : ℕ} (hn : 1 ≤ n) (Y : Fin (n - 1) → Fin n → K)
    (z : Fin n → K) :
    cofactorVec Y ⬝ᵥ z = (augMat Y z).det := by
  classical
  let r₀ : Fin n := ⟨n - 1, by omega⟩
  have hupd (u : Fin n → K) : augMat Y u = (augMat Y 0).updateRow r₀ u := by
    ext r j
    by_cases hr : r = r₀
    · subst hr
      simp [augMat, r₀]
    · have hlt : r.val < n - 1 := by
        have hne : r.val ≠ n - 1 := fun h ↦ hr (Fin.ext h)
        omega
      simp [augMat, Matrix.updateRow_ne hr, hlt]
  have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin (s : Finset (Fin n)) :
      (augMat Y (∑ j ∈ s, z j • Pi.single j (1 : K))).det =
        ∑ j ∈ s, cofactorVec Y j * z j := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero r₀ fun j ↦ by simp [augMat, r₀]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hupd, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ← hupd, ← hupd, ih, mul_comm (z a), cofactorVec]
  rw [dotProduct, ← hlin univ, ← hz]

/-- `cofactorVec Y` is orthogonal to every row `Y k`. -/
theorem cofactorVec_dotProduct_row {n : ℕ} (hn : 2 ≤ n) (Y : Fin (n - 1) → Fin n → K)
    (k : Fin (n - 1)) :
    cofactorVec Y ⬝ᵥ Y k = 0 := by
  rw [cofactorVec_dotProduct (by omega)]
  let r₁ : Fin n := ⟨k.val, by omega⟩
  let r₀ : Fin n := ⟨n - 1, by omega⟩
  have hne : r₁ ≠ r₀ := fun h ↦ by
    have := congrArg Fin.val h
    simp only [r₁, r₀] at this
    omega
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  simp [augMat, r₁, r₀, k.isLt]

/-- Pairing `cofactorVec` of the first `n - 1` rows of `x` with `x ⟨n - 1, _⟩` gives `det x`. -/
theorem cofactorVec_dotProduct_last {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin n → K) :
    cofactorVec (fun k : Fin (n - 1) ↦ x ⟨k.val, by omega⟩) ⬝ᵥ x ⟨n - 1, by omega⟩ =
      (Matrix.of x).det := by
  rw [cofactorVec_dotProduct hn]
  congr 1
  ext r j
  by_cases hr : r.val < n - 1
  · simp [augMat, hr]
  · have heq : r = ⟨n - 1, by omega⟩ := Fin.ext (show r.val = n - 1 by have := r.isLt; omega)
    rw [heq]
    simp [augMat]

/-- For a linearly independent family `x : Fin n → Fin n → K`, the cofactor vector of its first
`n - 1` rows is nonzero. -/
theorem cofactorVec_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : Fin n → Fin n → K}
    (hx : LinearIndependent K x) :
    cofactorVec (fun k : Fin (n - 1) ↦ x ⟨k.val, by omega⟩) ≠ 0 := by
  intro h0
  have hdet0 : (Matrix.of x).det = 0 := by
    rw [← cofactorVec_dotProduct_last hn x, h0, zero_dotProduct]
  have hdet_ne : (Matrix.of x).det ≠ 0 := by
    rw [← Pi.basisFun_det_apply]
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
      ⟨hx, hx.span_eq_top_of_card_eq_finrank'
        (Module.finrank_fintype_fun_eq_card K).symm⟩).ne_zero
  exact hdet_ne hdet0

/-- The Euclidean dual of the span of the first `n - 1` vectors of a basis `x` is the line spanned
by `cofactorVec`, and its relative subspace log-height equals `Height.logHeight (cofactorVec _)`. -/
theorem euclideanDual_span_init_eq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Fin n → K}
    (hx : LinearIndependent K x) :
    let Y : Fin (n - 1) → Fin n → K := fun k ↦ x ⟨k.val, by omega⟩
    (Submodule.span K (x '' {l : Fin n | l.val < n - 1})).euclideanDual =
      K ∙ cofactorVec Y := by
  intro Y
  set H := Submodule.span K (x '' {l : Fin n | l.val < n - 1})
  have hMne : cofactorVec Y ≠ 0 := cofactorVec_ne_zero (by omega) hx
  have hle : K ∙ cofactorVec Y ≤ H.euclideanDual := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_euclideanDual_span]
    rintro _ ⟨l, hl, rfl⟩
    rw [dotProduct_comm]
    exact cofactorVec_dotProduct_row hn Y ⟨l.val, hl⟩
  have hfinH : finrank K H = n - 1 := by
    have himg : x '' {l : Fin n | l.val < n - 1} = Set.range Y := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Y]
      exact ⟨fun ⟨l, hl, h⟩ ↦ ⟨⟨l.val, hl⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨⟨k.val, by omega⟩, k.isLt, h⟩⟩
    have hY_li : LinearIndependent K Y :=
      hx.comp (fun k : Fin (n - 1) ↦ ⟨k.val, by omega⟩)
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    rw [show H = Submodule.span K (Set.range Y) from by simp only [H, himg],
      finrank_span_eq_card hY_li, Fintype.card_fin]
  have hfinDual : finrank K H.euclideanDual = 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual H
    rw [hfinH, Fintype.card_fin] at hsum
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hMne, hfinDual])).symm

/-- Matrix-transformed cofactor identity: if `A` has rows `l i` and `IsUnit A.det`, then
`A.det * ((Aᵀ)⁻¹ *ᵥ cofactorVec Y) i = det (augMat (fun k j ↦ l j (Y k)) (Pi.single i 1))`. -/
theorem det_mul_dualCoord_eq_augMat_det {n : ℕ} (hn : 1 ≤ n)
    (l : Fin n → Dual K (Fin n → K))
    (hA : IsUnit (Matrix.of fun i j ↦ l i (Pi.single j 1)).det)
    (Y : Fin (n - 1) → Fin n → K) (i : Fin n) :
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun a b ↦ l a (Pi.single b 1)
    A.det * (Aᵀ⁻¹ *ᵥ cofactorVec Y) i =
      (augMat (fun k j ↦ l j (Y k)) (Pi.single i 1)).det := by
  classical
  intro A
  let u : Fin n → K := A⁻¹ *ᵥ Pi.single i 1
  have hAu : A *ᵥ u = Pi.single i 1 := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hβ_dot : (Aᵀ⁻¹ *ᵥ cofactorVec Y) i = (augMat Y u).det := by
    have hAt : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hA
    calc (Aᵀ⁻¹ *ᵥ cofactorVec Y) i
        = (Aᵀ⁻¹ *ᵥ cofactorVec Y) ⬝ᵥ Pi.single i 1 := by simp [dotProduct, Pi.single_apply]
      _ = (Aᵀ⁻¹ *ᵥ cofactorVec Y) ⬝ᵥ (A *ᵥ u) := by rw [hAu]
      _ = (Aᵀ *ᵥ (Aᵀ⁻¹ *ᵥ cofactorVec Y)) ⬝ᵥ u := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = cofactorVec Y ⬝ᵥ u := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aᵀ hAt, Matrix.one_mulVec]
      _ = (augMat Y u).det := cofactorVec_dotProduct hn Y u
  have hmul_mat : augMat Y u * Aᵀ = augMat (fun k j ↦ l j (Y k)) (Pi.single i 1) := by
    ext r j
    rw [Matrix.mul_apply]
    have hrow (v : Fin n → K) : ∑ t : Fin n, v t * Aᵀ t j = l j v := by
      have hv : v = ∑ t : Fin n, v t • Pi.single t (1 : K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      exact sum_congr rfl fun t _ ↦ by simp [A, smul_eq_mul]
    by_cases hr : r.val < n - 1
    · simp only [augMat, Matrix.of_apply, hr, ↓reduceDIte]
      exact hrow (Y ⟨r.val, hr⟩)
    · simp only [augMat, Matrix.of_apply, hr, ↓reduceDIte]
      have h1 : ∑ t : Fin n, u t * Aᵀ t j = (A *ᵥ u) j := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [h1, hAu]
  calc A.det * (Aᵀ⁻¹ *ᵥ cofactorVec Y) i
      = (augMat Y u).det * Aᵀ.det := by rw [hβ_dot, Matrix.det_transpose, mul_comm]
    _ = (augMat Y u * Aᵀ).det := (Matrix.det_mul _ _).symm
    _ = (augMat (fun k j ↦ l j (Y k)) (Pi.single i 1)).det := by rw [hmul_mat]

/-- The matrix of a linearly independent family of `n` linear forms on `Fin n → K` has unit
determinant. -/
theorem isUnit_det_formMatrix {n : ℕ} {l : Fin n → Dual K (Fin n → K)}
    (hl : LinearIndependent K l) :
    IsUnit (Matrix.of fun i j ↦ l i (Pi.single j 1)).det := by
  have hmat : (Matrix.of fun i j ↦ l i (Pi.single j 1)) =
      LinearMap.toMatrix' (LinearMap.pi l) := by
    ext i j
    simp [LinearMap.toMatrix'_apply]
  rw [hmat, LinearMap.det_toMatrix']
  exact isUnit_iff_ne_zero.mpr hl.det_pi_ne_zero

end Cofactor

end NumberField.SchmidtMinima
