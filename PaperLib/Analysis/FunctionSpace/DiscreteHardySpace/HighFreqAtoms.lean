/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.BandlimitedKernel

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Basic.Denumerable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Atomic Decomposition of the High-Frequency Residual `bHigh`

Decomposes the fixed high-frequency kernel
`highFreqKernel n k := (if k = 0 then 1 else 0) - thetaCheck n (latticeToEuclid k)`
into a convergent series of discrete `(p, ∞, d_p)`-atoms on `ℤ^n` (`0 < p ≤ 1`), using:
1. Super-polynomial decay and vanishing of ALL discrete polynomial moments of `highFreqKernel n`.
2. Linear independence of discrete monomials `{j ↦ j^β : |β| ≤ d}` on `discreteSymmCube 0 d`,
   yielding a fixed linear right inverse `S` for the moment map on `discreteSymmCube 0 d`.
3. Dyadic-shell telescoping `h = ∑_{r=0}^∞ c_r α_r` with `∑ |c_r|^p < ∞`.
4. Translation invariance of discrete atoms and convolution with any `b ∈ ℓ^p(ℤ^n)` to decompose
   `bHigh b := b - bLow b` into discrete `(p, ∞, d_p)`-atoms with `ℓ^p` coefficient bound controlled
   purely by `∑' j, ‖b j‖ₑ ^ p`.
-/

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate InnerProductSpace
open MeasureTheory Finset

namespace PaperLib

/-! ### 1. Public Definitions `bLow` and `bHigh` -/

public section

/-- Low-frequency bandlimited convolution `bLow b k = ∑' j, b j * θ̌(k - j)`. -/
noncomputable def bLow {n : ℕ} (b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) : ℂ :=
  ∑' j : Fin n → ℤ, b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j))

/-- High-frequency residual `bHigh b k = b k - bLow b k`. -/
noncomputable def bHigh {n : ℕ} (b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) : ℂ :=
  b k - bLow b k

theorem bLow_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) :
    bLow b k = ∑' j : Fin n → ℤ, b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j)) := by
  unfold bLow; rfl

theorem bHigh_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) :
    bHigh b k = b k - bLow b k := by
  unfold bHigh; rfl

end

/-! ### 2. Fixed-Cube Moment Right Inverse -/

section MomentRightInverse

/-- Finite set of multi-indices `β : Fin n → ℕ` of total degree `∑ l, β l ≤ d`. -/
private def multiIdxFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun β ↦ ∑ l : Fin n, β l ≤ d

private lemma mem_multiIdxFinset_iff {n d : ℕ} {β : Fin n → ℕ} :
    β ∈ multiIdxFinset n d ↔ ∑ l : Fin n, β l ≤ d := by
  simp only [multiIdxFinset, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h l
  have hle : β l ≤ ∑ i : Fin n, β i :=
    Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  omega

/-- Monomials `{j ↦ j^β : |β| ≤ d}` are linearly independent on `discreteSymmCube 0 d`. -/
private lemma latticeMultiPow_linear_indep :
    ∀ (n d : ℕ) (c : (Fin n → ℕ) → ℂ),
      (∀ j ∈ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d,
        ∑ β ∈ multiIdxFinset n d, c β * MeasureTheory.latticeMultiPow j β = 0) →
      ∀ β ∈ multiIdxFinset n d, c β = 0 := by
  intro n
  induction n with
  | zero =>
    intro d c hc β hβ
    have hβ0 : β = 0 := Subsingleton.elim β 0
    have h0mem : (0 : Fin 0 → ℤ) ∈ MeasureTheory.discreteSymmCube (0 : Fin 0 → ℤ) d :=
      MeasureTheory.self_mem_discreteSymmCube 0 d
    have hval := hc 0 h0mem
    have hsing : multiIdxFinset 0 d = {0} := by
      ext γ
      simp [mem_multiIdxFinset_iff, Subsingleton.elim γ 0]
    rw [hsing, Finset.sum_singleton, MeasureTheory.latticeMultiPow_zero_exp, mul_one] at hval
    rwa [hβ0]
  | succ m ih =>
    intro d c hc β hβ
    have hdeg_β : ∑ l : Fin (m + 1), β l ≤ d := mem_multiIdxFinset_iff.mp hβ
    let a₀ : ℕ := β 0
    let β' : Fin m → ℕ := Fin.tail β
    have hsum_β : a₀ + ∑ l : Fin m, β' l ≤ d := by
      simpa [a₀, β', Fin.tail, Fin.sum_univ_succ] using hdeg_β
    have ha₀_le : a₀ ≤ d := by omega
    have hβ'_mem : β' ∈ multiIdxFinset m (d - a₀) := by
      rw [mem_multiIdxFinset_iff]; omega
    have hcons_eq : Fin.cons a₀ β' = β := Fin.cons_self_tail β
    rw [← hcons_eq]
    refine ih (d - a₀) (fun γ ↦ c (Fin.cons a₀ γ)) (fun j' hj' ↦ ?_) β' hβ'_mem
    have hj'_d : j' ∈ MeasureTheory.discreteSymmCube (0 : Fin m → ℤ) d := by
      rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hj' ⊢
      intro l
      exact (hj' l).trans (by exact_mod_cast Nat.sub_le d a₀)
    -- Construct univariate polynomial P(X) = ∑_{a ≤ d} (∑_{|γ| ≤ d - a} c(a, γ) * j'^γ) X^a
    let coeffA : ℕ → ℂ := fun a ↦
      ∑ γ ∈ multiIdxFinset m (d - a), c (Fin.cons a γ) * MeasureTheory.latticeMultiPow j' γ
    let P : Polynomial ℂ :=
      ∑ a ∈ Finset.range (d + 1), Polynomial.C (coeffA a) * Polynomial.X ^ a
    have hP_eval : ∀ z : ℤ, |z| ≤ (d : ℤ) → P.eval (z : ℂ) = 0 := fun z hz ↦ by
      have hmem : Fin.cons z j' ∈ MeasureTheory.discreteSymmCube (0 : Fin (m + 1) → ℤ) d := by
        rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hj'_d ⊢
        intro l
        refine Fin.cases ?_ (fun i ↦ ?_) l
        · simpa using hz
        · simpa using hj'_d i
      have hsum0 := hc (Fin.cons z j') hmem
      have hpe : P.eval (z : ℂ) =
          ∑ a ∈ Finset.range (d + 1),
            ∑ γ ∈ multiIdxFinset m (d - a),
              c (Fin.cons a γ) * MeasureTheory.latticeMultiPow (Fin.cons z j') (Fin.cons a γ) := by
        change Polynomial.evalRingHom (z : ℂ) P = _
        dsimp only [P]
        rw [map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, coeffA, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
        simp only [MeasureTheory.latticeMultiPow_def, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        ring
      rw [hpe]
      let fPair : (Σ a : ℕ, Fin m → ℕ) → (Fin (m + 1) → ℕ) :=
        fun p ↦ Fin.cons p.1 p.2
      have hbij : Finset.sum
          (Finset.sigma (Finset.range (d + 1)) (fun a ↦ multiIdxFinset m (d - a)))
          (fun p ↦ c (fPair p) * MeasureTheory.latticeMultiPow (Fin.cons z j') (fPair p)) =
          ∑ γ ∈ multiIdxFinset (m + 1) d,
            c γ * MeasureTheory.latticeMultiPow (Fin.cons z j') γ := by
        refine Finset.sum_nbij fPair (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
          (fun γ hγ ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIdxFinset_iff] at hp ⊢
          simp only [fPair, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          omega
        · have h0 : p₁.1 = p₂.1 := by
            have := congrFun heq 0; simpa [fPair] using this
          have htail : p₁.2 = p₂.2 := by
            funext i; have := congrFun heq i.succ; simpa [fPair] using this
          cases p₁; cases p₂; simp only at h0 htail; subst h0; subst htail; rfl
        · refine ⟨⟨γ 0, Fin.tail γ⟩, ?_, Fin.cons_self_tail γ⟩
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
            mem_multiIdxFinset_iff] at hγ ⊢
          have hsum : γ 0 + ∑ i : Fin m, γ i.succ ≤ d := by
            simpa [Fin.sum_univ_succ] using hγ
          exact ⟨by omega, by change ∑ i : Fin m, γ i.succ ≤ d - γ 0; omega⟩
      rw [← hsum0, ← hbij, Finset.sum_sigma]
    have hP_deg : P.natDegree ≤ d := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun a ha ↦ ?_
      have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact (Polynomial.natDegree_C_mul_X_pow_le (coeffA a) a).trans ha_le
    let rootsSet : Finset ℂ :=
      (Finset.Icc (-(d : ℤ)) (d : ℤ)).image (fun z : ℤ ↦ (z : ℂ))
    have hcard : d < rootsSet.card := by
      rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
      omega
    have hP_zero : P = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P rootsSet (fun r hr ↦ ?_)
        (hP_deg.trans_lt hcard)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Icc] at hz
      exact hP_eval z (abs_le.mpr hz)
    have hcoeff_a₀ : P.coeff a₀ = coeffA a₀ := by
      change Polynomial.lcoeff ℂ a₀ P = coeffA a₀
      dsimp only [P]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hzero : coeffA a₀ = 0 := by rw [← hcoeff_a₀, hP_zero, Polynomial.coeff_zero]
    exact hzero

/-- Existence of a fixed linear right inverse `S` for the discrete moment map on
`discreteSymmCube 0 d`, with a uniform operator bound `‖S v j‖ ≤ C * ∑ |v β|`. -/
private lemma exists_moment_rightInverse (n d : ℕ) :
    ∃ (S : ((Fin n → ℕ) → ℂ) → (Fin n → ℤ) → ℂ) (C : ℝ),
      0 < C ∧
      (∀ v j, j ∉ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d → S v j = 0) ∧
      (∀ v β, β ∈ multiIdxFinset n d →
        ∑ j ∈ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d,
          MeasureTheory.latticeMultiPow j β * S v j = v β) ∧
      (∀ v j, ‖S v j‖ ≤ C * ∑ β ∈ multiIdxFinset n d, ‖v β‖) := by
  let Q := MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d
  let B := multiIdxFinset n d
  let M : ({j : Fin n → ℤ // j ∈ Q} → ℂ) →ₗ[ℂ] EuclideanSpace ℂ {β : Fin n → ℕ // β ∈ B} :=
    { toFun := fun f ↦ WithLp.toLp 2 fun β ↦
        ∑ j : {j : Fin n → ℤ // j ∈ Q}, MeasureTheory.latticeMultiPow j.val β.val * f j
      map_add' := fun f g ↦ by
        ext β
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext β
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hrange : LinearMap.range M = ⊤ := by
    by_contra hne
    have horth : (LinearMap.range M)ᗮ ≠ ⊥ := by
      intro hbot
      exact hne ((Submodule.orthogonal_eq_bot_iff.mp hbot))
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
    let cFull : (Fin n → ℕ) → ℂ :=
      fun β ↦ if h : β ∈ B then star (c.ofLp ⟨β, h⟩) else 0
    have hvan : ∀ j ∈ Q, ∑ β ∈ B, cFull β * MeasureTheory.latticeMultiPow j β = 0 := by
      intro j hj
      have h0 := hc_mem (M (Pi.single ⟨j, hj⟩ (1 : ℂ))) ⟨Pi.single ⟨j, hj⟩ 1, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simp only [dotProduct, M, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at h0
      have h0' : ∑ β : {β : Fin n → ℕ // β ∈ B},
          c.ofLp β * star (MeasureTheory.latticeMultiPow j β.val) = 0 := by
        refine (Finset.sum_congr rfl fun β _ ↦ ?_).symm.trans h0
        congr 2
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hconj := congrArg (starRingEnd ℂ) h0'
      simp only [map_sum, map_mul, map_zero, starRingEnd_apply, star_star] at hconj
      rw [← Finset.sum_attach (s := B)]
      refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hconj
      simp [cFull, β.property]
    have hzero := latticeMultiPow_linear_indep n d cFull hvan
    apply hc_ne
    ext β
    have hβ0 := hzero β.val β.property
    simp only [cFull, β.property, ↓reduceDIte, star_eq_zero] at hβ0
    exact hβ0
  obtain ⟨Slin, hSlin⟩ := M.exists_rightInverse_of_surjective hrange
  let S : ((Fin n → ℕ) → ℂ) → (Fin n → ℤ) → ℂ := fun v j ↦
    if hj : j ∈ Q then Slin (WithLp.toLp 2 fun β ↦ v β.val) ⟨j, hj⟩ else 0
  let eB : {β : Fin n → ℕ // β ∈ B} → EuclideanSpace ℂ {β : Fin n → ℕ // β ∈ B} :=
    fun β ↦ WithLp.toLp 2 (Pi.single β (1 : ℂ))
  let Sbase : {β : Fin n → ℕ // β ∈ B} → {j : Fin n → ℤ // j ∈ Q} → ℂ :=
    fun β j ↦ Slin (eB β) j
  let C : ℝ := (∑ β : {β : Fin n → ℕ // β ∈ B}, ∑ j : {j : Fin n → ℤ // j ∈ Q},
    ‖Sbase β j‖) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨S, C, hC_pos, ?_, ?_, ?_⟩
  · intro v j hj; exact dite_eq_right_iff.mpr fun h ↦ absurd h hj
  · intro v β hβ
    have hcomp := congrArg
      (fun x : EuclideanSpace ℂ {β : Fin n → ℕ // β ∈ B} ↦ x.ofLp ⟨β, hβ⟩)
      (LinearMap.comp_apply (f := M) (g := Slin) (x := WithLp.toLp 2 fun γ ↦ v γ.val) ▸
        congrArg
          (fun L : EuclideanSpace ℂ {β : Fin n → ℕ // β ∈ B} →ₗ[ℂ]
            EuclideanSpace ℂ {β : Fin n → ℕ // β ∈ B} ↦ L (WithLp.toLp 2 fun γ ↦ v γ.val))
          hSlin)
    simp only [LinearMap.id_apply, M, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at hcomp
    rw [← Finset.sum_attach (s := Q)]
    refine (Finset.sum_congr rfl fun j _ ↦ by simp [S, j.property]).trans hcomp
  · intro v j
    by_cases hj : j ∈ Q
    · simp only [S, hj, ↓reduceDIte]
      have hdecomp : (WithLp.toLp 2 fun β : {β : Fin n → ℕ // β ∈ B} ↦ v β.val) =
          ∑ β : {β : Fin n → ℕ // β ∈ B}, v β.val • eB β := by
        ext γ
        simp only [eB, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single γ]
        · simp
        · intro β _ hβγ; simp [Pi.single_eq_of_ne (Ne.symm hβγ)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp, map_sum, Finset.sum_apply]
      calc
        ‖∑ β : {β : Fin n → ℕ // β ∈ B}, (Slin (v β.val • eB β)) ⟨j, hj⟩‖
          ≤ ∑ β : {β : Fin n → ℕ // β ∈ B},
              ‖(Slin (v β.val • eB β)) ⟨j, hj⟩‖ := norm_sum_le _ _
        _ = ∑ β : {β : Fin n → ℕ // β ∈ B},
              ‖v β.val‖ * ‖Sbase β ⟨j, hj⟩‖ := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ ≤ ∑ β : {β : Fin n → ℕ // β ∈ B}, ‖v β.val‖ * C := by
            refine Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have h1 : ‖Sbase β ⟨j, hj⟩‖ ≤
                ∑ k : {k : Fin n → ℤ // k ∈ Q}, ‖Sbase β k‖ :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
            have h2 : (∑ k : {k : Fin n → ℤ // k ∈ Q}, ‖Sbase β k‖) ≤
                ∑ γ : {γ : Fin n → ℕ // γ ∈ B},
                  ∑ k : {k : Fin n → ℤ // k ∈ Q}, ‖Sbase γ k‖ :=
              Finset.single_le_sum (f := fun γ ↦ ∑ k, ‖Sbase γ k‖)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ β)
            linarith
        _ = C * ∑ β ∈ B, ‖v β‖ := by
            rw [← Finset.sum_mul, mul_comm, Finset.sum_coe_sort B (fun β ↦ ‖v β‖)]
    · simp only [S, hj, ↓reduceDIte, norm_zero]
      exact mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end MomentRightInverse

/-! ### 3. High-Frequency Kernel Decomposition into Atoms -/

section HighFreqKernelDecomp

/-- Fixed high-frequency kernel `h(k) = δ₀(k) - θ̌(k)` on `ℤ^n`. -/
private noncomputable def highFreqKernel (n : ℕ) (k : Fin n → ℤ) : ℂ :=
  (if k = 0 then (1 : ℂ) else 0) - thetaCheck n (MeasureTheory.latticeToEuclid k)

private lemma exists_norm_highFreqKernel_le (n M : ℕ) :
    ∃ C > (0 : ℝ), ∀ k : Fin n → ℤ,
      ‖highFreqKernel n k‖ ≤ C * (1 + MeasureTheory.latticeNorm k) ^ (-(M : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := exists_norm_thetaCheck_le n M
  refine ⟨C + 1, by linarith, fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk
    simp only [highFreqKernel, ↓reduceIte, MeasureTheory.latticeToEuclid_zero,
      MeasureTheory.latticeNorm_zero, add_zero, Real.one_rpow, mul_one]
    have h0 := hdec 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  · simp only [highFreqKernel, hk, ↓reduceIte, zero_sub, norm_neg]
    have h1 := hdec (MeasureTheory.latticeToEuclid k)
    rw [← MeasureTheory.latticeNorm_eq_norm_latticeToEuclid] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg k]) _))

private lemma summable_norm_latticeMultiPow_mul_highFreqKernel (n : ℕ) (β : Fin n → ℕ) :
    Summable (fun k : Fin n → ℤ ↦ ‖MeasureTheory.latticeMultiPow k β * highFreqKernel n k‖) := by
  let d : ℕ := ∑ l : Fin n, β l
  obtain ⟨C, hC, hdec⟩ := exists_norm_highFreqKernel_le n (n + d + 1)
  have hdom : Summable (fun k : Fin n → ℤ ↦
      C * (if k = 0 then (1 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)))) := by
    have h0 : Summable (fun k : Fin n → ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {(0 : Fin n → ℤ)}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk]
    refine ((MeasureTheory.summable_inv_latticeNorm_rpow n zero_lt_one).add h0).congr
      (fun k ↦ ?_) |>.mul_left C
    by_cases hk : k = 0 <;> simp [hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  have hpow_le : ‖MeasureTheory.latticeMultiPow k β‖ ≤ (1 + MeasureTheory.latticeNorm k) ^ d := by
    rw [MeasureTheory.latticeMultiPow_def, norm_prod]
    calc
      ∏ l : Fin n, ‖(k l : ℂ) ^ β l‖
        ≤ ∏ l : Fin n, (1 + MeasureTheory.latticeNorm k) ^ β l := by
          gcongr with l _
          rw [norm_pow, Complex.norm_intCast]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ (β l)
          have hcoord : |(k l : ℝ)| ≤ MeasureTheory.latticeNorm k := by
            rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
            have := PiLp.norm_apply_le (MeasureTheory.latticeToEuclid k) l
            simpa [MeasureTheory.latticeToEuclid_apply, Real.norm_eq_abs] using this
          linarith
      _ = (1 + MeasureTheory.latticeNorm k) ^ d := by
          rw [Finset.prod_pow_eq_pow_sum]
  rw [norm_mul]
  calc
    ‖MeasureTheory.latticeMultiPow k β‖ * ‖highFreqKernel n k‖
      ≤ (1 + MeasureTheory.latticeNorm k) ^ d *
          (C * (1 + MeasureTheory.latticeNorm k) ^ (-((n + d + 1 : ℕ) : ℝ))) :=
        mul_le_mul hpow_le (hdec k) (norm_nonneg _)
          (pow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg k]) _)
    _ = C * ((1 + MeasureTheory.latticeNorm k) ^ (d : ℝ) *
          (1 + MeasureTheory.latticeNorm k) ^ (-((n + d + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
    _ = C * (1 + MeasureTheory.latticeNorm k) ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_add (by linarith [MeasureTheory.latticeNorm_nonneg k])]
        congr 2; push_cast; ring
    _ ≤ C * (if k = 0 then (1 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          exact Real.rpow_le_rpow_of_nonpos (MeasureTheory.latticeNorm_pos_iff.mpr hk)
            (by linarith) (by linarith)

private lemma tsum_latticeMultiPow_mul_highFreqKernel_eq_zero (n : ℕ) (β : Fin n → ℕ) :
    ∑' k : Fin n → ℤ, MeasureTheory.latticeMultiPow k β * highFreqKernel n k = 0 := by
  have hrew : (fun k : Fin n → ℤ ↦ MeasureTheory.latticeMultiPow k β * highFreqKernel n k) =
      fun k ↦ (MeasureTheory.latticeMultiPow k β * if k = 0 then (1 : ℂ) else 0) -
        (MeasureTheory.latticeMultiPow k β * thetaCheck n (MeasureTheory.latticeToEuclid k)) := by
    funext k; simp [highFreqKernel, mul_sub]
  rw [hrew]
  have hs1 : Summable (fun k : Fin n → ℤ ↦
      MeasureTheory.latticeMultiPow k β * if k = 0 then (1 : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {(0 : Fin n → ℤ)}) fun k hk ↦ by
      simp [Finset.mem_singleton.not.mp hk]
  have hs2 : Summable (fun k : Fin n → ℤ ↦
      MeasureTheory.latticeMultiPow k β * thetaCheck n (MeasureTheory.latticeToEuclid k)) := by
    have hdiff := (summable_norm_latticeMultiPow_mul_highFreqKernel n β).of_norm
    have hsub : (fun k : Fin n → ℤ ↦
        MeasureTheory.latticeMultiPow k β * thetaCheck n (MeasureTheory.latticeToEuclid k)) =
        fun k ↦ (MeasureTheory.latticeMultiPow k β * if k = 0 then (1 : ℂ) else 0) -
          MeasureTheory.latticeMultiPow k β * highFreqKernel n k := by
      funext k; simp [highFreqKernel, mul_sub]
    rw [hsub]; exact hs1.sub hdiff
  rw [hs1.tsum_sub hs2]
  by_cases hβ : β = 0
  · subst hβ
    simp only [MeasureTheory.latticeMultiPow_zero_exp, one_mul, tsum_thetaCheck_lattice]
    rw [tsum_eq_single (0 : Fin n → ℤ) (fun k hk ↦ by simp [hk])]
    simp
  · have h1 : (∑' k : Fin n → ℤ,
        MeasureTheory.latticeMultiPow k β * if k = 0 then (1 : ℂ) else 0) = 0 := by
      rw [tsum_eq_single (0 : Fin n → ℤ) (fun k hk ↦ by simp [hk])]
      have hex : ∃ l₀ : Fin n, β l₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hβ (funext hall)
      obtain ⟨l₀, hl₀⟩ := hex
      simp only [↓reduceIte, mul_one, MeasureTheory.latticeMultiPow_def]
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [zero_pow hl₀])
    rw [h1, tsum_latticeMultiPow_mul_thetaCheck_eq_zero n hβ, sub_zero]

/-- Translating a discrete `(p, ∞, d_p)`-atom centered at `0` by `j₀ : ℤ^n` produces a discrete
`(p, ∞, d_p)`-atom centered at `j₀` with the same radius `m`. -/
private lemma isDiscreteAtom_translate {n : ℕ} {p : ℝ} {m : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : MeasureTheory.IsDiscreteAtom p (0 : Fin n → ℤ) m a) (j₀ : Fin n → ℤ) :
    MeasureTheory.IsDiscreteAtom p j₀ m (fun k ↦ a (k - j₀)) where
  eq_zero_of_notMem k hk := by
    apply ha.eq_zero_of_notMem
    intro hmem
    apply hk
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hmem ⊢
    simpa [Pi.sub_apply] using hmem
  norm_le_card k := by
    simpa [MeasureTheory.card_discreteSymmCube] using ha.norm_le_card (k - j₀)
  moment_eq_zero β hβ := by
    have hbij : ∑ k ∈ MeasureTheory.discreteSymmCube j₀ m,
        MeasureTheory.latticeMultiPow k β * a (k - j₀) =
        ∑ u ∈ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) m,
          MeasureTheory.latticeMultiPow (u + j₀) β * a u := by
      refine Finset.sum_nbij (fun k ↦ k - j₀) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
        (fun u hu ↦ ⟨u + j₀, ?_, add_sub_cancel_right u j₀⟩) (fun k _ ↦ by rw [sub_add_cancel])
      · rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hk ⊢
        simpa [Pi.sub_apply] using hk
      · exact sub_left_inj.mp heq
      · simp only [Finset.mem_coe, MeasureTheory.mem_discreteSymmCube_iff_abs] at hu ⊢
        simpa [Pi.add_apply] using hu
    rw [hbij]
    have hpoly : MeasureTheory.IsLatticePolyOfDeg (∑ l : Fin n, β l)
        (fun u : Fin n → ℤ ↦ MeasureTheory.latticeMultiPow (u + j₀) β) := by
      simp_rw [MeasureTheory.latticeMultiPow_def]
      refine MeasureTheory.isLatticePolyOfDeg_prod Finset.univ
        (deg := β) (F := fun l (u : Fin n → ℤ) ↦ ((u + j₀) l : ℂ) ^ β l) fun l _ ↦ ?_
      have hlin : MeasureTheory.IsLatticePolyOfDeg 1
          (fun u : Fin n → ℤ ↦ ((u + j₀) l : ℂ)) := by
        have h1 : (fun u : Fin n → ℤ ↦ ((u + j₀) l : ℂ)) =
            (fun u ↦ (u l : ℂ)) + (fun _ ↦ (j₀ l : ℂ)) := by
          funext u; simp [Pi.add_apply]
        rw [h1]
        have hu : MeasureTheory.IsLatticePolyOfDeg 1 (fun u : Fin n → ℤ ↦ (u l : ℂ)) := by
          have heq : (fun u : Fin n → ℤ ↦
              MeasureTheory.latticeMultiPow u (Function.update 0 l 1)) =
              fun u ↦ (u l : ℂ) := by
            funext u
            rw [MeasureTheory.latticeMultiPow_def,
              Finset.prod_eq_single l (fun i _ hi ↦ by simp [Function.update_of_ne hi])
                (fun h ↦ absurd (Finset.mem_univ l) h)]
            simp
          rw [← heq]
          exact MeasureTheory.isLatticePolyOfDeg_latticeMultiPow (n := n) (d := 1)
            (Function.update 0 l 1) (by
              rw [Finset.sum_eq_single l (fun i _ hi ↦ by simp [Function.update_of_ne hi])
                (fun h ↦ absurd (Finset.mem_univ l) h)]
              simp)
        have hc : MeasureTheory.IsLatticePolyOfDeg 1 (fun _ : Fin n → ℤ ↦ (j₀ l : ℂ)) := by
          have := MeasureTheory.isLatticePolyOfDeg_one (n := n) (d := 1)
          have := this.smul (j₀ l : ℂ)
          simpa [Pi.smul_def] using this
        exact hu.add hc
      have hpow_eq : ((fun u : Fin n → ℤ ↦ ((u + j₀) l : ℂ)) ^ β l) =
          fun u : Fin n → ℤ ↦ ((u + j₀) l : ℂ) ^ β l := funext fun _ ↦ rfl
      rw [← hpow_eq]
      simpa [mul_one] using MeasureTheory.isLatticePolyOfDeg_pow hlin (β l)
    exact ha.sum_of_isLatticePolyOfDeg_eq_zero hpoly hβ

/-- Atomic decomposition of the fixed high-frequency kernel `highFreqKernel n` into concentric
discrete `(p, ∞, d_p)`-atoms centered at `0`. -/
private lemma exists_highFreqKernel_atomic_decomp (n : ℕ) {p : ℝ} (hp₀ : 0 < p) :
    ∃ (m : ℕ → ℕ) (α : ℕ → (Fin n → ℤ) → ℂ) (c : ℕ → ℂ),
      (∀ r : ℕ, MeasureTheory.IsDiscreteAtom p (0 : Fin n → ℤ) (m r) (α r)) ∧
      Summable (fun r : ℕ ↦ ‖c r‖ ^ p) ∧
      Summable (fun r : ℕ ↦ ‖c r‖) ∧
      (∀ k : Fin n → ℤ, HasSum (fun r : ℕ ↦ c r * α r k) (highFreqKernel n k)) := by
  let d : ℕ := MeasureTheory.discreteAtomOrder n p
  obtain ⟨S, C_S, hC_S_pos, hS_supp, hS_mom, hS_norm⟩ := exists_moment_rightInverse n d
  let R : ℕ → ℕ := fun r ↦ d + 2 ^ r
  let Q : ℕ → Finset (Fin n → ℤ) := fun r ↦ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) (R r)
  have hQ_sub : ∀ r : ℕ, MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d ⊆ Q r := fun r k hk ↦ by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hk ⊢
    intro l; exact (hk l).trans (by exact_mod_cast Nat.le_add_right d (2 ^ r))
  have hQ_mono : ∀ r : ℕ, Q r ⊆ Q (r + 1) := fun r k hk ↦ by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hk ⊢
    intro l
    have hle : R r ≤ R (r + 1) :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)) d
    exact (hk l).trans (by exact_mod_cast hle)
  -- Tail moments M_r(β) = ∑'_{k ∉ Q_r} k^β h(k) = - ∑_{k ∈ Q_r} k^β h(k)
  let Mtail : ℕ → (Fin n → ℕ) → ℂ := fun r β ↦
    - ∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * highFreqKernel n k
  have hMtail_eq : ∀ r β, Mtail r β =
      ∑' k : Fin n → ℤ,
        if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k := by
    intro r β
    have hs := (summable_norm_latticeMultiPow_mul_highFreqKernel n β).of_norm
    have hsplit : (∑' k : Fin n → ℤ, MeasureTheory.latticeMultiPow k β * highFreqKernel n k) =
        (∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * highFreqKernel n k) +
        (∑' k : Fin n → ℤ,
          if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k) := by
      have hs_in : Summable (fun k : Fin n → ℤ ↦
          if k ∈ Q r then MeasureTheory.latticeMultiPow k β * highFreqKernel n k else 0) :=
        summable_of_ne_finset_zero (s := Q r) fun k hk ↦ by simp [hk]
      have hs_out : Summable (fun k : Fin n → ℤ ↦
          if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k) := by
        have hrew : (fun k : Fin n → ℤ ↦
            if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k) =
            fun k ↦ MeasureTheory.latticeMultiPow k β * highFreqKernel n k -
              if k ∈ Q r then MeasureTheory.latticeMultiPow k β * highFreqKernel n k else 0 := by
          funext k; by_cases hk : k ∈ Q r <;> simp [hk]
        rw [hrew]; exact hs.sub hs_in
      have hin : (∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * highFreqKernel n k) =
          ∑' k : Fin n → ℤ,
            if k ∈ Q r then MeasureTheory.latticeMultiPow k β * highFreqKernel n k else 0 := by
        rw [tsum_eq_sum (s := Q r) (fun k hk ↦ by simp [hk])]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [hin, ← hs_in.tsum_add hs_out]
      refine tsum_congr fun k ↦ by by_cases hk : k ∈ Q r <;> simp [hk]
    rw [tsum_latticeMultiPow_mul_highFreqKernel_eq_zero n β] at hsplit
    exact (eq_neg_of_add_eq_zero_right hsplit.symm).symm
  -- Shell functions h_r and corrected pieces g_r
  let hShell : ℕ → (Fin n → ℤ) → ℂ := fun r k ↦
    match r with
    | 0 => if k ∈ Q 0 then highFreqKernel n k else 0
    | r + 1 => if k ∈ Q (r + 1) ∧ k ∉ Q r then highFreqKernel n k else 0
  let g : ℕ → (Fin n → ℤ) → ℂ := fun r k ↦
    match r with
    | 0 => hShell 0 k + S (Mtail 0) k
    | r + 1 => hShell (r + 1) k - S (Mtail r) k + S (Mtail (r + 1)) k
  -- Support of g r is contained in Q r
  have hg_supp : ∀ r k, k ∉ Q r → g r k = 0 := by
    intro r k hk
    cases r with
    | zero =>
      have hk_d : k ∉ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d := fun h ↦ hk (hQ_sub 0 h)
      simp [g, hShell, hk, hS_supp _ _ hk_d]
    | succ r =>
      have hk_d : k ∉ MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) d :=
        fun h ↦ hk (hQ_sub (r + 1) h)
      simp [g, hShell, hk, hS_supp _ _ hk_d]
  -- Vanishing moments of g r for |β| ≤ d
  have hg_mom : ∀ r β, ∑ l : Fin n, β l ≤ d →
      ∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * g r k = 0 := by
    intro r β hβ
    have hβ_mem : β ∈ multiIdxFinset n d := mem_multiIdxFinset_iff.mpr hβ
    have hS_sum : ∀ r' v, ∑ k ∈ Q r', MeasureTheory.latticeMultiPow k β * S v k = v β := by
      intro r' v
      rw [← Finset.sum_subset (hQ_sub r') (fun k _ hk ↦ by simp [hS_supp v k hk])]
      exact hS_mom v β hβ_mem
    cases r with
    | zero =>
      simp only [g, hShell, mul_add, Finset.sum_add_distrib, hS_sum]
      have h1 : ∑ k ∈ Q 0, MeasureTheory.latticeMultiPow k β *
          (if k ∈ Q 0 then highFreqKernel n k else 0) =
          ∑ k ∈ Q 0, MeasureTheory.latticeMultiPow k β * highFreqKernel n k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [h1]
      simp [Mtail]
    | succ r =>
      simp only [g, hShell, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hS_sum]
      have h1 : ∑ k ∈ Q (r + 1), MeasureTheory.latticeMultiPow k β *
          (if k ∈ Q (r + 1) ∧ k ∉ Q r then highFreqKernel n k else 0) =
          (∑ k ∈ Q (r + 1), MeasureTheory.latticeMultiPow k β * highFreqKernel n k) -
          (∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * highFreqKernel n k) := by
        have hrew : ∑ k ∈ Q (r + 1), MeasureTheory.latticeMultiPow k β *
            (if k ∈ Q (r + 1) ∧ k ∉ Q r then highFreqKernel n k else 0) =
            ∑ k ∈ Q (r + 1) \ Q r, MeasureTheory.latticeMultiPow k β * highFreqKernel n k := by
          rw [← Finset.sum_subset Finset.sdiff_subset]
          · refine Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_sdiff] at hk; simp [hk.1, hk.2]
          · intro k hk hnot
            rw [Finset.mem_sdiff] at hnot
            have : k ∈ Q r := by tauto
            simp [this]
        rw [hrew, ← Finset.sum_sdiff (hQ_mono r)]
        ring
      rw [h1]
      simp only [Mtail]; ring
  -- Choose decay order M large enough so ‖g r‖_∞ * (#Q_r)^{1/p} ≤ C_g * (2^r)^{-K} with K * p > 1
  let K : ℕ := Nat.ceil (2 / p) + 1
  let D_p : ℕ := Nat.ceil ((n : ℝ) / p) + 1
  let M : ℕ := n + d + D_p + K + 2
  obtain ⟨C_h, hC_h_pos, hdec_h⟩ := exists_norm_highFreqKernel_le n M
  -- Tail sum bound: for |β| ≤ d, ‖Mtail r β‖ ≤ C_tail * (2^r)^{-(D_p + K)}
  have hS_inv := MeasureTheory.summable_inv_latticeNorm_rpow n zero_lt_one
  let C_lat : ℝ := (∑' k : Fin n → ℤ,
      if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1))) + 1
  have hC_lat_pos : 0 < C_lat := by
    have hnn : 0 ≤ ∑' k : Fin n → ℤ,
        if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)) :=
      tsum_nonneg fun k ↦ by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (MeasureTheory.latticeNorm_nonneg k) _
    linarith
  have hMtail_le : ∀ r β, β ∈ multiIdxFinset n d →
      ‖Mtail r β‖ ≤ C_h * C_lat * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by
    intro r β hβ
    have hdeg_β : ∑ l : Fin n, β l ≤ d := mem_multiIdxFinset_iff.mp hβ
    rw [hMtail_eq r β]
    have hterm_le : ∀ k : Fin n → ℤ,
        ‖if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k‖ ≤
          (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) *
            (if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1))) := by
      intro k
      by_cases hk : k ∈ Q r
      · simp only [hk, ↓reduceIte, norm_zero]
        refine mul_nonneg (by positivity) ?_
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (MeasureTheory.latticeNorm_nonneg k) _
      · simp only [hk, ↓reduceIte]
        have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ MeasureTheory.self_mem_discreteSymmCube 0 (R r))
        simp only [hk0, ↓reduceIte]
        have hnorm_ge : (2 : ℝ) ^ r ≤ MeasureTheory.latticeNorm k := by
          rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hk
          push Not at hk
          obtain ⟨l, hl⟩ := hk
          simp only [Pi.zero_apply, sub_zero] at hl
          have h1 : (R r : ℝ) < |(k l : ℝ)| := by exact_mod_cast hl
          have h2 : |(k l : ℝ)| ≤ MeasureTheory.latticeNorm k := by
            rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
            have := PiLp.norm_apply_le (MeasureTheory.latticeToEuclid k) l
            simpa [MeasureTheory.latticeToEuclid_apply, Real.norm_eq_abs] using this
          have h3 : ((2 : ℝ) ^ r) ≤ (R r : ℝ) := by
            dsimp only [R]; push_cast; linarith
          linarith
        have hpow_le : ‖MeasureTheory.latticeMultiPow k β‖ ≤
            (1 + MeasureTheory.latticeNorm k) ^ d := by
          rw [MeasureTheory.latticeMultiPow_def, norm_prod]
          calc
            ∏ l : Fin n, ‖(k l : ℂ) ^ β l‖
              ≤ ∏ l : Fin n, (1 + MeasureTheory.latticeNorm k) ^ β l := by
                gcongr with l _
                rw [norm_pow, Complex.norm_intCast]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ (β l)
                have hcoord : |(k l : ℝ)| ≤ MeasureTheory.latticeNorm k := by
                  rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
                  have := PiLp.norm_apply_le (MeasureTheory.latticeToEuclid k) l
                  simpa [MeasureTheory.latticeToEuclid_apply, Real.norm_eq_abs] using this
                linarith
            _ = (1 + MeasureTheory.latticeNorm k) ^ (∑ l : Fin n, β l) := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ (1 + MeasureTheory.latticeNorm k) ^ d :=
                pow_le_pow_right₀ (by linarith [MeasureTheory.latticeNorm_nonneg k]) hdeg_β
        have hpos_k : 0 < MeasureTheory.latticeNorm k := MeasureTheory.latticeNorm_pos_iff.mpr hk0
        rw [norm_mul]
        calc
          ‖MeasureTheory.latticeMultiPow k β‖ * ‖highFreqKernel n k‖
            ≤ (1 + MeasureTheory.latticeNorm k) ^ d *
                (C_h * (1 + MeasureTheory.latticeNorm k) ^ (-(M : ℝ))) :=
              mul_le_mul hpow_le (hdec_h k) (norm_nonneg _)
                (pow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg k]) _)
          _ = C_h * ((1 + MeasureTheory.latticeNorm k) ^ (d : ℝ) *
                (1 + MeasureTheory.latticeNorm k) ^ (-(M : ℝ))) := by
              rw [Real.rpow_natCast]; ring
          _ = C_h * (1 + MeasureTheory.latticeNorm k) ^ (-((n + D_p + K + 2 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by linarith [MeasureTheory.latticeNorm_nonneg k])]
              congr 2; dsimp only [M]; push_cast; ring
          _ ≤ C_h * ((1 + MeasureTheory.latticeNorm k) ^ (-((D_p + K : ℕ) : ℝ)) *
                (1 + MeasureTheory.latticeNorm k) ^ (-((n : ℝ) + 1))) := by
              rw [← Real.rpow_add (by linarith [MeasureTheory.latticeNorm_nonneg k])]
              refine mul_le_mul_of_nonneg_left ?_ hC_h_pos.le
              refine Real.rpow_le_rpow_of_exponent_le
                (by linarith [MeasureTheory.latticeNorm_nonneg k]) ?_
              push_cast; linarith
          _ ≤ C_h * (((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) *
                MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
                hC_h_pos.le
              · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
                  (neg_nonpos.mpr (by positivity))
              · exact Real.rpow_le_rpow_of_nonpos hpos_k (by linarith) (by linarith)
          _ = (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) *
                MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)) := by ring
    have hdom_summ : Summable (fun k : Fin n → ℤ ↦
        (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) *
          (if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)))) :=
      hS_inv.mul_left _
    have hsumm_norm : Summable (fun k : Fin n → ℤ ↦
        ‖if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_summ
    calc
      ‖∑' k : Fin n → ℤ,
          if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k‖
        ≤ ∑' k : Fin n → ℤ,
            ‖if k ∈ Q r then (0 : ℂ) else MeasureTheory.latticeMultiPow k β * highFreqKernel n k‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' k : Fin n → ℤ,
            (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) *
              (if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1))) :=
          hsumm_norm.tsum_le_tsum hterm_le hdom_summ
      _ = (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) *
            ∑' k : Fin n → ℤ,
              if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)) :=
          tsum_mul_left
      _ ≤ C_h * C_lat * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by
          have hle : (∑' k : Fin n → ℤ,
              if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1))) ≤
              C_lat := by
            dsimp only [C_lat]; linarith
          calc
            (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) *
                (∑' k : Fin n → ℤ,
                  if k = 0 then (0 : ℝ) else MeasureTheory.latticeNorm k ^ (-((n : ℝ) + 1)))
              ≤ (C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ))) * C_lat :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = C_h * C_lat * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by ring
  -- Uniform ℓ^∞ bound on g r
  let Bcard : ℝ := ((multiIdxFinset n d).card : ℝ)
  let C_g : ℝ := (C_h + 2 * C_S * Bcard * C_h * C_lat) * (2 : ℝ) ^ (D_p + K)
  have hC_g_pos : 0 < C_g := by
    have h1 : 0 ≤ 2 * C_S * Bcard * C_h * C_lat := by positivity
    have h2 : 0 < (2 : ℝ) ^ (D_p + K) := by positivity
    exact mul_pos (by linarith) h2
  have hg_norm : ∀ r k, ‖g r k‖ ≤ C_g * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by
    intro r k
    have hS_bd : ∀ s, ‖S (Mtail s) k‖ ≤
        (C_S * Bcard * C_h * C_lat) * ((2 : ℝ) ^ s) ^ (-((D_p + K : ℕ) : ℝ)) := fun s ↦ by
      calc
        ‖S (Mtail s) k‖ ≤ C_S * ∑ β ∈ multiIdxFinset n d, ‖Mtail s β‖ := hS_norm _ k
        _ ≤ C_S * ∑ _β ∈ multiIdxFinset n d,
              C_h * C_lat * ((2 : ℝ) ^ s) ^ (-((D_p + K : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β hβ ↦ hMtail_le s β hβ) hC_S_pos.le
        _ = (C_S * Bcard * C_h * C_lat) * ((2 : ℝ) ^ s) ^ (-((D_p + K : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [Bcard]; ring
    cases r with
    | zero =>
      have hh0 : ‖hShell 0 k‖ ≤ C_h := by
        dsimp only [hShell]
        split_ifs
        · exact (hdec_h k).trans (by
            have : (1 + MeasureTheory.latticeNorm k) ^ (-(M : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg (by linarith [MeasureTheory.latticeNorm_nonneg k])]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow
                (by linarith [MeasureTheory.latticeNorm_nonneg k]) (Nat.cast_nonneg M))
            nlinarith)
        · simp [hC_h_pos.le]
      have hS0 := hS_bd 0
      simp only [pow_zero, Real.one_rpow, mul_one] at hS0 ⊢
      have htri : ‖g 0 k‖ ≤ ‖hShell 0 k‖ + ‖S (Mtail 0) k‖ := norm_add_le _ _
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (D_p + K) := one_le_pow₀ (by norm_num)
      have hnonneg : 0 ≤ C_S * Bcard * C_h * C_lat := by positivity
      calc
        ‖g 0 k‖ ≤ C_h + C_S * Bcard * C_h * C_lat := by linarith
        _ ≤ C_h + 2 * C_S * Bcard * C_h * C_lat := by linarith
        _ ≤ (C_h + 2 * C_S * Bcard * C_h * C_lat) * (2 : ℝ) ^ (D_p + K) :=
            le_mul_of_one_le_right (by linarith) hpow1
    | succ r =>
      have hstep : ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) =
          (2 : ℝ) ^ (D_p + K) * ((2 : ℝ) ^ (r + 1)) ^ (-((D_p + K : ℕ) : ℝ)) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        have h2ne : ((2 : ℝ) ^ (D_p + K)) ≠ 0 := by positivity
        field_simp [h2ne]
      have hhs : ‖hShell (r + 1) k‖ ≤
          C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by
        dsimp only [hShell]
        split_ifs with hcond
        · have hnot : k ∉ Q r := hcond.2
          have hnorm_ge : (2 : ℝ) ^ r ≤ MeasureTheory.latticeNorm k := by
            rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hnot
            push Not at hnot
            obtain ⟨l, hl⟩ := hnot
            simp only [Pi.zero_apply, sub_zero] at hl
            have h1 : (R r : ℝ) < |(k l : ℝ)| := by exact_mod_cast hl
            have h2 : |(k l : ℝ)| ≤ MeasureTheory.latticeNorm k := by
              rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
              have := PiLp.norm_apply_le (MeasureTheory.latticeToEuclid k) l
              simpa [MeasureTheory.latticeToEuclid_apply, Real.norm_eq_abs] using this
            have h3 : ((2 : ℝ) ^ r) ≤ (R r : ℝ) := by dsimp only [R]; push_cast; linarith
            linarith
          calc
            ‖highFreqKernel n k‖
              ≤ C_h * (1 + MeasureTheory.latticeNorm k) ^ (-(M : ℝ)) := hdec_h k
            _ ≤ C_h * (1 + MeasureTheory.latticeNorm k) ^ (-((D_p + K : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ hC_h_pos.le
                refine Real.rpow_le_rpow_of_exponent_le
                  (by linarith [MeasureTheory.latticeNorm_nonneg k]) ?_
                dsimp only [M]; push_cast; linarith
            _ ≤ C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
                  (by linarith) (neg_nonpos.mpr (by positivity))) hC_h_pos.le
        · rw [norm_zero]; positivity
      have htri : ‖g (r + 1) k‖ ≤
          ‖hShell (r + 1) k‖ + ‖S (Mtail r) k‖ + ‖S (Mtail (r + 1)) k‖ := by
        calc
          ‖hShell (r + 1) k - S (Mtail r) k + S (Mtail (r + 1)) k‖
            ≤ ‖hShell (r + 1) k - S (Mtail r) k‖ + ‖S (Mtail (r + 1)) k‖ := norm_add_le _ _
          _ ≤ ‖hShell (r + 1) k‖ + ‖S (Mtail r) k‖ + ‖S (Mtail (r + 1)) k‖ := by
              linarith [norm_sub_le (hShell (r + 1) k) (S (Mtail r) k)]
      have hmono : ((2 : ℝ) ^ (r + 1)) ^ (-((D_p + K : ℕ) : ℝ)) ≤
          ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r])
          (neg_nonpos.mpr (by positivity))
      have hSr := hS_bd r
      have hSr1 := hS_bd (r + 1)
      have hnonneg : 0 ≤ C_S * Bcard * C_h * C_lat := by positivity
      calc
        ‖g (r + 1) k‖
          ≤ C_h * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) +
              (C_S * Bcard * C_h * C_lat) * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) +
              (C_S * Bcard * C_h * C_lat) * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hmono hnonneg
            linarith
        _ = (C_h + 2 * C_S * Bcard * C_h * C_lat) * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := by
            ring
        _ = C_g * ((2 : ℝ) ^ (r + 1)) ^ (-((D_p + K : ℕ) : ℝ)) := by
            rw [hstep]; dsimp only [C_g]; ring
  -- Define c r and α r so g r = c r • α r and α r is an atom on Q r
  let lamR : ℕ → ℝ := fun r ↦
    C_g * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) * ((Q r).card : ℝ) ^ (1 / p)
  have hlamR_pos : ∀ r, 0 < lamR r := fun r ↦ by
    have hcard : (0 : ℝ) < ((Q r).card : ℝ) := by
      exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty (0 : Fin n → ℤ) (R r)).card_pos
    exact mul_pos (mul_pos hC_g_pos (by positivity)) (Real.rpow_pos_of_pos hcard _)
  let c : ℕ → ℂ := fun r ↦ (lamR r : ℂ)
  let α : ℕ → (Fin n → ℤ) → ℂ := fun r k ↦ (c r)⁻¹ * g r k
  have hα_atom : ∀ r, MeasureTheory.IsDiscreteAtom p (0 : Fin n → ℤ) (R r) (α r) := fun r ↦
    { eq_zero_of_notMem := fun k hk ↦ by simp [α, hg_supp r k hk]
      norm_le_card := fun k ↦ by
        simp only [α, c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hlamR_pos r)]
        have hcard : (0 : ℝ) < ((Q r).card : ℝ) := by
          exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty (0 : Fin n → ℤ) (R r)).card_pos
        rw [inv_mul_le_iff₀ (hlamR_pos r)]
        calc
          ‖g r k‖ ≤ C_g * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) := hg_norm r k
          _ = lamR r * ((Q r).card : ℝ) ^ (-(1 / p)) := by
              dsimp only [lamR]
              rw [mul_assoc (C_g * _), ← Real.rpow_add hcard, add_neg_cancel, Real.rpow_zero,
                mul_one]
      moment_eq_zero := fun β hβ ↦ by
        simp only [α]
        have hrew : ∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * ((c r)⁻¹ * g r k) =
            (c r)⁻¹ * ∑ k ∈ Q r, MeasureTheory.latticeMultiPow k β * g r k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew, hg_mom r β hβ, mul_zero] }
  -- Geometric bound on lamR r: lamR r ≤ C_geom * (2 ^ (-K))^r
  have hcard_le : ∀ r, ((Q r).card : ℝ) ^ (1 / p) ≤
      ((2 * (d + 1) + 1 : ℝ) ^ ((n : ℝ) / p)) * ((2 : ℝ) ^ r) ^ (D_p : ℝ) := fun r ↦ by
    have hq : ((Q r).card : ℝ) ≤ (2 * (d + 1) + 1 : ℝ) ^ n * ((2 : ℝ) ^ r) ^ n := by
      rw [MeasureTheory.card_discreteSymmCube]
      have hbase : ((2 * R r + 1 : ℕ) : ℝ) ≤ (2 * (d + 1) + 1 : ℝ) * (2 : ℝ) ^ r := by
        have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        dsimp only [R]; push_cast; nlinarith
      calc
        (((2 * R r + 1) ^ n : ℕ) : ℝ) = ((2 * R r + 1 : ℕ) : ℝ) ^ n := by push_cast; rfl
        _ ≤ ((2 * (d + 1) + 1 : ℝ) * (2 : ℝ) ^ r) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase n
        _ = (2 * (d + 1) + 1 : ℝ) ^ n * ((2 : ℝ) ^ r) ^ n := mul_pow _ _ n
    calc
      ((Q r).card : ℝ) ^ (1 / p)
        ≤ ((2 * (d + 1) + 1 : ℝ) ^ n * ((2 : ℝ) ^ r) ^ n) ^ (1 / p) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hq (by positivity)
      _ = ((2 * (d + 1) + 1 : ℝ) ^ n) ^ (1 / p) * (((2 : ℝ) ^ r) ^ n) ^ (1 / p) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * (d + 1) + 1 : ℝ) ^ ((n : ℝ) / p) * ((2 : ℝ) ^ r) ^ ((n : ℝ) / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
      _ ≤ (2 * (d + 1) + 1 : ℝ) ^ ((n : ℝ) / p) * ((2 : ℝ) ^ r) ^ (D_p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_
          have : (n : ℝ) / p ≤ (Nat.ceil ((n : ℝ) / p) : ℝ) := Nat.le_ceil _
          dsimp only [D_p]; push_cast; linarith
  let C_geom : ℝ := C_g * (2 * (d + 1) + 1 : ℝ) ^ ((n : ℝ) / p)
  have hlamR_le : ∀ r, lamR r ≤ C_geom * ((2 : ℝ) ^ (-(K : ℝ))) ^ r := fun r ↦ by
    calc
      lamR r ≤ C_g * ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) *
            ((2 * (d + 1) + 1 : ℝ) ^ ((n : ℝ) / p) * ((2 : ℝ) ^ r) ^ (D_p : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcard_le r) (by positivity)
      _ = C_geom * (((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) * ((2 : ℝ) ^ r) ^ (D_p : ℝ)) := by
          dsimp only [C_geom]; ring
      _ = C_geom * ((2 : ℝ) ^ r) ^ (-(K : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; push_cast; ring
      _ = C_geom * ((2 : ℝ) ^ (-(K : ℝ))) ^ r := by
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(K : ℝ))) r, ← Real.rpow_mul (by norm_num), mul_comm]
  have hc_summ_p : Summable (fun r : ℕ ↦ ‖c r‖ ^ p) := by
    have hq_lt : ((2 : ℝ) ^ (-(K : ℝ))) ^ p < 1 := by
      rw [← Real.rpow_mul (by norm_num)]
      refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
      have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
      nlinarith
    have hgeom : Summable (fun r : ℕ ↦ (C_geom ^ p) * (((2 : ℝ) ^ (-(K : ℝ))) ^ p) ^ r) :=
      (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hgeom
    have hnorm_c : ‖c r‖ = lamR r := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlamR_pos r)]
    rw [hnorm_c]
    calc
      (lamR r) ^ p ≤ (C_geom * ((2 : ℝ) ^ (-(K : ℝ))) ^ r) ^ p :=
        Real.rpow_le_rpow (hlamR_pos r).le (hlamR_le r) hp₀.le
      _ = C_geom ^ p * (((2 : ℝ) ^ (-(K : ℝ))) ^ r) ^ p :=
        Real.mul_rpow (by positivity) (by positivity)
      _ = C_geom ^ p * (((2 : ℝ) ^ (-(K : ℝ))) ^ p) ^ r := by
        congr 1
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(K : ℝ))) r, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (((2 : ℝ) ^ (-(K : ℝ))) ^ p) r, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
  have hc_summ_1 : Summable (fun r : ℕ ↦ ‖c r‖) := by
    have hq_lt : (2 : ℝ) ^ (-(K : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (neg_neg_of_pos (by dsimp only [K]; positivity))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left C_geom)
    simpa [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlamR_pos r)] using hlamR_le r
  -- Pointwise convergence ∑' r, c r * α r k = highFreqKernel n k via telescoping
  have hhasSum : ∀ k : Fin n → ℤ,
      HasSum (fun r : ℕ ↦ c r * α r k) (highFreqKernel n k) := by
    intro k
    have hterm_eq : ∀ r, c r * α r k = g r k := fun r ↦ by
      have hne : c r ≠ 0 := by simp [c, (hlamR_pos r).ne']
      simp [α, mul_inv_cancel_left₀ hne]
    simp_rw [hterm_eq]
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · -- Partial sum ∑_{r < N + 1} g r k = (if k ∈ Q N then h k else 0) + S (Mtail N) k
      have hpart : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), g r k =
          (if k ∈ Q N then highFreqKernel n k else 0) + S (Mtail N) k := by
        intro N
        induction N with
        | zero => simp [g, hShell]
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [g, hShell]
          by_cases hkN : k ∈ Q N
          · have hkN1 : k ∈ Q (N + 1) := hQ_mono N hkN
            simp only [hkN, hkN1, not_true_eq_false, and_false, ↓reduceIte]; ring
          · by_cases hkN1 : k ∈ Q (N + 1)
            · simp only [hkN, hkN1, not_false_eq_true, and_self, ↓reduceIte]; ring
            · simp only [hkN, hkN1, false_and, ↓reduceIte]; ring
      -- Find N₀ with k ∈ Q N₀
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, k ∈ Q N₀ := by
        let bound : ℕ := ∑ l : Fin n, (k l).natAbs
        refine ⟨bound, ?_⟩
        rw [MeasureTheory.mem_discreteSymmCube_iff_abs]
        intro l
        have h1 : (k l).natAbs ≤ bound :=
          Finset.single_le_sum (f := fun l : Fin n ↦ (k l).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        have h2 : bound ≤ 2 ^ bound := Nat.lt_two_pow_self.le
        have h3 : (k l).natAbs ≤ R bound := by dsimp only [R]; omega
        have h4 : |k l| = ((k l).natAbs : ℤ) := Int.abs_eq_natAbs (k l)
        simp only [Pi.zero_apply, sub_zero]
        rw [h4]; exact_mod_cast h3
      -- S (Mtail N) k → 0 as N → ∞
      have hS_tendsto : Filter.Tendsto (fun N : ℕ ↦ S (Mtail N) k) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero
          (g := fun N : ℕ ↦ C_S * ∑ _β ∈ multiIdxFinset n d,
            C_h * C_lat * ((2 : ℝ) ^ N) ^ (-((D_p + K : ℕ) : ℝ)))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · exact (hS_norm (Mtail N) k).trans
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β hβ ↦ hMtail_le N β hβ) hC_S_pos.le)
        · have hrew : (fun N : ℕ ↦ C_S * ∑ _β ∈ multiIdxFinset n d,
              C_h * C_lat * ((2 : ℝ) ^ N) ^ (-((D_p + K : ℕ) : ℝ))) =
              fun N ↦ (C_S * Bcard * C_h * C_lat) * ((2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ))) ^ N := by
            funext N
            rw [Finset.sum_const, nsmul_eq_mul]
            dsimp only [Bcard]
            have hpow : ((2 : ℝ) ^ N) ^ (-((D_p + K : ℕ) : ℝ)) =
                ((2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ))) ^ N := by
              rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ))) N,
                ← Real.rpow_mul (by norm_num), mul_comm]
            rw [hpow]; ring
          rw [hrew]
          have hlt1 : (2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ)) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
              (neg_neg_of_pos (by dsimp only [K]; positivity))
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul
            (C_S * Bcard * C_h * C_lat)
      have hshift : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 1), g r k)
          Filter.atTop (nhds (highFreqKernel n k)) := by
        have hev : (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 1), g r k) =ᶠ[Filter.atTop]
            fun N ↦ highFreqKernel n k + S (Mtail N) k := by
          filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
          rw [hpart N]
          have hkN : k ∈ Q N := by
            have hmono : Q N₀ ⊆ Q N := by
              intro j hj
              rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hj ⊢
              intro l
              have hle : R N₀ ≤ R N := by
                dsimp only [R]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hN) d
              exact (hj l).trans (by exact_mod_cast hle)
            exact hmono hN₀
          simp [hkN]
        refine Filter.Tendsto.congr' hev.symm ?_
        simpa using tendsto_const_nhds.add hS_tendsto
      exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
    · have hq_lt : (2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (neg_neg_of_pos (by dsimp only [K]; positivity))
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left C_g)
      have hpow : ((2 : ℝ) ^ r) ^ (-((D_p + K : ℕ) : ℝ)) =
          ((2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ))) ^ r := by
        rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-((D_p + K : ℕ) : ℝ))) r,
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [← hpow]
      exact hg_norm r k
  exact ⟨R, α, c, hα_atom, hc_summ_p, hc_summ_1, hhasSum⟩

end HighFreqKernelDecomp

/-! ### 4. Public Theorem: Atomic Decomposition of `bHigh b` -/

public section

/-- Atomic decomposition of the high-frequency residual `bHigh b` for any `b ∈ ℓ^p(ℤ^n)`
(`0 < p ≤ 1`), with `ℓ^p` coefficient norm controlled solely by `∑' j, ‖b j‖ₑ ^ p`. -/
theorem exists_highFreq_atomic_decomp {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, (∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p) < ⊤ →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ r : ℕ, MeasureTheory.IsDiscreteAtom p (k₀ r) (m r) (a r)) ∧
        (∑' r : ℕ, ‖lam r‖ₑ ^ p) ≤ ENNReal.ofReal C * ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p ∧
        (∀ k : Fin n → ℤ, HasSum (fun r : ℕ ↦ lam r * a r k) (bHigh b k)) := by
  obtain ⟨m₀, α, c, hα_atom, hc_p, hc_1, hα_sum⟩ := exists_highFreqKernel_atomic_decomp n hp₀
  let C : ℝ := (∑' r : ℕ, ‖c r‖ ^ p) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑' r : ℕ, ‖c r‖ ^ p := tsum_nonneg fun _ ↦ by positivity
    linarith
  obtain ⟨hden⟩ := nonempty_denumerable ((Fin n → ℤ) × ℕ)
  let e : ℕ ≃ ((Fin n → ℤ) × ℕ) := (@Denumerable.eqv ((Fin n → ℤ) × ℕ) hden).symm
  refine ⟨C, hC_pos, fun b hb_lt ↦ ?_⟩
  let k₀ : ℕ → Fin n → ℤ := fun s ↦ (e s).1
  let m : ℕ → ℕ := fun s ↦ m₀ (e s).2
  let a : ℕ → (Fin n → ℤ) → ℂ := fun s k ↦ α (e s).2 (k - (e s).1)
  let lam : ℕ → ℂ := fun s ↦ b (e s).1 * c (e s).2
  refine ⟨k₀, m, a, lam, ?_, ?_, ?_⟩
  · intro s
    exact isDiscreteAtom_translate (hα_atom (e s).2) (e s).1
  · -- ℓ^p coefficient bound
    have heq : (∑' s : ℕ, ‖lam s‖ₑ ^ p) =
        ∑' q : (Fin n → ℤ) × ℕ, ‖b q.1‖ₑ ^ p * ‖c q.2‖ₑ ^ p := by
      rw [← e.tsum_eq (fun q : (Fin n → ℤ) × ℕ ↦ ‖b q.1‖ₑ ^ p * ‖c q.2‖ₑ ^ p)]
      refine tsum_congr fun s ↦ ?_
      simp only [lam, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
    rw [heq, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [mul_comm]
    gcongr
    have hsum_c : (∑' r : ℕ, ‖c r‖ₑ ^ p) = ENNReal.ofReal (∑' r : ℕ, ‖c r‖ ^ p) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hc_p]
      refine tsum_congr fun r ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
    rw [hsum_c]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
  · -- Pointwise HasSum to bHigh b k
    intro k
    -- First show b ∈ ℓ¹(ℤ^n) from b ∈ ℓ^p(ℤ^n) and 0 < p ≤ 1
    have hb_l1 : Summable (fun j : Fin n → ℤ ↦ ‖b j‖) := by
      have h1 : (∑' j : Fin n → ℤ, ‖b j‖ₑ) ^ p ≤ ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p :=
        ennreal_tsum_rpow_le (fun j ↦ ‖b j‖ₑ) hp₀ hp₁
      have hlt1 : (∑' j : Fin n → ℤ, ‖b j‖ₑ) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos hp₀, top_le_iff] at h1
        exact hb_lt.ne h1
      refine summable_of_sum_le (c := (∑' j : Fin n → ℤ, ‖b j‖ₑ).toReal)
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hlt1.ne,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      calc
        ∑ j ∈ s, ENNReal.ofReal ‖b j‖ = ∑ j ∈ s, ‖b j‖ₑ :=
          Finset.sum_congr rfl fun _ _ ↦ ofReal_norm _
        _ ≤ ∑' j : Fin n → ℤ, ‖b j‖ₑ := sum_le_tsum s
    -- Each atom satisfies ‖α r x‖ ≤ 1 since (#Q_r) ≥ 1
    have hα_bdd : ∀ r x, ‖α r x‖ ≤ 1 := fun r x ↦ by
      have h1 := (hα_atom r).norm_le_card x
      have hcard1 : (1 : ℝ) ≤
          ((MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) (m₀ r)).card : ℝ) := by
        exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty (0 : Fin n → ℤ) (m₀ r)).card_pos
      have hrpow : ((MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) (m₀ r)).card : ℝ) ^ (-(1 / p)) ≤
          1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hcard1 (by positivity))
      exact h1.trans hrpow
    -- Product summability of (j, r) ↦ b j * c r * α r (k - j)
    have hprod_summ : Summable (fun q : (Fin n → ℤ) × ℕ ↦ b q.1 * c q.2 * α q.2 (k - q.1)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
        (hb_l1.mul_of_nonneg hc_1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_right (by positivity) (hα_bdd q.2 (k - q.1))
    -- Re-index via e : ℕ ≃ ((Fin n → ℤ) × ℕ)
    have htarget : (∑' q : (Fin n → ℤ) × ℕ, b q.1 * c q.2 * α q.2 (k - q.1)) = bHigh b k := by
      rw [hprod_summ.tsum_prod]
      have hinner : ∀ j : Fin n → ℤ,
          ∑' r : ℕ, b j * c r * α r (k - j) = b j * highFreqKernel n (k - j) := fun j ↦ by
        simp_rw [mul_assoc, tsum_mul_left]
        rw [(hα_sum (k - j)).tsum_eq]
      simp_rw [hinner]
      -- Now ∑' j, b j * ((if k - j = 0 then 1 else 0) - θ̌(k - j)) = b k - bLow b k
      have hs1 : Summable (fun j : Fin n → ℤ ↦ b j * if k - j = 0 then (1 : ℂ) else 0) :=
        summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
          have hne : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_singleton.not.mp hj))
          simp [hne]
      have hs2 : Summable (fun j : Fin n → ℤ ↦
          b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j))) := by
        obtain ⟨C₀, hC₀, hθ0⟩ := exists_norm_thetaCheck_le n 0
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hb_l1.mul_right C₀)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using hθ0 _) (norm_nonneg _)
      have hsub_eq : (fun j : Fin n → ℤ ↦ b j * highFreqKernel n (k - j)) =
          fun j ↦ (b j * if k - j = 0 then (1 : ℂ) else 0) -
            (b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j))) := by
        funext j; simp [highFreqKernel, mul_sub]
      rw [hsub_eq, hs1.tsum_sub hs2]
      have hfirst : (∑' j : Fin n → ℤ, b j * if k - j = 0 then (1 : ℂ) else 0) = b k := by
        rw [tsum_eq_single k (fun j hj ↦ by simp [sub_ne_zero.mpr (Ne.symm hj)])]
        simp
      rw [hfirst]; rfl
    rw [← htarget]
    have hcomp : (fun s : ℕ ↦ lam s * a s k) =
        (fun q : (Fin n → ℤ) × ℕ ↦ b q.1 * c q.2 * α q.2 (k - q.1)) ∘ e := by
      funext s; simp [lam, a]
    rw [hcomp]
    exact e.hasSum_iff.mpr hprod_summ.hasSum

end

end PaperLib
