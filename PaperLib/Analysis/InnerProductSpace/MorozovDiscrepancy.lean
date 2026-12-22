/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.TruncatedEigendecomposition

/-!
# Morozov Discrepancy Principle and Regularization Convergence

This module formulates the Morozov discrepancy principle for selecting the truncated
eigendecomposition (TEIG) truncation parameter `κ_d` of a continuous linear operator
`K : H →L[ℝ] EuclideanSpace ℝ (Fin N)`, proving well-posedness, explicit error bounds, uniform
regularization convergence as the noise level vanishes, asymptotic threshold sharpness of `κ_d`,
and a concrete two-dimensional benchmark. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ContinuousLinearMap.morozovTruncParam`: the Morozov discrepancy truncation parameter
  `κ_d(g, τ, δ)`.

## Main results

* `ContinuousLinearMap.exists_morozov_trunc`, `ContinuousLinearMap.morozovTruncParam_le`,
  `ContinuousLinearMap.sum_tail_morozovTruncParam_le`: well-posedness, upper bound `κ_d ≤ N`, and
  tail-energy bound for `morozovTruncParam`.
* `ContinuousLinearMap.norm_residual_morozovTruncParam_le`,
  `ContinuousLinearMap.lt_norm_residual_of_lt_morozovTruncParam`: discrepancy residual bound and
  strict minimality of `morozovTruncParam`.
* `ContinuousLinearMap.norm_teigSol_morozov_sub_moorePenrose_le`,
  `ContinuousLinearMap.teigSol_morozov_converges`: explicit stability error estimate and uniform
  regularization convergence as the noise level `δ → 0⁺`.
* `ContinuousLinearMap.morozovTruncParam_eq_card_of_last_inner_ne_zero`,
  `ContinuousLinearMap.morozovTruncParam_lt_of_last_inner_eq_zero`: asymptotic threshold
  sharpness of `morozovTruncParam` governed by the last spectral coordinate.
* `ContinuousLinearMap.exists_truncatedSpectral_witness_finTwo`: concrete two-dimensional
  regularization benchmark with strict TEIG norm growth, residual decay, and `κ_d = 1`.

## References

* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Springer, 1996,
  `doi:10.1007/978-94-009-1740-8`.
* P. C. Hansen, *Rank-Deficient and Discrete Ill-Posed Problems*, SIAM, 1998,
  `doi:10.1137/1.9780898719697`.
* M. T. Nair, E. Schock, and U. Tautenhahn, *Morozov's Discrepancy Principle under General Source
  Conditions*, Z. Anal. Anwendungen (2003), `doi:10.4171/zaa/1140`.
* H. Gfrerer, *An a posteriori parameter choice for ordinary and iterated Tikhonov regularization
  of ill-posed problems leading to optimal convergence rates*, Math. Comp. (1987),
  `doi:10.1090/s0025-5718-1987-0906185-4`.
* R. Ramlau, *Morozov's Discrepancy Principle for Tikhonov-Regularization of Nonlinear
  Operators*, Numer. Funct. Anal. Optim. (2002), `doi:10.1081/nfa-120003676`.
* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).

## Tags

Morozov discrepancy principle, truncated eigendecomposition, inverse problem, regularization,
Moore-Penrose pseudoinverse
-/

public section

open scoped InnerProduct InnerProductSpace Matrix

namespace ContinuousLinearMap

private lemma norm_sq_parseval {N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N)) : ‖v‖ ^ 2 = ∑ ℓ : Fin N, ⟪u ℓ, v⟫_ℝ ^ 2 := by
  rw [← u.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [OrthonormalBasis.repr_apply_apply]

/-! ### Morozov discrepancy principle and regularization convergence -/

section MorozovParam

variable {N : ℕ}

private lemma sum_tail_card_le (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (τ δ : ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ N ≤ ℓ.val), ⟪u ℓ, g⟫_ℝ ^ 2 ≤ (τ * δ) ^ 2 := by
  rw [show Finset.univ.filter (fun ℓ : Fin N ↦ N ≤ ℓ.val) = ∅ by
    ext ℓ; simp [not_le.mpr ℓ.isLt], Finset.sum_empty]
  exact sq_nonneg _

/-- Existence of a truncation index satisfying the Morozov tail-energy bound (attained at `N`). -/
theorem exists_morozov_trunc (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (τ δ : ℝ) :
    ∃ κ : ℕ, ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ κ ≤ ℓ.val), ⟪u ℓ, g⟫_ℝ ^ 2 ≤
      (τ * δ) ^ 2 :=
  ⟨N, sum_tail_card_le u g τ δ⟩

/-- The Morozov discrepancy truncation parameter `κ_d`. -/
@[expose] noncomputable def morozovTruncParam
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (τ δ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_morozov_trunc u g τ δ)

/-- The Morozov truncation parameter never exceeds `N`. -/
theorem morozovTruncParam_le (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (τ δ : ℝ) :
    morozovTruncParam u g τ δ ≤ N := by
  classical
  exact Nat.find_min' (exists_morozov_trunc u g τ δ) (sum_tail_card_le u g τ δ)

/-- Tail-energy bound satisfied by `morozovTruncParam`. -/
theorem sum_tail_morozovTruncParam_le
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (τ δ : ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ morozovTruncParam u g τ δ ≤ ℓ.val),
      ⟪u ℓ, g⟫_ℝ ^ 2 ≤ (τ * δ) ^ 2 := by
  classical
  exact Nat.find_spec (exists_morozov_trunc u g τ δ)

private lemma abs_inner_le_of_morozovTruncParam_le
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) {τ δ : ℝ} (hτδ : 0 ≤ τ * δ)
    {ℓ : Fin N} (hℓ : morozovTruncParam u g τ δ ≤ ℓ.val) :
    |⟪u ℓ, g⟫_ℝ| ≤ τ * δ := by
  have hmem : ℓ ∈ Finset.univ.filter (fun j : Fin N ↦ morozovTruncParam u g τ δ ≤ j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩
  have hterm_le : ⟪u ℓ, g⟫_ℝ ^ 2 ≤ (τ * δ) ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun j : Fin N ↦ ⟪u j, g⟫_ℝ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem) (sum_tail_morozovTruncParam_le u g τ δ)
  have hsq : |⟪u ℓ, g⟫_ℝ| ^ 2 ≤ (τ * δ) ^ 2 := by simpa [sq_abs] using hterm_le
  nlinarith [abs_nonneg ⟪u ℓ, g⟫_ℝ]

/-- When `N > 0` and `⟪u ⟨N - 1, _⟩, g_exact⟫_ℝ ≠ 0`, the Morozov discrepancy parameter equals `N`
for all sufficiently small `δ ≥ 0` and all `g_δ` with `‖g_δ - g_exact‖ ≤ δ`. -/
theorem morozovTruncParam_eq_card_of_last_inner_ne_zero
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g_exact : EuclideanSpace ℝ (Fin N)) (hN : 0 < N)
    (hlast : ⟪u ⟨N - 1, Nat.sub_lt hN one_pos⟩, g_exact⟫_ℝ ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
      ∀ g_δ : EuclideanSpace ℝ (Fin N), ‖g_δ - g_exact‖ ≤ δ →
        morozovTruncParam u g_δ τ δ = N := by
  set ℓlast : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
  set c : ℝ := |⟪u ℓlast, g_exact⟫_ℝ|
  refine ⟨c / (τ + 1), div_pos (abs_pos.mpr hlast) (by linarith), fun δ hδ hδlt g_δ hnoise ↦ ?_⟩
  apply le_antisymm (morozovTruncParam_le u g_δ τ δ)
  by_contra hlt
  have hlt' : morozovTruncParam u g_δ τ δ < N := not_le.mp hlt
  have hle_last : morozovTruncParam u g_δ τ δ ≤ ℓlast.val := by
    change morozovTruncParam u g_δ τ δ ≤ N - 1; omega
  have habs_le : |⟪u ℓlast, g_δ⟫_ℝ| ≤ τ * δ :=
    abs_inner_le_of_morozovTruncParam_le u g_δ (mul_nonneg hτ hδ) hle_last
  have hdiff : |⟪u ℓlast, g_δ⟫_ℝ - ⟪u ℓlast, g_exact⟫_ℝ| ≤ δ := by
    rw [← inner_sub_right]
    calc |⟪u ℓlast, g_δ - g_exact⟫_ℝ| ≤ ‖u ℓlast‖ * ‖g_δ - g_exact‖ := abs_real_inner_le_norm _ _
      _ = ‖g_δ - g_exact‖ := by rw [u.orthonormal.1 ℓlast, one_mul]
      _ ≤ δ := hnoise
  have htri : c ≤ |⟪u ℓlast, g_δ⟫_ℝ| + |⟪u ℓlast, g_δ⟫_ℝ - ⟪u ℓlast, g_exact⟫_ℝ| := by
    have h := abs_sub_abs_le_abs_sub ⟪u ℓlast, g_exact⟫_ℝ ⟪u ℓlast, g_δ⟫_ℝ
    rw [abs_sub_comm] at h; linarith
  have hlt_mul : (τ + 1) * δ < c := by
    have h := mul_lt_mul_of_pos_left hδlt (show (0 : ℝ) < τ + 1 by linarith)
    rwa [mul_div_cancel₀ _ (by linarith : τ + 1 ≠ 0)] at h
  linarith

end MorozovParam

section Morozov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ}
variable (K : H →L[ℝ] EuclideanSpace ℝ (Fin N))

/-- Discrepancy bound: at `κ_d = morozovTruncParam u g τ δ`, the TEIG residual norm is at most
`τ * δ`. -/
theorem norm_residual_morozovTruncParam_le {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) {τ δ : ℝ} (hτδ : 0 ≤ τ * δ) :
    ‖K (K.teigSol lam u (morozovTruncParam u g τ δ) g) - g‖ ≤ τ * δ := by
  have hsq : ‖K (K.teigSol lam u (morozovTruncParam u g τ δ) g) - g‖ ^ 2 ≤ (τ * δ) ^ 2 := by
    rw [K.norm_residual_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g]
    exact sum_tail_morozovTruncParam_le u g τ δ
  nlinarith [norm_nonneg (K (K.teigSol lam u (morozovTruncParam u g τ δ) g) - g)]

/-- Minimality of `morozovTruncParam`: every `κ < κ_d` has residual norm strictly exceeding
`τ * δ`. -/
theorem lt_norm_residual_of_lt_morozovTruncParam {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) {τ δ : ℝ} (hτδ : 0 ≤ τ * δ)
    {κ : ℕ} (hκ : κ < morozovTruncParam u g τ δ) :
    τ * δ < ‖K (K.teigSol lam u κ g) - g‖ := by
  classical
  have hnot := Nat.find_min (exists_morozov_trunc u g τ δ) hκ
  have hgt : (τ * δ) ^ 2 < ‖K (K.teigSol lam u κ g) - g‖ ^ 2 := by
    rw [K.norm_residual_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g]; exact lt_of_not_ge hnot
  nlinarith [norm_nonneg (K (K.teigSol lam u κ g) - g)]

/-- Explicit Morozov TEIG error bound: under `0 < lam_min ≤ lam ℓ` and `‖g_δ - g_exact‖ ≤ δ`,
`‖K.teigSol lam u (morozovTruncParam u g_δ τ δ) g_δ - K⁺ g_exact‖ ≤ ((τ + 1) / √lam_min) * δ`. -/
theorem norm_teigSol_morozov_sub_moorePenrose_le {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {lam_min : ℝ} (hmin_pos : 0 < lam_min) (hmin_le : ∀ ℓ : Fin N, lam_min ≤ lam ℓ)
    {g_exact g_δ : EuclideanSpace ℝ (Fin N)} {τ δ : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hnoise : ‖g_δ - g_exact‖ ≤ δ) :
    ‖K.teigSol lam u (morozovTruncParam u g_δ τ δ) g_δ -
        K.moorePenrose K.isClosed_range_fin g_exact‖ ≤
      ((τ + 1) / Real.sqrt lam_min) * δ := by
  have hpos : ∀ ℓ : Fin N, 0 < lam ℓ := fun ℓ ↦ lt_of_lt_of_le hmin_pos (hmin_le ℓ)
  set κ := morozovTruncParam u g_δ τ δ
  set coeff : Fin N → ℝ := fun ℓ ↦
    ((if ℓ.val < κ then ⟪u ℓ, g_δ⟫_ℝ else 0) - ⟪u ℓ, g_exact⟫_ℝ) / Real.sqrt (lam ℓ)
  set d : H := K.teigSol lam u κ g_δ - K.moorePenrose K.isClosed_range_fin g_exact
  -- Step 1: Expand `d` in the orthonormal `orthoRiesz` basis and compute `‖d‖ ^ 2`.
  have hd_expand : d = ∑ ℓ : Fin N, coeff ℓ • K.orthoRiesz lam u ℓ := by
    rw [show d = K.teigSol lam u κ g_δ - K.moorePenrose K.isClosed_range_fin g_exact from rfl,
      K.moorePenrose_eq_sum_orthoRiesz hspec hpos g_exact, K.teigSol_def, Finset.sum_filter]
    rw [show (∑ x : Fin N, if x.val < κ then orthoCoeff lam u g_δ x • K.orthoRiesz lam u x else 0) =
        ∑ ℓ : Fin N, (if ℓ.val < κ then orthoCoeff lam u g_δ ℓ else 0) • K.orthoRiesz lam u ℓ from
        Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← sub_smul, orthoCoeff_apply, orthoCoeff_apply]
    congr 1; simp only [coeff]; split_ifs <;> ring
  have hd_norm_sq : ‖d‖ ^ 2 = ∑ ℓ : Fin N, coeff ℓ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hd_expand, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ h : Fin N,
        ⟪coeff k • K.orthoRiesz lam u k, coeff h • K.orthoRiesz lam u h⟫_ℝ =
        if k = h then coeff k ^ 2 else 0 := fun h ↦ by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        K.inner_orthoRiesz_eq hspec (hpos k) (hpos h)]
      by_cases hkh : k = h
      · subst hkh; simp [sq]
      · simp [hkh]
    simp_rw [hterm]; simp
  -- Step 2: Express the residual against `g_exact` in the eigenbasis `u` via Parseval.
  have hKd_norm_sq : ‖K (K.teigSol lam u κ g_δ) - g_exact‖ ^ 2 =
      ∑ ℓ : Fin N, ((if ℓ.val < κ then ⟪u ℓ, g_δ⟫_ℝ else 0) - ⟪u ℓ, g_exact⟫_ℝ) ^ 2 := by
    rw [norm_sq_parseval u]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; congr 1
    rw [inner_sub_right, K.apply_teigSol_eq_sum hspec (fun j _ ↦ hpos j) g_δ, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal]
    by_cases hℓ : ℓ.val < κ <;> simp [hℓ]
  -- Step 3: Compare `‖d‖` with `‖K (K.teigSol lam u κ g_δ) - g_exact‖ / √lam_min`.
  have hbound_sq :
      ‖d‖ ^ 2 ≤ (‖K (K.teigSol lam u κ g_δ) - g_exact‖ / Real.sqrt lam_min) ^ 2 := by
    rw [hd_norm_sq, div_pow, Real.sq_sqrt hmin_pos.le, hKd_norm_sq, Finset.sum_div]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    simp only [coeff]; rw [div_pow, Real.sq_sqrt (hpos ℓ).le]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hmin_pos (hmin_le ℓ)
  have hbound : ‖d‖ ≤ ‖K (K.teigSol lam u κ g_δ) - g_exact‖ / Real.sqrt lam_min := by
    nlinarith [norm_nonneg d, div_nonneg (norm_nonneg (K (K.teigSol lam u κ g_δ) - g_exact))
      (Real.sqrt_nonneg lam_min)]
  -- Step 4: Bound `‖K (K.teigSol lam u κ g_δ) - g_exact‖ ≤ (τ + 1) * δ` via Morozov discrepancy.
  have htri : ‖K (K.teigSol lam u κ g_δ) - g_exact‖ ≤ (τ + 1) * δ := by
    calc ‖K (K.teigSol lam u κ g_δ) - g_exact‖
        = ‖(K (K.teigSol lam u κ g_δ) - g_δ) + (g_δ - g_exact)‖ := by congr 1; abel
      _ ≤ ‖K (K.teigSol lam u κ g_δ) - g_δ‖ + ‖g_δ - g_exact‖ := norm_add_le _ _
      _ ≤ τ * δ + δ := add_le_add
          (K.norm_residual_morozovTruncParam_le hspec hpos g_δ (mul_nonneg hτ hδ)) hnoise
      _ = (τ + 1) * δ := by ring
  calc ‖d‖ ≤ ‖K (K.teigSol lam u κ g_δ) - g_exact‖ / Real.sqrt lam_min := hbound
    _ ≤ ((τ + 1) * δ) / Real.sqrt lam_min := div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)
    _ = ((τ + 1) / Real.sqrt lam_min) * δ := by ring

/-- Regularization convergence: as `δ → 0⁺`, the Morozov TEIG solution converges uniformly over
`‖g_δ - g_exact‖ ≤ δ` to `K.moorePenrose K.isClosed_range_fin g_exact`. -/
theorem teigSol_morozov_converges {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g_exact : EuclideanSpace ℝ (Fin N)) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
      ∀ g_δ : EuclideanSpace ℝ (Fin N), ‖g_δ - g_exact‖ ≤ δ →
        ‖K.teigSol lam u (morozovTruncParam u g_δ τ δ) g_δ -
            K.moorePenrose K.isClosed_range_fin g_exact‖ < ε := by
  intro ε hε
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, one_pos, fun δ _ _ g_δ _ ↦ ?_⟩
    rw [show K.teigSol lam u (morozovTruncParam u g_δ τ δ) g_δ -
        K.moorePenrose K.isClosed_range_fin g_exact = 0 by
      rw [K.moorePenrose_eq_sum_orthoRiesz hspec hpos g_exact, K.teigSol_def]; simp, norm_zero]
    exact hε
  · obtain ⟨ℓ₀, _, hℓ₀_min⟩ := Finset.exists_min_image Finset.univ lam
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩)
    set C : ℝ := (τ + 1) / Real.sqrt (lam ℓ₀)
    have hC_pos : 0 < C := div_pos (by linarith) (Real.sqrt_pos.mpr (hpos ℓ₀))
    refine ⟨ε / C, div_pos hε hC_pos, fun δ hδ hδlt g_δ hnoise ↦ ?_⟩
    calc ‖K.teigSol lam u (morozovTruncParam u g_δ τ δ) g_δ -
          K.moorePenrose K.isClosed_range_fin g_exact‖
        ≤ C * δ := K.norm_teigSol_morozov_sub_moorePenrose_le hspec (hpos ℓ₀)
          (fun ℓ ↦ hℓ₀_min ℓ (Finset.mem_univ ℓ)) hτ hδ hnoise
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hδlt hC_pos
      _ = ε := mul_div_cancel₀ _ hC_pos.ne'

private lemma teigSol_eq_moorePenrose_of_tail_inner_eq_zero {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) {κ : ℕ}
    (htail : ∀ ℓ : Fin N, κ ≤ ℓ.val → ⟪u ℓ, g⟫_ℝ = 0) :
    K.teigSol lam u κ g = K.moorePenrose K.isClosed_range_fin g := by
  rw [K.moorePenrose_eq_sum_orthoRiesz hspec hpos g, K.teigSol_def]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin N ↦ ℓ.val < κ)]
  have hrest : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ¬ ℓ.val < κ),
      orthoCoeff lam u g ℓ • K.orthoRiesz lam u ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by
      simp [orthoCoeff_apply, htail ℓ (not_lt.mp (Finset.mem_filter.mp hℓ).2)]
  rw [hrest, add_zero]

/-- Sharpness remark: if `N ≥ 2` and `⟪u ⟨N - 1, _⟩, g_exact⟫_ℝ = 0`, then
`morozovTruncParam u g_exact τ δ < N` for every `δ`, yet for all sufficiently small `δ ≥ 0`,
`K.teigSol lam u (morozovTruncParam u g_exact τ δ) g_exact` already equals `K⁺ g_exact`. -/
theorem morozovTruncParam_lt_of_last_inner_eq_zero {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g_exact : EuclideanSpace ℝ (Fin N)) (hN : 2 ≤ N)
    (hlast : ⟪u ⟨N - 1, by omega⟩, g_exact⟫_ℝ = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ δ : ℝ, morozovTruncParam u g_exact τ δ < N) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
        K.teigSol lam u (morozovTruncParam u g_exact τ δ) g_exact =
          K.moorePenrose K.isClosed_range_fin g_exact := by
  classical
  -- Step 1: Since the last spectral coordinate vanishes, `κ = N - 1` makes the tail energy zero.
  have hlt_all : ∀ δ : ℝ, morozovTruncParam u g_exact τ δ < N := fun δ ↦ by
    have hle_pred : morozovTruncParam u g_exact τ δ ≤ N - 1 := by
      refine Nat.find_min' (exists_morozov_trunc u g_exact τ δ) ?_
      have hzero : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ N - 1 ≤ ℓ.val),
          ⟪u ℓ, g_exact⟫_ℝ ^ 2 = 0 := Finset.sum_eq_zero fun ℓ hℓ ↦ by
        have heq : ℓ = ⟨N - 1, by omega⟩ := Fin.ext (by
          have h1 : N - 1 ≤ ℓ.val := (Finset.mem_filter.mp hℓ).2
          have h2 : ℓ.val < N := ℓ.isLt; change ℓ.val = N - 1; omega)
        rw [heq, hlast, zero_pow (by norm_num)]
      rw [hzero]; exact sq_nonneg _
    omega
  refine ⟨hlt_all, ?_⟩
  -- Step 2: For `τ * δ` below the smallest nonzero mode amplitude, all omitted modes vanish.
  set S : Finset (Fin N) := Finset.univ.filter (fun ℓ : Fin N ↦ ⟪u ℓ, g_exact⟫_ℝ ≠ 0)
  by_cases hS : S.Nonempty
  · obtain ⟨ℓ₀, hℓ₀S, hℓ₀_min⟩ := Finset.exists_min_image S (fun ℓ ↦ |⟪u ℓ, g_exact⟫_ℝ|) hS
    have hmin_pos : 0 < |⟪u ℓ₀, g_exact⟫_ℝ| := abs_pos.mpr (Finset.mem_filter.mp hℓ₀S).2
    refine ⟨|⟪u ℓ₀, g_exact⟫_ℝ| / (τ + 1), div_pos hmin_pos (by linarith), fun δ hδ hδlt ↦ ?_⟩
    have hτδ_lt : τ * δ < |⟪u ℓ₀, g_exact⟫_ℝ| := by
      have h1 : (τ + 1) * δ < |⟪u ℓ₀, g_exact⟫_ℝ| := by
        have hmul := mul_lt_mul_of_pos_left hδlt (show (0 : ℝ) < τ + 1 by linarith)
        rwa [mul_div_cancel₀ _ (by linarith : τ + 1 ≠ 0)] at hmul
      nlinarith
    refine K.teigSol_eq_moorePenrose_of_tail_inner_eq_zero hspec hpos g_exact fun ℓ hge ↦ ?_
    by_contra hne
    have hle_min := hℓ₀_min ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have habs_le : |⟪u ℓ, g_exact⟫_ℝ| ≤ τ * δ :=
      abs_inner_le_of_morozovTruncParam_le u g_exact (mul_nonneg hτ hδ) hge
    linarith
  · refine ⟨1, one_pos, fun δ _ _ ↦ ?_⟩
    exact K.teigSol_eq_moorePenrose_of_tail_inner_eq_zero hspec hpos g_exact fun ℓ _ ↦ by
      by_contra hne; exact hS ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩

end Morozov

/-! ### Concrete witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private noncomputable def finTwoDiagOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * x 0 else x 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma finTwoDiagOp_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoDiagOp x) i = if i = 0 then 2 * x 0 else x 1 := rfl

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: the diagonal operator
`K (x₀, x₁) = (2 x₀, x₁)` has positive-definite Gram matrix `diag(4, 1)` with distinct positive
eigenvalues `λ₀ = 4 > λ₁ = 1`, standard orthonormal singular vectors, strict TEIG norm growth and
residual decay across `κ = 0, 1, 2`, and nontrivial intermediate Morozov truncation `κ_d = 1` at
`g = (2, 1)`, `τ = 2`, `δ = 1 / 2`. -/
theorem exists_truncatedSpectral_witness_finTwo :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (lam : Fin 2 → ℝ) (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2)),
      K.gramMatrix.PosDef ∧ lam 1 < lam 0 ∧ 0 < lam 1 ∧
      (∀ ℓ : Fin 2, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp) ∧
      (∀ ℓ : Fin 2, K (K.orthoRiesz lam u ℓ) = Real.sqrt (lam ℓ) • u ℓ) ∧
      (∀ ℓ : Fin 2, K.adjoint (u ℓ) = Real.sqrt (lam ℓ) • K.orthoRiesz lam u ℓ) ∧
      ‖K.teigSol lam u 0 g‖ < ‖K.teigSol lam u 1 g‖ ∧
      ‖K.teigSol lam u 1 g‖ < ‖K.teigSol lam u 2 g‖ ∧
      ‖K (K.teigSol lam u 2 g) - g‖ < ‖K (K.teigSol lam u 1 g) - g‖ ∧
      ‖K (K.teigSol lam u 1 g) - g‖ < ‖K (K.teigSol lam u 0 g) - g‖ ∧
      morozovTruncParam u g 2 (1 / 2) = 1 := by
  let K := finTwoDiagOp
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1
  let u := EuclideanSpace.basisFun (Fin 2) ℝ
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 else 1)
  -- Step 1: Identify Riesz representers, Gram matrix `diag(4, 1)`, and eigenpairs.
  have hriesz0 : K.rieszRepresenter 0 = (2 : ℝ) • u 0 := by
    apply ext_inner_right ℝ; intro f
    rw [K.inner_rieszRepresenter_eq 0, inner_smul_left, RCLike.conj_to_real]
    simp [K, u, finTwoDiagOp_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hriesz1 : K.rieszRepresenter 1 = u 1 := by
    apply ext_inner_right ℝ; intro f; rw [K.inner_rieszRepresenter_eq 1]
    simp [K, u, finTwoDiagOp_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hgram : K.gramMatrix = Matrix.diagonal lam := by
    ext i j; fin_cases i <;> fin_cases j
    · simp only [K.gramMatrix_apply, Fin.zero_eta, Fin.isValue, hriesz0,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        orthonormal_iff_ite.mp u.orthonormal, ↓reduceIte, Matrix.diagonal_apply, lam]; norm_num
    · simp only [K.gramMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, hriesz0,
        hriesz1, inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp u.orthonormal,
        zero_ne_one, ↓reduceIte, mul_zero, Matrix.diagonal_apply]
    · simp only [K.gramMatrix_apply, Fin.mk_one, Fin.zero_eta, Fin.isValue, hriesz0,
        hriesz1, inner_smul_right, orthonormal_iff_ite.mp u.orthonormal, one_ne_zero, ↓reduceIte,
        mul_zero, Matrix.diagonal_apply]
    · simp only [K.gramMatrix_apply, Fin.mk_one, Fin.isValue, hriesz1,
        orthonormal_iff_ite.mp u.orthonormal, ↓reduceIte, Matrix.diagonal_apply, lam, one_ne_zero]
  have hpos : ∀ ℓ : Fin 2, 0 < lam ℓ := fun ℓ ↦ by fin_cases ℓ <;> simp [lam]
  have hpd : K.gramMatrix.PosDef := by
    rw [K.posDef_gramMatrix_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, hriesz0, hriesz1, u, EuclideanSpace.basisFun_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, PiLp.zero_apply,
      Fin.isValue, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one] at h0 h1
    intro j; fin_cases j <;> [change c 0 = 0; change c 1 = 0] <;> linarith
  have hspec : ∀ ℓ : Fin 2, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp := fun ℓ ↦ by
    rw [hgram]; ext i; fin_cases ℓ <;> fin_cases i <;>
      simp [Matrix.mulVec_diagonal, lam, u, EuclideanSpace.basisFun_apply]
  -- Step 2: Evaluate spectral coordinates `⟪u ℓ, g⟫_ℝ`, TEIG solution norms, and residuals.
  have hinner0 : ⟪u 0, g⟫_ℝ = 2 := by
    simp [u, g, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hinner1 : ⟪u 1, g⟫_ℝ = 1 := by
    simp [u, g, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have h4 : Real.sqrt (lam 0) = 2 := by
    simp only [lam, ↓reduceIte]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : Real.sqrt (lam 1) = 1 := by simp [lam]
  have hnorm0 : ‖K.teigSol lam u 0 g‖ ^ 2 = 0 := by
    rw [K.norm_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      show Finset.univ.filter (fun ℓ : Fin 2 ↦ ℓ.val < 0) = ∅ by ext ℓ; simp, Finset.sum_empty]
  have hnorm1 : ‖K.teigSol lam u 1 g‖ ^ 2 = 1 := by
    rw [K.norm_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      show Finset.univ.filter (fun ℓ : Fin 2 ↦ ℓ.val < 1) = {0} by ext ℓ; fin_cases ℓ <;> simp,
      Finset.sum_singleton, orthoCoeff_apply, hinner0, h4]; norm_num
  have hnorm2 : ‖K.teigSol lam u 2 g‖ ^ 2 = 2 := by
    rw [K.norm_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      show Finset.univ.filter (fun ℓ : Fin 2 ↦ ℓ.val < 2) = Finset.univ by
        ext ℓ; fin_cases ℓ <;> simp,
      Fin.sum_univ_two, orthoCoeff_apply, orthoCoeff_apply, hinner0, hinner1, h4, h1]; norm_num
  have hres0 : ‖K (K.teigSol lam u 0 g) - g‖ ^ 2 = 5 := by
    rw [K.norm_residual_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      show Finset.univ.filter (fun ℓ : Fin 2 ↦ 0 ≤ ℓ.val) = Finset.univ by ext ℓ; simp,
      Fin.sum_univ_two, hinner0, hinner1]; norm_num
  have hres1 : ‖K (K.teigSol lam u 1 g) - g‖ ^ 2 = 1 := by
    rw [K.norm_residual_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      show Finset.univ.filter (fun ℓ : Fin 2 ↦ 1 ≤ ℓ.val) = {1} by ext ℓ; fin_cases ℓ <;> simp,
      Finset.sum_singleton, hinner1]; norm_num
  have hres2 : ‖K (K.teigSol lam u 2 g) - g‖ ^ 2 = 0 := by
    rw [K.norm_residual_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      show Finset.univ.filter (fun ℓ : Fin 2 ↦ 2 ≤ ℓ.val) = ∅ by ext ℓ; fin_cases ℓ <;> simp,
      Finset.sum_empty]
  -- Step 3: Verify `morozovTruncParam u g 2 (1 / 2) = 1` and assemble the witness.
  have hmorozov : morozovTruncParam u g 2 (1 / 2) = 1 := by
    apply le_antisymm
    · classical
      refine Nat.find_min' (exists_morozov_trunc u g 2 (1 / 2)) ?_
      rw [show Finset.univ.filter (fun ℓ : Fin 2 ↦ 1 ≤ ℓ.val) = {1} by
        ext ℓ; fin_cases ℓ <;> simp, Finset.sum_singleton, hinner1]; norm_num
    · by_contra hlt
      have h0 : morozovTruncParam u g 2 (1 / 2) = 0 := by omega
      have hle := sum_tail_morozovTruncParam_le u g 2 (1 / 2)
      rw [h0, show Finset.univ.filter (fun ℓ : Fin 2 ↦ 0 ≤ ℓ.val) = Finset.univ by ext ℓ; simp,
        Fin.sum_univ_two, hinner0, hinner1] at hle; norm_num at hle
  refine ⟨K, lam, u, g, hpd, by simp [lam], by simp [lam], hspec,
    fun ℓ ↦ K.apply_orthoRiesz hspec (hpos ℓ), fun ℓ ↦ K.adjoint_eigvec_eq (hpos ℓ),
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith),
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith),
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith),
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith), hmorozov⟩

end Witness

end ContinuousLinearMap
