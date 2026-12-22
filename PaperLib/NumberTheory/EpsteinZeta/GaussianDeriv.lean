module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.NumberTheory.EpsteinZeta.CrandallBessel
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Crandall--Hermite Derivative Polynomials and Gaussian Partial Derivatives

This module defines the one-dimensional and multivariate Crandall--Hermite derivative polynomials
$P_{n,l}(x)$ and $P_{\alpha,\beta}(r)$ over $\mathbb{R}$ and $\mathbb{C}$, establishes their
differential recurrence, tensor product factorization, origin evaluation, and scaling bridge to
physicists' Hermite polynomials $H_n$, and derives closed-form expressions for arbitrary-order
iterated derivatives of scaled Gaussians $\exp(-\pi c x^2)$ and multi-index partial derivatives
$\partial^\alpha \exp(-\pi c \|r\|_2^2)$ on $\mathbb{R}^d$ and $\mathbb{C}^d$.

## Main declarations

* `Real.crandallPoly1D`, `Complex.crandallPoly1D`, `Real.ofReal_crandallPoly1D`,
  `Real.crandallPoly1D_of_lt`, `Complex.crandallPoly1D_of_lt`, `Real.crandallPoly1D_zero_zero`,
  `Complex.crandallPoly1D_zero_zero`, `Real.crandallPoly1D_zero_right`,
  `Complex.crandallPoly1D_zero_right`, `Real.crandallPoly1D_zero_left`,
  `Complex.crandallPoly1D_zero_left`: one-dimensional Crandall--Hermite derivative polynomials and
  boundary evaluations.
* `Real.crandallPoly1D_succ_zero`, `Complex.crandallPoly1D_succ_zero`,
  `Real.hasDerivAt_crandallPoly1D`, `Complex.hasDerivAt_crandallPoly1D`,
  `Real.differentiable_crandallPoly1D`, `Complex.differentiable_crandallPoly1D`: differential
  recurrence and smoothness of $P_{n,l}$.
* `Real.physicistsHermite_eq_sum_crandallPoly1D`: Hermite polynomial expansion in terms of
  $P_{n,l}$.
* `Real.iteratedDeriv_exp_neg_pi_mul_sq`, `Complex.iteratedDeriv_exp_neg_pi_mul_sq`: one-dimensional
  $n$-th derivative of $\exp(-\pi c x^2)$.
* `Real.crandallPoly`, `Complex.crandallPoly`, `Real.ofReal_crandallPoly`,
  `Real.crandallPoly_eq_prod`, `Complex.crandallPoly_eq_prod`,
  `Real.crandallPoly_eq_zero_of_not_two_smul_le`,
  `Complex.crandallPoly_eq_zero_of_not_two_smul_le`, `Real.crandallPoly_zero`,
  `Complex.crandallPoly_zero`: multivariate Crandall--Hermite derivative polynomials, tensor
  factorization, and origin evaluation.
* `Real.partialDerivVec_exp_neg_pi_mul_sum_sq`, `Real.partialDerivVec_exp_neg_pi_sum_sq_div_sq`,
  `Real.partialDerivVec_exp_neg_pi_sum_sq_mul_sq`,
  `Complex.partialDerivVec_exp_neg_pi_mul_euclidSq`,
  `Complex.partialDerivVec_exp_neg_pi_euclidSq_div_sq`,
  `Complex.partialDerivVec_exp_neg_pi_euclidSq_mul_sq`: multi-index partial derivatives of scaled
  real and complex Gaussians.

## References

* Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, Filipp N. Rybakov, *Zeta expansion for
  long-range interactions under periodic boundary conditions with applications to
  micromagnetics*, arXiv:2509.26274 (2025) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset

/-! ### Private field-generic algebraic helpers -/

private def crandallPoly1DGen {K : Type*} [Field K] (c : K) (n l : ℕ) (x : K) : K :=
  if 2 * l ≤ n then
    c ^ (n - l) *
      ((n.factorial : K) / ((l.factorial : K) * ((n - 2 * l).factorial : K))) *
      (2 * x) ^ (n - 2 * l)
  else 0

private def crandallPolyGen {K : Type*} [Field K] (c : K) {d : ℕ}
    (α β : MultiIndex d) (r : Fin d → K) : K :=
  if ∀ i, 2 * β i ≤ α i then
    c ^ (α.degree - β.degree) * (α.choose β : K) *
      (((α - β).factorial : K) / ((α - 2 • β).factorial : K)) *
      MultiIndex.monomial (fun i ↦ 2 * r i) (α - 2 • β)
  else 0

private lemma crandallPoly1DGen_of_lt {K : Type*} [Field K] (c : K) {n l : ℕ}
    (h : n < 2 * l) (x : K) : crandallPoly1DGen c n l x = 0 :=
  ite_eq_right (Nat.not_le.mpr h)

private lemma crandallPoly1DGen_zero_zero {K : Type*} [Field K] (c x : K) :
    crandallPoly1DGen c 0 0 x = 1 := by
  simp [crandallPoly1DGen]

private lemma crandallPoly1DGen_zero_right {K : Type*} [Field K] [CharZero K]
    (c : K) (n : ℕ) (x : K) :
    crandallPoly1DGen c n 0 x = c ^ n * (2 * x) ^ n := by
  have hne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [crandallPoly1DGen, div_self hne]

private lemma crandallPoly1DGen_zero_left {K : Type*} [Field K] (c : K) (n l : ℕ) :
    crandallPoly1DGen c n l 0 =
      if n = 2 * l then c ^ l * ((n.factorial : K) / (l.factorial : K)) else 0 := by
  unfold crandallPoly1DGen
  split_ifs with h1 h2 h2
  · subst h2
    simp [show 2 * l - l = l by omega]
  · have hpos : n - 2 * l ≠ 0 := by omega
    simp [zero_pow hpos]
  · omega
  · rfl

private lemma crandallPoly1DGen_succ_zero {K : Type*} [Field K] [CharZero K]
    (c : K) (n : ℕ) (x : K) :
    crandallPoly1DGen c (n + 1) 0 x = 2 * c * x * crandallPoly1DGen c n 0 x := by
  rw [crandallPoly1DGen_zero_right, crandallPoly1DGen_zero_right, pow_succ', pow_succ']
  ring

private lemma crandallPoly1DGen_step_identity {K : Type*} [Field K] [CharZero K]
    (c : K) {n l : ℕ} (h : 2 * l + 1 ≤ n) (x : K) :
    c ^ (n - l) *
        ((n.factorial : K) / ((l.factorial : K) * ((n - 2 * l).factorial : K))) *
        ((n - 2 * l : ℕ) : K) * (2 * x) ^ (n - 2 * l - 1) * 2 =
      crandallPoly1DGen c (n + 1) (l + 1) x - 2 * c * x * crandallPoly1DGen c n (l + 1) x := by
  have h1 : 2 * (l + 1) ≤ n + 1 := by omega
  have hl_ne : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hl1_ne : ((l + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1_ne : ((n - 2 * l - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub1 : n + 1 - (l + 1) = n - l := by omega
  have hsub2 : n + 1 - 2 * (l + 1) = n - 2 * l - 1 := by omega
  have hfac_m : ((n - 2 * l).factorial : K) =
      ((n - 2 * l : ℕ) : K) * ((n - 2 * l - 1).factorial : K) := by
    have heq : n - 2 * l = (n - 2 * l - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [Nat.cast_mul, ← heq]
  have hfac_l : ((l + 1).factorial : K) = ((l + 1 : ℕ) : K) * (l.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_n : ((n + 1).factorial : K) = ((n + 1 : ℕ) : K) * (n.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hm_pos : ((n - 2 * l : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl_succ_ne : ((l + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlhs_simp :
      c ^ (n - l) *
          ((n.factorial : K) / ((l.factorial : K) * ((n - 2 * l).factorial : K))) *
          ((n - 2 * l : ℕ) : K) * (2 * x) ^ (n - 2 * l - 1) * 2 =
        2 * c ^ (n - l) *
          ((n.factorial : K) / ((l.factorial : K) * ((n - 2 * l - 1).factorial : K))) *
          (2 * x) ^ (n - 2 * l - 1) := by
    rw [hfac_m]
    field_simp [hl_ne, hm1_ne, hm_pos]
  rw [hlhs_simp]
  by_cases h2 : 2 * (l + 1) ≤ n
  · have hsub3 : n - (l + 1) = n - l - 1 := by omega
    have hsub4 : n - 2 * (l + 1) = n - 2 * l - 2 := by omega
    have hm2_ne : ((n - 2 * (l + 1)).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_pos : ((n - 2 * l - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_c : c ^ (n - l) = c * c ^ (n - (l + 1)) := by
      rw [hsub3, ← pow_succ']; congr 1; omega
    have hpow_x : (2 * x) ^ (n - 2 * l - 1) = (2 * x) * (2 * x) ^ (n - 2 * (l + 1)) := by
      rw [hsub4, ← pow_succ']; congr 1; omega
    have hfac_m1 : ((n - 2 * l - 1).factorial : K) =
        ((n - 2 * l - 1 : ℕ) : K) * ((n - 2 * (l + 1)).factorial : K) := by
      have heq : n - 2 * l - 1 = (n - 2 * (l + 1)) + 1 := by omega
      conv_lhs => rw [heq, Nat.factorial_succ]
      rw [Nat.cast_mul, ← heq]
    unfold crandallPoly1DGen
    rw [ite_eq_left h1, ite_eq_left h2, hsub1, hsub2, hfac_n, hfac_l, hfac_m1, hpow_c, hpow_x]
    have hcast : ((n + 1 : ℕ) : K) - ((n - 2 * l - 1 : ℕ) : K) = 2 * ((l + 1 : ℕ) : K) := by
      rw [show n - 2 * l - 1 = n - (2 * l + 1) by omega,
        Nat.cast_sub (by omega : 2 * l + 1 ≤ n)]
      push_cast; ring
    field_simp [hl_ne, hl_succ_ne, hm1_pos, hm2_ne]
    rw [hcast]
    ring
  · have hn_eq : n = 2 * l + 1 := by omega
    unfold crandallPoly1DGen
    rw [ite_eq_left h1, ite_eq_right h2, hsub1, hsub2, hfac_n, hfac_l, mul_zero, sub_zero]
    have hcast : ((n + 1 : ℕ) : K) = 2 * ((l + 1 : ℕ) : K) := by
      rw [hn_eq]; push_cast; ring
    field_simp [hl_ne, hl_succ_ne, hm1_ne]
    rw [hcast]
    ring

private lemma crandallPolyGen_eq_prod {K : Type*} [Field K] [CharZero K] (c : K) {d : ℕ}
    (α β : MultiIndex d) (r : Fin d → K) :
    crandallPolyGen c α β r = ∏ i : Fin d, crandallPoly1DGen c (α i) (β i) (r i) := by
  by_cases h : ∀ i, 2 * β i ≤ α i
  · have hβle : β ≤ α := fun i ↦ by
      have hi : 2 * β i ≤ α i := h i
      dsimp at hi ⊢; omega
    have hsub_deg : (α - β).degree = α.degree - β.degree := MultiIndex.degree_sub hβle
    have h_choose : (α.choose β : K) * (((α - β).factorial : K) / ((α - 2 • β).factorial : K)) =
        ∏ i : Fin d, ((α i).factorial : K) /
          (((β i).factorial : K) * ((α i - 2 * β i).factorial : K)) := by
      rw [MultiIndex.cast_choose_eq_div hβle]
      have hne1 : ((α - β).factorial : K) ≠ 0 := MultiIndex.cast_factorial_ne_zero (α - β)
      have hne2 : (β.factorial : K) ≠ 0 := MultiIndex.cast_factorial_ne_zero β
      have hne3 : ((α - 2 • β).factorial : K) ≠ 0 := MultiIndex.cast_factorial_ne_zero (α - 2 • β)
      have hlhs : (α.factorial : K) / ((β.factorial : K) * ((α - β).factorial : K)) *
          (((α - β).factorial : K) / ((α - 2 • β).factorial : K)) =
          (α.factorial : K) / ((β.factorial : K) * ((α - 2 • β).factorial : K)) := by
        field_simp [hne1, hne2, hne3]
      rw [hlhs, MultiIndex.factorial_def, MultiIndex.factorial_def, MultiIndex.factorial_def]
      push_cast
      rw [← prod_mul_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      simp [Pi.sub_apply]
    have h_pow : c ^ (α.degree - β.degree) = ∏ i : Fin d, c ^ (α i - β i) := by
      rw [← hsub_deg, MultiIndex.degree_def, prod_pow_eq_pow_sum]
      rfl
    unfold crandallPolyGen
    rw [ite_eq_left h, h_pow, mul_assoc (∏ i : Fin d, c ^ (α i - β i)), h_choose,
      MultiIndex.monomial_def]
    have hrhs :
        ∏ i : Fin d, crandallPoly1DGen c (α i) (β i) (r i) =
          (∏ i : Fin d, c ^ (α i - β i)) *
            (∏ i : Fin d, ((α i).factorial : K) /
              (((β i).factorial : K) * ((α i - 2 * β i).factorial : K))) *
            ∏ i : Fin d, (2 * r i) ^ ((α - 2 • β) i) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      unfold crandallPoly1DGen
      rw [ite_eq_left (h i)]
      simp [Pi.sub_apply]
    rw [hrhs]
  · unfold crandallPolyGen
    rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨i, hi⟩
    exact (prod_eq_zero (mem_univ i) (crandallPoly1DGen_of_lt c hi (r i))).symm

private lemma crandallPolyGen_zero {K : Type*} [Field K] [CharZero K] (c : K) {d : ℕ}
    (α β : MultiIndex d) :
    crandallPolyGen c α β 0 =
      if α = 2 • β then c ^ β.degree * ((α.factorial : K) / (β.factorial : K)) else 0 := by
  by_cases h : α = 2 • β
  · subst h
    have hle : ∀ i, 2 * β i ≤ (2 • β) i := fun i ↦ by simp
    have hβle : β ≤ 2 • β := fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul]; omega
    have hdeg : (2 • β).degree - β.degree = β.degree := by
      rw [← MultiIndex.degree_sub hβle]
      congr 1; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; omega
    have hsub0 : (2 • β : MultiIndex d) - 2 • β = 0 := by
      ext i; exact Nat.sub_self _
    have hne1 : (((2 • β : MultiIndex d) - β).factorial : K) ≠ 0 :=
      MultiIndex.cast_factorial_ne_zero _
    have hne2 : (β.factorial : K) ≠ 0 := MultiIndex.cast_factorial_ne_zero β
    unfold crandallPolyGen
    rw [ite_eq_left hle, ite_eq_left rfl, hdeg, hsub0, MultiIndex.factorial_zero, Nat.cast_one,
      div_one, MultiIndex.monomial_zero_right, mul_one, MultiIndex.cast_choose_eq_div hβle]
    field_simp [hne1, hne2]
  · rw [ite_eq_right h]
    unfold crandallPolyGen
    split_ifs with hle
    · have hne0 : α - 2 • β ≠ 0 := by
        intro h0
        apply h; ext i
        have hi1 : (2 • β) i ≤ α i := by simpa [smul_eq_mul] using hle i
        have hi2 : α i - (2 • β) i = 0 := congr_fun h0 i
        simp only [Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
        omega
      rw [show (fun i : Fin d ↦ (2 : K) * (0 : Fin d → K) i) = 0 from funext fun _ ↦ mul_zero _,
        MultiIndex.monomial_zero_left, ite_eq_right hne0, mul_zero]
    · rfl

private lemma partialDerivVec_prod_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {d : ℕ}
    (f : Fin d → 𝕜 → 𝕜) (hf : ∀ (i : Fin d) (k : ℕ), ContDiff 𝕜 k (f i))
    (α : MultiIndex d) (r : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, f i (y i)) r =
      ∏ i : Fin d, iteratedDeriv (α i) (f i) (r i) := by
  have hcd_prod : ∀ k : ℕ, ContDiff 𝕜 k (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, f i (y i)) :=
    fun k ↦ contDiff_prod fun i _ ↦ (hf i k).comp (contDiff_apply 𝕜 (fun _ : Fin d ↦ 𝕜) i)
  suffices h : ∀ (m : ℕ) (β : MultiIndex d), β.degree = m → ∀ x : Fin d → 𝕜,
      partialDerivVec 𝕜 β (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, f i (y i)) x =
        ∏ i : Fin d, iteratedDeriv (β i) (f i) (x i) from h α.degree α rfl r
  intro m
  induction m with
  | zero =>
    intro β hβ x
    have h0 : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ
    subst h0
    simp [partialDerivVec_zero]
  | succ m ih =>
    intro β hβ x
    have hne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    have hex : ∃ δ : Fin d, β δ ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    rcases hex with ⟨δ, hδ⟩
    let β' : MultiIndex d := Function.update β δ (β δ - 1)
    let eδ : MultiIndex d := Pi.single δ 1
    let vδ : Fin d → 𝕜 := Pi.single δ 1
    have hβ_eq : eδ + β' = β := by
      ext i
      by_cases hi : i = δ
      · subst hi; simp [eδ, β']; omega
      · simp [eδ, β', hi]
    have hβ'_deg : β'.degree = m := by
      have hdeg := congrArg MultiIndex.degree hβ_eq
      rw [MultiIndex.degree_add] at hdeg
      have he_deg : eδ.degree = 1 := MultiIndex.degree_single δ 1
      rw [he_deg, hβ] at hdeg
      omega
    rw [← hβ_eq, partialDerivVec_single_add δ β' (hcd_prod (β'.degree + 1)).contDiffAt]
    have hfun_eq : partialDerivVec 𝕜 β' (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, f i (y i)) =
        fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) (y i) :=
      funext fun y ↦ ih β' hβ'_deg y
    rw [hfun_eq]
    have hdiff_iter : ∀ i : Fin d, Differentiable 𝕜 (iteratedDeriv (β' i) (f i)) := fun i ↦
      ContDiff.differentiable_iteratedDeriv' (β' i) (hf i (β' i + 1))
    have hdiff_rhs : Differentiable 𝕜
        (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) (y i)) := by
      fun_prop
    have hline : HasDerivAt
        (fun s : 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) ((x + s • vδ) i))
        (fderiv 𝕜 (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) (y i)) x vδ) 0 := by
      have h1 : HasFDerivAt (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) (y i))
          (fderiv 𝕜 (fun y : Fin d → 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) (y i)) x)
          (x + (0 : 𝕜) • vδ) := by
        rw [zero_smul, add_zero]
        exact (hdiff_rhs x).hasFDerivAt
      have h2 : HasDerivAt (fun s : 𝕜 ↦ x + s • vδ) vδ 0 := by
        simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const vδ).const_add x
      simpa [Function.comp_def] using h1.comp_hasDerivAt 0 h2
    have hline_simpl :
        (fun s : 𝕜 ↦ ∏ i : Fin d, iteratedDeriv (β' i) (f i) ((x + s • vδ) i)) =
          fun s : 𝕜 ↦ iteratedDeriv (β' δ) (f δ) (x δ + s) *
            ∏ i ∈ univ.erase δ, iteratedDeriv (β' i) (f i) (x i) := by
      funext s
      rw [← mul_prod_erase univ (fun i ↦ iteratedDeriv (β' i) (f i) ((x + s • vδ) i)) (mem_univ δ)]
      simp only [vδ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      have hid : i ≠ δ := ne_of_mem_erase hi
      simp [hid]
    have hderiv_s : HasDerivAt
        (fun s : 𝕜 ↦ iteratedDeriv (β' δ) (f δ) (x δ + s) *
          ∏ i ∈ univ.erase δ, iteratedDeriv (β' i) (f i) (x i))
        (iteratedDeriv (β' δ + 1) (f δ) (x δ) *
          ∏ i ∈ univ.erase δ, iteratedDeriv (β' i) (f i) (x i)) 0 := by
      have hd1 : HasDerivAt (iteratedDeriv (β' δ) (f δ))
          (iteratedDeriv (β' δ + 1) (f δ) (x δ)) (x δ + 0) := by
        rw [add_zero, iteratedDeriv_succ]
        exact (hdiff_iter δ (x δ)).hasDerivAt
      have hd2 : HasDerivAt (fun s : 𝕜 ↦ x δ + s) 1 0 :=
        (hasDerivAt_id (0 : 𝕜)).const_add (x δ)
      simpa using (hd1.comp (0 : 𝕜) hd2).mul_const
        (∏ i ∈ univ.erase δ, iteratedDeriv (β' i) (f i) (x i))
    rw [hline_simpl] at hline
    rw [hline.unique hderiv_s,
      ← mul_prod_erase univ (fun i ↦ iteratedDeriv ((eδ + β') i) (f i) (x i)) (mem_univ δ)]
    have hδ_val : β' δ + 1 = (eδ + β') δ := by simp [eδ, β']; omega
    rw [hδ_val]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have hid : i ≠ δ := ne_of_mem_erase hi
    simp [eδ, β', hid]

/-! ### Real one-dimensional Crandall--Hermite derivative polynomials -/

namespace Real

/-- The one-dimensional real Crandall--Hermite derivative polynomial
$P_{n,l}(x) = (-\pi)^{n-l} \frac{n!}{l!\,(n-2l)!} (2x)^{n-2l}$ for $2l \le n$, and $0$
otherwise. -/
def crandallPoly1D (n l : ℕ) (x : ℝ) : ℝ :=
  if 2 * l ≤ n then
    (-Real.pi) ^ (n - l) *
      ((n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - 2 * l).factorial : ℝ))) *
      (2 * x) ^ (n - 2 * l)
  else 0

/-- Unfolding lemma for `Real.crandallPoly1D`. -/
theorem crandallPoly1D_def (n l : ℕ) (x : ℝ) :
    crandallPoly1D n l x =
      if 2 * l ≤ n then
        (-Real.pi) ^ (n - l) *
          ((n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - 2 * l).factorial : ℝ))) *
          (2 * x) ^ (n - 2 * l)
      else 0 := by
  rw [crandallPoly1D]

/-- Vanishing of `Real.crandallPoly1D n l x` when `n < 2 * l`. -/
theorem crandallPoly1D_of_lt {n l : ℕ} (h : n < 2 * l) (x : ℝ) :
    crandallPoly1D n l x = 0 :=
  crandallPoly1DGen_of_lt (-Real.pi) h x

/-- Base value `Real.crandallPoly1D 0 0 x = 1`. -/
@[grind =]
theorem crandallPoly1D_zero_zero (x : ℝ) : crandallPoly1D 0 0 x = 1 :=
  crandallPoly1DGen_zero_zero (-Real.pi) x

/-- Leading-order polynomial `Real.crandallPoly1D n 0 x = (-π) ^ n * (2 * x) ^ n`. -/
@[simp, grind =]
theorem crandallPoly1D_zero_right (n : ℕ) (x : ℝ) :
    crandallPoly1D n 0 x = (-Real.pi) ^ n * (2 * x) ^ n :=
  crandallPoly1DGen_zero_right (-Real.pi) n x

/-- Origin evaluation of `Real.crandallPoly1D n l 0`. -/
@[simp, grind =]
theorem crandallPoly1D_zero_left (n l : ℕ) :
    crandallPoly1D n l 0 =
      if n = 2 * l then (-Real.pi) ^ l * ((n.factorial : ℝ) / (l.factorial : ℝ)) else 0 :=
  crandallPoly1DGen_zero_left (-Real.pi) n l

/-- Zero-index step relation
`Real.crandallPoly1D (n + 1) 0 x = -2 * π * x * Real.crandallPoly1D n 0 x`. -/
theorem crandallPoly1D_succ_zero (n : ℕ) (x : ℝ) :
    crandallPoly1D (n + 1) 0 x = -2 * Real.pi * x * crandallPoly1D n 0 x := by
  have h := crandallPoly1DGen_succ_zero (-Real.pi) n x
  change crandallPoly1D (n + 1) 0 x = 2 * (-Real.pi) * x * crandallPoly1D n 0 x at h
  linarith

/-- Differential recurrence for `Real.crandallPoly1D`:
`d/dx P_{n,l}(x) = P_{n+1,l+1}(x) + 2π x P_{n,l+1}(x)`. -/
theorem hasDerivAt_crandallPoly1D (n l : ℕ) (x : ℝ) :
    HasDerivAt (crandallPoly1D n l)
      (crandallPoly1D (n + 1) (l + 1) x + 2 * Real.pi * x * crandallPoly1D n (l + 1) x) x := by
  by_cases h0 : 2 * l ≤ n
  · by_cases h1 : 2 * l + 1 ≤ n
    · have hfn : crandallPoly1D n l = fun y : ℝ ↦
          (-Real.pi) ^ (n - l) *
            ((n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - 2 * l).factorial : ℝ))) *
            (2 * y) ^ (n - 2 * l) :=
        funext fun y ↦ ite_eq_left h0
      rw [hfn]
      have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hd_pow : HasDerivAt (fun y : ℝ ↦ (2 * y) ^ (n - 2 * l))
          (((n - 2 * l : ℕ) : ℝ) * (2 * x) ^ (n - 2 * l - 1) * 2) x :=
        hd_lin.pow (n - 2 * l)
      refine (hd_pow.const_mul _).congr_deriv ?_
      have hstep := crandallPoly1DGen_step_identity (-Real.pi) h1 x
      change (-Real.pi) ^ (n - l) *
          ((n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - 2 * l).factorial : ℝ))) *
          ((n - 2 * l : ℕ) : ℝ) * (2 * x) ^ (n - 2 * l - 1) * 2 =
        crandallPoly1D (n + 1) (l + 1) x -
          2 * (-Real.pi) * x * crandallPoly1D n (l + 1) x at hstep
      linarith
    · have hnl : n = 2 * l := by omega
      have hfn : crandallPoly1D n l = fun _ : ℝ ↦
          (-Real.pi) ^ (n - l) *
            ((n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - 2 * l).factorial : ℝ))) :=
        funext fun y ↦ by simp [crandallPoly1D, h0, show n - 2 * l = 0 by omega]
      rw [hfn, crandallPoly1D_of_lt (by omega : n + 1 < 2 * (l + 1)),
        crandallPoly1D_of_lt (by omega : n < 2 * (l + 1))]
      simpa using hasDerivAt_const x _
  · have hfn : crandallPoly1D n l = fun _ : ℝ ↦ 0 :=
      funext fun y ↦ crandallPoly1D_of_lt (Nat.not_le.mp h0) y
    rw [hfn, crandallPoly1D_of_lt (by omega : n + 1 < 2 * (l + 1)),
      crandallPoly1D_of_lt (by omega : n < 2 * (l + 1))]
    simpa using hasDerivAt_const x (0 : ℝ)

/-- Every one-dimensional real Crandall--Hermite polynomial `Real.crandallPoly1D n l` is
differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_crandallPoly1D (n l : ℕ) : Differentiable ℝ (crandallPoly1D n l) :=
  fun x ↦ (hasDerivAt_crandallPoly1D n l x).differentiableAt

/-- Scaling relation expressing `PaperLib.Polynomial.physicistsHermite n` evaluated at `√π * x / t`
as a
weighted sum of `Real.crandallPoly1D n l x` for `0 < t`. -/
theorem physicistsHermite_eq_sum_crandallPoly1D (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (-1 : ℝ) ^ n * Real.pi ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ)) *
        Polynomial.aeval (Real.sqrt Real.pi * x / t) (PaperLib.Polynomial.physicistsHermite n) =
      ∑ l ∈ range (n / 2 + 1), t ^ (-(2 * (n - l : ℕ) : ℝ)) * crandallPoly1D n l x := by
  rw [PaperLib.Polynomial.aeval_physicistsHermite_eq_sum_range_div, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [mem_range] at hl
  have h2l : 2 * l ≤ n := by omega
  simp only [crandallPoly1D, h2l, ↓reduceIte]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ l = (-1 : ℝ) ^ (n - l) := by
    rw [← pow_add, show n + l = (n - l) + 2 * l by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hpi : Real.pi ^ ((n : ℝ) / 2) * (Real.sqrt Real.pi) ^ (n - 2 * l) =
      Real.pi ^ (n - l) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_add Real.pi_pos,
      ← Real.rpow_natCast Real.pi (n - l)]
    congr 1
    rw [Nat.cast_sub h2l, Nat.cast_sub (by omega : l ≤ n)]
    push_cast; ring
  have ht_pow : t ^ (-(n : ℝ)) * (t⁻¹) ^ (n - 2 * l) = t ^ (-(2 * (n - l : ℕ) : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast t, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1
    rw [Nat.cast_sub h2l, Nat.cast_sub (by omega : l ≤ n)]
    push_cast; ring
  have hx_pow : (2 * (Real.sqrt Real.pi * x / t)) ^ (n - 2 * l) =
      (Real.sqrt Real.pi) ^ (n - 2 * l) * (t⁻¹) ^ (n - 2 * l) * (2 * x) ^ (n - 2 * l) := by
    rw [div_eq_mul_inv, show 2 * (Real.sqrt Real.pi * x * t⁻¹) =
      Real.sqrt Real.pi * t⁻¹ * (2 * x) by ring, mul_pow, mul_pow]
  have hneg_pi : (-Real.pi) ^ (n - l) = (-1 : ℝ) ^ (n - l) * Real.pi ^ (n - l) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hx_pow, hneg_pi, ← hsign, ← hpi, ← ht_pow]
  ring

/-- Iterated `n`-th derivative of the one-dimensional scaled Gaussian `x ↦ exp(-π c x^2)`. -/
theorem iteratedDeriv_exp_neg_pi_mul_sq (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-Real.pi * c * y ^ 2)) x =
      ∑ l ∈ range (n + 1),
        c ^ (n - l) * crandallPoly1D n l x *
          Real.exp (-Real.pi * c * x ^ 2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y : ℝ ↦ Real.exp (-Real.pi * c * y ^ 2)) =
        fun y : ℝ ↦ ∑ l ∈ range (n + 1),
          c ^ (n - l) * crandallPoly1D n l y * Real.exp (-Real.pi * c * y ^ 2) :=
      funext ih
    rw [hfun]
    have hexp_deriv (y : ℝ) :
        HasDerivAt (fun w : ℝ ↦ Real.exp (-Real.pi * c * w ^ 2))
          (-2 * Real.pi * c * y * Real.exp (-Real.pi * c * y ^ 2)) y := by
      have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      refine ((hsq.const_mul (-Real.pi * c)).exp).congr_deriv ?_
      ring
    have hterm_deriv (l : ℕ) :
        HasDerivAt
          (fun w : ℝ ↦ c ^ (n - l) * crandallPoly1D n l w * Real.exp (-Real.pi * c * w ^ 2))
          ((c ^ (n - l) * crandallPoly1D (n + 1) (l + 1) x +
              c ^ (n - l) * 2 * Real.pi * x * crandallPoly1D n (l + 1) x -
              c ^ (n - l + 1) * 2 * Real.pi * x * crandallPoly1D n l x) *
            Real.exp (-Real.pi * c * x ^ 2)) x := by
      refine (((hasDerivAt_crandallPoly1D n l x).const_mul (c ^ (n - l))).mul
        (hexp_deriv x)).congr_deriv ?_
      rw [pow_succ']
      ring
    have hsum_raw := HasDerivAt.sum (u := range (n + 1)) fun l _ ↦ hterm_deriv l
    have hsum_eq :
        (∑ l ∈ range (n + 1),
          fun w : ℝ ↦ c ^ (n - l) * crandallPoly1D n l w * Real.exp (-Real.pi * c * w ^ 2)) =
        fun y : ℝ ↦ ∑ l ∈ range (n + 1),
          c ^ (n - l) * crandallPoly1D n l y * Real.exp (-Real.pi * c * y ^ 2) :=
      funext fun y ↦ Finset.sum_apply y (range (n + 1)) _
    have hsum_deriv :
        HasDerivAt
          (fun y : ℝ ↦ ∑ l ∈ range (n + 1),
            c ^ (n - l) * crandallPoly1D n l y * Real.exp (-Real.pi * c * y ^ 2))
          (∑ l ∈ range (n + 1),
            (c ^ (n - l) * crandallPoly1D (n + 1) (l + 1) x +
              c ^ (n - l) * 2 * Real.pi * x * crandallPoly1D n (l + 1) x -
              c ^ (n - l + 1) * 2 * Real.pi * x * crandallPoly1D n l x) *
            Real.exp (-Real.pi * c * x ^ 2)) x := by
      rw [← hsum_eq]; exact hsum_raw
    rw [hsum_deriv.deriv, ← sum_mul, ← sum_mul]
    congr 1
    simp only [sum_add_distrib, sum_sub_distrib]
    have htele :
        (∑ l ∈ range (n + 1), c ^ (n - l) * 2 * Real.pi * x * crandallPoly1D n (l + 1) x) -
          (∑ l ∈ range (n + 1), c ^ (n - l + 1) * 2 * Real.pi * x * crandallPoly1D n l x) =
        c ^ (n + 1 - 0) * crandallPoly1D (n + 1) 0 x := by
      have hcongr :
          ∑ l ∈ range (n + 1), c ^ (n - l) * 2 * Real.pi * x * crandallPoly1D n (l + 1) x =
            ∑ l ∈ range (n + 1),
              c ^ (n - (l + 1) + 1) * 2 * Real.pi * x * crandallPoly1D n (l + 1) x := by
        refine sum_congr rfl fun l hl ↦ ?_
        rw [mem_range] at hl
        by_cases hln : l = n
        · subst hln
          simp [crandallPoly1D_of_lt (by omega : l < 2 * (l + 1))]
        · rw [show n - l = n - (l + 1) + 1 by omega]
      have hsub_tele :
          ∑ l ∈ range (n + 1),
            (c ^ (n - (l + 1) + 1) * 2 * Real.pi * x * crandallPoly1D n (l + 1) x -
              c ^ (n - l + 1) * 2 * Real.pi * x * crandallPoly1D n l x) =
            c ^ (n - (n + 1) + 1) * 2 * Real.pi * x * crandallPoly1D n (n + 1) x -
              c ^ (n - 0 + 1) * 2 * Real.pi * x * crandallPoly1D n 0 x :=
        sum_range_sub (fun l ↦ c ^ (n - l + 1) * 2 * Real.pi * x * crandallPoly1D n l x) (n + 1)
      rw [hcongr, ← sum_sub_distrib, hsub_tele,
        crandallPoly1D_of_lt (by omega : n < 2 * (n + 1)), mul_zero, zero_sub,
        crandallPoly1D_succ_zero]
      simp only [Nat.sub_zero]
      rw [pow_succ']
      ring
    have hshift :
        ∑ m ∈ range (n + 2), c ^ (n + 1 - m) * crandallPoly1D (n + 1) m x =
          c ^ (n + 1 - 0) * crandallPoly1D (n + 1) 0 x +
            ∑ l ∈ range (n + 1), c ^ (n - l) * crandallPoly1D (n + 1) (l + 1) x := by
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub]
      ring
    rw [hshift]
    linarith

end Real

/-! ### Complex one-dimensional Crandall--Hermite derivative polynomials -/

namespace Complex

/-- The one-dimensional complex Crandall--Hermite derivative polynomial
$P_{n,l}(z) = (-\pi)^{n-l} \frac{n!}{l!\,(n-2l)!} (2z)^{n-2l}$ for $2l \le n$, and $0$
otherwise. -/
def crandallPoly1D (n l : ℕ) (z : ℂ) : ℂ :=
  if 2 * l ≤ n then
    (-Real.pi : ℂ) ^ (n - l) *
      ((n.factorial : ℂ) / ((l.factorial : ℂ) * ((n - 2 * l).factorial : ℂ))) *
      (2 * z) ^ (n - 2 * l)
  else 0

/-- Unfolding lemma for `Complex.crandallPoly1D`. -/
theorem crandallPoly1D_def (n l : ℕ) (z : ℂ) :
    crandallPoly1D n l z =
      if 2 * l ≤ n then
        (-Real.pi : ℂ) ^ (n - l) *
          ((n.factorial : ℂ) / ((l.factorial : ℂ) * ((n - 2 * l).factorial : ℂ))) *
          (2 * z) ^ (n - 2 * l)
      else 0 := by
  rw [crandallPoly1D]

/-- Vanishing of `Complex.crandallPoly1D n l z` when `n < 2 * l`. -/
theorem crandallPoly1D_of_lt {n l : ℕ} (h : n < 2 * l) (z : ℂ) :
    crandallPoly1D n l z = 0 :=
  crandallPoly1DGen_of_lt (-Real.pi : ℂ) h z

/-- Base value `Complex.crandallPoly1D 0 0 z = 1`. -/
@[grind =]
theorem crandallPoly1D_zero_zero (z : ℂ) : crandallPoly1D 0 0 z = 1 :=
  crandallPoly1DGen_zero_zero (-Real.pi : ℂ) z

/-- Leading-order polynomial `Complex.crandallPoly1D n 0 z = (-π) ^ n * (2 * z) ^ n`. -/
@[simp, grind =]
theorem crandallPoly1D_zero_right (n : ℕ) (z : ℂ) :
    crandallPoly1D n 0 z = (-Real.pi : ℂ) ^ n * (2 * z) ^ n :=
  crandallPoly1DGen_zero_right (-Real.pi : ℂ) n z

/-- Origin evaluation of `Complex.crandallPoly1D n l 0`. -/
@[simp, grind =]
theorem crandallPoly1D_zero_left (n l : ℕ) :
    crandallPoly1D n l 0 =
      if n = 2 * l then (-Real.pi : ℂ) ^ l * ((n.factorial : ℂ) / (l.factorial : ℂ)) else 0 :=
  crandallPoly1DGen_zero_left (-Real.pi : ℂ) n l

/-- Zero-index step relation
`Complex.crandallPoly1D (n + 1) 0 z = -2 * π * z * Complex.crandallPoly1D n 0 z`. -/
theorem crandallPoly1D_succ_zero (n : ℕ) (z : ℂ) :
    crandallPoly1D (n + 1) 0 z = -2 * Real.pi * z * crandallPoly1D n 0 z := by
  have h := crandallPoly1DGen_succ_zero (-Real.pi : ℂ) n z
  change crandallPoly1D (n + 1) 0 z = 2 * (-Real.pi : ℂ) * z * crandallPoly1D n 0 z at h
  linear_combination h

/-- Complex differential recurrence for `Complex.crandallPoly1D`:
`d/dz P_{n,l}(z) = P_{n+1,l+1}(z) + 2π z P_{n,l+1}(z)`. -/
theorem hasDerivAt_crandallPoly1D (n l : ℕ) (z : ℂ) :
    HasDerivAt (crandallPoly1D n l)
      (crandallPoly1D (n + 1) (l + 1) z + 2 * Real.pi * z * crandallPoly1D n (l + 1) z) z := by
  by_cases h0 : 2 * l ≤ n
  · by_cases h1 : 2 * l + 1 ≤ n
    · have hfn : crandallPoly1D n l = fun w : ℂ ↦
          (-Real.pi : ℂ) ^ (n - l) *
            ((n.factorial : ℂ) / ((l.factorial : ℂ) * ((n - 2 * l).factorial : ℂ))) *
            (2 * w) ^ (n - 2 * l) :=
        funext fun w ↦ ite_eq_left h0
      rw [hfn]
      have hd_lin : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
        simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
      have hd_pow : HasDerivAt (fun w : ℂ ↦ (2 * w) ^ (n - 2 * l))
          (((n - 2 * l : ℕ) : ℂ) * (2 * z) ^ (n - 2 * l - 1) * 2) z :=
        hd_lin.pow (n - 2 * l)
      refine (hd_pow.const_mul _).congr_deriv ?_
      have hstep := crandallPoly1DGen_step_identity (-Real.pi : ℂ) h1 z
      change (-Real.pi : ℂ) ^ (n - l) *
          ((n.factorial : ℂ) / ((l.factorial : ℂ) * ((n - 2 * l).factorial : ℂ))) *
          ((n - 2 * l : ℕ) : ℂ) * (2 * z) ^ (n - 2 * l - 1) * 2 =
        crandallPoly1D (n + 1) (l + 1) z -
          2 * (-Real.pi : ℂ) * z * crandallPoly1D n (l + 1) z at hstep
      linear_combination hstep
    · have hnl : n = 2 * l := by omega
      have hfn : crandallPoly1D n l = fun _ : ℂ ↦
          (-Real.pi : ℂ) ^ (n - l) *
            ((n.factorial : ℂ) / ((l.factorial : ℂ) * ((n - 2 * l).factorial : ℂ))) :=
        funext fun w ↦ by simp [crandallPoly1D, h0, show n - 2 * l = 0 by omega]
      rw [hfn, crandallPoly1D_of_lt (by omega : n + 1 < 2 * (l + 1)),
        crandallPoly1D_of_lt (by omega : n < 2 * (l + 1))]
      simpa using hasDerivAt_const z _
  · have hfn : crandallPoly1D n l = fun _ : ℂ ↦ 0 :=
      funext fun w ↦ crandallPoly1D_of_lt (Nat.not_le.mp h0) w
    rw [hfn, crandallPoly1D_of_lt (by omega : n + 1 < 2 * (l + 1)),
      crandallPoly1D_of_lt (by omega : n < 2 * (l + 1))]
    simpa using hasDerivAt_const z (0 : ℂ)

/-- Every one-dimensional complex Crandall--Hermite polynomial `Complex.crandallPoly1D n l` is
entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_crandallPoly1D (n l : ℕ) : Differentiable ℂ (crandallPoly1D n l) :=
  fun z ↦ (hasDerivAt_crandallPoly1D n l z).differentiableAt

/-- Iterated `n`-th complex derivative of `z ↦ exp(-π c z^2)`. -/
theorem iteratedDeriv_exp_neg_pi_mul_sq (c : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-Real.pi * c * w ^ 2)) z =
      ∑ l ∈ range (n + 1),
        c ^ (n - l) * crandallPoly1D n l z *
          Complex.exp (-Real.pi * c * z ^ 2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-Real.pi * c * w ^ 2)) =
        fun w : ℂ ↦ ∑ l ∈ range (n + 1),
          c ^ (n - l) * crandallPoly1D n l w * Complex.exp (-Real.pi * c * w ^ 2) :=
      funext ih
    rw [hfun]
    have hexp_deriv (w : ℂ) :
        HasDerivAt (fun u : ℂ ↦ Complex.exp (-Real.pi * c * u ^ 2))
          (-2 * Real.pi * c * w * Complex.exp (-Real.pi * c * w ^ 2)) w := by
      have hsq : HasDerivAt (fun u : ℂ ↦ u ^ 2) (2 * w) w := by
        simpa using hasDerivAt_pow 2 w
      refine ((hsq.const_mul (-Real.pi * c)).cexp).congr_deriv ?_
      ring
    have hterm_deriv (l : ℕ) :
        HasDerivAt
          (fun u : ℂ ↦ c ^ (n - l) * crandallPoly1D n l u * Complex.exp (-Real.pi * c * u ^ 2))
          ((c ^ (n - l) * crandallPoly1D (n + 1) (l + 1) z +
              c ^ (n - l) * 2 * Real.pi * z * crandallPoly1D n (l + 1) z -
              c ^ (n - l + 1) * 2 * Real.pi * z * crandallPoly1D n l z) *
            Complex.exp (-Real.pi * c * z ^ 2)) z := by
      refine (((hasDerivAt_crandallPoly1D n l z).const_mul (c ^ (n - l))).mul
        (hexp_deriv z)).congr_deriv ?_
      rw [pow_succ']
      ring
    have hsum_raw := HasDerivAt.sum (u := range (n + 1)) fun l _ ↦ hterm_deriv l
    have hsum_eq :
        (∑ l ∈ range (n + 1),
          fun u : ℂ ↦ c ^ (n - l) * crandallPoly1D n l u * Complex.exp (-Real.pi * c * u ^ 2)) =
        fun w : ℂ ↦ ∑ l ∈ range (n + 1),
          c ^ (n - l) * crandallPoly1D n l w * Complex.exp (-Real.pi * c * w ^ 2) :=
      funext fun w ↦ Finset.sum_apply w (range (n + 1)) _
    have hsum_deriv :
        HasDerivAt
          (fun w : ℂ ↦ ∑ l ∈ range (n + 1),
            c ^ (n - l) * crandallPoly1D n l w * Complex.exp (-Real.pi * c * w ^ 2))
          (∑ l ∈ range (n + 1),
            (c ^ (n - l) * crandallPoly1D (n + 1) (l + 1) z +
              c ^ (n - l) * 2 * Real.pi * z * crandallPoly1D n (l + 1) z -
              c ^ (n - l + 1) * 2 * Real.pi * z * crandallPoly1D n l z) *
            Complex.exp (-Real.pi * c * z ^ 2)) z := by
      rw [← hsum_eq]; exact hsum_raw
    rw [hsum_deriv.deriv, ← sum_mul, ← sum_mul]
    congr 1
    simp only [sum_add_distrib, sum_sub_distrib]
    have htele :
        (∑ l ∈ range (n + 1), c ^ (n - l) * 2 * Real.pi * z * crandallPoly1D n (l + 1) z) -
          (∑ l ∈ range (n + 1), c ^ (n - l + 1) * 2 * Real.pi * z * crandallPoly1D n l z) =
        c ^ (n + 1 - 0) * crandallPoly1D (n + 1) 0 z := by
      have hcongr :
          ∑ l ∈ range (n + 1), c ^ (n - l) * 2 * Real.pi * z * crandallPoly1D n (l + 1) z =
            ∑ l ∈ range (n + 1),
              c ^ (n - (l + 1) + 1) * 2 * Real.pi * z * crandallPoly1D n (l + 1) z := by
        refine sum_congr rfl fun l hl ↦ ?_
        rw [mem_range] at hl
        by_cases hln : l = n
        · subst hln
          simp [crandallPoly1D_of_lt (by omega : l < 2 * (l + 1))]
        · rw [show n - l = n - (l + 1) + 1 by omega]
      have hsub_tele :
          ∑ l ∈ range (n + 1),
            (c ^ (n - (l + 1) + 1) * 2 * Real.pi * z * crandallPoly1D n (l + 1) z -
              c ^ (n - l + 1) * 2 * Real.pi * z * crandallPoly1D n l z) =
            c ^ (n - (n + 1) + 1) * 2 * Real.pi * z * crandallPoly1D n (n + 1) z -
              c ^ (n - 0 + 1) * 2 * Real.pi * z * crandallPoly1D n 0 z :=
        sum_range_sub (fun l ↦ c ^ (n - l + 1) * 2 * Real.pi * z * crandallPoly1D n l z) (n + 1)
      rw [hcongr, ← sum_sub_distrib, hsub_tele,
        crandallPoly1D_of_lt (by omega : n < 2 * (n + 1)), mul_zero, zero_sub,
        crandallPoly1D_succ_zero]
      simp only [Nat.sub_zero]
      rw [pow_succ']
      ring
    have hshift :
        ∑ m ∈ range (n + 2), c ^ (n + 1 - m) * crandallPoly1D (n + 1) m z =
          c ^ (n + 1 - 0) * crandallPoly1D (n + 1) 0 z +
            ∑ l ∈ range (n + 1), c ^ (n - l) * crandallPoly1D (n + 1) (l + 1) z := by
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub]
      ring
    rw [hshift]
    linear_combination htele

end Complex

namespace Real

/-- Compatibility between `Real.crandallPoly1D` and `Complex.crandallPoly1D`. -/
@[simp, grind =]
theorem ofReal_crandallPoly1D (n l : ℕ) (x : ℝ) :
    (crandallPoly1D n l x : ℂ) = Complex.crandallPoly1D n l (x : ℂ) := by
  unfold crandallPoly1D Complex.crandallPoly1D
  split_ifs <;> push_cast <;> rfl

end Real

/-! ### Multivariate Crandall--Hermite derivative polynomials and Gaussian partial derivatives -/

namespace Real

/-- The `d`-dimensional real Crandall--Hermite derivative polynomial
$P_{\alpha,\beta}(r) = (-\pi)^{|\alpha|-|\beta|} \binom{\alpha}{\beta}
\frac{(\alpha - \beta)!}{(\alpha - 2\beta)!} (2r)^{\alpha - 2\beta}$ for $2\beta \le \alpha$, and
$0$ otherwise. -/
def crandallPoly {d : ℕ} (α β : MultiIndex d) (r : Fin d → ℝ) : ℝ :=
  if ∀ i, 2 * β i ≤ α i then
    (-Real.pi) ^ (α.degree - β.degree) * (α.choose β : ℝ) *
      (((α - β).factorial : ℝ) / ((α - 2 • β).factorial : ℝ)) *
      MultiIndex.monomial (fun i ↦ 2 * r i) (α - 2 • β)
  else 0

/-- Unfolding lemma for `Real.crandallPoly`. -/
theorem crandallPoly_def {d : ℕ} (α β : MultiIndex d) (r : Fin d → ℝ) :
    crandallPoly α β r =
      if ∀ i, 2 * β i ≤ α i then
        (-Real.pi) ^ (α.degree - β.degree) * (α.choose β : ℝ) *
          (((α - β).factorial : ℝ) / ((α - 2 • β).factorial : ℝ)) *
          MultiIndex.monomial (fun i ↦ 2 * r i) (α - 2 • β)
      else 0 := by
  rw [crandallPoly]

/-- Tensor product factorization of `Real.crandallPoly` into `Real.crandallPoly1D`. -/
theorem crandallPoly_eq_prod {d : ℕ} (α β : MultiIndex d) (r : Fin d → ℝ) :
    crandallPoly α β r = ∏ i : Fin d, crandallPoly1D (α i) (β i) (r i) :=
  crandallPolyGen_eq_prod (-Real.pi) α β r

/-- Vanishing of `Real.crandallPoly α β r` when `¬ 2 • β ≤ α`. -/
theorem crandallPoly_eq_zero_of_not_two_smul_le {d : ℕ} {α β : MultiIndex d}
    (h : ¬ 2 • β ≤ α) (r : Fin d → ℝ) :
    crandallPoly α β r = 0 :=
  ite_eq_right fun h' ↦ h fun i ↦ by simpa [smul_eq_mul] using h' i

/-- Origin evaluation of `Real.crandallPoly α β 0`. -/
@[simp, grind =]
theorem crandallPoly_zero {d : ℕ} (α β : MultiIndex d) :
    crandallPoly α β 0 =
      if α = 2 • β then (-Real.pi) ^ β.degree * ((α.factorial : ℝ) / (β.factorial : ℝ)) else 0 :=
  crandallPolyGen_zero (-Real.pi) α β

/-- Multi-index partial derivative of the scaled real Gaussian `r ↦ exp(-π c ∑ i, r i ^ 2)`. -/
theorem partialDerivVec_exp_neg_pi_mul_sum_sq {d : ℕ} (c : ℝ) (α : MultiIndex d)
    (r : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * c * ∑ i, y i ^ 2)) r =
      (∑ β ∈ α.iicFinset, c ^ (α.degree - β.degree) * crandallPoly α β r) *
        Real.exp (-Real.pi * c * ∑ i, r i ^ 2) := by
  have hfun : (fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * c * ∑ i, y i ^ 2)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-Real.pi * c * y i ^ 2) := by
    funext y
    rw [← Real.exp_sum, ← mul_sum]
  have hcd_one : ∀ k : ℕ, ContDiff ℝ k (fun y : ℝ ↦ Real.exp (-Real.pi * c * y ^ 2)) :=
    fun _ ↦ by fun_prop
  rw [hfun, partialDerivVec_prod_apply (fun _ y ↦ Real.exp (-Real.pi * c * y ^ 2))
    (fun _ k ↦ hcd_one k)]
  simp_rw [iteratedDeriv_exp_neg_pi_mul_sq, Finset.prod_univ_sum, sum_mul]
  rw [← MultiIndex.iicFinset_def]
  refine sum_congr rfl fun β hβ ↦ ?_
  have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
  have hpow : ∏ i : Fin d, c ^ (α i - β i) = c ^ (α.degree - MultiIndex.degree β) := by
    rw [← MultiIndex.degree_sub hβle, MultiIndex.degree_def, prod_pow_eq_pow_sum]
    rfl
  have hexp : ∏ i : Fin d, Real.exp (-Real.pi * c * r i ^ 2) =
      Real.exp (-Real.pi * c * ∑ i, r i ^ 2) := by
    rw [← Real.exp_sum, ← mul_sum]
  simp only [prod_mul_distrib]
  rw [hpow, ← crandallPoly_eq_prod, hexp]

/-- Multi-index partial derivative of the dilated real Gaussian
`r ↦ exp(-π (∑ i, r i ^ 2) / t ^ 2)`. -/
theorem partialDerivVec_exp_neg_pi_sum_sq_div_sq {d : ℕ} (t : ℝ) (α : MultiIndex d)
    (r : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * (∑ i, y i ^ 2) / t ^ 2)) r =
      (∑ β ∈ α.iicFinset, (t ^ (2 * (α.degree - β.degree)))⁻¹ * crandallPoly α β r) *
        Real.exp (-Real.pi * (∑ i, r i ^ 2) / t ^ 2) := by
  have hfun : (fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * (∑ i, y i ^ 2) / t ^ 2)) =
      fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * (t ^ 2)⁻¹ * ∑ i, y i ^ 2) := by
    funext y; congr 1; ring
  rw [hfun, partialDerivVec_exp_neg_pi_mul_sum_sq]
  congr 1
  · refine sum_congr rfl fun β _ ↦ ?_
    rw [inv_pow, ← pow_mul]
  · congr 1; ring

/-- Multi-index partial derivative of the rescaled real Gaussian
`r ↦ exp(-π (∑ i, r i ^ 2) * t ^ 2)`. -/
theorem partialDerivVec_exp_neg_pi_sum_sq_mul_sq {d : ℕ} (t : ℝ) (α : MultiIndex d)
    (r : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * (∑ i, y i ^ 2) * t ^ 2)) r =
      (∑ β ∈ α.iicFinset, t ^ (2 * (α.degree - β.degree)) * crandallPoly α β r) *
        Real.exp (-Real.pi * (∑ i, r i ^ 2) * t ^ 2) := by
  have hfun : (fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * (∑ i, y i ^ 2) * t ^ 2)) =
      fun y : Fin d → ℝ ↦ Real.exp (-Real.pi * t ^ 2 * ∑ i, y i ^ 2) := by
    funext y; congr 1; ring
  rw [hfun, partialDerivVec_exp_neg_pi_mul_sum_sq]
  congr 1
  · refine sum_congr rfl fun β _ ↦ ?_
    rw [← pow_mul]
  · congr 1; ring

end Real

namespace Complex

/-- The `d`-dimensional complex Crandall--Hermite derivative polynomial
$P_{\alpha,\beta}(u) = (-\pi)^{|\alpha|-|\beta|} \binom{\alpha}{\beta}
\frac{(\alpha - \beta)!}{(\alpha - 2\beta)!} (2u)^{\alpha - 2\beta}$ for $2\beta \le \alpha$, and
$0$ otherwise. -/
def crandallPoly {d : ℕ} (α β : MultiIndex d) (u : Fin d → ℂ) : ℂ :=
  if ∀ i, 2 * β i ≤ α i then
    (-Real.pi : ℂ) ^ (α.degree - β.degree) * (α.choose β : ℂ) *
      (((α - β).factorial : ℂ) / ((α - 2 • β).factorial : ℂ)) *
      MultiIndex.monomial (fun i ↦ 2 * u i) (α - 2 • β)
  else 0

/-- Unfolding lemma for `Complex.crandallPoly`. -/
theorem crandallPoly_def {d : ℕ} (α β : MultiIndex d) (u : Fin d → ℂ) :
    crandallPoly α β u =
      if ∀ i, 2 * β i ≤ α i then
        (-Real.pi : ℂ) ^ (α.degree - β.degree) * (α.choose β : ℂ) *
          (((α - β).factorial : ℂ) / ((α - 2 • β).factorial : ℂ)) *
          MultiIndex.monomial (fun i ↦ 2 * u i) (α - 2 • β)
      else 0 := by
  rw [crandallPoly]

/-- Tensor product factorization of `Complex.crandallPoly` into `Complex.crandallPoly1D`. -/
theorem crandallPoly_eq_prod {d : ℕ} (α β : MultiIndex d) (u : Fin d → ℂ) :
    crandallPoly α β u = ∏ i : Fin d, crandallPoly1D (α i) (β i) (u i) :=
  crandallPolyGen_eq_prod (-Real.pi : ℂ) α β u

/-- Vanishing of `Complex.crandallPoly α β u` when `¬ 2 • β ≤ α`. -/
theorem crandallPoly_eq_zero_of_not_two_smul_le {d : ℕ} {α β : MultiIndex d}
    (h : ¬ 2 • β ≤ α) (u : Fin d → ℂ) :
    crandallPoly α β u = 0 :=
  ite_eq_right fun h' ↦ h fun i ↦ by simpa [smul_eq_mul] using h' i

/-- Origin evaluation of `Complex.crandallPoly α β 0`. -/
@[simp, grind =]
theorem crandallPoly_zero {d : ℕ} (α β : MultiIndex d) :
    crandallPoly α β 0 =
      if α = 2 • β then
        (-Real.pi : ℂ) ^ β.degree * ((α.factorial : ℂ) / (β.factorial : ℂ))
      else 0 :=
  crandallPolyGen_zero (-Real.pi : ℂ) α β

/-- Multi-index complex partial derivative of the scaled complex Gaussian
`u ↦ exp(-π c euclidSq u)`. -/
theorem partialDerivVec_exp_neg_pi_mul_euclidSq {d : ℕ} (c : ℂ) (α : MultiIndex d)
    (u : Fin d → ℂ) :
    partialDerivVec ℂ α (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * c * euclidSq w)) u =
      (∑ β ∈ α.iicFinset, c ^ (α.degree - β.degree) * crandallPoly α β u) *
        Complex.exp (-Real.pi * c * euclidSq u) := by
  have hfun : (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * c * euclidSq w)) =
      fun w : Fin d → ℂ ↦ ∏ i : Fin d, Complex.exp (-Real.pi * c * w i ^ 2) := by
    funext w
    rw [euclidSq_def, ← Complex.exp_sum, ← mul_sum]
  have hcd_one : ∀ k : ℕ, ContDiff ℂ k (fun w : ℂ ↦ Complex.exp (-Real.pi * c * w ^ 2)) :=
    fun _ ↦ by fun_prop
  rw [hfun, partialDerivVec_prod_apply (fun _ w ↦ Complex.exp (-Real.pi * c * w ^ 2))
    (fun _ k ↦ hcd_one k)]
  simp_rw [iteratedDeriv_exp_neg_pi_mul_sq, Finset.prod_univ_sum, sum_mul]
  rw [← MultiIndex.iicFinset_def]
  refine sum_congr rfl fun β hβ ↦ ?_
  have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
  have hpow : ∏ i : Fin d, c ^ (α i - β i) = c ^ (α.degree - MultiIndex.degree β) := by
    rw [← MultiIndex.degree_sub hβle, MultiIndex.degree_def, prod_pow_eq_pow_sum]
    rfl
  have hexp : ∏ i : Fin d, Complex.exp (-Real.pi * c * u i ^ 2) =
      Complex.exp (-Real.pi * c * euclidSq u) := by
    rw [euclidSq_def, ← Complex.exp_sum, ← mul_sum]
  simp only [prod_mul_distrib]
  rw [hpow, ← crandallPoly_eq_prod, hexp]

/-- Multi-index complex partial derivative of the dilated complex Gaussian
`u ↦ exp(-π euclidSq u / t ^ 2)`. -/
theorem partialDerivVec_exp_neg_pi_euclidSq_div_sq {d : ℕ} (t : ℂ) (α : MultiIndex d)
    (u : Fin d → ℂ) :
    partialDerivVec ℂ α (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq w / t ^ 2)) u =
      (∑ β ∈ α.iicFinset, (t ^ (2 * (α.degree - β.degree)))⁻¹ * crandallPoly α β u) *
        Complex.exp (-Real.pi * euclidSq u / t ^ 2) := by
  have hfun : (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq w / t ^ 2)) =
      fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * (t ^ 2)⁻¹ * euclidSq w) := by
    funext w; congr 1; ring
  rw [hfun, partialDerivVec_exp_neg_pi_mul_euclidSq]
  congr 1
  · refine sum_congr rfl fun β _ ↦ ?_
    rw [inv_pow, ← pow_mul]
  · congr 1; ring

/-- Multi-index complex partial derivative of the rescaled complex Gaussian
`u ↦ exp(-π euclidSq u * t ^ 2)`. -/
theorem partialDerivVec_exp_neg_pi_euclidSq_mul_sq {d : ℕ} (t : ℂ) (α : MultiIndex d)
    (u : Fin d → ℂ) :
    partialDerivVec ℂ α (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq w * t ^ 2)) u =
      (∑ β ∈ α.iicFinset, t ^ (2 * (α.degree - β.degree)) * crandallPoly α β u) *
        Complex.exp (-Real.pi * euclidSq u * t ^ 2) := by
  have hfun : (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq w * t ^ 2)) =
      fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * t ^ 2 * euclidSq w) := by
    funext w; congr 1; ring
  rw [hfun, partialDerivVec_exp_neg_pi_mul_euclidSq]
  congr 1
  · refine sum_congr rfl fun β _ ↦ ?_
    rw [← pow_mul]
  · congr 1; ring

end Complex

namespace Real

/-- Compatibility between `Real.crandallPoly` and `Complex.crandallPoly`. -/
@[simp, grind =]
theorem ofReal_crandallPoly {d : ℕ} (α β : MultiIndex d) (r : Fin d → ℝ) :
    (crandallPoly α β r : ℂ) = Complex.crandallPoly α β (fun i ↦ (r i : ℂ)) := by
  unfold crandallPoly Complex.crandallPoly
  split_ifs with h
  · simp only [MultiIndex.monomial_def, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_prod,
      Complex.ofReal_ofNat]
  · simp

end Real
