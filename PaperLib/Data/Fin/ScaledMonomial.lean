module

public import PaperLib.Data.Fin.ColexRanking
public import Mathlib.RingTheory.MvPolynomial.Basic

import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Scaled Centered Monomials and Bounded-Degree Polynomial Bases

This module develops anisotropic, isotropic, and divided-power scaled centered monomials over
fields, their formal counterparts in `MvPolynomial.restrictTotalDegree`, colexicographically
indexed basis families, and formal and functional polynomial bases:

1. **Scaled centered monomials**: `MultiIndex.anisotropicMonomial`, `MultiIndex.scaledMonomial`, and
   `MultiIndex.taylorMonomial` over arbitrary fields, center Kronecker-delta identities, exponent
   multiplicativity, `Fin.snoc` factorization, `MultiIndex.snocZero` invariance, and trace laws.
2. **Formal polynomials and colexicographical families**: `MultiIndex.anisotropicMvPolynomial` and
   `MultiIndex.taylorMvPolynomial` in `MvPolynomial.restrictTotalDegree (Fin d) K N`, together with
   `MultiIndex.colexAnisotropicBasis` and `MultiIndex.colexScaledBasis`.
3. **Bounded-degree polynomial bases, linear independence, and unique reproduction**:
   `MultiIndex.colexAnisotropicMvBasis`, `MultiIndex.colexScaledMvBasis`,
   `MultiIndex.anisotropicMvBasis`, `MultiIndex.scaledMvBasis`, and `MultiIndex.taylorMvBasis`,
   functional linear independence and unique polynomial reproduction over infinite and
   characteristic-zero fields, and a concrete reproduction witness on `Fin 2 → ℚ`.

## Main declarations

- `MultiIndex.anisotropicMonomial`, `MultiIndex.scaledMonomial`, `MultiIndex.taylorMonomial`,
  `MultiIndex.scaledMonomial_eq_inv_pow_mul_monomial`, `MultiIndex.factorial_mul_taylorMonomial`.
- `MultiIndex.anisotropicMvPolynomial`, `MultiIndex.taylorMvPolynomial`,
  `MultiIndex.totalDegree_anisotropicMvPolynomial_le`,
  `MultiIndex.totalDegree_taylorMvPolynomial_le`,
  `MultiIndex.colexAnisotropicBasis`, `MultiIndex.colexScaledBasis`.
- `MultiIndex.colexAnisotropicMvBasis`, `MultiIndex.colexScaledMvBasis`,
  `MultiIndex.anisotropicMvBasis`, `MultiIndex.scaledMvBasis`, `MultiIndex.taylorMvBasis`.
- `MultiIndex.linearIndependent_anisotropicMonomial`, `MultiIndex.linearIndependent_scaledMonomial`,
  `MultiIndex.linearIndependent_taylorMonomial`,
  `MultiIndex.linearIndependent_colexAnisotropicBasis`,
  `MultiIndex.linearIndependent_colexScaledBasis`,
  `MultiIndex.existsUnique_colexAnisotropicBasis_coeffs`,
  `MultiIndex.existsUnique_colexScaledBasis_coeffs`,
  `MultiIndex.exists_fin_two_rat_colexScaledBasis_reproduction`.

## References

* Ryeongkyung Yoon, Harish S. Bhat, Braxton Osting, *A non-autonomous equation discovery method
  for time signal classification*, arXiv:2011.11096 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace MultiIndex

section ScaledFieldMonomials

variable {K : Type*} [Field K] {d : ℕ}

/-- Anisotropic scaled centered monomial $\prod_{k=0}^{d-1} ((x_k - c_k) / h_k)^{\ell_k}$. -/
def anisotropicMonomial (c h x : Fin d → K) (ℓ : MultiIndex d) : K :=
  ∏ k : Fin d, ((x k - c k) / h k) ^ (ℓ k)

/-- Defining product formula for `MultiIndex.anisotropicMonomial`. -/
theorem anisotropicMonomial_def (c h x : Fin d → K) (ℓ : MultiIndex d) :
    anisotropicMonomial c h x ℓ = ∏ k : Fin d, ((x k - c k) / h k) ^ (ℓ k) := rfl

/-- Isolating coordinate $\delta \in \mathrm{Fin}\, d$ in `MultiIndex.anisotropicMonomial`. -/
theorem anisotropicMonomial_eq_mul_prod_erase (c h x : Fin d → K) (ℓ : MultiIndex d) (δ : Fin d) :
    anisotropicMonomial c h x ℓ =
      ((x δ - c δ) / h δ) ^ (ℓ δ) * ∏ k ∈ univ.erase δ, ((x k - c k) / h k) ^ (ℓ k) :=
  (mul_prod_erase univ (fun k : Fin d ↦ ((x k - c k) / h k) ^ (ℓ k)) (mem_univ δ)).symm

/-- At $\ell = 0$, `MultiIndex.anisotropicMonomial` evaluates to $1$. -/
@[simp, grind =] theorem anisotropicMonomial_zero_right (c h x : Fin d → K) :
    anisotropicMonomial c h x 0 = 1 := by simp [anisotropicMonomial_def]

/-- Evaluating `MultiIndex.anisotropicMonomial` at the center $x = c$ yields $\delta_{\ell, 0}$. -/
@[simp, grind =] theorem anisotropicMonomial_self (c h : Fin d → K) (ℓ : MultiIndex d) :
    anisotropicMonomial c h c ℓ = if ℓ = 0 then 1 else 0 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · simp only [hℓ, ↓reduceIte, anisotropicMonomial_def]
    have ⟨k, hk⟩ : ∃ k : Fin d, ℓ k ≠ 0 := by by_contra! hall; exact hℓ (funext hall)
    exact prod_eq_zero (mem_univ k) (by simp [hk])

/-- `MultiIndex.anisotropicMonomial` converts multi-index addition into multiplication. -/
theorem anisotropicMonomial_add_right (c h x : Fin d → K) (ℓ m : MultiIndex d) :
    anisotropicMonomial c h x (ℓ + m) =
      anisotropicMonomial c h x ℓ * anisotropicMonomial c h x m := by
  simp only [anisotropicMonomial_def, Pi.add_apply, pow_add, prod_mul_distrib]

/-- Factorization of `MultiIndex.anisotropicMonomial` on $(d + 1)$-tuples formed by `Fin.snoc`. -/
theorem anisotropicMonomial_snoc (c h x : Fin d → K) (t₀ Δt t : K) (ℓ : MultiIndex d) (m : ℕ) :
    anisotropicMonomial (Fin.snoc c t₀) (Fin.snoc h Δt) (Fin.snoc x t) (Fin.snoc ℓ m) =
      anisotropicMonomial c h x ℓ * ((t - t₀) / Δt) ^ m := by
  rw [anisotropicMonomial_def, Fin.prod_univ_castSucc]; simp [anisotropicMonomial_def]

/-- Zero-extension invariance for `MultiIndex.anisotropicMonomial` at `MultiIndex.snocZero ℓ`. -/
@[simp, grind =] theorem anisotropicMonomial_snocZero (c h x : Fin d → K) (t₀ Δt t : K)
    (ℓ : MultiIndex d) :
    anisotropicMonomial (Fin.snoc c t₀) (Fin.snoc h Δt) (Fin.snoc x t) (snocZero ℓ) =
      anisotropicMonomial c h x ℓ := by
  rw [snocZero_def, anisotropicMonomial_snoc, pow_zero, mul_one]

/-- Trace identity at $t = t_0$ for $(d + 1)$-dimensional `MultiIndex.anisotropicMonomial`. -/
theorem anisotropicMonomial_snoc_self_last (c h x : Fin d → K) (t₀ Δt : K)
    (α : MultiIndex (d + 1)) :
    anisotropicMonomial (Fin.snoc c t₀) (Fin.snoc h Δt) (Fin.snoc x t₀) α =
      if α (Fin.last d) = 0 then anisotropicMonomial c h x (Fin.init α) else 0 := by
  conv_lhs => rw [← Fin.snoc_init_self α]
  rw [anisotropicMonomial_snoc]
  by_cases hlast : α (Fin.last d) = 0 <;> simp [hlast, zero_pow]

/-- Isotropic scaled centered monomial $\prod_{k=0}^{d-1} ((x_k - c_k) / h)^{\ell_k}$ over $K$. -/
def scaledMonomial (c : Fin d → K) (h : K) (x : Fin d → K) (ℓ : MultiIndex d) : K :=
  anisotropicMonomial c (fun _ ↦ h) x ℓ

/-- Defining product formula for `MultiIndex.scaledMonomial`. -/
theorem scaledMonomial_def (c : Fin d → K) (h : K) (x : Fin d → K) (ℓ : MultiIndex d) :
    scaledMonomial c h x ℓ = ∏ k : Fin d, ((x k - c k) / h) ^ (ℓ k) := rfl

/-- `MultiIndex.scaledMonomial` equals `MultiIndex.anisotropicMonomial` at the constant scale
tuple `fun _ ↦ h`. -/
theorem scaledMonomial_eq_anisotropicMonomial (c : Fin d → K) (h : K) (x : Fin d → K)
    (ℓ : MultiIndex d) : scaledMonomial c h x ℓ = anisotropicMonomial c (fun _ ↦ h) x ℓ := rfl

/-- Over any field $K$, `MultiIndex.scaledMonomial` equals $(h^{-1})^{|\ell|}(x - c)^\ell$. -/
theorem scaledMonomial_eq_inv_pow_mul_monomial (c : Fin d → K) (h : K) (x : Fin d → K)
    (ℓ : MultiIndex d) : scaledMonomial c h x ℓ = (h⁻¹) ^ ℓ.degree * monomial (x - c) ℓ := by
  rw [scaledMonomial_def, monomial_def, degree_def, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ ↦ by rw [div_eq_inv_mul, mul_pow, Pi.sub_apply]

/-- At $\ell = 0$, `MultiIndex.scaledMonomial` evaluates to $1$. -/
@[simp, grind =] theorem scaledMonomial_zero_right (c : Fin d → K) (h : K) (x : Fin d → K) :
    scaledMonomial c h x 0 = 1 := anisotropicMonomial_zero_right c (fun _ ↦ h) x

/-- Evaluating `MultiIndex.scaledMonomial` at the center $x = c$ yields $\delta_{\ell, 0}$. -/
@[simp, grind =] theorem scaledMonomial_self (c : Fin d → K) (h : K) (ℓ : MultiIndex d) :
    scaledMonomial c h c ℓ = if ℓ = 0 then 1 else 0 := anisotropicMonomial_self c (fun _ ↦ h) ℓ

/-- Multiplicativity of `MultiIndex.scaledMonomial` in the multi-index exponent. -/
theorem scaledMonomial_add_right (c : Fin d → K) (h : K) (x : Fin d → K) (ℓ m : MultiIndex d) :
    scaledMonomial c h x (ℓ + m) = scaledMonomial c h x ℓ * scaledMonomial c h x m :=
  anisotropicMonomial_add_right c (fun _ ↦ h) x ℓ m

/-- Zero-extension invariance for `MultiIndex.scaledMonomial` along `MultiIndex.snocZero`. -/
@[simp, grind =] theorem scaledMonomial_snocZero (c : Fin d → K) (c_last h : K) (x : Fin d → K)
    (t : K) (ℓ : MultiIndex d) :
    scaledMonomial (Fin.snoc c c_last) h (Fin.snoc x t) (snocZero ℓ) = scaledMonomial c h x ℓ := by
  have hc : (fun _ : Fin (d + 1) ↦ h) = Fin.snoc (fun _ : Fin d ↦ h) h := by
    ext k; cases k using Fin.lastCases <;> simp
  rw [scaledMonomial_eq_anisotropicMonomial, hc, anisotropicMonomial_snocZero,
    ← scaledMonomial_eq_anisotropicMonomial]

/-- Divided-power scaled centered Taylor monomial $(\ell!)^{-1} \phi_{c, h, \ell}(x)$ over $K$. -/
def taylorMonomial (c : Fin d → K) (h : K) (x : Fin d → K) (ℓ : MultiIndex d) : K :=
  scaledMonomial c h x ℓ / (ℓ.factorial : K)

/-- Defining quotient formula for `MultiIndex.taylorMonomial`. -/
theorem taylorMonomial_def (c : Fin d → K) (h : K) (x : Fin d → K) (ℓ : MultiIndex d) :
    taylorMonomial c h x ℓ = scaledMonomial c h x ℓ / (ℓ.factorial : K) := rfl

/-- Over any characteristic-zero field $K$, $\ell! \cdot \tau_{c, h, \ell} = \phi_{c, h, \ell}$. -/
theorem factorial_mul_taylorMonomial [CharZero K] (c : Fin d → K) (h : K) (x : Fin d → K)
    (ℓ : MultiIndex d) : (ℓ.factorial : K) * taylorMonomial c h x ℓ = scaledMonomial c h x ℓ :=
  mul_div_cancel₀ _ (cast_factorial_ne_zero ℓ)

/-- At $\ell = 0$, `MultiIndex.taylorMonomial` evaluates to $1$. -/
@[simp, grind =] theorem taylorMonomial_zero_right (c : Fin d → K) (h : K) (x : Fin d → K) :
    taylorMonomial c h x 0 = 1 := by
  rw [taylorMonomial_def, scaledMonomial_zero_right, factorial_zero, Nat.cast_one, div_one]

/-- Evaluating `MultiIndex.taylorMonomial` at the center $x = c$ yields $\delta_{\ell, 0}$. -/
@[simp, grind =] theorem taylorMonomial_self (c : Fin d → K) (h : K) (ℓ : MultiIndex d) :
    taylorMonomial c h c ℓ = if ℓ = 0 then 1 else 0 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · simp [taylorMonomial_def, hℓ]

/-- Zero-extension invariance for `MultiIndex.taylorMonomial` along `MultiIndex.snocZero`. -/
@[simp, grind =] theorem taylorMonomial_snocZero (c : Fin d → K) (c_last h : K) (x : Fin d → K)
    (t : K) (ℓ : MultiIndex d) :
    taylorMonomial (Fin.snoc c c_last) h (Fin.snoc x t) (snocZero ℓ) = taylorMonomial c h x ℓ := by
  rw [taylorMonomial_def, scaledMonomial_snocZero, factorial_snocZero, ← taylorMonomial_def]

end ScaledFieldMonomials

noncomputable section MvPolynomialAndColexBasis

variable {K : Type*} [Field K] {d : ℕ}

/-- Formal multivariate polynomial counterpart of `MultiIndex.anisotropicMonomial`. -/
def anisotropicMvPolynomial (c h : Fin d → K) (ℓ : MultiIndex d) : MvPolynomial (Fin d) K :=
  ∏ k : Fin d, (MvPolynomial.C ((h k)⁻¹) * (MvPolynomial.X k - MvPolynomial.C (c k))) ^ (ℓ k)

/-- Defining product formula for `MultiIndex.anisotropicMvPolynomial`. -/
theorem anisotropicMvPolynomial_def (c h : Fin d → K) (ℓ : MultiIndex d) :
    anisotropicMvPolynomial c h ℓ = ∏ k : Fin d,
      (MvPolynomial.C ((h k)⁻¹) * (MvPolynomial.X k - MvPolynomial.C (c k))) ^ (ℓ k) := rfl

/-- Evaluating `MultiIndex.anisotropicMvPolynomial` at $x$ recovers `anisotropicMonomial`. -/
@[simp, grind =] theorem eval_anisotropicMvPolynomial (c h x : Fin d → K) (ℓ : MultiIndex d) :
    MvPolynomial.eval x (anisotropicMvPolynomial c h ℓ) = anisotropicMonomial c h x ℓ := by
  simp [anisotropicMvPolynomial_def, anisotropicMonomial_def, div_eq_inv_mul, mul_comm]

/-- The total degree of `MultiIndex.anisotropicMvPolynomial c h ℓ` is at most $|\ell|$. -/
theorem totalDegree_anisotropicMvPolynomial_le (c h : Fin d → K) (ℓ : MultiIndex d) :
    (anisotropicMvPolynomial c h ℓ).totalDegree ≤ ℓ.degree := by
  rw [anisotropicMvPolynomial_def, degree_def]
  refine (MvPolynomial.totalDegree_finsetProd univ _).trans (sum_le_sum fun k _ ↦ ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1 :
      (MvPolynomial.C (h k)⁻¹ * (MvPolynomial.X k - MvPolynomial.C (c k))).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [sub_eq_add_neg, ← map_neg, MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans <| by
        simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, Nat.max_zero, le_rfl]
  simpa using Nat.mul_le_mul_left (ℓ k) h1

/-- For $\ell \in I_N^d$, `MultiIndex.anisotropicMvPolynomial` lies in `restrictTotalDegree`. -/
theorem anisotropicMvPolynomial_mem_restrictTotalDegree (c h : Fin d → K) {N : ℕ}
    (ℓ : DegreeLeIndex d N) :
    anisotropicMvPolynomial c h ℓ.val ∈ MvPolynomial.restrictTotalDegree (Fin d) K N :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <|
    (totalDegree_anisotropicMvPolynomial_le c h ℓ.val).trans (mem_degreeLeFinset_iff.mp ℓ.property)

/-- Formal multivariate polynomial counterpart of `MultiIndex.taylorMonomial`. -/
def taylorMvPolynomial (c : Fin d → K) (h : K) (ℓ : MultiIndex d) : MvPolynomial (Fin d) K :=
  ((ℓ.factorial : K)⁻¹) • anisotropicMvPolynomial c (fun _ ↦ h) ℓ

/-- Defining scalar-multiple formula for `MultiIndex.taylorMvPolynomial`. -/
theorem taylorMvPolynomial_def (c : Fin d → K) (h : K) (ℓ : MultiIndex d) :
    taylorMvPolynomial c h ℓ =
      ((ℓ.factorial : K)⁻¹) • anisotropicMvPolynomial c (fun _ ↦ h) ℓ := rfl

/-- Evaluating `MultiIndex.taylorMvPolynomial` at $x$ recovers `MultiIndex.taylorMonomial`. -/
@[simp, grind =] theorem eval_taylorMvPolynomial (c : Fin d → K) (h : K) (x : Fin d → K)
    (ℓ : MultiIndex d) :
    MvPolynomial.eval x (taylorMvPolynomial c h ℓ) = taylorMonomial c h x ℓ := by
  rw [taylorMvPolynomial_def, MvPolynomial.smul_eval, eval_anisotropicMvPolynomial,
    taylorMonomial_def, scaledMonomial_eq_anisotropicMonomial, div_eq_inv_mul]

/-- The total degree of `MultiIndex.taylorMvPolynomial c h ℓ` is at most $|\ell|$. -/
theorem totalDegree_taylorMvPolynomial_le (c : Fin d → K) (h : K) (ℓ : MultiIndex d) :
    (taylorMvPolynomial c h ℓ).totalDegree ≤ ℓ.degree :=
  (MvPolynomial.totalDegree_smul_le _ _).trans
    (totalDegree_anisotropicMvPolynomial_le c (fun _ ↦ h) ℓ)

/-- For $\ell \in I_N^d$, `MultiIndex.taylorMvPolynomial` lies in `restrictTotalDegree`. -/
theorem taylorMvPolynomial_mem_restrictTotalDegree (c : Fin d → K) (h : K) {N : ℕ}
    (ℓ : DegreeLeIndex d N) :
    taylorMvPolynomial c h ℓ.val ∈ MvPolynomial.restrictTotalDegree (Fin d) K N :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <|
    (totalDegree_taylorMvPolynomial_le c h ℓ.val).trans (mem_degreeLeFinset_iff.mp ℓ.property)

/-- Colexicographically indexed anisotropic scaled monomial family on `Fin d → K`. -/
def colexAnisotropicBasis (c h : Fin d → K) (N : ℕ)
    (k : Fin (Nat.choose (N + d) d)) (x : Fin d → K) : K :=
  anisotropicMonomial c h x (colexUnrank d N k).val

/-- Defining formula for `MultiIndex.colexAnisotropicBasis`. -/
theorem colexAnisotropicBasis_def (c h : Fin d → K) (N : ℕ) :
    colexAnisotropicBasis c h N = fun k x ↦ anisotropicMonomial c h x (colexUnrank d N k).val := rfl

/-- Pointwise evaluation formula for `MultiIndex.colexAnisotropicBasis`. -/
@[simp, grind =] theorem colexAnisotropicBasis_apply (c h : Fin d → K) (N : ℕ)
    (k : Fin (Nat.choose (N + d) d)) (x : Fin d → K) :
    colexAnisotropicBasis c h N k x = anisotropicMonomial c h x (colexUnrank d N k).val := rfl

/-- Mode $k = 0$ of `MultiIndex.colexAnisotropicBasis` is identically $1$. -/
@[grind =] theorem colexAnisotropicBasis_zero (c h : Fin d → K) (N : ℕ) (x : Fin d → K) :
    colexAnisotropicBasis c h N ⟨0, Nat.choose_pos (Nat.le_add_left d N)⟩ x = 1 := by
  simp [colexAnisotropicBasis_apply]

/-- Evaluating `MultiIndex.colexAnisotropicBasis` at the center $x = c$ yields $\delta_{k, 0}$. -/
theorem colexAnisotropicBasis_self (c h : Fin d → K) (N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    colexAnisotropicBasis c h N k c = if k.val = 0 then 1 else 0 := by
  rw [colexAnisotropicBasis_apply, anisotropicMonomial_self]
  have hzero : (colexUnrank d N k).val = 0 ↔ k.val = 0 :=
    ⟨fun h0 ↦ by
      have hr := congrArg (fun ℓ ↦ (colexRank ℓ).val)
        (Subtype.ext h0 : colexUnrank d N k = zeroDegreeLe d N)
      rwa [colexRank_colexUnrank, val_colexRank_zeroDegreeLe] at hr,
     fun hk ↦ by
      have hfin : k = ⟨0, Nat.choose_pos (Nat.le_add_left d N)⟩ := Fin.ext hk
      rw [hfin, colexUnrank_zero, coe_zeroDegreeLe]⟩
  by_cases hk : k.val = 0 <;> simp [hzero, hk]

/-- Dimension-stepping invariance for `MultiIndex.colexAnisotropicBasis`. -/
theorem colexAnisotropicBasis_snoc_of_lt (c h x : Fin d → K) (t₀ Δt t : K) {N : ℕ}
    (k : Fin (Nat.choose (N + d) d)) (hk : k.val < Nat.choose (N + (d + 1)) (d + 1)) :
    colexAnisotropicBasis (Fin.snoc c t₀) (Fin.snoc h Δt) N ⟨k.val, hk⟩ (Fin.snoc x t) =
      colexAnisotropicBasis c h N k x := by
  simp [colexUnrank_eq_snocZeroIndex_of_lt k hk]

/-- Trace identity at $t = t_0$ for $(d + 1)$-dimensional `MultiIndex.colexAnisotropicBasis`. -/
theorem colexAnisotropicBasis_snoc_self_last (c h x : Fin d → K) (t₀ Δt : K) {N : ℕ}
    (k : Fin (Nat.choose (N + (d + 1)) (d + 1))) :
    colexAnisotropicBasis (Fin.snoc c t₀) (Fin.snoc h Δt) N k (Fin.snoc x t₀) =
      if hk : k.val < Nat.choose (N + d) d then colexAnisotropicBasis c h N ⟨k.val, hk⟩ x
      else 0 := by
  by_cases hk : k.val < Nat.choose (N + d) d
  · simp only [hk, ↓reduceDIte]
    exact colexAnisotropicBasis_snoc_of_lt c h x t₀ Δt t₀ ⟨k.val, hk⟩ k.isLt
  · simp only [hk, ↓reduceDIte, colexAnisotropicBasis_apply, anisotropicMonomial_snoc_self_last]
    have hne : (colexUnrank (d + 1) N k).val (Fin.last d) ≠ 0 :=
      fun h0 ↦ hk ((colexUnrank_lt_choose_iff_last_eq_zero k).mpr h0)
    simp [hne]

/-- Colexicographically indexed isotropic scaled monomial family on `Fin d → K`. -/
def colexScaledBasis (c : Fin d → K) (h : K) (N : ℕ)
    (k : Fin (Nat.choose (N + d) d)) (x : Fin d → K) : K :=
  colexAnisotropicBasis c (fun _ ↦ h) N k x

/-- Defining formula for `MultiIndex.colexScaledBasis`. -/
theorem colexScaledBasis_def (c : Fin d → K) (h : K) (N : ℕ) :
    colexScaledBasis c h N = fun k x ↦ colexAnisotropicBasis c (fun _ ↦ h) N k x := rfl

/-- Pointwise evaluation formula for `MultiIndex.colexScaledBasis`. -/
@[simp, grind =] theorem colexScaledBasis_apply (c : Fin d → K) (h : K) (N : ℕ)
    (k : Fin (Nat.choose (N + d) d)) (x : Fin d → K) :
    colexScaledBasis c h N k x = scaledMonomial c h x (colexUnrank d N k).val := rfl

/-- Mode $k = 0$ of `MultiIndex.colexScaledBasis` is identically $1$. -/
@[grind =] theorem colexScaledBasis_zero (c : Fin d → K) (h : K) (N : ℕ) (x : Fin d → K) :
    colexScaledBasis c h N ⟨0, Nat.choose_pos (Nat.le_add_left d N)⟩ x = 1 :=
  colexAnisotropicBasis_zero c (fun _ ↦ h) N x

/-- Evaluating `MultiIndex.colexScaledBasis` at the center $x = c$ yields $\delta_{k, 0}$. -/
theorem colexScaledBasis_self (c : Fin d → K) (h : K) (N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    colexScaledBasis c h N k c = if k.val = 0 then 1 else 0 :=
  colexAnisotropicBasis_self c (fun _ ↦ h) N k

/-- Dimension-stepping invariance for `MultiIndex.colexScaledBasis`. -/
theorem colexScaledBasis_snoc_of_lt (c : Fin d → K) (c_last h : K) (x : Fin d → K) (t : K) {N : ℕ}
    (k : Fin (Nat.choose (N + d) d)) (hk : k.val < Nat.choose (N + (d + 1)) (d + 1)) :
    colexScaledBasis (Fin.snoc c c_last) h N ⟨k.val, hk⟩ (Fin.snoc x t) =
      colexScaledBasis c h N k x := by
  have hc : (fun _ : Fin (d + 1) ↦ h) = Fin.snoc (fun _ : Fin d ↦ h) h := by
    ext j; cases j using Fin.lastCases <;> simp
  change colexAnisotropicBasis (Fin.snoc c c_last) (fun _ ↦ h) N ⟨k.val, hk⟩ (Fin.snoc x t) = _
  rw [hc]; exact colexAnisotropicBasis_snoc_of_lt c (fun _ ↦ h) x c_last h t k hk

/-- Trace identity at $t = t_0$ for $(d + 1)$-dimensional `MultiIndex.colexScaledBasis`. -/
theorem colexScaledBasis_snoc_self_last (c : Fin d → K) (t₀ h : K) (x : Fin d → K) {N : ℕ}
    (k : Fin (Nat.choose (N + (d + 1)) (d + 1))) :
    colexScaledBasis (Fin.snoc c t₀) h N k (Fin.snoc x t₀) =
      if hk : k.val < Nat.choose (N + d) d then colexScaledBasis c h N ⟨k.val, hk⟩ x else 0 := by
  have hc : (fun _ : Fin (d + 1) ↦ h) = Fin.snoc (fun _ : Fin d ↦ h) h := by
    ext j; cases j using Fin.lastCases <;> simp
  change colexAnisotropicBasis (Fin.snoc c t₀) (fun _ ↦ h) N k (Fin.snoc x t₀) = _
  rw [hc, colexAnisotropicBasis_snoc_self_last]; rfl

end MvPolynomialAndColexBasis

noncomputable section PolynomialBasisAndReproduction

section FieldBasis

variable {K : Type*} [Field K] {d : ℕ}

private lemma anisotropicMvBasis_aux (c : Fin d → K) {h : Fin d → K} (hh : ∀ k, h k ≠ 0)
    (N : ℕ) :
    LinearIndependent K (fun k : Fin (Nat.choose (N + d) d) ↦
      (⟨anisotropicMvPolynomial c h (colexUnrank d N k).val,
        anisotropicMvPolynomial_mem_restrictTotalDegree c h (colexUnrank d N k)⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) K N)) ∧
    Submodule.span K (Set.range fun k : Fin (Nat.choose (N + d) d) ↦
      (⟨anisotropicMvPolynomial c h (colexUnrank d N k).val,
        anisotropicMvPolynomial_mem_restrictTotalDegree c h (colexUnrank d N k)⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) K N)) = ⊤ := by
  let u : Fin d → MvPolynomial (Fin d) K :=
    fun k ↦ MvPolynomial.C (h k)⁻¹ * (MvPolynomial.X k - MvPolynomial.C (c k))
  let v : Fin d → MvPolynomial (Fin d) K :=
    fun k ↦ MvPolynomial.C (h k) * MvPolynomial.X k + MvPolynomial.C (c k)
  have hu : ∀ k, (u k).totalDegree ≤ 1 := fun k ↦ (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [sub_eq_add_neg, ← map_neg, MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans <| by
      simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, Nat.max_zero, le_rfl]
  have hv : ∀ k, (v k).totalDegree ≤ 1 := fun k ↦
    (MvPolynomial.totalDegree_add _ _).trans <| max_le
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
      (by simp [MvPolynomial.totalDegree_C])
  let φ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K := MvPolynomial.aeval u
  let ψ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K := MvPolynomial.aeval v
  have hφψ : φ.comp ψ = AlgHom.id K (MvPolynomial (Fin d) K) := MvPolynomial.algHom_ext fun k ↦ by
    simp [φ, ψ, u, v, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ (hh k),
      _root_.sub_add_cancel]
  have hψφ : ψ.comp φ = AlgHom.id K (MvPolynomial (Fin d) K) := MvPolynomial.algHom_ext fun k ↦ by
    simp [φ, ψ, u, v, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ (hh k)]
  let e : MvPolynomial.restrictTotalDegree (Fin d) K N ≃ₗ[K]
      MvPolynomial.restrictTotalDegree (Fin d) K N :=
    { toFun := fun p ↦
        ⟨φ p.val, MvPolynomial.aeval_mem_restrictTotalDegree p.val (fun k _ ↦ hu k) p.property⟩
      invFun := fun p ↦
        ⟨ψ p.val, MvPolynomial.aeval_mem_restrictTotalDegree p.val (fun k _ ↦ hv k) p.property⟩
      left_inv := fun p ↦ Subtype.ext (AlgHom.congr_fun hψφ p.val)
      right_inv := fun p ↦ Subtype.ext (AlgHom.congr_fun hφψ p.val)
      map_add' := fun p q ↦ Subtype.ext (map_add φ p.val q.val)
      map_smul' := fun r p ↦ Subtype.ext (map_smul φ r p.val) }
  let B₀ := ((MvPolynomial.basisRestrictTotalDegree (Fin d) K N).reindex
    ((degreeLeEquivFinsupp d N).symm.trans (colexRankEquiv d N))).map e
  have hB₀ : (⇑B₀ : Fin (Nat.choose (N + d) d) → MvPolynomial.restrictTotalDegree (Fin d) K N) =
      fun k ↦ ⟨anisotropicMvPolynomial c h (colexUnrank d N k).val,
        anisotropicMvPolynomial_mem_restrictTotalDegree c h (colexUnrank d N k)⟩ := by
    ext k : 1; apply Subtype.ext
    simp only [B₀, Module.Basis.map_apply, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Module.Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      colexRankEquiv_symm_apply, MvPolynomial.coe_basisRestrictTotalDegree,
      coe_degreeLeEquivFinsupp_apply, φ, MvPolynomial.aeval_monomial, map_one, one_mul,
      anisotropicMvPolynomial_def]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact prod_congr rfl fun i _ ↦ by simp [u]
  rw [← hB₀]; exact ⟨B₀.linearIndependent, B₀.span_eq⟩

/-- Linear independence of the colexicographical `anisotropicMvPolynomial` family ($h_k \neq 0$). -/
theorem linearIndependent_anisotropicMvPolynomial (c : Fin d → K) {h : Fin d → K}
    (hh : ∀ k, h k ≠ 0) (N : ℕ) :
    LinearIndependent K (fun k : Fin (Nat.choose (N + d) d) ↦
      (⟨anisotropicMvPolynomial c h (colexUnrank d N k).val,
        anisotropicMvPolynomial_mem_restrictTotalDegree c h (colexUnrank d N k)⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) K N)) := (anisotropicMvBasis_aux c hh N).1

/-- Spanning of `restrictTotalDegree (Fin d) K N` by `anisotropicMvPolynomial` ($h_k \neq 0$). -/
theorem span_anisotropicMvPolynomial_eq_top (c : Fin d → K) {h : Fin d → K} (hh : ∀ k, h k ≠ 0)
    (N : ℕ) :
    Submodule.span K (Set.range fun k : Fin (Nat.choose (N + d) d) ↦
      (⟨anisotropicMvPolynomial c h (colexUnrank d N k).val,
        anisotropicMvPolynomial_mem_restrictTotalDegree c h (colexUnrank d N k)⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) K N)) = ⊤ := (anisotropicMvBasis_aux c hh N).2

/-- Colexicographical anisotropic `Module.Basis` of `restrictTotalDegree` ($h_k \neq 0$). -/
def colexAnisotropicMvBasis (c : Fin d → K) {h : Fin d → K} (hh : ∀ k, h k ≠ 0) (N : ℕ) :
    Module.Basis (Fin (Nat.choose (N + d) d)) K (MvPolynomial.restrictTotalDegree (Fin d) K N) :=
  Module.Basis.mk (linearIndependent_anisotropicMvPolynomial c hh N)
    (span_anisotropicMvPolynomial_eq_top c hh N).ge

/-- Defining `Module.Basis.mk` formula for `MultiIndex.colexAnisotropicMvBasis`. -/
theorem colexAnisotropicMvBasis_def (c : Fin d → K) {h : Fin d → K} (hh : ∀ k, h k ≠ 0) (N : ℕ) :
    colexAnisotropicMvBasis c hh N =
      Module.Basis.mk (linearIndependent_anisotropicMvPolynomial c hh N)
        (span_anisotropicMvPolynomial_eq_top c hh N).ge := rfl

/-- Underlying polynomial of the $k$-th vector in `MultiIndex.colexAnisotropicMvBasis`. -/
@[simp, grind =] theorem coe_colexAnisotropicMvBasis_apply (c : Fin d → K) {h : Fin d → K}
    (hh : ∀ k, h k ≠ 0) (N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    (colexAnisotropicMvBasis c hh N k : MvPolynomial (Fin d) K) =
      anisotropicMvPolynomial c h (colexUnrank d N k).val := by
  rw [colexAnisotropicMvBasis_def, Module.Basis.mk_apply]

/-- Colexicographical isotropic `Module.Basis` of `restrictTotalDegree` ($h \neq 0$). -/
def colexScaledMvBasis (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    Module.Basis (Fin (Nat.choose (N + d) d)) K (MvPolynomial.restrictTotalDegree (Fin d) K N) :=
  colexAnisotropicMvBasis c (fun _ ↦ hh) N

/-- Defining formula for `MultiIndex.colexScaledMvBasis`. -/
theorem colexScaledMvBasis_def (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    colexScaledMvBasis c hh N = colexAnisotropicMvBasis c (fun _ ↦ hh) N := rfl

/-- Underlying polynomial of the $k$-th vector in `MultiIndex.colexScaledMvBasis`. -/
@[simp, grind =] theorem coe_colexScaledMvBasis_apply (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ)
    (k : Fin (Nat.choose (N + d) d)) :
    (colexScaledMvBasis c hh N k : MvPolynomial (Fin d) K) =
      anisotropicMvPolynomial c (fun _ ↦ h) (colexUnrank d N k).val := by
  rw [colexScaledMvBasis_def, coe_colexAnisotropicMvBasis_apply]

/-- Simplex-indexed anisotropic `Module.Basis` of `restrictTotalDegree` ($h_k \neq 0$). -/
def anisotropicMvBasis (c : Fin d → K) {h : Fin d → K} (hh : ∀ k, h k ≠ 0) (N : ℕ) :
    Module.Basis (DegreeLeIndex d N) K (MvPolynomial.restrictTotalDegree (Fin d) K N) :=
  (colexAnisotropicMvBasis c hh N).reindex (colexRankEquiv d N).symm

/-- Defining `Module.Basis.reindex` formula for `MultiIndex.anisotropicMvBasis`. -/
theorem anisotropicMvBasis_def (c : Fin d → K) {h : Fin d → K} (hh : ∀ k, h k ≠ 0) (N : ℕ) :
    anisotropicMvBasis c hh N =
      (colexAnisotropicMvBasis c hh N).reindex (colexRankEquiv d N).symm := rfl

/-- Underlying polynomial of the $\ell$-th vector in `MultiIndex.anisotropicMvBasis`. -/
@[simp, grind =] theorem coe_anisotropicMvBasis_apply (c : Fin d → K) {h : Fin d → K}
    (hh : ∀ k, h k ≠ 0) (N : ℕ) (ℓ : DegreeLeIndex d N) :
    (anisotropicMvBasis c hh N ℓ : MvPolynomial (Fin d) K) = anisotropicMvPolynomial c h ℓ.val := by
  rw [anisotropicMvBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm,
    coe_colexAnisotropicMvBasis_apply, colexRankEquiv_apply, colexUnrank_colexRank]

/-- Simplex-indexed isotropic `Module.Basis` of `restrictTotalDegree` ($h \neq 0$). -/
def scaledMvBasis (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    Module.Basis (DegreeLeIndex d N) K (MvPolynomial.restrictTotalDegree (Fin d) K N) :=
  anisotropicMvBasis c (fun _ ↦ hh) N

/-- Defining formula for `MultiIndex.scaledMvBasis`. -/
theorem scaledMvBasis_def (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    scaledMvBasis c hh N = anisotropicMvBasis c (fun _ ↦ hh) N := rfl

/-- Underlying polynomial of the $\ell$-th vector in `MultiIndex.scaledMvBasis`. -/
@[simp, grind =] theorem coe_scaledMvBasis_apply (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ)
    (ℓ : DegreeLeIndex d N) :
    (scaledMvBasis c hh N ℓ : MvPolynomial (Fin d) K) =
      anisotropicMvPolynomial c (fun _ ↦ h) ℓ.val := by
  rw [scaledMvBasis_def, coe_anisotropicMvBasis_apply]

/-- Divided-power `Module.Basis` of `restrictTotalDegree` over `[CharZero K]` ($h \neq 0$). -/
def taylorMvBasis [CharZero K] (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    Module.Basis (DegreeLeIndex d N) K (MvPolynomial.restrictTotalDegree (Fin d) K N) :=
  (scaledMvBasis c hh N).unitsSMul fun ℓ ↦
    Units.mk0 ((ℓ.val.factorial : K)⁻¹) (inv_ne_zero (cast_factorial_ne_zero ℓ.val))

/-- Defining `Module.Basis.unitsSMul` formula for `MultiIndex.taylorMvBasis`. -/
theorem taylorMvBasis_def [CharZero K] (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    taylorMvBasis c hh N = (scaledMvBasis c hh N).unitsSMul fun ℓ ↦
      Units.mk0 ((ℓ.val.factorial : K)⁻¹) (inv_ne_zero (cast_factorial_ne_zero ℓ.val)) := rfl

/-- Underlying polynomial of the $\ell$-th vector in `MultiIndex.taylorMvBasis`. -/
@[simp, grind =] theorem coe_taylorMvBasis_apply [CharZero K] (c : Fin d → K) {h : K}
    (hh : h ≠ 0) (N : ℕ) (ℓ : DegreeLeIndex d N) :
    (taylorMvBasis c hh N ℓ : MvPolynomial (Fin d) K) = taylorMvPolynomial c h ℓ.val := by
  rw [taylorMvBasis_def, Module.Basis.unitsSMul_apply, Units.smul_def, SetLike.val_smul,
    Units.val_mk0, coe_scaledMvBasis_apply, ← taylorMvPolynomial_def]

end FieldBasis

section InfiniteFieldReproduction

variable {K : Type*} [Field K] {d : ℕ}

private def restrictTotalDegreeEvalLinearMap (N : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin d) K N →ₗ[K] ((Fin d → K) → K) where
  toFun p x := MvPolynomial.eval x p.val
  map_add' p q := funext fun x ↦ map_add (MvPolynomial.eval x) p.val q.val
  map_smul' r p := funext fun x ↦ by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma restrictTotalDegreeEvalLinearMap_injective [Infinite K] (N : ℕ) :
    Function.Injective (restrictTotalDegreeEvalLinearMap (K := K) (d := d) N) :=
  fun _ _ hpq ↦ Subtype.ext (MvPolynomial.funext fun x ↦ congr_fun hpq x)

/-- Over `[Infinite K]` with $h_k \neq 0$, `colexAnisotropicBasis c h N` is linearly independent. -/
theorem linearIndependent_colexAnisotropicBasis [Infinite K] (c : Fin d → K) {h : Fin d → K}
    (hh : ∀ k, h k ≠ 0) (N : ℕ) : LinearIndependent K (colexAnisotropicBasis c h N) := by
  have hcomp : restrictTotalDegreeEvalLinearMap N ∘ (colexAnisotropicMvBasis c hh N) =
      colexAnisotropicBasis c h N := by
    ext k x; simp [restrictTotalDegreeEvalLinearMap, coe_colexAnisotropicMvBasis_apply]
  rw [← hcomp]
  exact (colexAnisotropicMvBasis c hh N).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (restrictTotalDegreeEvalLinearMap_injective N))

/-- Over `[Infinite K]` ($h_k \neq 0$), `anisotropicMonomial` on $I_N^d$ is linearly independent. -/
theorem linearIndependent_anisotropicMonomial [Infinite K] (c : Fin d → K) {h : Fin d → K}
    (hh : ∀ k, h k ≠ 0) (N : ℕ) : LinearIndependent K
      (fun (ℓ : DegreeLeIndex d N) (x : Fin d → K) ↦ anisotropicMonomial c h x ℓ.val) := by
  have heq : (fun (ℓ : DegreeLeIndex d N) (x : Fin d → K) ↦ anisotropicMonomial c h x ℓ.val) =
      colexAnisotropicBasis c h N ∘ colexRankEquiv d N := by ext ℓ x; simp
  rw [heq]
  exact (linearIndependent_colexAnisotropicBasis c hh N).comp _ (colexRankEquiv d N).injective

/-- Over `[Infinite K]` with $h \neq 0$, `scaledMonomial` on $I_N^d$ is linearly independent. -/
theorem linearIndependent_scaledMonomial [Infinite K] (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    LinearIndependent K (fun (ℓ : DegreeLeIndex d N) (x : Fin d →
        K) ↦ scaledMonomial c h x ℓ.val) :=
  linearIndependent_anisotropicMonomial c (fun _ ↦ hh) N

/-- Over `[Infinite K]` with $h \neq 0$, `colexScaledBasis c h N` is linearly independent. -/
theorem linearIndependent_colexScaledBasis [Infinite K] (c : Fin d → K) {h : K} (hh : h ≠ 0)
    (N : ℕ) : LinearIndependent K (colexScaledBasis c h N) :=
  linearIndependent_colexAnisotropicBasis c (fun _ ↦ hh) N

/-- Over `[CharZero K]` with $h \neq 0$, `taylorMonomial` on $I_N^d$ is linearly independent. -/
theorem linearIndependent_taylorMonomial [CharZero K] (c : Fin d → K) {h : K} (hh : h ≠ 0) (N : ℕ) :
    LinearIndependent K
      (fun (ℓ : DegreeLeIndex d N) (x : Fin d → K) ↦ taylorMonomial c h x ℓ.val) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hcomp : restrictTotalDegreeEvalLinearMap N ∘ (taylorMvBasis c hh N) =
      fun (ℓ : DegreeLeIndex d N) (x : Fin d → K) ↦ taylorMonomial c h x ℓ.val := by
    ext ℓ x; simp [restrictTotalDegreeEvalLinearMap, coe_taylorMvBasis_apply]
  rw [← hcomp]
  exact (taylorMvBasis c hh N).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (restrictTotalDegreeEvalLinearMap_injective N))

/-- Unique polynomial reproduction in `colexAnisotropicBasis` over `[Infinite K]` ($h_k \neq 0$). -/
theorem existsUnique_colexAnisotropicBasis_coeffs [Infinite K] (c : Fin d → K) {h : Fin d → K}
    (hh : ∀ k, h k ≠ 0) (N : ℕ) (p : MvPolynomial.restrictTotalDegree (Fin d) K N) :
    ∃! u : Fin (Nat.choose (N + d) d) → K, ∀ x : Fin d → K,
      MvPolynomial.eval x p.val =
        ∑ k : Fin (Nat.choose (N + d) d), u k * colexAnisotropicBasis c h N k x := by
  let B := colexAnisotropicMvBasis c hh N
  have heval : ∀ x : Fin d → K, MvPolynomial.eval x p.val =
      ∑ k : Fin (Nat.choose (N + d) d), B.repr p k * colexAnisotropicBasis c h N k x := fun x ↦ by
    have hp := congr_fun (congrArg (restrictTotalDegreeEvalLinearMap N) (B.sum_repr p).symm) x
    rw [map_sum, Finset.sum_apply] at hp
    exact hp.trans (sum_congr rfl fun k _ ↦ by
      simp [B, restrictTotalDegreeEvalLinearMap, coe_colexAnisotropicMvBasis_apply])
  refine ⟨B.repr p, heval, fun u hu ↦ ?_⟩
  have hzero : ∑ k : Fin (Nat.choose (N + d) d),
      (u k - B.repr p k) • colexAnisotropicBasis c h N k = 0 := by
    ext x; rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, sum_sub_distrib,
      ← hu x, ← heval x, sub_self]
  ext k
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_colexAnisotropicBasis c hh N) _ hzero k)

/-- Unique polynomial reproduction in `colexScaledBasis` over `[Infinite K]` ($h \neq 0$). -/
theorem existsUnique_colexScaledBasis_coeffs [Infinite K] (c : Fin d → K) {h : K} (hh : h ≠ 0)
    (N : ℕ) (p : MvPolynomial.restrictTotalDegree (Fin d) K N) :
    ∃! u : Fin (Nat.choose (N + d) d) → K, ∀ x : Fin d → K,
      MvPolynomial.eval x p.val =
        ∑ k : Fin (Nat.choose (N + d) d), u k * colexScaledBasis c h N k x :=
  existsUnique_colexAnisotropicBasis_coeffs c (fun _ ↦ hh) N p

/-- Non-vacuity witness on `Fin 2 → ℚ` for `colexScaledBasis` reproduction of $X_0 + X_1$. -/
theorem exists_fin_two_rat_colexScaledBasis_reproduction :
    LinearIndependent ℚ (colexScaledBasis (![1, 2] : Fin 2 → ℚ) (2 : ℚ) 1) ∧
    ∃ p : MvPolynomial.restrictTotalDegree (Fin 2) ℚ 1, p.val ≠ 0 ∧
      ∃! u : Fin (Nat.choose (1 + 2) 2) → ℚ, ∀ x : Fin 2 → ℚ,
        MvPolynomial.eval x p.val =
          ∑ k : Fin (Nat.choose (1 + 2) 2), u k * colexScaledBasis (![1, 2]) 2 1 k x := by
  have hh : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨linearIndependent_colexScaledBasis (![1, 2]) hh 1, ?_⟩
  have hmem : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℚ 1 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <|
      (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X])
  refine ⟨⟨MvPolynomial.X 0 + MvPolynomial.X 1, hmem⟩, fun h0 ↦ ?_,
    existsUnique_colexScaledBasis_coeffs (![1, 2]) hh 1 _⟩
  have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
  norm_num at hev

end InfiniteFieldReproduction

end PolynomialBasisAndReproduction

end MultiIndex
