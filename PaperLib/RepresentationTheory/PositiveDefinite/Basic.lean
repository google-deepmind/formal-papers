module

public import PaperLib.RepresentationTheory.PositiveDefinite.Defs

import Mathlib.Analysis.Matrix.Order

/-!
# Krein's Inequality, Schur Product Theorem, and Positive-Type Domination

This module develops Krein's increment inequality and multiplicative kernel rigidity for functions
of positive type on groups, Bessel pairwise-orthogonal vanishing, the Hadamard–Schur pointwise
product theorem and pointwise powers, convex-cone and subgroup-extension closure properties, the
partial-order structure of positive-type domination $\psi \ll \varphi$, and concrete non-constant
Dirac witnesses and normalized Hermitian counterexamples on $\mathbb{Z}$ and
$\mathbb{Z}/3\mathbb{Z}$.

## Main declarations

* `Group.IsPositiveType.krein_ineq`: Krein's inequality
  $\|\varphi(x) - \varphi(y)\|^2 \le
    2\,\mathrm{Re}\,\varphi(1)(\mathrm{Re}\,\varphi(1) - \mathrm{Re}\,\varphi(x^{-1} y))$.
* `Group.IsPositiveType.eq_zero_of_pairwise_orthog`: Bessel pairwise-orthogonal vanishing for
  sequences along which $\varphi(x_m^{-1} x_n) = 0$ ($n \ne m$) and
  $\|\varphi(x_n)\| = \|\varphi(x_0)\|$.
* `Group.posTypeMatrix_mul`, `Group.IsPositiveType.mul`, `Group.IsPositiveType.pow`: Hadamard–Schur
  product theorem for pointwise products $\varphi_1 \cdot \varphi_2$ and pointwise powers
  $\varphi^k$.
* `Group.IsPositiveType.trivialExtension`, `Subgroup.isPositiveType_trivialExtension_iff`,
  `Group.IsPositiveType.diracIndicator`: positive definiteness of trivial extensions from subgroups
  and of the Dirac indicator.
* `Group.IsPositiveTypeDominated.antisymm`, `Group.IsPositiveTypeDominated.re_one_eq_iff`:
  partial-order antisymmetry and identity-equality rigidity of positive-type domination.
* `Group.altSignZMod3`, `Group.not_isPositiveType_altSignZMod3`: normalized Hermitian bounded
  counterexample on $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ failing positive
  definiteness.

## Source correspondence

* Section (`sec:krein_schur_domination`): module scope covering Krein's inequality, Schur products,
  cone closure, subgroup extensions, domination order, and witnesses.
* Theorem (`thm:krein_inequality`): `Group.IsPositiveType.three_point_quad_nonneg`,
  `Group.IsPositiveType.krein_ineq`, `Group.IsPositiveType.krein_ineq_of_map_one`,
  `Group.IsPositiveType.map_eq_of_re_inv_mul_eq_re_one`,
  `Group.IsPositiveType.map_mul_right_of_map_eq_one`,
  `Group.IsPositiveType.map_mul_left_of_map_eq_one`,
  `Group.IsPositiveType.norm_mul_sub_sq_le`.
* Lemma (`lem:positive_type_pairwise_orthog`): `Group.IsPositiveType.eq_zero_of_pairwise_orthog`.
* Theorem (`thm:positive_type_matrix_and_schur`): `Group.posTypeMatrix_mul`,
  `Group.IsPositiveType.mul`, `Group.IsPositiveType.const_one`, `Group.IsPositiveType.one`,
  `Group.IsPositiveType.pow`.
* Proposition (`prop:positive_type_cone_and_extensions`): `Group.IsPositiveType.zero`,
  `Group.IsPositiveType.add`, `Group.IsPositiveType.sum`,
  `Group.IsPositiveType.smul_of_nonneg`, `Group.IsPositiveType.const_of_nonneg`,
  `Group.IsPositiveType.conj`, `Group.IsPositiveType.inv_comp`,
  `Group.IsPositiveType.comp_monoidHom`, `Group.IsPositiveType.restrict_subgroup`,
  `Group.IsPositiveType.trivialExtension`, `Group.IsPositiveType.diracIndicator`,
  `Group.isPositiveType_comp_of_surjective`, `Group.isPositiveType_comp_mulEquiv_iff`,
  `Subgroup.isPositiveType_trivialExtension_iff`.
* Proposition (`prop:positive_type_domination_order`): `Group.isPositiveTypeDominated_zero_iff`,
  `Group.IsPositiveTypeDominated.zero_right`, `Group.IsPositiveTypeDominated.refl`,
  `Group.IsPositiveTypeDominated.trans`, `Group.IsPositiveTypeDominated.re_one_le`,
  `Group.IsPositiveTypeDominated.eq_of_re_one_eq`,
  `Group.IsPositiveTypeDominated.re_one_eq_iff`, `Group.IsPositiveTypeDominated.antisymm`,
  `Group.IsPositiveTypeDominated.add`, `Group.IsPositiveTypeDominated.smul_of_nonneg`,
  `Group.IsPositiveTypeDominated.smul_self`, `Group.IsPositiveTypeDominated.conj`,
  `Group.IsPositiveTypeDominated.comp_monoidHom`,
  `Group.IsPositiveTypeDominated.trivialExtension`.
* Proposition (`prop:positive_type_witnesses`): `Group.exists_diracIndicator_mulInt_ne_one`,
  `Group.exists_nontrivial_isPositiveType`, `Group.exists_nontrivial_isPositiveTypeDominated`,
  `Group.altSignZMod3`, `Group.altSignZMod3_def`, `Group.altSignZMod3_one`,
  `Group.altSignZMod3_of_ne_one`, `Group.altSignZMod3_inv`,
  `Group.norm_altSignZMod3_le_one`, `Group.not_isPositiveType_altSignZMod3`.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Group

namespace IsPositiveType

section KreinAndOrthogonal

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}

/-- Three-point real quadratic inequality for a function $\varphi : \Gamma \to \mathbb{C}$ of
positive type evaluated at $(1, x, y)$ with weights $(t, \overline{z}, -\overline{z})$, where
$z = \varphi(x) - \varphi(y)$. -/
lemma three_point_quad_nonneg (hφ : IsPositiveType φ) (x y : Γ) (t : ℝ) :
    0 ≤ t ^ 2 * (φ 1).re + 2 * t * Complex.normSq (φ x - φ y) +
      2 * Complex.normSq (φ x - φ y) * ((φ 1).re - (φ (x⁻¹ * y)).re) := by
  set z : ℂ := φ x - φ y
  have h := ((isPositiveType_iff φ).mp hφ 3 ![1, x, y] ![(t : ℂ), star z, -star z]).2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    inv_mul_cancel, inv_one, one_mul, mul_one] at h
  have hsym_xy : φ (y⁻¹ * x) = star (φ (x⁻¹ * y)) := by
    rw [← hφ.map_inv_eq_star (x⁻¹ * y), mul_inv_rev, inv_inv]
  rw [hφ.map_inv_eq_star x, hφ.map_inv_eq_star y, hsym_xy] at h
  have h_re : ((t : ℂ) * star (t : ℂ) * φ 1 + (t : ℂ) * star (star z) * star (φ x) +
      (t : ℂ) * star (-star z) * star (φ y) +
      (star z * star (t : ℂ) * φ x + star z * star (star z) * φ 1 +
        star z * star (-star z) * star (φ (x⁻¹ * y))) +
      (-star z * star (t : ℂ) * φ y + -star z * star (star z) * φ (x⁻¹ * y) +
        -star z * star (-star z) * φ 1)).re =
      t ^ 2 * (φ 1).re + 2 * t * Complex.normSq z +
        2 * Complex.normSq z * ((φ 1).re - (φ (x⁻¹ * y)).re) := by
    simp only [Complex.normSq_apply, z, Complex.star_def, Complex.add_re, Complex.sub_re,
      Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, hφ.im_one_eq_zero]
    ring
  linarith

/-- **Krein's inequality**: for any function $\varphi : \Gamma \to \mathbb{C}$ of positive type on
a group $\Gamma$ and any $x, y \in \Gamma$,
$\|\varphi(x) - \varphi(y)\|^2 \le
  2\,\mathrm{Re}\,\varphi(1)(\mathrm{Re}\,\varphi(1) - \mathrm{Re}\,\varphi(x^{-1} y))$. -/
theorem krein_ineq (hφ : IsPositiveType φ) (x y : Γ) :
    ‖φ x - φ y‖ ^ 2 ≤ 2 * (φ 1).re * ((φ 1).re - (φ (x⁻¹ * y)).re) := by
  rw [← Complex.normSq_eq_norm_sq]
  set B : ℝ := Complex.normSq (φ x - φ y)
  by_cases hB : B = 0
  · rw [hB]
    nlinarith [hφ.zero_le_re_one, hφ.re_le_re_one (x⁻¹ * y)]
  · have hB_pos : 0 < B := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hB)
    by_cases h0 : (φ 1).re = 0
    · have hzero : φ = 0 := hφ.eq_zero_of_re_one_eq_zero h0
      simp [B, hzero] at hB
    · have hq := hφ.three_point_quad_nonneg x y (-B / (φ 1).re)
      have hq' : 0 ≤ (φ 1).re * (
          (-B / (φ 1).re) ^ 2 * (φ 1).re + 2 * (-B / (φ 1).re) * B +
          2 * B * ((φ 1).re - (φ (x⁻¹ * y)).re)) := mul_nonneg hφ.zero_le_re_one hq
      have h_id : (φ 1).re * (
          (-B / (φ 1).re) ^ 2 * (φ 1).re + 2 * (-B / (φ 1).re) * B +
          2 * B * ((φ 1).re - (φ (x⁻¹ * y)).re)) =
          B * (2 * (φ 1).re * ((φ 1).re - (φ (x⁻¹ * y)).re) - B) := by
        field_simp
        ring
      rw [h_id] at hq'
      nlinarith

/-- Normalized Krein inequality: if $\varphi : \Gamma \to \mathbb{C}$ is of positive type with
$\varphi(1) = 1$, then $\|\varphi(x) - \varphi(y)\|^2 \le 2(1 - \mathrm{Re}\,\varphi(x^{-1} y))$
for all $x, y \in \Gamma$. -/
lemma krein_ineq_of_map_one (hφ : IsPositiveType φ) (h1 : φ 1 = 1) (x y : Γ) :
    ‖φ x - φ y‖ ^ 2 ≤ 2 * (1 - (φ (x⁻¹ * y)).re) := by
  simpa [h1] using hφ.krein_ineq x y

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type and
$\mathrm{Re}\,\varphi(x^{-1} y) = \mathrm{Re}\,\varphi(1)$, then $\varphi(x) = \varphi(y)$. -/
lemma map_eq_of_re_inv_mul_eq_re_one (hφ : IsPositiveType φ) {x y : Γ}
    (h : (φ (x⁻¹ * y)).re = (φ 1).re) :
    φ x = φ y := by
  have hk := hφ.krein_ineq x y
  rw [h, sub_self, mul_zero] at hk
  have hle : ‖φ x - φ y‖ ≤ 0 := by nlinarith [norm_nonneg (φ x - φ y)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Right translation invariance along elements attaining $\varphi(1)$: if
$\varphi : \Gamma \to \mathbb{C}$ is of positive type and $\varphi(k) = \varphi(1)$, then
$\varphi(\gamma k) = \varphi(\gamma)$ for every $\gamma \in \Gamma$. -/
lemma map_mul_right_of_map_eq_one (hφ : IsPositiveType φ) {k : Γ} (hk : φ k = φ 1) (γ : Γ) :
    φ (γ * k) = φ γ := by
  symm
  apply hφ.map_eq_of_re_inv_mul_eq_re_one
  rw [inv_mul_cancel_left, hk]

/-- Left translation invariance along elements attaining $\varphi(1)$: if
$\varphi : \Gamma \to \mathbb{C}$ is of positive type and $\varphi(k) = \varphi(1)$, then
$\varphi(k \gamma) = \varphi(\gamma)$ for every $\gamma \in \Gamma$. -/
lemma map_mul_left_of_map_eq_one (hφ : IsPositiveType φ) {k : Γ} (hk : φ k = φ 1) (γ : Γ) :
    φ (k * γ) = φ γ := by
  have hk_inv : φ k⁻¹ = φ 1 := by
    rw [hφ.map_inv_eq_star, hk, ← hφ.coe_re_one, Complex.star_def, Complex.conj_ofReal]
  calc
    φ (k * γ) = star (φ (k * γ)⁻¹) := by rw [hφ.map_inv_eq_star, star_star]
    _ = star (φ (γ⁻¹ * k⁻¹)) := by rw [mul_inv_rev]
    _ = star (φ γ⁻¹) := by rw [hφ.map_mul_right_of_map_eq_one hk_inv]
    _ = φ γ := by rw [hφ.map_inv_eq_star, star_star]

/-- Three-point Cauchy–Schwarz multiplicative defect bound for a normalized function of positive
type: $\|\varphi(y x) - \varphi(x)\varphi(y)\|^2 \le 1 - \|\varphi(x)\|^2$. -/
lemma norm_mul_sub_sq_le (hφ : IsPositiveType φ) (h1 : φ 1 = 1) (x y : Γ) :
    ‖φ (y * x) - φ x * φ y‖ ^ 2 ≤ 1 - ‖φ x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  set w : ℂ := φ (y * x) - φ x * φ y
  set B : ℝ := Complex.normSq w
  have h := ((isPositiveType_iff φ).mp hφ 3 ![1, x, y⁻¹] ![-φ x * star w, star w, -(B : ℂ)]).2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    inv_mul_cancel, mul_inv_cancel, inv_one, inv_inv, one_mul, mul_one, h1] at h
  have hsym_yx : φ (x⁻¹ * y⁻¹) = star (φ (y * x)) := by
    rw [← mul_inv_rev, hφ.map_inv_eq_star (y * x)]
  rw [hφ.map_inv_eq_star x, hφ.map_inv_eq_star y, hsym_yx] at h
  have h_re : ((-φ x * star w * star (-φ x * star w) +
      -φ x * star w * star (star w) * star (φ x) +
      -φ x * star w * star (-(B : ℂ)) * φ y) +
      (star w * star (-φ x * star w) * φ x +
        star w * star (star w) +
        star w * star (-(B : ℂ)) * φ (y * x)) +
      (-(B : ℂ) * star (-φ x * star w) * star (φ y) +
        -(B : ℂ) * star (star w) * star (φ (y * x)) +
        -(B : ℂ) * star (-(B : ℂ)))).re =
      B * (1 - Complex.normSq (φ x) - B) := by
    simp only [B, w, Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.sub_re,
      Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.neg_im]
    ring
  rw [h_re] at h
  by_cases hB : B = 0
  · rw [hB]
    have hle := hφ.norm_sq_le_re_one_sq x
    rw [← Complex.normSq_eq_norm_sq, h1, Complex.one_re, one_pow] at hle
    linarith
  · have hB_pos : 0 < B := lt_of_le_of_ne (Complex.normSq_nonneg w) (Ne.symm hB)
    nlinarith

/-- **Bessel pairwise-orthogonal vanishing for functions of positive type**: if
$\varphi : \Gamma \to \mathbb{C}$ is of positive type on a group $\Gamma$ and
$(x_n)_{n \in \mathbb{N}}$ is a sequence in $\Gamma$ satisfying $\varphi(x_m^{-1} x_n) = 0$ for
all $n \ne m$ and $\|\varphi(x_n)\| = \|\varphi(x_0)\|$ for all $n \in \mathbb{N}$, then
$\varphi(x_0) = 0$. -/
theorem eq_zero_of_pairwise_orthog (hφ : IsPositiveType φ) (x : ℕ → Γ)
    (horth : ∀ n m : ℕ, n ≠ m → φ ((x m)⁻¹ * x n) = 0)
    (hnorm : ∀ n : ℕ, ‖φ (x n)‖ = ‖φ (x 0)‖) :
    φ (x 0) = 0 := by
  by_cases h0 : (φ 1).re = 0
  · rw [hφ.eq_zero_of_re_one_eq_zero h0]
    rfl
  · set r : ℝ := (φ 1).re
    have hr_pos : 0 < r := lt_of_le_of_ne hφ.zero_le_re_one (Ne.symm h0)
    have hφ1 : φ 1 = (r : ℂ) := hφ.coe_re_one.symm
    set M : ℝ := Complex.normSq (φ (x 0))
    have hM_eq (n : ℕ) : Complex.normSq (φ (x n)) = M := by
      rw [Complex.normSq_eq_norm_sq, hnorm n, ← Complex.normSq_eq_norm_sq]
    have hbound (N : ℕ) : (N : ℝ) * M ≤ r ^ 2 := by
      let g : Fin (N + 1) → Γ := Fin.cases 1 (fun k ↦ x k.val)
      let c : Fin (N + 1) → ℂ := Fin.cases (-(N : ℝ) * M / r : ℝ) (fun k ↦ star (φ (x k.val)))
      have hq := ((isPositiveType_iff φ).mp hφ (N + 1) g c).2
      have h_inner_zero :
          (∑ j : Fin (N + 1), c 0 * star (c j) * φ ((g j)⁻¹ * g 0)) = 0 := by
        rw [Fin.sum_univ_succ]
        have h00 : c 0 * star (c 0) * φ ((g 0)⁻¹ * g 0) = (((N : ℝ) * M) ^ 2 / r : ℝ) := by
          simp only [c, g, Fin.cases_zero, inv_one, one_mul, hφ1, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1
          field_simp
        have h0k (k : Fin N) :
            c 0 * star (c k.succ) * φ ((g k.succ)⁻¹ * g 0) = (-(N : ℝ) * M ^ 2 / r : ℝ) := by
          simp only [c, g, Fin.cases_zero, Fin.cases_succ, mul_one, hφ.map_inv_eq_star, star_star]
          rw [mul_assoc, Complex.star_def, Complex.mul_conj, hM_eq k.val, ← Complex.ofReal_mul]
          congr 1
          ring
        rw [h00, Finset.sum_congr rfl fun k _ ↦ h0k k, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          ← Complex.ofReal_zero]
        congr 1
        ring
      have h_inner_succ (i : Fin N) :
          (∑ j : Fin (N + 1), c i.succ * star (c j) * φ ((g j)⁻¹ * g i.succ)) =
            (-(N : ℝ) * M ^ 2 / r + M * r : ℝ) := by
        rw [Fin.sum_univ_succ]
        have hi0 :
            c i.succ * star (c 0) * φ ((g 0)⁻¹ * g i.succ) = (-(N : ℝ) * M ^ 2 / r : ℝ) := by
          simp only [c, g, Fin.cases_zero, Fin.cases_succ, inv_one, one_mul, Complex.star_def,
            Complex.conj_ofReal]
          have hmul :
              (starRingEnd ℂ) (φ (x i.val)) * ((-(N : ℝ) * M / r : ℝ) : ℂ) * φ (x i.val) =
                ((-(N : ℝ) * M / r : ℝ) : ℂ) * (φ (x i.val) * (starRingEnd ℂ) (φ (x i.val))) := by
            ring
          rw [hmul, Complex.mul_conj, hM_eq i.val, ← Complex.ofReal_mul]
          congr 1
          ring
        have hsum_diag :
            (∑ k : Fin N, c i.succ * star (c k.succ) * φ ((g k.succ)⁻¹ * g i.succ)) =
              (M * r : ℝ) := by
          rw [Finset.sum_eq_single i]
          · simp only [c, g, Fin.cases_succ, inv_mul_cancel, star_star, hφ1]
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hM_eq i.val,
              ← Complex.ofReal_mul]
          · intro k _ hki
            have hne : i.val ≠ k.val := Fin.val_ne_of_ne hki.symm
            simp only [g, Fin.cases_succ, horth i.val k.val hne, mul_zero]
          · intro hi_abs
            exact absurd (Finset.mem_univ i) hi_abs
        rw [hi0, hsum_diag, ← Complex.ofReal_add]
      have h_total :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * star (c j) * φ ((g j)⁻¹ * g i)).re =
            (N : ℝ) * M * (r - (N : ℝ) * M / r) := by
        rw [Fin.sum_univ_succ, h_inner_zero, zero_add,
          Finset.sum_congr rfl fun i _ ↦ h_inner_succ i, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [h_total] at hq
      by_cases hNM : (N : ℝ) * M = 0
      · rw [hNM]
        exact sq_nonneg r
      · have hNM_pos : 0 < (N : ℝ) * M :=
          lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg N) (Complex.normSq_nonneg _)) (Ne.symm hNM)
        have hsub : 0 ≤ r - (N : ℝ) * M / r := nonneg_of_mul_nonneg_right hq hNM_pos
        have hmul_r : 0 ≤ r * (r - (N : ℝ) * M / r) := mul_nonneg hr_pos.le hsub
        have hr_id : r * (r - (N : ℝ) * M / r) = r ^ 2 - (N : ℝ) * M := by
          field_simp
        linarith
    by_contra hne
    have hM_pos : 0 < M := Complex.normSq_pos.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (r ^ 2 / M)
    have hgt : r ^ 2 < (N : ℝ) * M := (div_lt_iff₀ hM_pos).mp hN
    linarith [hbound N]

end KreinAndOrthogonal

end IsPositiveType

section SchurAndExtensions

variable {Γ Λ : Type*} [Group Γ] [Group Λ]

/-- The Toeplitz–Gram matrix of a pointwise product $\varphi_1 \cdot \varphi_2$ equals the
Hadamard (entrywise) product of the Toeplitz–Gram matrices of $\varphi_1$ and $\varphi_2$. -/
lemma posTypeMatrix_mul {ι : Type*} (φ₁ φ₂ : Γ → ℂ) (g : ι → Γ) :
    posTypeMatrix (φ₁ * φ₂) g = posTypeMatrix φ₁ g ⊙ posTypeMatrix φ₂ g := by
  ext i j
  simp only [posTypeMatrix_apply, Pi.mul_apply, Matrix.hadamard_apply]

/-- Left-coset equivalence fiber $\{m \in \mathrm{Fin}\,n \mid g_m^{-1} g_i \in H\}$ of an index
$i \in \mathrm{Fin}\,n$ along $g : \mathrm{Fin}\,n \to \Gamma$. -/
private noncomputable def cosetFiber {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun m : Fin n ↦ (g m)⁻¹ * g i ∈ H

private lemma mem_cosetFiber {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ) (i m : Fin n) :
    m ∈ cosetFiber H g i ↔ (g m)⁻¹ * g i ∈ H := by
  classical
  simp [cosetFiber]

/-- Subgroup translate $g_k^{-1} g_i \in H$ when $g_k^{-1} g_i \in H$, defaulting to $1 \in H$
outside the coset fiber. -/
private noncomputable def cosetTranslate {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ)
    (k i : Fin n) : H := by
  classical
  exact if h : (g k)⁻¹ * g i ∈ H then ⟨(g k)⁻¹ * g i, h⟩ else 1

private lemma cosetTranslate_of_mem {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ)
    {k i : Fin n} (h : (g k)⁻¹ * g i ∈ H) :
    cosetTranslate H g k i = ⟨(g k)⁻¹ * g i, h⟩ := by
  classical
  simp only [cosetTranslate, h, ↓reduceDIte]

/-- Restriction of scalar weights $c : \mathrm{Fin}\,n \to \mathbb{C}$ to a given coset fiber
$S \subseteq \mathrm{Fin}\,n$. -/
private noncomputable def cosetWeight {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ)
    (c : Fin n → ℂ) (S : Finset (Fin n)) (i : Fin n) : ℂ := by
  classical
  exact if cosetFiber H g i = S then c i else 0

private lemma cosetWeight_of_eq {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ)
    (c : Fin n → ℂ) {S : Finset (Fin n)} {i : Fin n} (h : cosetFiber H g i = S) :
    cosetWeight H g c S i = c i := by
  classical
  simp only [cosetWeight, h, ↓reduceIte]

private lemma cosetWeight_of_ne {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ)
    (c : Fin n → ℂ) {S : Finset (Fin n)} {i : Fin n} (h : cosetFiber H g i ≠ S) :
    cosetWeight H g c S i = 0 := by
  classical
  simp only [cosetWeight, h, ↓reduceIte]

private lemma cosetFiber_eq_iff {n : ℕ} (H : Subgroup Γ) (g : Fin n → Γ) (i j : Fin n) :
    cosetFiber H g i = cosetFiber H g j ↔ (g j)⁻¹ * g i ∈ H := by
  constructor
  · intro hij
    have hj : j ∈ cosetFiber H g i := hij ▸ (mem_cosetFiber H g j j).mpr (by simp [H.one_mem])
    exact (mem_cosetFiber H g i j).mp hj
  · intro hij
    ext m
    simp only [mem_cosetFiber]
    have h_mul : (g m)⁻¹ * g i = ((g m)⁻¹ * g j) * ((g j)⁻¹ * g i) := by group
    rw [h_mul, H.mul_mem_cancel_right hij]

private lemma sum_cosetFiber_trivialExtension {n : ℕ} (H : Subgroup Γ)
    (ψ : H → ℂ) (g : Fin n → Γ) (c : Fin n → ℂ) (k : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n,
      cosetWeight H g c (cosetFiber H g k) i *
        star (cosetWeight H g c (cosetFiber H g k) j) *
        H.trivialExtension ψ ((g j)⁻¹ * g i)) =
    ∑ i : Fin n, ∑ j : Fin n,
      cosetWeight H g c (cosetFiber H g k) i *
        star (cosetWeight H g c (cosetFiber H g k) j) *
        ψ ((cosetTranslate H g k j)⁻¹ * cosetTranslate H g k i) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : cosetFiber H g i = cosetFiber H g k
  · by_cases hj : cosetFiber H g j = cosetFiber H g k
    · have hik : (g k)⁻¹ * g i ∈ H := (cosetFiber_eq_iff H g i k).mp hi
      have hjk : (g k)⁻¹ * g j ∈ H := (cosetFiber_eq_iff H g j k).mp hj
      have hji : (g j)⁻¹ * g i ∈ H := (cosetFiber_eq_iff H g i j).mp (hi.trans hj.symm)
      have hu : (cosetTranslate H g k j)⁻¹ * cosetTranslate H g k i = ⟨(g j)⁻¹ * g i, hji⟩ := by
        ext
        simp only [cosetTranslate_of_mem H g hik, cosetTranslate_of_mem H g hjk,
          Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [hu, Subgroup.trivialExtension_of_mem H ψ hji]
    · rw [cosetWeight_of_ne H g c hj]
      simp
  · rw [cosetWeight_of_ne H g c hi]
    simp

namespace IsPositiveType

variable {φ φ₁ φ₂ : Γ → ℂ}

/-- **Hadamard–Schur pointwise product theorem**: if $\varphi_1, \varphi_2 : \Gamma \to \mathbb{C}$
are functions of positive type on a group $\Gamma$, then their pointwise product
$\varphi_1 \cdot \varphi_2$ is of positive type on $\Gamma$. -/
theorem mul (hφ₁ : IsPositiveType φ₁) (hφ₂ : IsPositiveType φ₂) :
    IsPositiveType (φ₁ * φ₂) := by
  rw [isPositiveType_iff_posSemidef]
  intro n g
  rw [posTypeMatrix_mul]
  exact (hφ₁.posSemidef_posTypeMatrix g).hadamard (hφ₂.posSemidef_posTypeMatrix g)

/-- The constant function $1$ on a group $\Gamma$ is of positive type. -/
lemma const_one : IsPositiveType (fun _ : Γ ↦ (1 : ℂ)) := by
  rw [isPositiveType_iff]
  intro n g c
  have h_sum : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (1 : ℂ)) =
      (∑ i : Fin n, c i) * star (∑ j : Fin n, c j) := by
    simp only [mul_one, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h_sum, Complex.star_def, Complex.mul_conj]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ Complex.normSq_nonneg _⟩

/-- The multiplicative unit $1 : \Gamma \to \mathbb{C}$ is of positive type. -/
lemma one : IsPositiveType (1 : Γ → ℂ) :=
  const_one

/-- Every natural-number pointwise power $\varphi^k$ ($k \in \mathbb{N}$) of a function
$\varphi : \Gamma \to \mathbb{C}$ of positive type is of positive type. -/
lemma pow (hφ : IsPositiveType φ) : ∀ k : ℕ, IsPositiveType (φ ^ k)
  | 0 => by simpa only [pow_zero] using one
  | k + 1 => by
      rw [pow_succ]
      exact (hφ.pow k).mul hφ

/-- The identically zero function $0 : \Gamma \to \mathbb{C}$ is of positive type. -/
lemma zero : IsPositiveType (0 : Γ → ℂ) := by
  rw [isPositiveType_iff]
  intro n g c
  simp

/-- The sum $\varphi_1 + \varphi_2$ of two functions of positive type on $\Gamma$ is of positive
type. -/
lemma add (hφ₁ : IsPositiveType φ₁) (hφ₂ : IsPositiveType φ₂) :
    IsPositiveType (φ₁ + φ₂) := by
  rw [isPositiveType_iff] at hφ₁ hφ₂ ⊢
  intro n g c
  have h_eq : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (φ₁ + φ₂) ((g j)⁻¹ * g i)) =
      (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ₁ ((g j)⁻¹ * g i)) +
      (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ₂ ((g j)⁻¹ * g i)) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h_eq, Complex.add_im, Complex.add_re, (hφ₁ n g c).1, (hφ₂ n g c).1, add_zero]
  exact ⟨rfl, add_nonneg (hφ₁ n g c).2 (hφ₂ n g c).2⟩

/-- Any finite sum of functions of positive type on $\Gamma$ is of positive type. -/
lemma sum {ι : Type*} (s : Finset ι) {f : ι → Γ → ℂ} (hf : ∀ a ∈ s, IsPositiveType (f a)) :
    IsPositiveType (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Scaling a function of positive type on $\Gamma$ by a nonnegative real scalar $t \ge 0$
preserves positive definiteness. -/
lemma smul_of_nonneg (hφ : IsPositiveType φ) {t : ℝ} (ht : 0 ≤ t) :
    IsPositiveType (t • φ) := by
  rw [isPositiveType_iff] at hφ ⊢
  intro n g c
  have h_eq : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (t • φ) ((g j)⁻¹ * g i)) =
      (t : ℂ) * (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)) := by
    simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_eq, Complex.im_ofReal_mul, Complex.re_ofReal_mul, (hφ n g c).1, mul_zero]
  exact ⟨rfl, mul_nonneg ht (hφ n g c).2⟩

/-- Any nonnegative real constant function $t \ge 0$ on a group $\Gamma$ is of positive type. -/
lemma const_of_nonneg {t : ℝ} (ht : 0 ≤ t) : IsPositiveType (fun _ : Γ ↦ (t : ℂ)) := by
  have h_eq : (fun _ : Γ ↦ (t : ℂ)) = t • (fun _ : Γ ↦ (1 : ℂ)) := by
    ext
    simp [Complex.real_smul]
  rw [h_eq]
  exact const_one.smul_of_nonneg ht

/-- Pointwise complex conjugation of a function of positive type on $\Gamma$ is of positive type. -/
lemma conj (hφ : IsPositiveType φ) : IsPositiveType (fun γ ↦ star (φ γ)) := by
  rw [isPositiveType_iff] at hφ ⊢
  intro n g c
  let c' : Fin n → ℂ := fun k ↦ star (c k)
  let S : ℂ := ∑ i : Fin n, ∑ j : Fin n, c' i * star (c' j) * φ ((g j)⁻¹ * g i)
  have hc : S.im = 0 ∧ 0 ≤ S.re := hφ n g c'
  have h_eq : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * star (φ ((g j)⁻¹ * g i))) =
      star S := by
    simp only [S, c', star_sum, star_mul', star_star]
  rw [h_eq, Complex.star_def, Complex.conj_im, Complex.conj_re, hc.1, neg_zero]
  exact ⟨rfl, hc.2⟩

/-- Precomposing a function of positive type on $\Gamma$ with group inversion yields a function of
positive type. -/
lemma inv_comp (hφ : IsPositiveType φ) : IsPositiveType (fun γ : Γ ↦ φ γ⁻¹) := by
  have h_eq : (fun γ : Γ ↦ φ γ⁻¹) = fun γ : Γ ↦ star (φ γ) := funext hφ.map_inv_eq_star
  rw [h_eq]
  exact hφ.conj

/-- Precomposing a function $\varphi : \Gamma \to \mathbb{C}$ of positive type with a group
homomorphism $f : \Lambda \to \Gamma$ yields a function of positive type on $\Lambda$. -/
lemma comp_monoidHom (hφ : IsPositiveType φ) (f : Λ →* Γ) :
    IsPositiveType (φ ∘ f) := by
  rw [isPositiveType_iff] at hφ ⊢
  intro n g c
  have h_eq : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (φ ∘ f) ((g j)⁻¹ * g i)) =
      ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((f (g j))⁻¹ * f (g i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Function.comp_apply]
  rw [h_eq]
  exact hφ n (f ∘ g) c

/-- Restricting a function of positive type on $\Gamma$ to any subgroup $H \le \Gamma$ yields a
function of positive type on $H$. -/
lemma restrict_subgroup (hφ : IsPositiveType φ) (H : Subgroup Γ) :
    IsPositiveType (fun x : H ↦ φ x) :=
  hφ.comp_monoidHom H.subtype

/-- Extending a function $\psi : H \to \mathbb{C}$ of positive type on a subgroup $H \le \Gamma$
by zero outside $H$ yields a function of positive type on $\Gamma$. -/
theorem trivialExtension (H : Subgroup Γ) {ψ : H → ℂ} (hψ : IsPositiveType ψ) :
    IsPositiveType (H.trivialExtension ψ) := by
  classical
  rw [isPositiveType_iff] at hψ ⊢
  intro n g c
  have h_partition :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * star (c j) * H.trivialExtension ψ ((g j)⁻¹ * g i)) =
      ∑ S ∈ Finset.univ.image (cosetFiber H g),
        ∑ i : Fin n, ∑ j : Fin n,
          cosetWeight H g c S i * star (cosetWeight H g c S j) *
            H.trivialExtension ψ ((g j)⁻¹ * g i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cosetFiber H g)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : cosetFiber H g i = S
    · simp only [hi, ↓reduceIte, cosetWeight_of_eq H g c hi]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : cosetFiber H g j = S
      · rw [cosetWeight_of_eq H g c hj]
      · have hji : (g j)⁻¹ * g i ∉ H := by
          rw [← cosetFiber_eq_iff H g i j, hi]
          exact Ne.symm hj
        rw [cosetWeight_of_ne H g c hj, Subgroup.trivialExtension_of_notMem H ψ hji]
        simp
    · simp only [hi, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [cosetWeight_of_ne H g c hi, zero_mul, zero_mul]
  rw [h_partition, Complex.im_sum, Complex.re_sum]
  exact ⟨Finset.sum_eq_zero fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨k, -, rfl⟩
    rw [sum_cosetFiber_trivialExtension H ψ g c k]
    exact (hψ n (cosetTranslate H g k) (cosetWeight H g c (cosetFiber H g k))).1,
    Finset.sum_nonneg fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨k, -, rfl⟩
    rw [sum_cosetFiber_trivialExtension H ψ g c k]
    exact (hψ n (cosetTranslate H g k) (cosetWeight H g c (cosetFiber H g k))).2⟩

/-- The complex-valued Dirac indicator `Group.diracIndicator` on any group $\Gamma$ is of positive
type. -/
lemma diracIndicator : IsPositiveType (Group.diracIndicator Γ : Γ → ℂ) := by
  rw [diracIndicator_eq_trivialExtension_bot]
  exact IsPositiveType.trivialExtension (⊥ : Subgroup Γ) IsPositiveType.const_one

end IsPositiveType

/-- Along a surjective group homomorphism $f : \Lambda \to \Gamma$, a function
$\varphi : \Gamma \to \mathbb{C}$ pulls back to a function of positive type on $\Lambda$ if and
only if $\varphi$ is of positive type on $\Gamma$. -/
lemma isPositiveType_comp_of_surjective {f : Λ →* Γ} (hf : Function.Surjective f) (φ : Γ → ℂ) :
    IsPositiveType (φ ∘ f) ↔ IsPositiveType φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_monoidHom f⟩
  rw [isPositiveType_iff] at h ⊢
  intro n g c
  choose lift hlift using fun i : Fin n ↦ hf (g i)
  have h_eq : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)) =
      ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (φ ∘ f) ((lift j)⁻¹ * lift i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Function.comp_apply, hlift]
  rw [h_eq]
  exact h n lift c

/-- Precomposition with a group isomorphism $e : \Lambda \simeq_* \Gamma$ preserves and reflects
functions of positive type. -/
lemma isPositiveType_comp_mulEquiv_iff (e : Λ ≃* Γ) (φ : Γ → ℂ) :
    IsPositiveType (φ ∘ e) ↔ IsPositiveType φ :=
  isPositiveType_comp_of_surjective (f := e.toMonoidHom) e.surjective φ

end SchurAndExtensions

end Group

/-- The trivial extension of $\psi : H \to \mathbb{C}$ from a subgroup $H \le \Gamma$ is of
positive type on $\Gamma$ if and only if $\psi$ is of positive type on $H$. -/
lemma Subgroup.isPositiveType_trivialExtension_iff {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) (ψ : H → ℂ) :
    Group.IsPositiveType (H.trivialExtension ψ) ↔ Group.IsPositiveType ψ := by
  refine ⟨fun h ↦ ?_, Group.IsPositiveType.trivialExtension H⟩
  have h_res := h.restrict_subgroup H
  have h_eq : (fun x : H ↦ H.trivialExtension ψ x) = ψ := funext (H.trivialExtension_coe ψ)
  rwa [h_eq] at h_res

namespace Group

section DominationPartialOrder

variable {Γ Λ : Type*} [Group Γ] [Group Λ]

/-- A function $\varphi : \Gamma \to \mathbb{C}$ dominates $0$ in the positive-type order if and
only if $\varphi$ is of positive type. -/
lemma isPositiveTypeDominated_zero_iff (φ : Γ → ℂ) :
    IsPositiveTypeDominated φ 0 ↔ IsPositiveType φ := by
  simp only [isPositiveTypeDominated_iff, sub_zero]

namespace IsPositiveTypeDominated

variable {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ : Γ → ℂ}

/-- Any function $\varphi : \Gamma \to \mathbb{C}$ of positive type dominates $0$. -/
lemma zero_right (hφ : IsPositiveType φ) : IsPositiveTypeDominated φ 0 :=
  (isPositiveTypeDominated_zero_iff φ).mpr hφ

/-- Reflexivity of positive-type domination: $\varphi \ll \varphi$. -/
lemma refl (φ : Γ → ℂ) : IsPositiveTypeDominated φ φ := by
  rw [isPositiveTypeDominated_iff, sub_self]
  exact IsPositiveType.zero

/-- Transitivity of positive-type domination: if $\psi \ll \varphi$ and $\chi \ll \psi$, then
$\chi \ll \varphi$. -/
lemma trans (h₁ : IsPositiveTypeDominated φ ψ) (h₂ : IsPositiveTypeDominated ψ χ) :
    IsPositiveTypeDominated φ χ := by
  rw [isPositiveTypeDominated_iff]
  have h_eq : φ - χ = (φ - ψ) + (ψ - χ) := by abel
  rw [h_eq]
  exact h₁.isPositiveType_sub.add h₂.isPositiveType_sub

/-- If $\psi \ll \varphi$, then $\mathrm{Re}\,\psi(1) \le \mathrm{Re}\,\varphi(1)$. -/
lemma re_one_le (h : IsPositiveTypeDominated φ ψ) : (ψ 1).re ≤ (φ 1).re := by
  have h0 : 0 ≤ ((φ - ψ) 1).re := h.isPositiveType_sub.zero_le_re_one
  simp only [Pi.sub_apply, Complex.sub_re] at h0
  linarith

/-- If $\psi \ll \varphi$ and $\mathrm{Re}\,\varphi(1) = \mathrm{Re}\,\psi(1)$, then
$\varphi = \psi$. -/
lemma eq_of_re_one_eq (h : IsPositiveTypeDominated φ ψ) (hre : (φ 1).re = (ψ 1).re) :
    φ = ψ := by
  have h0 : ((φ - ψ) 1).re = 0 := by
    simp only [Pi.sub_apply, Complex.sub_re, hre, sub_self]
  exact sub_eq_zero.mp (h.isPositiveType_sub.eq_zero_of_re_one_eq_zero h0)

/-- Let $\varphi, \psi : \Gamma \to \mathbb{C}$ satisfy $\psi \ll \varphi$ on a group $\Gamma$.
Then $\mathrm{Re}\,\psi(1) = \mathrm{Re}\,\varphi(1)$ if and only if $\varphi = \psi$. -/
lemma re_one_eq_iff (h : IsPositiveTypeDominated φ ψ) :
    (ψ 1).re = (φ 1).re ↔ φ = ψ :=
  ⟨fun hre ↦ h.eq_of_re_one_eq hre.symm, fun heq ↦ by rw [heq]⟩

/-- Antisymmetry of positive-type domination: if $\psi \ll \varphi$ and $\varphi \ll \psi$, then
$\varphi = \psi$. -/
theorem antisymm (h₁ : IsPositiveTypeDominated φ ψ) (h₂ : IsPositiveTypeDominated ψ φ) :
    φ = ψ :=
  h₁.eq_of_re_one_eq (le_antisymm h₂.re_one_le h₁.re_one_le)

/-- Positive-type domination is preserved under addition. -/
lemma add (h₁ : IsPositiveTypeDominated φ₁ ψ₁) (h₂ : IsPositiveTypeDominated φ₂ ψ₂) :
    IsPositiveTypeDominated (φ₁ + φ₂) (ψ₁ + ψ₂) := by
  rw [isPositiveTypeDominated_iff]
  have h_eq : (φ₁ + φ₂) - (ψ₁ + ψ₂) = (φ₁ - ψ₁) + (φ₂ - ψ₂) := by abel
  rw [h_eq]
  exact h₁.isPositiveType_sub.add h₂.isPositiveType_sub

/-- Positive-type domination is preserved under scaling by a nonnegative real scalar $t \ge 0$. -/
lemma smul_of_nonneg (h : IsPositiveTypeDominated φ ψ) {t : ℝ} (ht : 0 ≤ t) :
    IsPositiveTypeDominated (t • φ) (t • ψ) := by
  rw [isPositiveTypeDominated_iff, ← smul_sub]
  exact h.isPositiveType_sub.smul_of_nonneg ht

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type and $t \le 1$, then
$t \varphi \ll \varphi$. -/
lemma smul_self (hφ : IsPositiveType φ) {t : ℝ} (ht : t ≤ 1) :
    IsPositiveTypeDominated φ (t • φ) := by
  rw [isPositiveTypeDominated_iff]
  have h_eq : φ - t • φ = (1 - t) • φ := by
    rw [sub_smul, one_smul]
  rw [h_eq]
  exact hφ.smul_of_nonneg (sub_nonneg.mpr ht)

/-- Positive-type domination is preserved under pointwise complex conjugation. -/
lemma conj (h : IsPositiveTypeDominated φ ψ) :
    IsPositiveTypeDominated (fun γ ↦ star (φ γ)) (fun γ ↦ star (ψ γ)) := by
  rw [isPositiveTypeDominated_iff]
  simpa only [Pi.sub_def, star_sub] using h.isPositiveType_sub.conj

/-- Positive-type domination is preserved under precomposition with a group homomorphism. -/
lemma comp_monoidHom (h : IsPositiveTypeDominated φ ψ) (f : Λ →* Γ) :
    IsPositiveTypeDominated (φ ∘ f) (ψ ∘ f) := by
  rw [isPositiveTypeDominated_iff]
  exact h.isPositiveType_sub.comp_monoidHom f

/-- Positive-type domination is preserved under trivial extension from a subgroup $H \le \Gamma$. -/
lemma trivialExtension (H : Subgroup Γ) {φH ψH : H → ℂ}
    (h : IsPositiveTypeDominated φH ψH) :
    IsPositiveTypeDominated (H.trivialExtension φH) (H.trivialExtension ψH) := by
  rw [isPositiveTypeDominated_iff, ← Subgroup.trivialExtension_sub]
  exact IsPositiveType.trivialExtension H h.isPositiveType_sub

end IsPositiveTypeDominated

end DominationPartialOrder

section ConcreteWitnesses

/-- On the nontrivial group $\mathrm{Multiplicative}\,\mathbb{Z}$, the Dirac indicator is not
constant. -/
lemma exists_diracIndicator_mulInt_ne_one :
    ∃ γ : Multiplicative ℤ,
      (diracIndicator (Multiplicative ℤ) γ : ℂ) ≠ diracIndicator (Multiplicative ℤ) 1 := by
  refine ⟨Multiplicative.ofAdd 1, ?_⟩
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by
    intro h
    have h0 : (1 : ℤ) = 0 := Multiplicative.toAdd.injective h
    omega
  rw [diracIndicator_of_ne_one hne, diracIndicator_one]
  exact zero_ne_one

/-- Concrete non-vacuity witness: there exists a nontrivial group carrying a non-constant function
of positive type. -/
lemma exists_nontrivial_isPositiveType :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (φ : Γ → ℂ),
      IsPositiveType φ ∧ ∃ γ, φ γ ≠ φ 1 :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance,
    diracIndicator (Multiplicative ℤ), IsPositiveType.diracIndicator,
    exists_diracIndicator_mulInt_ne_one⟩

/-- Concrete non-vacuity witness for positive-type domination on a nontrivial group. -/
lemma exists_nontrivial_isPositiveTypeDominated :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (φ ψ : Γ → ℂ),
      φ ≠ ψ ∧ IsPositiveTypeDominated φ ψ :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance,
    (fun _ ↦ 1) + diracIndicator (Multiplicative ℤ), diracIndicator (Multiplicative ℤ),
    fun h ↦ one_ne_zero (add_eq_right.mp (congrFun h 1)), by
    rw [isPositiveTypeDominated_iff, add_sub_cancel_right]
    exact IsPositiveType.const_one⟩

/-- Normalized Hermitian-symmetric bounded test function on the cyclic group
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ equal to $1$ at $1$ and $-1$ elsewhere. -/
def altSignZMod3 (g : Multiplicative (ZMod 3)) : ℂ :=
  if g = 1 then 1 else -1

/-- Definitional unfolding of `Group.altSignZMod3`. -/
lemma altSignZMod3_def (g : Multiplicative (ZMod 3)) :
    altSignZMod3 g = if g = 1 then 1 else -1 :=
  rfl

@[simp, grind =]
lemma altSignZMod3_one : altSignZMod3 1 = 1 :=
  rfl

@[simp]
lemma altSignZMod3_of_ne_one {g : Multiplicative (ZMod 3)} (hg : g ≠ 1) :
    altSignZMod3 g = -1 := by
  simp only [altSignZMod3, hg, ↓reduceIte]

/-- Hermitian symmetry of `Group.altSignZMod3` under inversion. -/
lemma altSignZMod3_inv (g : Multiplicative (ZMod 3)) :
    altSignZMod3 g⁻¹ = star (altSignZMod3 g) := by
  by_cases hg : g = 1 <;> simp [hg, inv_eq_one]

/-- Pointwise norm bound `‖altSignZMod3 g‖ ≤ 1`. -/
lemma norm_altSignZMod3_le_one (g : Multiplicative (ZMod 3)) :
    ‖altSignZMod3 g‖ ≤ 1 := by
  by_cases hg : g = 1 <;> simp [hg]

/-- Although `Group.altSignZMod3` satisfies $\eta(1) = 1$, $\eta(g^{-1}) = \overline{\eta(g)}$, and
$\|\eta(g)\| \le 1$ on $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, it is not of positive
type. -/
lemma not_isPositiveType_altSignZMod3 : ¬ IsPositiveType altSignZMod3 := by
  intro h
  let g : Fin 3 → Multiplicative (ZMod 3) :=
    ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2]
  have hre := ((isPositiveType_iff altSignZMod3).mp h 3 g (fun _ ↦ 1)).2
  have h01 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ * Multiplicative.ofAdd 0 ≠ 1 := by decide
  have h02 : (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ * Multiplicative.ofAdd 0 ≠ 1 := by decide
  have h10 : (Multiplicative.ofAdd (0 : ZMod 3))⁻¹ * Multiplicative.ofAdd 1 ≠ 1 := by decide
  have h12 : (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ * Multiplicative.ofAdd 1 ≠ 1 := by decide
  have h20 : (Multiplicative.ofAdd (0 : ZMod 3))⁻¹ * Multiplicative.ofAdd 2 ≠ 1 := by decide
  have h21 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ * Multiplicative.ofAdd 2 ≠ 1 := by decide
  simp only [Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inv_mul_cancel, star_one, one_mul,
    altSignZMod3_one, altSignZMod3_of_ne_one h01, altSignZMod3_of_ne_one h02,
    altSignZMod3_of_ne_one h10, altSignZMod3_of_ne_one h12, altSignZMod3_of_ne_one h20,
    altSignZMod3_of_ne_one h21] at hre
  norm_num at hre

end ConcreteWitnesses

end Group
