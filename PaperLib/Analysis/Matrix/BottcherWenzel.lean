module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# The Böttcher–Wenzel Commutator Norm Inequality

This module establishes the sharp Böttcher–Wenzel inequality
`‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2` (and `‖A * B - B * A‖ ≤ √2 * ‖A‖ * ‖B‖`) in the
Frobenius norm for arbitrary square matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), following Audenaert's
singular-value proof via an exact two-square $2 \times 2$ scalar identity and a two-unit-vector
quadratic Frobenius bound. We also prove commutator vanishing on subsingleton index types and
dimension-independent sharpness (attained by a rank-one nilpotent matrix against a traceless
Hermitian normal matrix whenever `Nontrivial n`, identifying `2` as the least valid squared
constant).

## Main declarations

- `Matrix.norm_sq_two_by_two_frobenius_quad_eq`: exact $2 \times 2$ two-square scalar identity over
  `[RCLike 𝕜]` for real unit-circle parameters `c ^ 2 + s ^ 2 = 1`.
- `Matrix.norm_toEuclideanLin_sq_add_conjTranspose_sub_le_two_frobenius_norm_sq`: two-unit-vector
  quadratic Frobenius bound for `B : Matrix n n 𝕜` and unit vectors `u, v : EuclideanSpace 𝕜 n`.
- `Matrix.frobenius_norm_sq_mul_sub_mul_le`, `Matrix.frobenius_norm_mul_sub_mul_le`,
  `Matrix.frobenius_norm_sq_commutator_le`, `Matrix.frobenius_norm_commutator_le`: the
  Böttcher–Wenzel commutator norm inequalities in product-difference and Lie-bracket forms.
- `Matrix.mul_sub_mul_eq_zero_of_subsingleton`,
  `Matrix.frobenius_norm_mul_sub_mul_eq_zero_of_subsingleton`: commutator vanishing when
  `[Subsingleton n]`.
- `Matrix.frobenius_norm_sq_mul_sub_mul_single_eq`,
  `Matrix.exists_isHermitian_and_frobenius_norm_sq_mul_sub_mul_eq`,
  `Matrix.isLeast_bottcherWenzel_const`: explicit sharpness witnesses and `IsLeast` optimality of
  the squared Böttcher–Wenzel constant `2` when `[Nontrivial n]`.

## References

* Dariusz Chruscinski, Ryohei Fujii, Gen Kimura, Hiromichi Ohno, *Constraints for the spectra of
  generators of quantum dynamical semigroups*, arXiv:2106.08016 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Algebraic, Frobenius, and Unitary Helpers -/

private lemma norm_sq_eq_re_sq_add_im_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := by
  rw [RCLike.norm_sq_eq_def]
  ring

private lemma frobenius_norm_sq_eq_sum {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma frobenius_norm_sq_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix n n 𝕜) : ‖A.submatrix e e‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  refine Finset.sum_equiv e (by simp) fun i _ ↦ ?_
  exact Finset.sum_equiv e (by simp) fun j _ ↦ rfl

private lemma norm_add_mul_sq_le {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) {c s : ℝ}
    (hc : c ^ 2 + s ^ 2 = 1) :
    ‖(c : 𝕜) * x + (s : 𝕜) * y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hdiff : ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖(c : 𝕜) * x + (s : 𝕜) * y‖ ^ 2 =
      ‖(s : 𝕜) * x - (c : 𝕜) * y‖ ^ 2 := by
    simp only [norm_sq_eq_re_sq_add_im_sq, map_add, map_sub, RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul]
    linear_combination -(RCLike.re x ^ 2 + RCLike.im x ^ 2 + RCLike.re y ^ 2 + RCLike.im y ^ 2) *
      hc
  linarith [sq_nonneg ‖(s : 𝕜) * x - (c : 𝕜) * y‖]

private lemma norm_sub_mul_sq_le {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) (a b : ℝ) :
    ‖(a : 𝕜) * x - (b : 𝕜) * y‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hdiff : (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) - ‖(a : 𝕜) * x - (b : 𝕜) * y‖ ^ 2 =
      ‖(a : 𝕜) * y + (b : 𝕜) * x‖ ^ 2 := by
    simp only [norm_sq_eq_re_sq_add_im_sq, map_add, map_sub, RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul]
    ring
  linarith [sq_nonneg ‖(a : 𝕜) * y + (b : 𝕜) * x‖]

private lemma norm_sub_sq_eq_two_mul_sub_add_sq {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) - ‖x + y‖ ^ 2 := by
  simp only [norm_sq_eq_re_sq_add_im_sq, map_add, map_sub]
  ring

private lemma norm_toEuclideanLin_unitary {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin (U : Matrix n n 𝕜) x‖ = ‖x‖ := by
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hinner : ⟪toEuclideanLin (U : Matrix n n 𝕜) x, toEuclideanLin (U : Matrix n n 𝕜) x⟫_𝕜 =
      ⟪x, x⟫_𝕜 := by
    simpa [hU] using (U : Matrix n n 𝕜).inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖toEuclideanLin (U : Matrix n n 𝕜) x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hinner
  nlinarith [norm_nonneg (toEuclideanLin (U : Matrix n n 𝕜) x), norm_nonneg x]

private lemma real_two_by_two_frobenius_quad_eq (a b d e c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1) :
    a ^ 2 + d ^ 2 + a ^ 2 + b ^ 2 +
      (c * a + s * b) ^ 2 + (c * d + s * e) ^ 2 +
      (c * a + s * d) ^ 2 + (c * b + s * e) ^ 2 -
      ((1 + c ^ 2) * a + c * s * (b + d) + s ^ 2 * e) ^ 2 =
    2 * (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2) - (a + e) ^ 2 -
      (c ^ 2 * (a - e) + c * s * (b + d)) ^ 2 := by
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  calc
    a ^ 2 + d ^ 2 + a ^ 2 + b ^ 2 +
        (c * a + s * b) ^ 2 + (c * d + s * e) ^ 2 +
        (c * a + s * d) ^ 2 + (c * b + s * e) ^ 2 -
        ((1 + c ^ 2) * a + c * s * (b + d) + s ^ 2 * e) ^ 2
      = 2 * a ^ 2 + d ^ 2 + b ^ 2 +
          (2 * c ^ 2 * a ^ 2 + (c ^ 2 + s ^ 2) * (b ^ 2 + d ^ 2) + 2 * s ^ 2 * e ^ 2 +
            2 * c * s * (a + e) * (b + d)) -
          ((1 + c ^ 2) * a + c * s * (b + d) + s ^ 2 * e) ^ 2 := by ring
    _ = 2 * (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2) - (a + e) ^ 2 -
          (c ^ 2 * (a - e) + c * s * (b + d)) ^ 2 := by
      rw [hc, hs]
      ring

/-! ### 2. Two-Unit-Vector Quadratic Frobenius Inequality -/

/-- Exact $2 \times 2$ two-square scalar identity over `[RCLike 𝕜]` for real unit-circle
parameters `c ^ 2 + s ^ 2 = 1`. -/
theorem norm_sq_two_by_two_frobenius_quad_eq {𝕜 : Type*} [RCLike 𝕜] (a b d e : 𝕜)
    {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) :
    ‖a‖ ^ 2 + ‖d‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 +
      ‖(c : 𝕜) * a + (s : 𝕜) * b‖ ^ 2 + ‖(c : 𝕜) * d + (s : 𝕜) * e‖ ^ 2 +
      ‖(c : 𝕜) * star a + (s : 𝕜) * star d‖ ^ 2 +
      ‖(c : 𝕜) * star b + (s : 𝕜) * star e‖ ^ 2 -
      ‖((1 + c ^ 2 : ℝ) : 𝕜) * a + ((c * s : ℝ) : 𝕜) * (b + d) +
        ((s ^ 2 : ℝ) : 𝕜) * e‖ ^ 2 =
    2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) - ‖a + e‖ ^ 2 -
      ‖((c ^ 2 : ℝ) : 𝕜) * (a - e) + ((c * s : ℝ) : 𝕜) * (b + d)‖ ^ 2 := by
  have hre := real_two_by_two_frobenius_quad_eq (RCLike.re a) (RCLike.re b) (RCLike.re d)
    (RCLike.re e) c s hc
  have him := real_two_by_two_frobenius_quad_eq (RCLike.im a) (RCLike.im b) (RCLike.im d)
    (RCLike.im e) c s hc
  simp only [norm_sq_eq_re_sq_add_im_sq, RCLike.star_def, AddMonoidHom.map_add,
    AddMonoidHom.map_sub, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul, RCLike.conj_re,
    RCLike.conj_im]
  linear_combination hre + him

private lemma sum_erase_pair {n : Type*} [Fintype n] [DecidableEq n] {i₀ i₁ : n} (hij : i₀ ≠ i₁)
    (f : n → ℝ) :
    ∑ r : n, f r = f i₀ + f i₁ + ∑ r ∈ (Finset.univ.erase i₁).erase i₀, f r := by
  have hi₁ : i₁ ∈ (Finset.univ : Finset n) := Finset.mem_univ i₁
  have hi₀ : i₀ ∈ (Finset.univ : Finset n).erase i₁ := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi₁, ← Finset.add_sum_erase _ _ hi₀]
  ring

private lemma coord_two_vector_frobenius_quad_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (M : Matrix n n 𝕜) {i₀ i₁ : n} (hij : i₀ ≠ i₁) {c s : ℝ}
    (hc : c ^ 2 + s ^ 2 = 1) :
    let e₀ : EuclideanSpace 𝕜 n := EuclideanSpace.single i₀ 1
    let u₀ : EuclideanSpace 𝕜 n :=
      (c : 𝕜) • EuclideanSpace.single i₀ 1 + (s : 𝕜) • EuclideanSpace.single i₁ 1
    ‖toEuclideanLin M e₀‖ ^ 2 + ‖toEuclideanLin Mᴴ e₀‖ ^ 2 +
      ‖toEuclideanLin M u₀‖ ^ 2 + ‖toEuclideanLin Mᴴ u₀‖ ^ 2 -
      ‖⟪e₀, toEuclideanLin M e₀⟫_𝕜 + ⟪u₀, toEuclideanLin M u₀⟫_𝕜‖ ^ 2 ≤
    2 * ‖M‖ ^ 2 := by
  intro e₀ u₀
  let S : Finset n := (Finset.univ.erase i₁).erase i₀
  have hsingle_apply (A : Matrix n n 𝕜) (k r : n) :
      (toEuclideanLin A (EuclideanSpace.single k 1)) r = A r k := by
    simp [toLpLin_apply, mulVec_single]
  have he₀_apply (A : Matrix n n 𝕜) (r : n) : (toEuclideanLin A e₀) r = A r i₀ :=
    hsingle_apply A i₀ r
  have hu₀_apply (A : Matrix n n 𝕜) (r : n) :
      (toEuclideanLin A u₀) r = (c : 𝕜) * A r i₀ + (s : 𝕜) * A r i₁ := by
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, hsingle_apply, smul_eq_mul]
  have hinner_single (p q : n) :
      ⟪EuclideanSpace.single p (1 : 𝕜), toEuclideanLin M (EuclideanSpace.single q 1)⟫_𝕜 =
        M p q := by
    rw [EuclideanSpace.inner_single_left, hsingle_apply, map_one, one_mul]
  have hdiag : ⟪e₀, toEuclideanLin M e₀⟫_𝕜 + ⟪u₀, toEuclideanLin M u₀⟫_𝕜 =
      ((1 + c ^ 2 : ℝ) : 𝕜) * M i₀ i₀ + ((c * s : ℝ) : 𝕜) * (M i₀ i₁ + M i₁ i₀) +
        ((s ^ 2 : ℝ) : 𝕜) * M i₁ i₁ := by
    simp only [e₀, u₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_add, map_smul, RCLike.conj_ofReal, hinner_single]
    push_cast
    ring
  have hv₁ : ‖toEuclideanLin M e₀‖ ^ 2 =
      ‖M i₀ i₀‖ ^ 2 + ‖M i₁ i₀‖ ^ 2 + ∑ r ∈ S, ‖M r i₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_erase_pair hij]
    simp only [he₀_apply, S]
  have hv₂ : ‖toEuclideanLin Mᴴ e₀‖ ^ 2 =
      ‖M i₀ i₀‖ ^ 2 + ‖M i₀ i₁‖ ^ 2 + ∑ r ∈ S, ‖M i₀ r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_erase_pair hij]
    simp only [he₀_apply, conjTranspose_apply, norm_star, S]
  have hu₁ : ‖toEuclideanLin M u₀‖ ^ 2 =
      ‖(c : 𝕜) * M i₀ i₀ + (s : 𝕜) * M i₀ i₁‖ ^ 2 +
        ‖(c : 𝕜) * M i₁ i₀ + (s : 𝕜) * M i₁ i₁‖ ^ 2 +
        ∑ r ∈ S, ‖(c : 𝕜) * M r i₀ + (s : 𝕜) * M r i₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_erase_pair hij]
    simp only [hu₀_apply, S]
  have hu₂ : ‖toEuclideanLin Mᴴ u₀‖ ^ 2 =
      ‖(c : 𝕜) * star (M i₀ i₀) + (s : 𝕜) * star (M i₁ i₀)‖ ^ 2 +
        ‖(c : 𝕜) * star (M i₀ i₁) + (s : 𝕜) * star (M i₁ i₁)‖ ^ 2 +
        ∑ r ∈ S, ‖(c : 𝕜) * star (M i₀ r) + (s : 𝕜) * star (M i₁ r)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_erase_pair hij]
    simp only [hu₀_apply, conjTranspose_apply, S]
  have hcol_bound : ∑ r ∈ S, (‖M r i₀‖ ^ 2 + ‖(c : 𝕜) * M r i₀ + (s : 𝕜) * M r i₁‖ ^ 2) ≤
      2 * ∑ r ∈ S, (‖M r i₀‖ ^ 2 + ‖M r i₁‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hcs := norm_add_mul_sq_le (M r i₀) (M r i₁) hc
    linarith [sq_nonneg ‖M r i₁‖]
  have hrow_bound :
      ∑ r ∈ S, (‖M i₀ r‖ ^ 2 + ‖(c : 𝕜) * star (M i₀ r) + (s : 𝕜) * star (M i₁ r)‖ ^ 2) ≤
        2 * ∑ r ∈ S, (‖M i₀ r‖ ^ 2 + ‖M i₁ r‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hcs := norm_add_mul_sq_le (star (M i₀ r)) (star (M i₁ r)) hc
    simp only [norm_star] at hcs
    linarith [sq_nonneg ‖M i₁ r‖]
  have hfrob : ‖M i₀ i₀‖ ^ 2 + ‖M i₀ i₁‖ ^ 2 + ‖M i₁ i₀‖ ^ 2 + ‖M i₁ i₁‖ ^ 2 +
      ∑ r ∈ S, (‖M r i₀‖ ^ 2 + ‖M r i₁‖ ^ 2) + ∑ r ∈ S, (‖M i₀ r‖ ^ 2 + ‖M i₁ r‖ ^ 2) ≤
        ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, sum_erase_pair hij]
    have h0 := sum_erase_pair hij (fun q ↦ ‖M i₀ q‖ ^ 2)
    have h1 := sum_erase_pair hij (fun q ↦ ‖M i₁ q‖ ^ 2)
    have hS : ∑ r ∈ S, (‖M r i₀‖ ^ 2 + ‖M r i₁‖ ^ 2) ≤ ∑ r ∈ S, ∑ q : n, ‖M r q‖ ^ 2 := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [sum_erase_pair hij]
      have hnn : 0 ≤ ∑ q ∈ S, ‖M r q‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hrow_split : ∑ r ∈ S, (‖M i₀ r‖ ^ 2 + ‖M i₁ r‖ ^ 2) =
        (∑ r ∈ S, ‖M i₀ r‖ ^ 2) + ∑ r ∈ S, ‖M i₁ r‖ ^ 2 := Finset.sum_add_distrib
    rw [hrow_split]
    simp only [S] at h0 h1 hS ⊢
    rw [h0, h1]
    linarith
  have h2x2 := norm_sq_two_by_two_frobenius_quad_eq (M i₀ i₀) (M i₀ i₁) (M i₁ i₀) (M i₁ i₁) hc
  rw [hv₁, hv₂, hu₁, hu₂, hdiag]
  have hsq1 : 0 ≤ ‖M i₀ i₀ + M i₁ i₁‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖((c ^ 2 : ℝ) : 𝕜) * (M i₀ i₀ - M i₁ i₁) +
      ((c * s : ℝ) : 𝕜) * (M i₀ i₁ + M i₁ i₀)‖ ^ 2 := sq_nonneg _
  rw [Finset.sum_add_distrib] at hcol_bound hrow_bound
  linarith

private lemma exists_orthonormalBasis_two_unit {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {i₀ i₁ : n} (hij : i₀ ≠ i₁) {u v : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (ζ : 𝕜) (c s : ℝ),
      ‖ζ‖ = 1 ∧ c ^ 2 + s ^ 2 = 1 ∧ b i₀ = v ∧
        u = ζ • ((c : 𝕜) • b i₀ + (s : 𝕜) • b i₁) := by
  classical
  let α : 𝕜 := ⟪v, u⟫_𝕜
  let w : EuclideanSpace 𝕜 n := u - α • v
  have hvw : ⟪v, w⟫_𝕜 = 0 := by
    simp [w, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  have hpyth : ‖α‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have hu_eq : u = α • v + w := by simp [w]
    have horth : ⟪α • v, w⟫_𝕜 = 0 := by simp [inner_smul_left, hvw]
    have hsq : ‖u‖ * ‖u‖ = ‖α • v‖ * ‖α • v‖ + ‖w‖ * ‖w‖ := by
      rw [hu_eq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    rw [hu, norm_smul, hv, mul_one] at hsq
    linear_combination -hsq
  let c : ℝ := ‖α‖
  let s : ℝ := ‖w‖
  let ζ : 𝕜 := if α = 0 then 1 else α / (c : 𝕜)
  have hζ_norm : ‖ζ‖ = 1 := by
    by_cases hα : α = 0
    · simp [ζ, hα]
    · have hc_ne : c ≠ 0 := norm_ne_zero_iff.mpr hα
      have hζ_eq : ζ = α / (c : 𝕜) := by simp [ζ, hα]
      rw [hζ_eq, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg α), div_self hc_ne]
  have hζc : ζ * (c : 𝕜) = α := by
    by_cases hα : α = 0
    · simp [ζ, c, hα]
    · have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
      simp [ζ, hα, div_mul_cancel₀ _ hc_ne]
  have hcs : c ^ 2 + s ^ 2 = 1 := hpyth
  by_cases hw : w = 0
  · have horth₁ : Orthonormal 𝕜 (({i₀} : Set n).domRestrict fun _ ↦ v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Set.mem_singleton_iff] at hx hy
      subst hx hy
      simp only [↓reduceIte, Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, hv, one_pow,
        RCLike.ofReal_one]
    obtain ⟨b, hb⟩ := horth₁.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hb₀ : b i₀ = v := hb i₀ (Set.mem_singleton i₀)
    refine ⟨b, ζ, c, 0, hζ_norm, by simpa [s, hw] using hcs, hb₀, ?_⟩
    have hu_eq : u = α • v := by simpa [w, sub_eq_zero] using hw
    rw [hu_eq, hb₀, ← hζc]
    simp [mul_smul]
  · have hs_ne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_norm
    let e₁ : EuclideanSpace 𝕜 n := (ζ * (s : 𝕜))⁻¹ • w
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, norm_inv, norm_mul, hζ_norm, one_mul, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg w), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hve₁ : ⟪v, e₁⟫_𝕜 = 0 := by simp [e₁, inner_smul_right, hvw]
    let f : n → EuclideanSpace 𝕜 n := fun k ↦ if k = i₀ then v else e₁
    have horth₂ : Orthonormal 𝕜 (({i₀, i₁} : Set n).domRestrict f) := by
      rw [orthonormal_iff_ite]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp only [↓reduceIte, Set.domRestrict_apply, f, inner_self_eq_norm_sq_to_K, hv, one_pow,
          RCLike.ofReal_one]
      · simp only [Subtype.mk.injEq, hij, ↓reduceIte, Set.domRestrict_apply, f, hij.symm, hve₁]
      · have he₁v : ⟪e₁, v⟫_𝕜 = 0 := inner_eq_zero_symm.mp hve₁
        simp only [Subtype.mk.injEq, hij.symm, ↓reduceIte, Set.domRestrict_apply, f, he₁v]
      · simp only [↓reduceIte, Set.domRestrict_apply, f, hij.symm, inner_self_eq_norm_sq_to_K,
          he₁_norm, one_pow, RCLike.ofReal_one]
    obtain ⟨b, hb⟩ := horth₂.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hb₀ : b i₀ = v := by
      simpa [f] using hb i₀ (Set.mem_insert i₀ {i₁})
    have hb₁ : b i₁ = e₁ := by
      simpa [f, hij.symm] using hb i₁ (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁))
    refine ⟨b, ζ, c, s, hζ_norm, hcs, hb₀, ?_⟩
    rw [hb₀, hb₁, smul_add, smul_smul, hζc, smul_smul]
    have hmul : (ζ * (s : 𝕜)) * (ζ * (s : 𝕜))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hζ_ne hs_ne)
    dsimp only [e₁, w]
    rw [smul_smul, hmul, one_smul, add_sub_cancel]

/-- **Two-unit-vector quadratic Frobenius inequality**: for any square matrix `B : Matrix n n 𝕜`
over `[RCLike 𝕜]` and unit vectors `u, v : EuclideanSpace 𝕜 n` (`‖u‖ = 1`, `‖v‖ = 1`),
`‖B v‖ ^ 2 + ‖Bᴴ v‖ ^ 2 + ‖B u‖ ^ 2 + ‖Bᴴ u‖ ^ 2 - ‖⟪v, B v⟫ + ⟪u, B u⟫‖ ^ 2 ≤ 2 * ‖B‖ ^ 2`. -/
theorem norm_toEuclideanLin_sq_add_conjTranspose_sub_le_two_frobenius_norm_sq
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (B : Matrix n n 𝕜)
    {u v : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖toEuclideanLin B v‖ ^ 2 + ‖toEuclideanLin Bᴴ v‖ ^ 2 +
      ‖toEuclideanLin B u‖ ^ 2 + ‖toEuclideanLin Bᴴ u‖ ^ 2 -
      ‖⟪v, toEuclideanLin B v⟫_𝕜 + ⟪u, toEuclideanLin B u⟫_𝕜‖ ^ 2 ≤
    2 * ‖B‖ ^ 2 := by
  by_cases hcard : Fintype.card n ≤ 1
  · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hne : Nonempty n := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0] at hv
    obtain ⟨k⟩ := hne
    have hsum_R (g : n → ℝ) : (∑ r : n, g r) = g k :=
      Finset.sum_eq_single k (fun r _ hrk ↦ (hrk (Subsingleton.elim r k)).elim)
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    have hsum_K (g : n → 𝕜) : (∑ r : n, g r) = g k :=
      Finset.sum_eq_single k (fun r _ hrk ↦ (hrk (Subsingleton.elim r k)).elim)
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    have hnorm_x (x : EuclideanSpace 𝕜 n) (hx : ‖x‖ = 1) : ‖x k‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow, hsum_R] at h
      exact h.symm
    have happly (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
        (toEuclideanLin A x) k = A k k * x k := by
      simp only [toLpLin_apply, mulVec, dotProduct]
      exact hsum_K _
    have hAx_sq (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) (hx : ‖x‖ = 1) :
        ‖toEuclideanLin A x‖ ^ 2 = ‖A k k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum_R, happly, norm_mul, mul_pow, hnorm_x x hx, mul_one]
    have hinner_x (x : EuclideanSpace 𝕜 n) (hx : ‖x‖ = 1) :
        ⟪x, toEuclideanLin B x⟫_𝕜 = B k k := by
      rw [PiLp.inner_apply, hsum_K, RCLike.inner_apply, happly]
      calc
        B k k * x k * star (x k) = B k k * (star (x k) * x k) := by ring
        _ = B k k := by
          rw [RCLike.star_def, ← RCLike.inner_apply', inner_self_eq_norm_sq_to_K,
            ← RCLike.ofReal_pow, hnorm_x x hx, RCLike.ofReal_one, mul_one]
    have hsum : ‖⟪v, toEuclideanLin B v⟫_𝕜 + ⟪u, toEuclideanLin B u⟫_𝕜‖ ^ 2 =
        4 * ‖B k k‖ ^ 2 := by
      rw [hinner_x v hv, hinner_x u hu, ← two_mul, norm_mul, RCLike.norm_ofNat, mul_pow]
      ring
    have hfrob : ‖B‖ ^ 2 = ‖B k k‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum, hsum_R, hsum_R]
    rw [hAx_sq B v hv, hAx_sq Bᴴ v hv, hAx_sq B u hu, hAx_sq Bᴴ u hu, hsum, hfrob,
      conjTranspose_apply, norm_star]
    linarith [sq_nonneg ‖B k k‖]
  · obtain ⟨i₀, i₁, hij⟩ := Fintype.one_lt_card_iff.mp (not_le.mp hcard)
    obtain ⟨b, ζ, c, s, hζ, hcs, hb₀, hu_eq⟩ := exists_orthonormalBasis_two_unit hij hu hv
    let Umat : Matrix n n 𝕜 := (EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix b.toBasis
    have hU_mem : Umat ∈ unitaryGroup n 𝕜 :=
      (EuclideanSpace.basisFun n 𝕜).toMatrix_orthonormalBasis_mem_unitary b
    let U : unitaryGroup n 𝕜 := ⟨Umat, hU_mem⟩
    let M : Matrix n n 𝕜 := Umatᴴ * B * Umat
    have hU_single (k : n) : toEuclideanLin Umat (EuclideanSpace.single k 1) = b k := by
      ext r
      simp [Umat, toLpLin_apply, mulVec_single, Module.Basis.toMatrix_apply,
        EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    let e₀ : EuclideanSpace 𝕜 n := EuclideanSpace.single i₀ 1
    let u₀ : EuclideanSpace 𝕜 n :=
      (c : 𝕜) • EuclideanSpace.single i₀ 1 + (s : 𝕜) • EuclideanSpace.single i₁ 1
    have hUe₀ : toEuclideanLin Umat e₀ = v := by rw [hU_single, hb₀]
    have hUu₀ : ζ • toEuclideanLin Umat u₀ = u := by
      rw [hu_eq]
      simp [u₀, map_add, hU_single]
    have hnorm_eq (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
        ‖toEuclideanLin (Umatᴴ * A * Umat) x‖ = ‖toEuclideanLin A (toEuclideanLin Umat x)‖ := by
      have hcomp : toEuclideanLin (Umatᴴ * A * Umat) x =
          toEuclideanLin ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜)
            (toEuclideanLin A (toEuclideanLin Umat x)) := by
        simp [U, toEuclideanLin, toLpLin_mul_same, star_eq_conjTranspose]
      rw [hcomp, norm_toEuclideanLin_unitary (star U)]
    have hM_conj : Mᴴ = Umatᴴ * Bᴴ * Umat := by simp [M, Matrix.mul_assoc]
    have h1 : ‖toEuclideanLin B v‖ ^ 2 = ‖toEuclideanLin M e₀‖ ^ 2 := by
      rw [← hUe₀, ← hnorm_eq B e₀]
    have h2 : ‖toEuclideanLin Bᴴ v‖ ^ 2 = ‖toEuclideanLin Mᴴ e₀‖ ^ 2 := by
      rw [← hUe₀, hM_conj, hnorm_eq Bᴴ e₀]
    have h3 : ‖toEuclideanLin B u‖ ^ 2 = ‖toEuclideanLin M u₀‖ ^ 2 := by
      rw [← hUu₀, map_smul, norm_smul, hζ, one_mul, ← hnorm_eq B u₀]
    have h4 : ‖toEuclideanLin Bᴴ u‖ ^ 2 = ‖toEuclideanLin Mᴴ u₀‖ ^ 2 := by
      rw [← hUu₀, map_smul, norm_smul, hζ, one_mul, hM_conj, hnorm_eq Bᴴ u₀]
    have h5 : ⟪v, toEuclideanLin B v⟫_𝕜 = ⟪e₀, toEuclideanLin M e₀⟫_𝕜 := by
      rw [← hUe₀, Umat.inner_toEuclideanLin_toEuclideanLin B e₀]
    have h6 : ⟪u, toEuclideanLin B u⟫_𝕜 = ⟪u₀, toEuclideanLin M u₀⟫_𝕜 := by
      have hζ_mul : star ζ * ζ = 1 := by
        rw [RCLike.star_def, ← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, hζ,
          RCLike.ofReal_one, one_pow]
      calc
        ⟪u, toEuclideanLin B u⟫_𝕜 =
            ⟪ζ • toEuclideanLin Umat u₀, ζ • toEuclideanLin B (toEuclideanLin Umat u₀)⟫_𝕜 := by
          rw [← hUu₀, map_smul]
        _ = (star ζ * ζ) *
            ⟪toEuclideanLin Umat u₀, toEuclideanLin B (toEuclideanLin Umat u₀)⟫_𝕜 := by
          rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, mul_assoc]
        _ = ⟪u₀, toEuclideanLin M u₀⟫_𝕜 := by
          rw [hζ_mul, one_mul, Umat.inner_toEuclideanLin_toEuclideanLin B u₀]
    have hfrob_M : ‖M‖ = ‖B‖ := frobenius_norm_conj_unitary Umat B hU_mem
    rw [h1, h2, h3, h4, h5, h6, ← hfrob_M]
    exact coord_two_vector_frobenius_quad_le M hij hcs

/-! ### 3. The Böttcher–Wenzel Commutator Norm Inequality -/

private lemma unitary_conj_col_row_diag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (B : Matrix n n 𝕜) (Q : unitaryGroup n 𝕜) (i : n) :
    let M : Matrix n n 𝕜 := (Q : Matrix n n 𝕜)ᴴ * B * (Q : Matrix n n 𝕜)
    let q : EuclideanSpace 𝕜 n := toEuclideanLin (Q : Matrix n n 𝕜) (EuclideanSpace.single i 1)
    ‖q‖ = 1 ∧ M i i = ⟪q, toEuclideanLin B q⟫_𝕜 ∧
      (∑ j : n, ‖M j i‖ ^ 2) = ‖toEuclideanLin B q‖ ^ 2 ∧
      (∑ j : n, ‖M i j‖ ^ 2) = ‖toEuclideanLin Bᴴ q‖ ^ 2 := by
  intro M q
  let δ : EuclideanSpace 𝕜 n := EuclideanSpace.single i 1
  have hδ_norm : ‖δ‖ = 1 := by simp [δ]
  have hq_norm : ‖q‖ = 1 := by rw [norm_toEuclideanLin_unitary Q δ, hδ_norm]
  have hδ_apply (N : Matrix n n 𝕜) (j : n) : (toEuclideanLin N δ) j = N j i := by
    simp [δ, toLpLin_apply, mulVec_single]
  have hdiag : M i i = ⟪q, toEuclideanLin B q⟫_𝕜 := by
    have h1 : ⟪δ, toEuclideanLin M δ⟫_𝕜 = M i i := by
      rw [EuclideanSpace.inner_single_left, hδ_apply, map_one, one_mul]
    rw [← h1, ← (Q : Matrix n n 𝕜).inner_toEuclideanLin_toEuclideanLin B δ]
  have hcol_gen (A : Matrix n n 𝕜) :
      (∑ j : n, ‖((Q : Matrix n n 𝕜)ᴴ * A * (Q : Matrix n n 𝕜)) j i‖ ^ 2) =
        ‖toEuclideanLin A q‖ ^ 2 := by
    have hlhs : (∑ j : n, ‖((Q : Matrix n n 𝕜)ᴴ * A * (Q : Matrix n n 𝕜)) j i‖ ^ 2) =
        ‖toEuclideanLin ((Q : Matrix n n 𝕜)ᴴ * A * (Q : Matrix n n 𝕜)) δ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hδ_apply]
    have hcomp : toEuclideanLin ((Q : Matrix n n 𝕜)ᴴ * A * (Q : Matrix n n 𝕜)) δ =
        toEuclideanLin ((star Q : unitaryGroup n 𝕜) : Matrix n n 𝕜) (toEuclideanLin A q) := by
      simp [q, δ, toEuclideanLin, toLpLin_mul_same, star_eq_conjTranspose]
    rw [hlhs, hcomp, norm_toEuclideanLin_unitary (star Q)]
  have hrow : (∑ j : n, ‖M i j‖ ^ 2) = ‖toEuclideanLin Bᴴ q‖ ^ 2 := by
    rw [← hcol_gen Bᴴ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : ((Q : Matrix n n 𝕜)ᴴ * Bᴴ * (Q : Matrix n n 𝕜)) j i = star (M i j) := by
      have hconj : Mᴴ = (Q : Matrix n n 𝕜)ᴴ * Bᴴ * (Q : Matrix n n 𝕜) := by
        simp [M, Matrix.mul_assoc]
      rw [← hconj, conjTranspose_apply]
    rw [hentry, norm_star]
  exact ⟨hq_norm, hdiag, hcol_gen B, hrow⟩

/-- **Böttcher–Wenzel inequality** (squared Frobenius form): for any finite index type `n` and
square matrices `A, B : Matrix n n 𝕜` over `[RCLike 𝕜]`,
`‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem frobenius_norm_sq_mul_sub_mul_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A B : Matrix n n 𝕜) :
    ‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  let m := Fintype.card n
  let e : Fin m ≃ n := (Fintype.equivFin n).symm
  let A' : Matrix (Fin m) (Fin m) 𝕜 := A.submatrix e e
  let B' : Matrix (Fin m) (Fin m) 𝕜 := B.submatrix e e
  have hsub_comm : (A * B - B * A).submatrix e e = A' * B' - B' * A' := by
    calc
      (A * B - B * A).submatrix e e = (A * B).submatrix e e - (B * A).submatrix e e := rfl
      _ = A' * B' - B' * A' := by
        rw [← submatrix_mul_equiv A B e e e, ← submatrix_mul_equiv B A e e e]
  rw [← frobenius_norm_sq_submatrix_equiv e (A * B - B * A), hsub_comm,
    ← frobenius_norm_sq_submatrix_equiv e A, ← frobenius_norm_sq_submatrix_equiv e B]
  obtain ⟨U, V, hA'⟩ := exists_unitary_mul_diagonal_mul_unitary A'
  let s : Fin m → ℝ := fun i ↦ (toEuclideanLin A').singularValues i
  let D : Matrix (Fin m) (Fin m) 𝕜 := diagonal fun i ↦ (s i : 𝕜)
  have hA'_eq : A' = (U : Matrix (Fin m) (Fin m) 𝕜) * D * (V : Matrix (Fin m) (Fin m) 𝕜) := hA'
  have hA'_norm : ‖A'‖ ^ 2 = ∑ i : Fin m, s i ^ 2 := by
    have h1 : ‖A'‖ = ‖D‖ := by
      rw [hA'_eq, UnitaryGroup.frobenius_norm_mul_right, UnitaryGroup.frobenius_norm_mul_left]
    rw [h1, frobenius_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [D, sq_abs]
    · intro j _ hji
      simp [D, diagonal_apply_ne _ hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  let X : Matrix (Fin m) (Fin m) 𝕜 :=
    (V : Matrix (Fin m) (Fin m) 𝕜) * B' * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ
  let Y : Matrix (Fin m) (Fin m) 𝕜 :=
    (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B' * (U : Matrix (Fin m) (Fin m) 𝕜)
  have hcomm_eq : A' * B' - B' * A' =
      (U : Matrix (Fin m) (Fin m) 𝕜) * (D * X - Y * D) * (V : Matrix (Fin m) (Fin m) 𝕜) := by
    have hV : (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (V : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
    have hU : (U : Matrix (Fin m) (Fin m) 𝕜) * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
    rw [hA'_eq, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [X, Matrix.mul_assoc]
      rw [hV, Matrix.mul_one]
    · simp only [Y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) 𝕜) (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ,
        hU, Matrix.one_mul]
  have hcomm_norm : ‖A' * B' - B' * A'‖ ^ 2 = ‖D * X - Y * D‖ ^ 2 := by
    rw [hcomm_eq, UnitaryGroup.frobenius_norm_mul_right, UnitaryGroup.frobenius_norm_mul_left]
  let G : Fin m → Fin m → ℝ := fun i j ↦
    (s i ^ 2 + s j ^ 2) * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2) -
      if i = j then s i ^ 2 * ‖X i i + Y i i‖ ^ 2 else 0
  have hentry (i j : Fin m) : ‖(D * X - Y * D) i j‖ ^ 2 ≤ G i j := by
    have hDX : (D * X - Y * D) i j = (s i : 𝕜) * X i j - (s j : 𝕜) * Y i j := by
      simp [D, diagonal_mul, mul_diagonal, mul_comm]
    rw [hDX]
    by_cases hij : i = j
    · subst hij
      have hfactor : (s i : 𝕜) * X i i - (s i : 𝕜) * Y i i = (s i : 𝕜) * (X i i - Y i i) := by
        ring
      rw [hfactor, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
        norm_sub_sq_eq_two_mul_sub_add_sq]
      simp only [G, ↓reduceIte]
      exact le_of_eq (by ring)
    · simp only [G, hij, ↓reduceIte, sub_zero]
      exact norm_sub_mul_sq_le (X i j) (Y i j) (s i) (s j)
  let C : Fin m → ℝ := fun i ↦
    (∑ j : Fin m, ‖X j i‖ ^ 2) + (∑ j : Fin m, ‖X i j‖ ^ 2) +
      (∑ j : Fin m, ‖Y j i‖ ^ 2) + (∑ j : Fin m, ‖Y i j‖ ^ 2) - ‖X i i + Y i i‖ ^ 2
  have hG_sum : (∑ i : Fin m, ∑ j : Fin m, G i j) = ∑ i : Fin m, s i ^ 2 * C i := by
    simp only [G, Finset.sum_sub_distrib]
    have hdiag_sum : (∑ i : Fin m, ∑ j : Fin m,
        if i = j then s i ^ 2 * ‖X i i + Y i i‖ ^ 2 else 0) =
        ∑ i : Fin m, s i ^ 2 * ‖X i i + Y i i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hmain_sum : (∑ i : Fin m, ∑ j : Fin m,
        (s i ^ 2 + s j ^ 2) * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2)) =
        (∑ i : Fin m, s i ^ 2 * ∑ j : Fin m, (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2)) +
          (∑ i : Fin m, s i ^ 2 * ∑ j : Fin m, (‖X j i‖ ^ 2 + ‖Y j i‖ ^ 2)) := by
      have hsplit : (∑ i : Fin m, ∑ j : Fin m,
          (s i ^ 2 + s j ^ 2) * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2)) =
          (∑ i : Fin m, ∑ j : Fin m, s i ^ 2 * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2)) +
            (∑ i : Fin m, ∑ j : Fin m, s j ^ 2 * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2)) := by
        simp only [add_mul, Finset.sum_add_distrib]
      rw [hsplit, Finset.sum_comm (f := fun i j ↦ s j ^ 2 * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2))]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
    rw [hdiag_sum, hmain_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [C, Finset.sum_add_distrib]
    ring
  have hC_bound (i : Fin m) : C i ≤ 2 * ‖B'‖ ^ 2 := by
    obtain ⟨hv_norm, hX_diag, hX_col, hX_row⟩ := unitary_conj_col_row_diag B' (star V) i
    obtain ⟨hu_norm, hY_diag, hY_col, hY_row⟩ := unitary_conj_col_row_diag B' U i
    have hX_eq : ((star V : unitaryGroup (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B' *
        ((star V : unitaryGroup (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜) = X := by
      simp [X, star_eq_conjTranspose]
    simp only [hX_eq] at hX_diag hX_col hX_row
    change Y i i = _ at hY_diag
    change (∑ j : Fin m, ‖Y j i‖ ^ 2) = _ at hY_col
    change (∑ j : Fin m, ‖Y i j‖ ^ 2) = _ at hY_row
    dsimp only [C]
    rw [hX_col, hX_row, hY_col, hY_row, hX_diag, hY_diag]
    exact norm_toEuclideanLin_sq_add_conjTranspose_sub_le_two_frobenius_norm_sq B' hu_norm hv_norm
  rw [hcomm_norm, frobenius_norm_sq_eq_sum]
  calc
    ∑ i : Fin m, ∑ j : Fin m, ‖(D * X - Y * D) i j‖ ^ 2
        ≤ ∑ i : Fin m, ∑ j : Fin m, G i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = ∑ i : Fin m, s i ^ 2 * C i := hG_sum
    _ ≤ ∑ i : Fin m, s i ^ 2 * (2 * ‖B'‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hC_bound i) (sq_nonneg _)
    _ = 2 * (∑ i : Fin m, s i ^ 2) * ‖B'‖ ^ 2 := by rw [← Finset.sum_mul]; ring
    _ = 2 * ‖A'‖ ^ 2 * ‖B'‖ ^ 2 := by rw [hA'_norm]

/-- **Böttcher–Wenzel inequality**: for any finite index type `n` and square matrices
`A, B : Matrix n n 𝕜` over `[RCLike 𝕜]`, `‖A * B - B * A‖ ≤ √2 * ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_mul_sub_mul_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A B : Matrix n n 𝕜) :
    ‖A * B - B * A‖ ≤ √2 * ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc
    ‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := frobenius_norm_sq_mul_sub_mul_le A B
    _ = √2 ^ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = (√2 * ‖A‖ * ‖B‖) ^ 2 := by ring

/-- **Böttcher–Wenzel inequality** in squared Lie-bracket commutator form: for any finite index
type `n` and square matrices `A, B : Matrix n n 𝕜` over `[RCLike 𝕜]`,
`‖⁅A, B⁆‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem frobenius_norm_sq_commutator_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A B : Matrix n n 𝕜) :
    ‖⁅A, B⁆‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  frobenius_norm_sq_mul_sub_mul_le A B

/-- **Böttcher–Wenzel inequality** in Lie-bracket commutator form: for any finite index type `n`
and square matrices `A, B : Matrix n n 𝕜` over `[RCLike 𝕜]`,
`‖⁅A, B⁆‖ ≤ √2 * ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_commutator_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A B : Matrix n n 𝕜) :
    ‖⁅A, B⁆‖ ≤ √2 * ‖A‖ * ‖B‖ :=
  frobenius_norm_mul_sub_mul_le A B

/-! ### 4. Subsingleton Collapse and Sharpness for Nontrivial Index Types -/

/-- On a subsingleton index type `n`, all square matrices over `[RCLike 𝕜]` commute:
`A * B - B * A = 0`. -/
theorem mul_sub_mul_eq_zero_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [Subsingleton n]
    (A B : Matrix n n 𝕜) :
    A * B - B * A = 0 := by
  refine sub_eq_zero.mpr ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Subsingleton.elim i k, Subsingleton.elim j k, mul_comm]

/-- On a finite subsingleton index type `n`, the Frobenius norm of `A * B - B * A` vanishes for
all `A, B : Matrix n n 𝕜` over `[RCLike 𝕜]`. -/
theorem frobenius_norm_mul_sub_mul_eq_zero_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [Subsingleton n] (A B : Matrix n n 𝕜) :
    ‖A * B - B * A‖ = 0 := by
  rw [mul_sub_mul_eq_zero_of_subsingleton, norm_zero]

private lemma frobenius_norm_sq_single_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (i j : n) : ‖Matrix.single i j (1 : 𝕜)‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hqj
      simp [hqj.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · intro r _ hri
    exact Finset.sum_eq_zero fun q _ ↦ by simp [hri.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Explicit attainment of the Böttcher–Wenzel constant `2` on any pair of distinct indices
`i ≠ j` in `n` by the rank-one nilpotent matrix `Matrix.single i j 1` and the traceless Hermitian
normal matrix `Matrix.single i i 1 - Matrix.single j j 1`. -/
theorem frobenius_norm_sq_mul_sub_mul_single_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {i j : n} (hij : i ≠ j) :
    ‖Matrix.single i j (1 : 𝕜) * (Matrix.single i i (1 : 𝕜) - Matrix.single j j (1 : 𝕜)) -
        (Matrix.single i i (1 : 𝕜) - Matrix.single j j (1 : 𝕜)) *
          Matrix.single i j (1 : 𝕜)‖ ^ 2 =
      2 * ‖Matrix.single i j (1 : 𝕜)‖ ^ 2 *
        ‖Matrix.single i i (1 : 𝕜) - Matrix.single j j (1 : 𝕜)‖ ^ 2 := by
  let A : Matrix n n 𝕜 := Matrix.single i j 1
  let B : Matrix n n 𝕜 := Matrix.single i i 1 - Matrix.single j j 1
  have hAB : A * B = -A := by
    simp [A, B, Matrix.mul_sub, hij.symm]
  have hBA : B * A = A := by
    simp [A, B, Matrix.sub_mul, hij.symm]
  have hcomm : A * B - B * A = -(2 : 𝕜) • A := by
    rw [hAB, hBA]
    ext r q
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hA_sq : ‖A‖ ^ 2 = 1 := frobenius_norm_sq_single_one i j
  have hcomm_sq : ‖A * B - B * A‖ ^ 2 = 4 := by
    rw [hcomm, norm_smul, mul_pow, hA_sq, norm_neg, RCLike.norm_ofNat]
    ring
  have hB_sq : ‖B‖ ^ 2 = 2 := by
    have hmul0 : Matrix.single i i (1 : 𝕜) * Matrix.single j j (1 : 𝕜) = 0 := by simp [hij]
    have horth : ⟪Matrix.single i i (1 : 𝕜), Matrix.single j j (1 : 𝕜)⟫_𝕜 = 0 := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_single, star_one, hmul0,
        trace_zero]
    have hsub : ‖B‖ ^ 2 = ‖Matrix.single i i (1 : 𝕜)‖ ^ 2 + ‖Matrix.single j j (1 : 𝕜)‖ ^ 2 := by
      have hneg : ⟪Matrix.single i i (1 : 𝕜), -Matrix.single j j (1 : 𝕜)⟫_𝕜 = 0 := by
        simp [inner_neg_right, horth]
      simp only [sq]
      simpa [B, sub_eq_add_neg] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hneg
    rw [hsub, frobenius_norm_sq_single_one, frobenius_norm_sq_single_one]
    ring
  change ‖A * B - B * A‖ ^ 2 = 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2
  rw [hcomm_sq, hA_sq, hB_sq]
  ring

/-- **Sharpness of the Böttcher–Wenzel inequality**: on every nontrivial finite index type `n`,
there exist nonzero matrices `A, B : Matrix n n 𝕜` with `B` Hermitian, normal, and traceless
attaining `‖A * B - B * A‖ ^ 2 = 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_isHermitian_and_frobenius_norm_sq_mul_sub_mul_eq {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [Nontrivial n] :
    ∃ A B : Matrix n n 𝕜,
      A ≠ 0 ∧ B ≠ 0 ∧ B.IsHermitian ∧ IsStarNormal B ∧ B.trace = 0 ∧
        ‖A * B - B * A‖ ^ 2 = 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  let A : Matrix n n 𝕜 := Matrix.single i j 1
  let B : Matrix n n 𝕜 := Matrix.single i i 1 - Matrix.single j j 1
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h1 : A i j = 0 := by simp [h]
    simp [A] at h1
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h1 : B i i = 0 := by simp [h]
    simp [B, hij.symm] at h1
  have hB_herm : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_single, conjTranspose_single, star_one]
  have hB_norm : IsStarNormal B := ⟨by rw [commute_iff_eq, star_eq_conjTranspose, hB_herm]⟩
  have hB_tr : B.trace = 0 := by
    simp [B, trace_sub, trace_single_eq_same]
  exact ⟨A, B, hA_ne, hB_ne, hB_herm, hB_norm, hB_tr, frobenius_norm_sq_mul_sub_mul_single_eq hij⟩

/-- **Optimality of the squared Böttcher–Wenzel constant**: when `Nontrivial n`, `2` is the least
real constant `c` satisfying `‖A * B - B * A‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2` for all
`A, B : Matrix n n 𝕜`. -/
theorem isLeast_bottcherWenzel_const {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [Nontrivial n] :
    IsLeast {c : ℝ | ∀ A B : Matrix n n 𝕜, ‖A * B - B * A‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2} 2 := by
  refine ⟨fun A B ↦ frobenius_norm_sq_mul_sub_mul_le A B, fun c hc ↦ ?_⟩
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  let A : Matrix n n 𝕜 := Matrix.single i j 1
  let B : Matrix n n 𝕜 := Matrix.single i i 1 - Matrix.single j j 1
  have heq : ‖A * B - B * A‖ ^ 2 = 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    frobenius_norm_sq_mul_sub_mul_single_eq hij
  have hle : ‖A * B - B * A‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2 := hc A B
  have hA_sq : ‖A‖ ^ 2 = 1 := frobenius_norm_sq_single_one i j
  have hB_pos : 0 < ‖B‖ ^ 2 := by
    have hB_ge : ‖B i i‖ ^ 2 ≤ ‖B‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]
      refine le_trans ?_
        (Finset.single_le_sum (f := fun r : n ↦ ∑ q : n, ‖B r q‖ ^ 2)
          (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun q : n ↦ ‖B i q‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hBii : ‖B i i‖ ^ 2 = 1 := by simp [B, hij.symm]
    linarith
  rw [heq, hA_sq] at hle
  nlinarith

end Matrix
