module

public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Strong Numerical Radius Orthogonality When `T ^ 2 ≠ 0` in Dimension Two

This module establishes the kernel characterization of strong numerical radius orthogonality
`T ⊥_w^s A` in `Matrix (Fin 2) (Fin 2) ℂ` whenever `T ^ 2 ≠ 0`: `T ⊥_w^s A` holds if and only
if some numerical-radius-attaining unit vector `x` satisfies `Aᴴ *ᵥ x.ofLp = 0`.

## Main declarations

- `Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_ne_zero`: when `T ^ 2 ≠ 0`, `T ⊥_w^s A`
  holds if and only if some unit vector `x` attaining `T.numericalRadius` satisfies
  `Aᴴ *ᵥ x.ofLp = 0`.

## References

* Shaoxing Sun, Jinchuan Hou, Xiaofei Qi, *Orthograph related to mutual (strong) numerical
  radius orthogonality on operator algebra*, arXiv:2610.33422 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace Matrix

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma complex_re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (star z * w).re + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma inner_finTwo_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def]; ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma inner_self_finTwo_eq (x : EuclideanSpace ℂ (Fin 2)) :
    star (x 0) * x 0 + star (x 1) * x 1 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_finTwo_eq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  push_cast; rfl

private lemma inner_toEuclideanLin_finTwo (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ =
      star (x 0) * (A 0 0 * y 0 + A 0 1 * y 1) + star (x 1) * (A 1 0 * y 0 + A 1 1 * y 1) := by
  simp only [inner_finTwo_eq, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]

private lemma inner_self_unit {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]

private lemma star_mul_self_of_norm_one {ω : ℂ} (hω : ‖ω‖ = 1) :
    star ω * ω = 1 := by
  rw [RCLike.star_def, mul_comm, RCLike.mul_conj, hω, RCLike.ofReal_one, one_pow]

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (hx : x ≠ 0) : ‖((‖x‖ : ℂ))⁻¹ • x‖ = 1 := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

private lemma quartic_nonneg_double_root {a₄ a₃ a₂ a₁ a₀ x₁ : ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
    (hz₁ : a₄ * x₁ ^ 4 + a₃ * x₁ ^ 3 + a₂ * x₁ ^ 2 + a₁ * x₁ + a₀ = 0) :
    ∃ q₁ q₀ : ℝ, ∀ t : ℝ,
      a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ =
        (t - x₁) ^ 2 * (a₄ * t ^ 2 + q₁ * t + q₀) := by
  let q₁ : ℝ := a₃ + 2 * a₄ * x₁
  let q₀ : ℝ := a₂ + 2 * a₃ * x₁ + 3 * a₄ * x₁ ^ 2
  let r₁ : ℝ := a₁ + 2 * a₂ * x₁ + 3 * a₃ * x₁ ^ 2 + 4 * a₄ * x₁ ^ 3
  have hid : ∀ t : ℝ, a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ =
      (t - x₁) ^ 2 * (a₄ * t ^ 2 + q₁ * t + q₀) + r₁ * (t - x₁) := by
    intro t; dsimp only [q₁, q₀, r₁]; linear_combination hz₁
  have hr₁ : r₁ = 0 := by
    by_contra hrne
    let M : ℝ := |a₄| * (|x₁| + 1) ^ 2 + |q₁| * (|x₁| + 1) + |q₀| + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := min 1 (|r₁| / (2 * M))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    let s : ℝ := if 0 < r₁ then -ε else ε
    have hs_abs : |s| = ε := by dsimp only [s]; split_ifs <;> simp [abs_of_pos hε_pos]
    have hxs : |x₁ + s| ≤ |x₁| + 1 :=
      (abs_add_le x₁ s).trans (by linarith [hs_abs, min_le_left 1 (|r₁| / (2 * M))])
    have hq_bnd : |a₄ * (x₁ + s) ^ 2 + q₁ * (x₁ + s) + q₀| ≤ M := by
      calc _ ≤ |a₄ * (x₁ + s) ^ 2 + q₁ * (x₁ + s)| + |q₀| := abs_add_le _ _
        _ ≤ |a₄| * |x₁ + s| ^ 2 + |q₁| * |x₁ + s| + |q₀| := by
            have := abs_add_le (a₄ * (x₁ + s) ^ 2) (q₁ * (x₁ + s))
            simp only [abs_mul, abs_pow] at this; linarith
        _ ≤ M := by
            dsimp only [M]
            nlinarith [abs_nonneg a₄, abs_nonneg q₁, abs_nonneg (x₁ + s),
              pow_le_pow_left₀ (abs_nonneg (x₁ + s)) hxs 2]
    have hrs : r₁ * s = -(|r₁| * ε) := by
      dsimp only [s]; split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · push Not at hpos; rw [abs_of_neg (lt_of_le_of_ne hpos hrne)]; ring
    have hval := hnonneg (x₁ + s)
    rw [hid (x₁ + s), add_sub_cancel_left] at hval
    have hquad_term : s ^ 2 * (a₄ * (x₁ + s) ^ 2 + q₁ * (x₁ + s) + q₀) ≤ ε ^ 2 * M := by
      rw [← sq_abs, hs_abs]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq_bnd) (sq_nonneg ε)
    have hεM : ε ^ 2 * M ≤ |r₁| * ε / 2 := by
      calc _ = ε * (M * ε) := by ring
        _ ≤ ε * (M * (|r₁| / (2 * M))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le) hε_pos.le
        _ = |r₁| * ε / 2 := by field_simp [hM_pos.ne']
    have hr_pos : 0 < |r₁| * ε := mul_pos (abs_pos.mpr hrne) hε_pos
    linarith
  exact ⟨q₁, q₀, fun t ↦ by rw [hid t, hr₁, zero_mul, add_zero]⟩

private lemma quartic_nonneg_three_roots_false {a₄ a₃ a₂ a₁ a₀ x₁ x₂ x₃ : ℝ}
    (ha₄ : 0 < a₄) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hnonneg : ∀ t : ℝ, 0 ≤ a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
    (hz₁ : a₄ * x₁ ^ 4 + a₃ * x₁ ^ 3 + a₂ * x₁ ^ 2 + a₁ * x₁ + a₀ = 0)
    (hz₂ : a₄ * x₂ ^ 4 + a₃ * x₂ ^ 3 + a₂ * x₂ ^ 2 + a₁ * x₂ + a₀ = 0)
    (hz₃ : a₄ * x₃ ^ 4 + a₃ * x₃ ^ 3 + a₂ * x₃ ^ 2 + a₁ * x₃ + a₀ = 0) : False := by
  obtain ⟨q₁, q₀, hid₁⟩ := quartic_nonneg_double_root hnonneg hz₁
  have hnonneg₂ : ∀ t : ℝ, 0 ≤ 0 * t ^ 4 + 0 * t ^ 3 + a₄ * t ^ 2 + q₁ * t + q₀ := by
    intro t
    by_cases ht1 : t = x₁
    · rw [ht1]
      by_contra hlt; push Not at hlt
      set v : ℝ := a₄ * x₁ ^ 2 + q₁ * x₁ + q₀
      have hv_neg : v < 0 := by dsimp only [v]; linarith
      let B : ℝ := |2 * a₄ * x₁ + q₁| + a₄ + 1
      have hB_pos : 0 < B := by positivity
      let δ : ℝ := min 1 (-v / (2 * B))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (neg_pos.mpr hv_neg) (by positivity))
      have h1 := hnonneg (x₁ + δ)
      rw [hid₁ (x₁ + δ), add_sub_cancel_left] at h1
      have hq1 : 0 ≤ a₄ * (x₁ + δ) ^ 2 + q₁ * (x₁ + δ) + q₀ :=
        nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos hδ_pos)
      have hdiff : a₄ * (x₁ + δ) ^ 2 + q₁ * (x₁ + δ) + q₀ - v ≤ B * δ := by
        have hexp : a₄ * (x₁ + δ) ^ 2 + q₁ * (x₁ + δ) + q₀ - v =
            (2 * a₄ * x₁ + q₁) * δ + a₄ * δ ^ 2 := by dsimp only [v]; ring
        rw [hexp]
        have h1' : (2 * a₄ * x₁ + q₁) * δ ≤ |2 * a₄ * x₁ + q₁| * δ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hδ_pos.le
        have h2' : a₄ * δ ^ 2 ≤ a₄ * δ :=
          mul_le_mul_of_nonneg_left (by nlinarith [min_le_left 1 (-v / (2 * B)), hδ_pos]) ha₄.le
        dsimp only [B]; nlinarith
      have hBδ : B * δ ≤ -v / 2 := by
        calc _ ≤ B * (-v / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le
          _ = -v / 2 := by field_simp [hB_pos.ne']
      linarith
    · have hv := hnonneg t; rw [hid₁ t] at hv
      have hq := nonneg_of_mul_nonneg_right hv (sq_pos_of_ne_zero (sub_ne_zero.mpr ht1))
      linarith
  have hz₂' : 0 * x₂ ^ 4 + 0 * x₂ ^ 3 + a₄ * x₂ ^ 2 + q₁ * x₂ + q₀ = 0 := by
    have hv := hid₁ x₂; rw [hz₂] at hv
    have := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr h12.symm))
    linarith
  obtain ⟨r₁, r₀, hid₂⟩ := quartic_nonneg_double_root hnonneg₂ hz₂'
  have hr_eq : ∀ t : ℝ, a₄ * t ^ 2 + q₁ * t + q₀ = a₄ * (t - x₂) ^ 2 := by
    intro t
    have h := hid₂ t; have hp := hid₂ (x₂ + 1); have hm := hid₂ (x₂ - 1)
    simp only [zero_mul, zero_add] at h hp hm
    have hdiff1 : ((x₂ + 1) - x₂) ^ 2 = (1 : ℝ) := by ring
    have hdiff2 : ((x₂ - 1) - x₂) ^ 2 = (1 : ℝ) := by ring
    rw [hdiff1] at hp
    rw [hdiff2] at hm
    have hlin_nonneg : ∀ s : ℝ, 0 ≤ r₁ * s + r₀ := by
      intro s
      by_cases hs : s = x₂
      · rw [hs]
        have hn1 := hnonneg₂ (x₂ + 1); have hn2 := hnonneg₂ (x₂ - 1)
        simp only [zero_mul, zero_add] at hn1 hn2
        rw [hp, one_mul] at hn1; rw [hm, one_mul] at hn2
        linarith
      · have h1 := hid₂ s; have hn := hnonneg₂ s
        simp only [zero_mul, zero_add] at h1 hn; rw [h1] at hn
        exact nonneg_of_mul_nonneg_right hn (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))
    have hr1_0 : r₁ = 0 := by
      by_contra hr1
      have hneg := hlin_nonneg (-(r₀ + 1) / r₁)
      have hval : r₁ * (-(r₀ + 1) / r₁) + r₀ = -1 := by field_simp [hr1]; ring
      linarith
    rw [hr1_0] at hp hm
    have hq1 : q₁ + 2 * a₄ * x₂ = 0 := by linear_combination (hp - hm) / 2
    have hq0 : q₀ + q₁ * x₂ + a₄ * x₂ ^ 2 = 0 := by linear_combination hz₂'
    have hr0_a4 : r₀ = a₄ := by linear_combination -hp + hq1 + hq0
    linear_combination h + (t - x₂) ^ 2 * (t * hr1_0 + hr0_a4)
  have hv3 := hid₁ x₃
  rw [hz₃, hr_eq x₃] at hv3
  have hpos3 : 0 < (x₃ - x₁) ^ 2 * (a₄ * (x₃ - x₂) ^ 2) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h13.symm))
      (mul_pos ha₄ (sq_pos_of_ne_zero (sub_ne_zero.mpr h23.symm)))
  linarith

private lemma exists_unitary_conj_upperTriangular_finTwo (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ l₁ b l₂ : ℂ,
      Uᴴ * T * U = Matrix.of ![![l₁, b], ![0, l₂]] := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 -
    Polynomial.C (T 0 0 + T 1 1) * Polynomial.X + Polynomial.C (T 0 0 * T 1 1 - T 0 1 * T 1 0)
  have hdeg : P.degree ≠ 0 := by
    intro h0
    have h2 : P.coeff 2 = 0 := by rw [Polynomial.eq_C_of_degree_eq_zero h0]; simp
    simp [P] at h2
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P hdeg
  simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hμ
  have hdet : (T 0 0 - μ) * (T 1 1 - μ) - T 0 1 * T 1 0 = 0 := by linear_combination hμ
  have hex : ∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧ T.toEuclideanLin v = μ • v := by
    have hsolve : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ T *ᵥ w = μ • w := by
      by_cases h0 : T 0 0 - μ = 0 ∧ T 0 1 = 0
      · by_cases h1 : T 1 0 = 0 ∧ T 1 1 - μ = 0
        · refine ⟨![1, 0], fun hw ↦ by simpa using congrFun hw 0, ?_⟩
          ext i; fin_cases i
          · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, mul_one,
              mul_zero, add_zero]
            linear_combination h0.1
          · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.mk_one, Pi.smul_apply, smul_eq_mul, h1.1, zero_mul,
              mul_zero, add_zero]
        · refine ⟨![T 1 1 - μ, -T 1 0], fun hw ↦ h1
            ⟨neg_eq_zero.mp (by simpa using congrFun hw 1), by simpa using congrFun hw 0⟩, ?_⟩
          ext i; fin_cases i
          · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0.2, zero_mul,
              add_zero]
            linear_combination (T 1 1 - μ) * h0.1
          · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      · refine ⟨![T 0 1, -(T 0 0 - μ)], fun hw ↦ h0
          ⟨neg_eq_zero.mp (by simpa using congrFun hw 1), by simpa using congrFun hw 0⟩, ?_⟩
        ext i; fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet
    obtain ⟨w, hw_ne, hTw⟩ := hsolve
    refine ⟨WithLp.toLp 2 w, fun hv0 ↦ hw_ne (congrArg WithLp.ofLp hv0), ?_⟩
    exact WithLp.ofLp_injective 2 hTw
  obtain ⟨v, hv_ne, hv_eig⟩ := hex
  let e₁ : EuclideanSpace ℂ (Fin 2) := ((‖v‖ : ℂ))⁻¹ • v
  have he₁ : ‖e₁‖ = 1 := norm_inv_norm_smul hv_ne
  have he₁_eig : T.toEuclideanLin e₁ = μ • e₁ := by
    dsimp only [e₁]; rw [map_smul, hv_eig, smul_comm]
  let e₂ : EuclideanSpace ℂ (Fin 2) := orthComplementFinTwo e₁
  have he₂ : ‖e₂‖ = 1 := norm_orthComplementFinTwo he₁
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := inner_orthComplementFinTwo e₁
  let U := unitaryOfOrthonormalFinTwo he₁ he₂ he₁₂
  have hU := unitaryOfOrthonormalFinTwo_mem_unitaryGroup he₁ he₂ he₁₂
  refine ⟨U, hU, (Uᴴ * T * U) 0 0, (Uᴴ * T * U) 0 1, (Uᴴ * T * U) 1 1, ?_⟩
  have h10 : (Uᴴ * T * U) 1 0 = 0 := by
    have hcomp : (Uᴴ * T * U) 1 0 = ⟪e₂, T.toEuclideanLin e₁⟫_ℂ := by
      simp only [U, Matrix.mul_apply, conjTranspose_apply, unitaryOfOrthonormalFinTwo_apply,
        Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, inner_toEuclideanLin_finTwo]
      ring
    rw [hcomp, he₁_eig, inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) e₂ e₁, he₁₂, map_zero,
      mul_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10]

private lemma isUnit_of_conjTranspose_mulVec_ne_zero_finTwo
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → Aᴴ *ᵥ x.ofLp ≠ 0) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hdet' : Aᴴ.det = 0 := by rw [Matrix.det_conjTranspose, hdet, star_zero]
  rw [Matrix.det_fin_two] at hdet'
  have hex : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ Aᴴ *ᵥ v = 0 := by
    by_cases h0 : Aᴴ 0 0 = 0 ∧ Aᴴ 0 1 = 0
    · by_cases h1 : Aᴴ 1 0 = 0 ∧ Aᴴ 1 1 = 0
      · exact ⟨![1, 0], fun hv ↦ by simpa using congrFun hv 0, by
          ext i; fin_cases i <;>
            simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Pi.zero_apply, h0.1, h0.2,
              h1.1, h1.2, zero_mul, mul_zero, add_zero]⟩
      · refine ⟨![Aᴴ 1 1, -Aᴴ 1 0], fun hv ↦ h1
          ⟨neg_eq_zero.mp (by simpa using congrFun hv 1), by simpa using congrFun hv 0⟩, ?_⟩
        ext i; fin_cases i
        · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.zero_eta, Pi.zero_apply]
          linear_combination hdet'
        · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.mk_one, Pi.zero_apply]
          ring
    · refine ⟨![Aᴴ 0 1, -Aᴴ 0 0], fun hv ↦ h0
        ⟨neg_eq_zero.mp (by simpa using congrFun hv 1), by simpa using congrFun hv 0⟩, ?_⟩
      ext i; fin_cases i
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta, Pi.zero_apply]
        ring
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.zero_apply, Fin.mk_one, Fin.isValue]
        linear_combination -hdet'
  obtain ⟨v, hv_ne, hv0⟩ := hex
  let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hy_ne : y ≠ 0 := fun hy0 ↦ hv_ne (congrArg WithLp.ofLp hy0)
  let x : EuclideanSpace ℂ (Fin 2) := ((‖y‖ : ℂ))⁻¹ • y
  apply h x (norm_inv_norm_smul hy_ne)
  have hxi : x.ofLp = ((‖y‖ : ℂ))⁻¹ • v := rfl
  rw [hxi, Matrix.mulVec_smul, hv0, smul_zero]

private lemma unique_circle_max_point
    {x₀ y₀ R_sq : ℝ}
    (hR : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → (x₀ + x) ^ 2 + (y₀ + y) ^ 2 ≤ R_sq)
    (hxy0 : x₀ ≠ 0 ∨ y₀ ≠ 0) {p : ℝ × ℝ}
    (hell : p.1 ^ 2 + p.2 ^ 2 = 1) (hrad : (x₀ + p.1) ^ 2 + (y₀ + p.2) ^ 2 = R_sq) :
    p = (x₀ / Real.sqrt (x₀ ^ 2 + y₀ ^ 2), y₀ / Real.sqrt (x₀ ^ 2 + y₀ ^ 2)) := by
  set s : ℝ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    rcases hxy0 with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y₀]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x₀])
  have hs_sq : s ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hq_le := hR (x₀ / s) (y₀ / s) (by
    rw [div_pow, div_pow, ← add_div, ← hs_sq, div_self (sq_pos_of_pos hs_pos).ne'])
  have hq_val : (x₀ + x₀ / s) ^ 2 + (y₀ + y₀ / s) ^ 2 = (s + 1) ^ 2 := by
    have hexp : (x₀ + x₀ / s) ^ 2 + (y₀ + y₀ / s) ^ 2 =
        (x₀ ^ 2 + y₀ ^ 2) * (1 + 1 / s) ^ 2 := by ring
    rw [hexp, ← hs_sq]; field_simp [hs_pos.ne']
  have hcs : x₀ * p.1 + y₀ * p.2 ≤ s := by
    have hsq : (x₀ * p.1 + y₀ * p.2) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq]; nlinarith [sq_nonneg (x₀ * p.2 - y₀ * p.1)]
    nlinarith [hs_pos]
  have hp_le : (x₀ + p.1) ^ 2 + (y₀ + p.2) ^ 2 ≤ (s + 1) ^ 2 := by
    calc (x₀ + p.1) ^ 2 + (y₀ + p.2) ^ 2
        = x₀ ^ 2 + y₀ ^ 2 + (p.1 ^ 2 + p.2 ^ 2) + 2 * (x₀ * p.1 + y₀ * p.2) := by ring
      _ = s ^ 2 + 1 + 2 * (x₀ * p.1 + y₀ * p.2) := by rw [← hs_sq, hell]
      _ ≤ s ^ 2 + 1 + 2 * s := by linarith only [hcs]
      _ = (s + 1) ^ 2 := by ring
  have hcs_ge : s ≤ x₀ * p.1 + y₀ * p.2 := by
    have hsr : (s + 1) ^ 2 = R_sq := by linarith only [hq_le, hq_val, hrad, hp_le]
    have h1 : (s + 1) ^ 2 ≤ s ^ 2 + 1 + 2 * (x₀ * p.1 + y₀ * p.2) :=
      le_of_eq (by linear_combination hsr - hrad - hs_sq + hell)
    linarith only [h1]
  have hcs_eq : x₀ * p.1 + y₀ * p.2 = s := le_antisymm hcs hcs_ge
  have hlag : (x₀ * p.2 - y₀ * p.1) ^ 2 = 0 := by
    have hid : s ^ 2 * 1 = s ^ 2 + (x₀ * p.2 - y₀ * p.1) ^ 2 := by
      calc s ^ 2 * 1 = (x₀ ^ 2 + y₀ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by rw [hs_sq, hell]
        _ = (x₀ * p.1 + y₀ * p.2) ^ 2 + (x₀ * p.2 - y₀ * p.1) ^ 2 := by ring
        _ = s ^ 2 + (x₀ * p.2 - y₀ * p.1) ^ 2 := by rw [hcs_eq]
    linarith only [hid]
  have hcross : x₀ * p.2 = y₀ * p.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hlag)
  ext
  · change p.1 = x₀ / s; apply mul_left_cancel₀ hs_pos.ne'
    have h1 : s * p.1 = x₀ * (p.1 ^ 2 + p.2 ^ 2) := by
      linear_combination -p.1 * hcs_eq - p.2 * hcross
    rw [h1, hell, mul_one, mul_div_cancel₀ _ hs_pos.ne']
  · change p.2 = y₀ / s; apply mul_left_cancel₀ hs_pos.ne'
    have h1 : s * p.2 = y₀ * (p.1 ^ 2 + p.2 ^ 2) := by
      linear_combination -p.2 * hcs_eq + p.1 * hcross
    rw [h1, hell, mul_one, mul_div_cancel₀ _ hs_pos.ne']

private lemma card_le_two_axis_ellipse_max_points
    {A_sq x₀ R_sq : ℝ} (hA : 1 < A_sq)
    (hR : ∀ x y : ℝ, x ^ 2 / A_sq + y ^ 2 = 1 → (x₀ + x) ^ 2 + y ^ 2 ≤ R_sq)
    {p₁ p₂ p₃ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 / A_sq + p₁.2 ^ 2 = 1 ∧ (x₀ + p₁.1) ^ 2 + p₁.2 ^ 2 = R_sq)
    (hp₂ : p₂.1 ^ 2 / A_sq + p₂.2 ^ 2 = 1 ∧ (x₀ + p₂.1) ^ 2 + p₂.2 ^ 2 = R_sq)
    (hp₃ : p₃.1 ^ 2 / A_sq + p₃.2 ^ 2 = 1 ∧ (x₀ + p₃.1) ^ 2 + p₃.2 ^ 2 = R_sq) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  have hA_pos : 0 < A_sq := by linarith
  set c₀ : ℝ := 1 - 1 / A_sq
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; rw [sub_pos, div_lt_one hA_pos]; exact hA
  set d₀ : ℝ := x₀ ^ 2 + 1 - R_sq
  have hline : ∀ p : ℝ × ℝ,
      p.1 ^ 2 / A_sq + p.2 ^ 2 = 1 → (x₀ + p.1) ^ 2 + p.2 ^ 2 = R_sq →
      c₀ * p.1 ^ 2 + 2 * x₀ * p.1 + d₀ = 0 := by
    intro p hell hrad
    have h1 : p.1 ^ 2 / A_sq = p.1 ^ 2 * (1 / A_sq) := by ring
    dsimp only [c₀, d₀]; linear_combination hrad - hell + h1
  by_cases hx₀ : x₀ = 0
  · have hzero : ∀ p : ℝ × ℝ,
        p.1 ^ 2 / A_sq + p.2 ^ 2 = 1 → (x₀ + p.1) ^ 2 + p.2 ^ 2 = R_sq →
        p = (Real.sqrt A_sq, 0) ∨ p = (-Real.sqrt A_sq, 0) := by
      intro p hell hrad
      have hA_le := hR (Real.sqrt A_sq) 0 (by
        rw [Real.sq_sqrt hA_pos.le, div_self hA_pos.ne', zero_pow (by decide : 2 ≠ 0), add_zero])
      simp only [hx₀, zero_add, Real.sq_sqrt hA_pos.le, zero_pow (by decide : 2 ≠ 0),
        add_zero] at hA_le hrad
      have hp2_zero : p.2 = 0 := by
        have h3 : p.1 ^ 2 = A_sq * (1 - p.2 ^ 2) := by
          have h2 : p.1 ^ 2 / A_sq = 1 - p.2 ^ 2 := by linarith
          field_simp [hA_pos.ne'] at h2; linarith
        have hsq0 : (A_sq - 1) * p.2 ^ 2 = A_sq - R_sq := by linarith
        have hgap : 0 < A_sq - 1 := by linarith
        have hp2_sq : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.2]
        exact sq_eq_zero_iff.mp hp2_sq
      have hp1_sq : p.1 ^ 2 = Real.sqrt A_sq ^ 2 := by
        rw [Real.sq_sqrt hA_pos.le]
        rw [hp2_zero, zero_pow (by decide : 2 ≠ 0), add_zero, div_eq_one_iff_eq hA_pos.ne'] at hell
        exact hell
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp1_sq with hpos | hneg
      · exact Or.inl (Prod.ext hpos hp2_zero)
      · exact Or.inr (Prod.ext hneg hp2_zero)
    rcases hzero p₁ hp₁.1 hp₁.2 with h1 | h1 <;>
      rcases hzero p₂ hp₂.1 hp₂.2 with h2 | h2 <;>
      rcases hzero p₃ hp₃.1 hp₃.2 with h3 | h3
    all_goals first
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (Or.inl (h1.trans h3.symm))
      | exact Or.inr (Or.inr (h2.trans h3.symm))
  · have hx_sign : ∀ p : ℝ × ℝ,
        p.1 ^ 2 / A_sq + p.2 ^ 2 = 1 → (x₀ + p.1) ^ 2 + p.2 ^ 2 = R_sq → 0 ≤ x₀ * p.1 := by
      intro p hell hrad; have hneg_le := hR (-p.1) p.2 (by simpa using hell); linarith
    have hxeq : ∀ a b : ℝ × ℝ,
        a.1 ^ 2 / A_sq + a.2 ^ 2 = 1 → (x₀ + a.1) ^ 2 + a.2 ^ 2 = R_sq →
        b.1 ^ 2 / A_sq + b.2 ^ 2 = 1 → (x₀ + b.1) ^ 2 + b.2 ^ 2 = R_sq → a.1 = b.1 := by
      intro a b ha1 ha2 hb1 hb2; by_contra hab
      have hla := hline a ha1 ha2; have hlb := hline b hb1 hb2
      have hsum : a.1 + b.1 = -2 * x₀ / c₀ := by
        have hsub : (a.1 - b.1) * (c₀ * (a.1 + b.1) + 2 * x₀) = 0 := by linear_combination hla - hlb
        have hfac := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab)
        field_simp [hc₀_pos.ne']; linarith
      have hsa := hx_sign a ha1 ha2; have hsb := hx_sign b hb1 hb2
      have hx0_sq : 0 < 2 * x₀ ^ 2 / c₀ := by positivity
      have hneg_eq : x₀ * a.1 + x₀ * b.1 = -(2 * x₀ ^ 2 / c₀) := by
        calc x₀ * a.1 + x₀ * b.1 = x₀ * (a.1 + b.1) := by ring
          _ = x₀ * (-2 * x₀ / c₀) := by rw [hsum]
          _ = -(2 * x₀ ^ 2 / c₀) := by ring
      linarith
    have hx12 := hxeq p₁ p₂ hp₁.1 hp₁.2 hp₂.1 hp₂.2
    have hx13 := hxeq p₁ p₃ hp₁.1 hp₁.2 hp₃.1 hp₃.2
    have hyeq : ∀ a b : ℝ × ℝ, a.1 = b.1 →
        a.1 ^ 2 / A_sq + a.2 ^ 2 = 1 → b.1 ^ 2 / A_sq + b.2 ^ 2 = 1 → a.2 = b.2 ∨ a.2 = -b.2 := by
      intro a b hxab ha1 hb1; rw [hxab] at ha1; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases hyeq p₁ p₂ hx12 hp₁.1 hp₂.1 with hy12 | hy12
    · exact Or.inl (Prod.ext hx12 hy12)
    · rcases hyeq p₁ p₃ hx13 hp₁.1 hp₃.1 with hy13 | hy13
      · exact Or.inr (Or.inl (Prod.ext hx13 hy13))
      · exact Or.inr (Or.inr (Prod.ext (hx12.symm.trans hx13) (by linarith)))

private lemma card_le_two_ellipse_max_points
    {A_sq x₀ y₀ R_sq : ℝ} (hA : 1 ≤ A_sq)
    (hR : ∀ x y : ℝ, x ^ 2 / A_sq + y ^ 2 = 1 → (x₀ + x) ^ 2 + (y₀ + y) ^ 2 ≤ R_sq)
    (hne : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ 1 < A_sq)
    {p₁ p₂ p₃ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 / A_sq + p₁.2 ^ 2 = 1 ∧ (x₀ + p₁.1) ^ 2 + (y₀ + p₁.2) ^ 2 = R_sq)
    (hp₂ : p₂.1 ^ 2 / A_sq + p₂.2 ^ 2 = 1 ∧ (x₀ + p₂.1) ^ 2 + (y₀ + p₂.2) ^ 2 = R_sq)
    (hp₃ : p₃.1 ^ 2 / A_sq + p₃.2 ^ 2 = 1 ∧ (x₀ + p₃.1) ^ 2 + (y₀ + p₃.2) ^ 2 = R_sq) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  have hA_pos : 0 < A_sq := by linarith
  by_cases hA1 : A_sq = 1
  · have hxy0 : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
      rcases hne with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith
    have hR' : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → (x₀ + x) ^ 2 + (y₀ + y) ^ 2 ≤ R_sq := fun x y h ↦
      hR x y (by rw [hA1, div_one]; exact h)
    have h1 := unique_circle_max_point hR' hxy0
      (by have h := hp₁.1; rwa [hA1, div_one] at h) hp₁.2
    have h2 := unique_circle_max_point hR' hxy0
      (by have h := hp₂.1; rwa [hA1, div_one] at h) hp₂.2
    rw [h1, h2]; exact Or.inl rfl
  · have hA_gt : 1 < A_sq := lt_of_le_of_ne hA (Ne.symm hA1)
    by_cases hy₀ : y₀ = 0
    · simp only [hy₀, zero_add] at hR hp₁ hp₂ hp₃
      exact card_le_two_axis_ellipse_max_points hA_gt hR hp₁ hp₂ hp₃
    · set c₀ : ℝ := 1 - 1 / A_sq
      have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; rw [sub_pos, div_lt_one hA_pos]; exact hA_gt
      set d₀ : ℝ := x₀ ^ 2 + y₀ ^ 2 + 1 - R_sq
      have hline : ∀ p : ℝ × ℝ,
          p.1 ^ 2 / A_sq + p.2 ^ 2 = 1 → (x₀ + p.1) ^ 2 + (y₀ + p.2) ^ 2 = R_sq →
          c₀ * p.1 ^ 2 + 2 * x₀ * p.1 + 2 * y₀ * p.2 + d₀ = 0 := by
        intro p hell hrad
        have h1 : p.1 ^ 2 / A_sq = p.1 ^ 2 * (1 / A_sq) := by ring
        dsimp only [c₀, d₀]; linear_combination hrad - hell + h1
      by_contra hdistinct; push Not at hdistinct; obtain ⟨h12, h13, h23⟩ := hdistinct
      have hx_ne : ∀ a b : ℝ × ℝ,
          a.1 ^ 2 / A_sq + a.2 ^ 2 = 1 → (x₀ + a.1) ^ 2 + (y₀ + a.2) ^ 2 = R_sq →
          b.1 ^ 2 / A_sq + b.2 ^ 2 = 1 → (x₀ + b.1) ^ 2 + (y₀ + b.2) ^ 2 = R_sq →
          a ≠ b → a.1 ≠ b.1 := by
        intro a b ha1 ha2 hb1 hb2 hab hxab; apply hab; ext
        · exact hxab
        · have hla := hline a ha1 ha2; have hlb := hline b hb1 hb2; rw [hxab] at hla
          have hy_diff : 2 * y₀ * (a.2 - b.2) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hy_diff).resolve_left (mul_ne_zero two_ne_zero hy₀))
      have hnonneg_q : ∀ t : ℝ,
          0 ≤ (c₀ ^ 2) * t ^ 4 + (4 * c₀ * x₀) * t ^ 3 +
            (2 * c₀ * d₀ + 4 * x₀ ^ 2 + 4 * y₀ ^ 2 / A_sq) * t ^ 2 +
            (4 * x₀ * d₀) * t + (d₀ ^ 2 - 4 * y₀ ^ 2) := by
        intro t
        set L_t : ℝ := c₀ * t ^ 2 + 2 * x₀ * t + d₀
        have hid_q : (c₀ ^ 2) * t ^ 4 + (4 * c₀ * x₀) * t ^ 3 +
            (2 * c₀ * d₀ + 4 * x₀ ^ 2 + 4 * y₀ ^ 2 / A_sq) * t ^ 2 +
            (4 * x₀ * d₀) * t + (d₀ ^ 2 - 4 * y₀ ^ 2) =
            (-L_t) ^ 2 - 4 * y₀ ^ 2 * (1 - t ^ 2 / A_sq) := by
          have h1 : 4 * y₀ ^ 2 * (t ^ 2 / A_sq) = (4 * y₀ ^ 2 / A_sq) * t ^ 2 := by ring
          dsimp only [L_t]; linear_combination h1
        rw [hid_q]
        by_cases ht_le : t ^ 2 / A_sq ≤ 1
        · set u : ℝ := Real.sqrt (1 - t ^ 2 / A_sq)
          have hu_sq : u ^ 2 = 1 - t ^ 2 / A_sq := Real.sq_sqrt (by linarith)
          have hplus := hR t u (by linarith)
          have hminus := hR t (-u) (by linarith [show (-u) ^ 2 = u ^ 2 by ring])
          have hL_eq : L_t = (x₀ + t) ^ 2 + y₀ ^ 2 + u ^ 2 - R_sq := by
            have h1 : t ^ 2 / A_sq = t ^ 2 * (1 / A_sq) := by ring
            dsimp only [L_t, c₀, d₀]; linear_combination -hu_sq - h1
          have hL_abs : 2 * |y₀| * u ≤ -L_t := by
            by_cases hyp : 0 ≤ y₀
            · rw [abs_of_nonneg hyp]; linarith
            · push Not at hyp; rw [abs_of_neg hyp]; linarith
          have hL_sq : (2 * |y₀| * u) ^ 2 ≤ (-L_t) ^ 2 := pow_le_pow_left₀ (by positivity) hL_abs 2
          have h2 : (2 * |y₀| * u) ^ 2 = 4 * y₀ ^ 2 * (1 - t ^ 2 / A_sq) := by
            rw [← hu_sq]; linear_combination 4 * u ^ 2 * sq_abs y₀
          linarith
        · push Not at ht_le; nlinarith [sq_nonneg (-L_t), sq_nonneg y₀]
      have hroot_q : ∀ p : ℝ × ℝ,
          p.1 ^ 2 / A_sq + p.2 ^ 2 = 1 → (x₀ + p.1) ^ 2 + (y₀ + p.2) ^ 2 = R_sq →
          (c₀ ^ 2) * p.1 ^ 4 + (4 * c₀ * x₀) * p.1 ^ 3 +
            (2 * c₀ * d₀ + 4 * x₀ ^ 2 + 4 * y₀ ^ 2 / A_sq) * p.1 ^ 2 +
            (4 * x₀ * d₀) * p.1 + (d₀ ^ 2 - 4 * y₀ ^ 2) = 0 := by
        intro p hell hrad
        have hl := hline p hell hrad
        have hLp : c₀ * p.1 ^ 2 + 2 * x₀ * p.1 + d₀ = -2 * y₀ * p.2 := by linarith
        have h1 : 4 * y₀ ^ 2 * (p.1 ^ 2 / A_sq) = (4 * y₀ ^ 2 / A_sq) * p.1 ^ 2 := by ring
        linear_combination (c₀ * p.1 ^ 2 + 2 * x₀ * p.1 + d₀ - 2 * y₀ * p.2) * hLp +
          4 * y₀ ^ 2 * hell + h1
      exact quartic_nonneg_three_roots_false (sq_pos_of_pos hc₀_pos)
        (hx_ne p₁ p₂ hp₁.1 hp₁.2 hp₂.1 hp₂.2 h12)
        (hx_ne p₁ p₃ hp₁.1 hp₁.2 hp₃.1 hp₃.2 h13)
        (hx_ne p₂ p₃ hp₂.1 hp₂.2 hp₃.1 hp₃.2 h23)
        hnonneg_q (hroot_q p₁ hp₁.1 hp₁.2) (hroot_q p₂ hp₂.1 hp₂.2) (hroot_q p₃ hp₃.1 hp₃.2)

private lemma ellipse_interior_not_max
    {A_sq x₀ y₀ R_sq px py : ℝ} (hA : 1 ≤ A_sq) (hR_pos : 0 < R_sq)
    (hR_ell : ∀ X Y : ℝ, X ^ 2 / A_sq + Y ^ 2 ≤ 1 → (x₀ + X) ^ 2 + (y₀ + Y) ^ 2 ≤ R_sq)
    (hrad : (x₀ + px) ^ 2 + (y₀ + py) ^ 2 = R_sq) :
    ¬(px ^ 2 / A_sq + py ^ 2 < 1) := by
  have hA_pos : 0 < A_sq := by linarith
  intro hlt
  set q_val : ℝ := px ^ 2 / A_sq + py ^ 2
  set vx : ℝ := x₀ + px
  set vy : ℝ := y₀ + py
  have hv_sq : vx ^ 2 + vy ^ 2 = R_sq := hrad
  let M_dir : ℝ := vx ^ 2 / A_sq + vy ^ 2 + 1
  have hM_pos : 0 < M_dir := by positivity
  let ε : ℝ := min ((1 - q_val) / 2) ((1 - q_val) / (2 * M_dir))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_le1 : ε ≤ (1 - q_val) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - q_val) / (2 * M_dir) := min_le_right _ _
  have hell_new : (px + ε * vx) ^ 2 / A_sq + (py + ε * vy) ^ 2 ≤ 1 := by
    have hcs1 : (px + ε * vx) ^ 2 ≤ (1 + ε) * (px ^ 2 + ε * vx ^ 2) := by
      nlinarith [sq_nonneg (px - vx), hε_pos]
    have hcs2 : (py + ε * vy) ^ 2 ≤ (1 + ε) * (py ^ 2 + ε * vy ^ 2) := by
      nlinarith [sq_nonneg (py - vy), hε_pos]
    have hdiv : (px + ε * vx) ^ 2 / A_sq + (py + ε * vy) ^ 2 ≤
        (1 + ε) * (q_val + ε * (vx ^ 2 / A_sq + vy ^ 2)) := by
      have h1 := div_le_div_of_nonneg_right hcs1 hA_pos.le
      dsimp only [q_val]
      have h2 : (1 + ε) * (px ^ 2 + ε * vx ^ 2) / A_sq + (1 + ε) * (py ^ 2 + ε * vy ^ 2) =
          (1 + ε) * (px ^ 2 / A_sq + py ^ 2 + ε * (vx ^ 2 / A_sq + vy ^ 2)) := by
        field_simp [hA_pos.ne']; ring
      linarith
    have hprod1 : ε * (vx ^ 2 / A_sq + vy ^ 2) ≤ (1 - q_val) / 2 := by
      have hM_gt : vx ^ 2 / A_sq + vy ^ 2 ≤ M_dir := by dsimp only [M_dir]; linarith
      calc ε * (vx ^ 2 / A_sq + vy ^ 2)
          ≤ ((1 - q_val) / (2 * M_dir)) * M_dir :=
            mul_le_mul hε_le2 hM_gt (by positivity) (by positivity)
        _ = (1 - q_val) / 2 := by field_simp [hM_pos.ne']
    have hq_nonneg : 0 ≤ q_val := by dsimp only [q_val]; positivity
    nlinarith [sq_nonneg (1 - q_val)]
  have hrad_le := hR_ell (px + ε * vx) (py + ε * vy) hell_new
  have hid : (x₀ + (px + ε * vx)) ^ 2 + (y₀ + (py + ε * vy)) ^ 2 = (1 + ε) ^ 2 * R_sq := by
    rw [← hv_sq]; dsimp only [vx, vy]; ring
  rw [hid] at hrad_le
  nlinarith [hR_pos, sq_pos_of_pos hε_pos]

private lemma exists_finTwo_maximizer_rays
    {l₁ b l₂ : ℂ} (hT2 : (Matrix.of ![![l₁, b], ![0, l₂]]) ^ 2 ≠ 0)
    (hnonscal : ∀ μ : ℂ, Matrix.of ![![l₁, b], ![0, l₂]] ≠ μ • 1) :
    ∃ x₁ x₂ : EuclideanSpace ℂ (Fin 2),
      ‖x₁‖ = 1 ∧ ‖x₂‖ = 1 ∧
      ‖⟪x₁, (Matrix.of ![![l₁, b], ![0, l₂]]).toEuclideanLin x₁⟫_ℂ‖ =
        (Matrix.of ![![l₁, b], ![0, l₂]]).numericalRadius ∧
      ‖⟪x₂, (Matrix.of ![![l₁, b], ![0, l₂]]).toEuclideanLin x₂⟫_ℂ‖ =
        (Matrix.of ![![l₁, b], ![0, l₂]]).numericalRadius ∧
      (x₂ = x₁ ∨ x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0 ≠ 0) ∧
      ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        ‖⟪x, (Matrix.of ![![l₁, b], ![0, l₂]]).toEuclideanLin x⟫_ℂ‖ =
          (Matrix.of ![![l₁, b], ![0, l₂]]).numericalRadius →
        ∃ ω : ℂ, ‖ω‖ = 1 ∧ (x = ω • x₁ ∨ x = ω • x₂) := by
  set T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l₁, b], ![0, l₂]]
  have hT_ne : T ≠ 0 := fun h0 ↦ hT2 (by rw [h0, zero_pow (by decide)])
  have hw_pos : 0 < T.numericalRadius :=
    lt_of_le_of_ne T.numericalRadius_nonneg (Ne.symm (mt numericalRadius_eq_zero_iff.mp hT_ne))
  have hlam_ne : l₁ ≠ 0 ∨ l₂ ≠ 0 := by
    by_contra h0; push Not at h0; apply hT2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, sq, Matrix.mul_apply, Fin.sum_univ_two, h0.1, h0.2]
  by_cases hb : b = 0
  · have hlam12 : l₁ ≠ l₂ :=
      fun heq ↦ hnonscal l₁ (by ext i j; fin_cases i <;> fin_cases j <;> simp [T, hb, heq])
    have hdiag_eq : T = diagonal ![l₁, l₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T, hb]
    have hw_diag : T.numericalRadius = max ‖l₁‖ ‖l₂‖ := by
      rw [hdiag_eq, numericalRadius_diagonal, l2_opNorm_diagonal, Pi.norm_def, Fin.univ_succ]
      simp [Finset.sup_singleton]
    have hquad_diag : ∀ x : EuclideanSpace ℂ (Fin 2),
        ⟪x, T.toEuclideanLin x⟫_ℂ = l₁ * ((‖x 0‖ ^ 2 : ℝ) : ℂ) + l₂ * ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hn : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp only [inner_toEuclideanLin_finTwo, T, hb, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination l₁ * hn (x 0) + l₂ * hn (x 1)
    let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
    have he₀ : ‖e₀‖ = 1 := norm_eq_one_of_sq (by rw [norm_sq_finTwo]; simp [e₀])
    have he₁ : ‖e₁‖ = 1 := norm_eq_one_of_sq (by rw [norm_sq_finTwo]; simp [e₁])
    have he₀_val : ‖⟪e₀, T.toEuclideanLin e₀⟫_ℂ‖ = ‖l₁‖ := by rw [hquad_diag]; simp [e₀]
    have he₁_val : ‖⟪e₁, T.toEuclideanLin e₁⟫_ℂ‖ = ‖l₂‖ := by rw [hquad_diag]; simp [e₁]
    by_cases hgt1 : ‖l₂‖ < ‖l₁‖
    · refine ⟨e₀, e₀, he₀, he₀, by rw [he₀_val, hw_diag, max_eq_left hgt1.le],
        by rw [he₀_val, hw_diag, max_eq_left hgt1.le], Or.inl rfl, fun x hx hmax ↦ ?_⟩
      have hx_sq := norm_sq_finTwo x; rw [hx, one_pow] at hx_sq
      rw [hquad_diag, hw_diag, max_eq_left hgt1.le] at hmax
      have htri : ‖l₁ * ((‖x 0‖ ^ 2 : ℝ) : ℂ) + l₂ * ((‖x 1‖ ^ 2 : ℝ) : ℂ)‖ ≤
          ‖l₁‖ * ‖x 0‖ ^ 2 + ‖l₂‖ * ‖x 1‖ ^ 2 :=
        (norm_add_le _ _).trans (by simp [Complex.norm_real])
      rw [hmax] at htri
      have hx1_0 : x 1 = 0 := norm_le_zero_iff.mp (by
        have h1 : ‖l₁‖ = ‖l₁‖ * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by rw [← hx_sq, mul_one]
        have hgap : 0 < ‖l₁‖ - ‖l₂‖ := by linarith
        have hx1_sq_le : ‖x 1‖ ^ 2 * (‖l₁‖ - ‖l₂‖) ≤ 0 := by nlinarith
        have hx1_sq0 : ‖x 1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hx1_sq_le hgap
        nlinarith [sq_nonneg ‖x 1‖, norm_nonneg (x 1)])
      refine ⟨x 0, norm_eq_one_of_sq (by simp [hx1_0] at hx_sq; exact hx_sq.symm),
        Or.inl (by ext i; fin_cases i <;> simp [e₀, hx1_0])⟩
    · push Not at hgt1
      by_cases hgt2 : ‖l₁‖ < ‖l₂‖
      · refine ⟨e₁, e₁, he₁, he₁, by rw [he₁_val, hw_diag, max_eq_right hgt2.le],
          by rw [he₁_val, hw_diag, max_eq_right hgt2.le], Or.inl rfl, fun x hx hmax ↦ ?_⟩
        have hx_sq := norm_sq_finTwo x; rw [hx, one_pow] at hx_sq
        rw [hquad_diag, hw_diag, max_eq_right hgt2.le] at hmax
        have htri : ‖l₁ * ((‖x 0‖ ^ 2 : ℝ) : ℂ) + l₂ * ((‖x 1‖ ^ 2 : ℝ) : ℂ)‖ ≤
            ‖l₁‖ * ‖x 0‖ ^ 2 + ‖l₂‖ * ‖x 1‖ ^ 2 :=
          (norm_add_le _ _).trans (by simp [Complex.norm_real])
        rw [hmax] at htri
        have hx0_0 : x 0 = 0 := norm_le_zero_iff.mp (by
          have h1 : ‖l₂‖ = ‖l₂‖ * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by rw [← hx_sq, mul_one]
          have hgap : 0 < ‖l₂‖ - ‖l₁‖ := by linarith
          have hx0_sq_le : ‖x 0‖ ^ 2 * (‖l₂‖ - ‖l₁‖) ≤ 0 := by nlinarith
          have hx0_sq0 : ‖x 0‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hx0_sq_le hgap
          nlinarith [sq_nonneg ‖x 0‖, norm_nonneg (x 0)])
        refine ⟨x 1, norm_eq_one_of_sq (by simp [hx0_0] at hx_sq; exact hx_sq.symm),
          Or.inl (by ext i; fin_cases i <;> simp [e₁, hx0_0])⟩
      · push Not at hgt2
        have heq_norm : ‖l₁‖ = ‖l₂‖ := le_antisymm hgt1 hgt2
        refine ⟨e₀, e₁, he₀, he₁, by rw [he₀_val, hw_diag, heq_norm, max_self],
          by rw [he₁_val, hw_diag, max_eq_right hgt1], Or.inr (by simp [e₀, e₁]),
          fun x hx hmax ↦ ?_⟩
        have hx_sq := norm_sq_finTwo x; rw [hx, one_pow] at hx_sq
        rw [hquad_diag, hw_diag, heq_norm, max_self] at hmax
        by_cases hx1 : x 1 = 0
        · exact ⟨x 0, norm_eq_one_of_sq (by simp [hx1] at hx_sq; exact hx_sq.symm),
            Or.inl (by ext i; fin_cases i <;> simp [e₀, hx1])⟩
        · by_cases hx0 : x 0 = 0
          · exact ⟨x 1, norm_eq_one_of_sq (by simp [hx0] at hx_sq; exact hx_sq.symm),
              Or.inr (by ext i; fin_cases i <;> simp [e₁, hx0])⟩
          · exfalso
            set z₁ : ℂ := l₁ * ((‖x 0‖ ^ 2 : ℝ) : ℂ)
            set z₂ : ℂ := l₂ * ((‖x 1‖ ^ 2 : ℝ) : ℂ)
            have hz1_norm : ‖z₁‖ = ‖l₂‖ * ‖x 0‖ ^ 2 := by
              simp [z₁, Complex.norm_real, heq_norm]
            have hz2_norm : ‖z₂‖ = ‖l₂‖ * ‖x 1‖ ^ 2 := by
              simp [z₂, Complex.norm_real]
            have hsq_eq : ‖z₁ + z₂‖ ^ 2 = (‖z₁‖ + ‖z₂‖) ^ 2 := by
              have hsum1 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := hx_sq.symm
              rw [hmax, hz1_norm, hz2_norm, ← mul_add, hsum1, mul_one]
            rw [norm_add_sq_complex] at hsq_eq
            have hre_eq : (star z₁ * z₂).re = ‖star z₁ * z₂‖ := by
              rw [norm_mul, norm_star]; linarith
            have him_0 : (star z₁ * z₂).im = 0 := by
              have h := complex_re_sq_add_im_sq (star z₁ * z₂); rw [hre_eq] at h
              nlinarith [sq_nonneg (star z₁ * z₂).im]
            have hprod_real : star z₁ * z₂ = ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) := by
              apply Complex.ext
              · rw [hre_eq, norm_mul, norm_star, Complex.ofReal_re]
              · rw [him_0, Complex.ofReal_im]
            have hlam_prod : star l₁ * l₂ = ((‖l₂‖ ^ 2 : ℝ) : ℂ) := by
              have hx0_pos : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
              have hx1_pos : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx1)
              have hfac : (((‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 : ℝ) : ℂ)) * (star l₁ * l₂) =
                  (((‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 : ℝ) : ℂ)) * ((‖l₂‖ ^ 2 : ℝ) : ℂ) := by
                have h1 : (((‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 : ℝ) : ℂ)) * (star l₁ * l₂) = star z₁ * z₂ := by
                  dsimp only [z₁, z₂]; simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
                  push_cast; ring
                rw [h1, hprod_real, hz1_norm, hz2_norm]; push_cast; ring
              exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos hx0_pos hx1_pos).ne') hfac
            have hlam_eq : l₁ = l₂ := by
              have h1 : l₁ * (star l₁ * l₂) = l₁ * ((‖l₂‖ ^ 2 : ℝ) : ℂ) := by rw [hlam_prod]
              have h2 : l₁ * star l₁ = ((‖l₂‖ ^ 2 : ℝ) : ℂ) := by
                have h1' : l₁ * star l₁ = ((‖l₁‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                    Complex.ofReal_pow]
                rw [h1', heq_norm]
              have h3 : ((‖l₂‖ ^ 2 : ℝ) : ℂ) * l₂ = ((‖l₂‖ ^ 2 : ℝ) : ℂ) * l₁ := by
                linear_combination h1 - l₂ * h2
              have hl2_ne : l₂ ≠ 0 := fun hl20 ↦ by
                rw [hl20, norm_zero] at heq_norm
                rcases hlam_ne with h | h
                · exact h (norm_le_zero_iff.mp (by rw [heq_norm]))
                · exact h hl20
              exact (mul_left_cancel₀
                (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hl2_ne)).ne') h3).symm
            exact hlam12 hlam_eq
  · set μ : ℂ := (l₁ + l₂) / 2
    set a : ℂ := (l₁ - l₂) / 2
    have hμa : μ ≠ 0 ∨ a ≠ 0 := by
      by_contra h0; push Not at h0
      rcases hlam_ne with h | h
      · apply h; dsimp only [μ, a] at h0; linear_combination h0.1 + h0.2
      · apply h; dsimp only [μ, a] at h0; linear_combination h0.1 - h0.2
    set α : ℂ := 2 * a / b
    set φ₀ : ℝ := α.arg
    set ω₀ : ℂ := Complex.exp (φ₀ * Complex.I)
    have hω₀_norm : ‖ω₀‖ = 1 := Complex.norm_exp_ofReal_mul_I φ₀
    set c_scale : ℂ := b * ω₀ / 2
    have hc_pos : 0 < ‖c_scale‖ := by
      dsimp only [c_scale]; rw [norm_div, norm_mul, hω₀_norm, mul_one, RCLike.norm_ofNat]
      exact div_pos (norm_pos_iff.mpr hb) zero_lt_two
    have hc_ne : c_scale ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
    set z₀ : ℂ := μ / c_scale
    set x₀ : ℝ := z₀.re
    set y₀ : ℝ := z₀.im
    set A_sq : ℝ := ‖α‖ ^ 2 + 1
    have hA_ge : 1 ≤ A_sq := by dsimp only [A_sq]; nlinarith [sq_nonneg ‖α‖]
    have hA_pos : 0 < A_sq := by linarith
    have hne_ell : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ 1 < A_sq := by
      by_cases hα0 : α = 0
      · have ha0 : a = 0 := by
          dsimp only [α] at hα0
          exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hα0).resolve_right hb)).resolve_left
            two_ne_zero
        have hz0 : z₀ ≠ 0 := div_ne_zero (hμa.resolve_right (not_not.mpr ha0)) hc_ne
        by_cases hx : x₀ = 0
        · exact Or.inr (Or.inl fun hy ↦ hz0 (Complex.ext hx hy))
        · exact Or.inl hx
      · refine Or.inr (Or.inr ?_)
        dsimp only [A_sq]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hα0)]
    have hreim : ∀ z : ℂ, (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := fun z ↦ by
      apply Complex.ext <;> simp
    let rot : ℝ × ℝ → ℝ × ℝ := fun q ↦
      let w : ℂ := Complex.exp (-(φ₀ * Complex.I)) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
      (w.re, w.im)
    let unrot : ℝ × ℝ → ℝ × ℝ := fun s ↦
      let w : ℂ := ω₀ * ((s.1 : ℂ) + Complex.I * (s.2 : ℂ))
      (w.re, w.im)
    have hrot_unrot : ∀ s : ℝ × ℝ, rot (unrot s) = s := by
      intro s; dsimp only [rot, unrot]
      rw [hreim]
      have hexp : Complex.exp (-(↑φ₀ * Complex.I)) * ω₀ = 1 := by
        dsimp only [ω₀]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
      have h2 : Complex.exp (-(↑φ₀ * Complex.I)) * (ω₀ * ((s.1 : ℂ) + Complex.I * (s.2 : ℂ))) =
          (s.1 : ℂ) + Complex.I * (s.2 : ℂ) := by rw [← mul_assoc, hexp, one_mul]
      rw [h2]; ext <;> simp
    have hunrot_rot : ∀ q : ℝ × ℝ, unrot (rot q) = q := by
      intro q; dsimp only [rot, unrot]
      rw [hreim]
      have hexp : ω₀ * Complex.exp (-(↑φ₀ * Complex.I)) = 1 := by
        dsimp only [ω₀]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
      have h2 : ω₀ * (Complex.exp (-(↑φ₀ * Complex.I)) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) =
          (q.1 : ℂ) + Complex.I * (q.2 : ℂ) := by rw [← mul_assoc, hexp, one_mul]
      rw [h2]; ext <;> simp
    have hunrot_sq : ∀ s : ℝ × ℝ, (unrot s).1 ^ 2 + (unrot s).2 ^ 2 = s.1 ^ 2 + s.2 ^ 2 := by
      intro s; dsimp only [unrot]
      rw [complex_re_sq_add_im_sq, norm_mul, hω₀_norm, one_mul, ← complex_re_sq_add_im_sq]; simp
    have hquad_T : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        ⟪x, T.toEuclideanLin x⟫_ℂ =
          c_scale * (z₀ + ((‖α‖ * (blochMap x) 0 +
            (rot ((blochMap x) 1, (blochMap x) 2)).1 : ℝ) : ℂ) +
            Complex.I * ((rot ((blochMap x) 1, (blochMap x) 2)).2 : ℂ)) := by
      intro x hx
      have h1_c : star (x 0) * x 0 + star (x 1) * x 1 = 1 := by
        have h := inner_self_finTwo_eq x; rw [hx, one_pow, Complex.ofReal_one] at h; exact h
      have hn0 : ((‖x 0‖ ^ 2 : ℝ) : ℂ) = star (x 0) * x 0 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hn1 : ((‖x 1‖ ^ 2 : ℝ) : ℂ) = star (x 1) * x 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hT_decomp : ⟪x, T.toEuclideanLin x⟫_ℂ =
          μ + ((blochMap x) 0 : ℂ) * a +
            (((blochMap x) 1 : ℂ) + Complex.I * ((blochMap x) 2 : ℂ)) * (b / 2) := by
        have hb0 : ((blochMap x) 0 : ℂ) = star (x 0) * x 0 - star (x 1) * x 1 := by
          simp only [blochMap_def, Matrix.cons_val_zero, Complex.ofReal_sub, hn0, hn1]
        have hb12 : ((blochMap x) 1 : ℂ) + Complex.I * ((blochMap x) 2 : ℂ) =
            2 * (star (x 0) * x 1) := by
          simp only [blochMap_def, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
          push_cast; linear_combination 2 * hreim (star (x 0) * x 1)
        rw [hb0, hb12]
        simp only [inner_toEuclideanLin_finTwo, T, of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, μ, a]
        linear_combination ((l₁ + l₂) / 2) * h1_c
      rw [hT_decomp]
      have ha_eq : a = c_scale * (‖α‖ : ℂ) := by
        dsimp only [c_scale]
        have h1 : 2 * a = b * α := by
          dsimp only [α]; rw [mul_comm b]; exact (div_mul_cancel₀ _ hb).symm
        rw [← Complex.norm_mul_exp_arg_mul_I α] at h1
        linear_combination (1 / 2 : ℂ) * h1
      have hb_eq : b / 2 = c_scale * Complex.exp (-(φ₀ * Complex.I)) := by
        dsimp only [c_scale, ω₀]
        have hexp : Complex.exp (↑φ₀ * Complex.I) * Complex.exp (-(↑φ₀ * Complex.I)) = 1 := by
          rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
        calc b / 2 = (b / 2) * 1 := (mul_one _).symm
          _ = (b / 2) * (Complex.exp (↑φ₀ * Complex.I) * Complex.exp (-(↑φ₀ * Complex.I))) := by
              rw [hexp]
          _ = (b * Complex.exp (↑φ₀ * Complex.I) / 2) * Complex.exp (-(↑φ₀ * Complex.I)) := by ring
      have hμ_eq : μ = c_scale * z₀ := by dsimp only [z₀]; exact (mul_div_cancel₀ _ hc_ne).symm
      rw [hμ_eq, ha_eq, hb_eq]; dsimp only [rot]
      set w : ℂ := Complex.exp (-(↑φ₀ * Complex.I)) *
        (((blochMap x) 1 : ℂ) + Complex.I * ((blochMap x) 2 : ℂ))
      push_cast; linear_combination c_scale * (hreim w).symm
    let pt : EuclideanSpace ℂ (Fin 2) → ℝ × ℝ := fun x ↦
      (‖α‖ * (blochMap x) 0 + (rot ((blochMap x) 1, (blochMap x) 2)).1,
        (rot ((blochMap x) 1, (blochMap x) 2)).2)
    set R_sq : ℝ := (T.numericalRadius / ‖c_scale‖) ^ 2
    have hR_pos : 0 < R_sq := sq_pos_of_pos (div_pos hw_pos hc_pos)
    have hpt_rad : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        (x₀ + (pt x).1) ^ 2 + (y₀ + (pt x).2) ^ 2 =
          (‖⟪x, T.toEuclideanLin x⟫_ℂ‖ / ‖c_scale‖) ^ 2 := by
      intro x hx
      rw [hquad_T x hx, norm_mul, mul_div_cancel_left₀ _ hc_pos.ne', ← complex_re_sq_add_im_sq]
      dsimp only [pt, x₀, y₀]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hpt_ell : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        (pt x).1 ^ 2 / A_sq + (pt x).2 ^ 2 ≤ 1 ∧
          ((pt x).1 ^ 2 / A_sq + (pt x).2 ^ 2 = 1 →
            blochMap x =
              !₂[‖α‖ * ((pt x).1 / A_sq), (unrot ((pt x).1 / A_sq, (pt x).2)).1,
                (unrot ((pt x).1 / A_sq, (pt x).2)).2]) := by
      intro x hx
      have hr_sq : (blochMap x) 0 ^ 2 + (blochMap x) 1 ^ 2 + (blochMap x) 2 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (blochMap x)
        have hr1 : ‖blochMap x‖ = 1 := norm_blochMap_of_norm_eq_one hx
        rw [hr1, one_pow, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs] at h; linarith
      let s := rot ((blochMap x) 1, (blochMap x) 2)
      have hs_sq : s.1 ^ 2 + s.2 ^ 2 = 1 - (blochMap x) 0 ^ 2 := by
        have h := hunrot_sq s; rw [hunrot_rot] at h; linarith
      have hcs_lag : (‖α‖ * (blochMap x) 0 + s.1) ^ 2 +
          ((blochMap x) 0 - ‖α‖ * s.1) ^ 2 = A_sq * ((blochMap x) 0 ^ 2 + s.1 ^ 2) := by
        dsimp only [A_sq]; ring
      have hell_le : (pt x).1 ^ 2 / A_sq + (pt x).2 ^ 2 ≤ 1 := by
        dsimp only [pt, s] at hcs_lag ⊢; rw [div_add' _ _ _ hA_pos.ne', div_le_one hA_pos]
        nlinarith [hs_sq, sq_nonneg ((blochMap x) 0 - ‖α‖ * s.1)]
      refine ⟨hell_le, fun hell_eq ↦ ?_⟩
      dsimp only [pt] at hell_eq ⊢
      have hzero_lag : ((blochMap x) 0 - ‖α‖ * s.1) ^ 2 = 0 := by
        dsimp only [s] at hcs_lag hs_sq ⊢
        rw [div_add' _ _ _ hA_pos.ne', div_eq_one_iff_eq hA_pos.ne'] at hell_eq; nlinarith
      have hr0_eq : (blochMap x) 0 = ‖α‖ * s.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero_lag)
      have hs1_eq : s.1 = (‖α‖ * (blochMap x) 0 + s.1) / A_sq := by
        rw [hr0_eq]; have : ‖α‖ * (‖α‖ * s.1) + s.1 = A_sq * s.1 := by dsimp only [A_sq]; ring
        rw [this, mul_div_cancel_left₀ _ hA_pos.ne']
      have hunr : unrot ((‖α‖ * (blochMap x) 0 + s.1) / A_sq, s.2) =
          ((blochMap x) 1, (blochMap x) 2) := by rw [← hs1_eq]; exact hunrot_rot _
      ext i; fin_cases i
      · change (blochMap x) 0 = ‖α‖ * ((‖α‖ * (blochMap x) 0 + s.1) / A_sq)
        rw [← hs1_eq]; exact hr0_eq
      · change (blochMap x) 1 = (unrot ((‖α‖ * (blochMap x) 0 + s.1) / A_sq, s.2)).1
        rw [hunr]
      · change (blochMap x) 2 = (unrot ((‖α‖ * (blochMap x) 0 + s.1) / A_sq, s.2)).2
        rw [hunr]
    have hR_ell : ∀ X Y : ℝ, X ^ 2 / A_sq + Y ^ 2 ≤ 1 → (x₀ + X) ^ 2 + (y₀ + Y) ^ 2 ≤ R_sq := by
      intro X Y hell
      have hrem_nonneg : 0 ≤ (1 - (X ^ 2 / A_sq + Y ^ 2)) / A_sq :=
        div_nonneg (by linarith) hA_pos.le
      let δ : ℝ := Real.sqrt ((1 - (X ^ 2 / A_sq + Y ^ 2)) / A_sq)
      have hδ_sq : δ ^ 2 = (1 - (X ^ 2 / A_sq + Y ^ 2)) / A_sq := Real.sq_sqrt hrem_nonneg
      let s1 : ℝ := X / A_sq - ‖α‖ * δ
      let r0 : ℝ := ‖α‖ * (X / A_sq) + δ
      let q := unrot (s1, Y)
      let r : EuclideanSpace ℝ (Fin 3) := !₂[r0, q.1, q.2]
      have hr : ‖r‖ = 1 := by
        apply norm_eq_one_of_sq
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        change ‖r0‖ ^ 2 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1
        simp only [Real.norm_eq_abs, sq_abs]
        have hq_sq : q.1 ^ 2 + q.2 ^ 2 = s1 ^ 2 + Y ^ 2 := hunrot_sq (s1, Y)
        have hr0_s1 : r0 ^ 2 + s1 ^ 2 = A_sq * ((X / A_sq) ^ 2 + δ ^ 2) := by
          dsimp only [r0, s1, A_sq]; ring
        have hAsq_mul : A_sq * ((X / A_sq) ^ 2 + δ ^ 2) = 1 - Y ^ 2 := by
          rw [hδ_sq]; field_simp [hA_pos.ne']; ring
        linarith
      obtain ⟨u, hu, hbu⟩ := blochMap_surjective_sphere hr
      have hptu : pt u = (X, Y) := by
        dsimp only [pt]; rw [hbu]
        have hrot_q : rot (q.1, q.2) = (s1, Y) := hrot_unrot (s1, Y)
        change (‖α‖ * r0 + (rot (q.1, q.2)).1, (rot (q.1, q.2)).2) = (X, Y); rw [hrot_q]
        ext
        · dsimp only [r0, s1]
          have : ‖α‖ * (‖α‖ * (X / A_sq) + δ) + (X / A_sq - ‖α‖ * δ) = (X * A_sq) / A_sq := by
            dsimp only [A_sq]; ring
          rw [this, mul_div_cancel_right₀ _ hA_pos.ne']
        · rfl
      have hle_T :=
        norm_le_numericalRadius_of_mem (mem_numericalRange_iff (A := T).mpr ⟨u, hu, rfl⟩)
      have hpt1 : (pt u).1 = X := congrArg Prod.fst hptu
      have hpt2 : (pt u).2 = Y := congrArg Prod.snd hptu
      rw [← hpt1, ← hpt2, hpt_rad u hu]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hc_pos.le)
        (div_le_div_of_nonneg_right hle_T hc_pos.le) 2
    have hmax_bdry : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius →
        (pt x).1 ^ 2 / A_sq + (pt x).2 ^ 2 = 1 := fun x hx hmax ↦
      le_antisymm (hpt_ell x hx).1 (not_lt.mp (ellipse_interior_not_max hA_ge hR_pos hR_ell
        (by dsimp only [R_sq]; rw [hpt_rad x hx, hmax])))
    have hray_of_pt : ∀ x y : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → ‖y‖ = 1 →
        ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius →
        ‖⟪y, T.toEuclideanLin y⟫_ℂ‖ = T.numericalRadius →
        pt x = pt y → ∃ ω : ℂ, ‖ω‖ = 1 ∧ x = ω • y := by
      intro x y hx hy hmx hmy hpt_eq
      have hbx := (hpt_ell x hx).2 (hmax_bdry x hx hmx)
      have hby := (hpt_ell y hy).2 (hmax_bdry y hy hmy)
      rw [hpt_eq] at hbx
      exact (blochMap_eq_iff_exists_norm_one hy hx).mp (hby.trans hbx.symm)
    have hdet_ne : ∀ x y : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → ‖y‖ = 1 →
        (∀ ω : ℂ, ‖ω‖ = 1 → x ≠ ω • y) → x 0 * y 1 - x 1 * y 0 ≠ 0 := by
      intro x y hx hy hnot hdet
      have hcross : x 0 * y 1 = x 1 * y 0 := sub_eq_zero.mp hdet
      have hx_sq := norm_sq_finTwo x; rw [hx, one_pow] at hx_sq
      have hy_sq := norm_sq_finTwo y; rw [hy, one_pow] at hy_sq
      by_cases hy0 : y 0 = 0
      · have hy1_ne : y 1 ≠ 0 := fun h1 ↦ by simp [hy0, h1] at hy_sq
        have hx0 : x 0 = 0 := (mul_eq_zero.mp (by rw [hcross, hy0, mul_zero])).resolve_right hy1_ne
        have hx1_norm : ‖x 1‖ = 1 := norm_eq_one_of_sq (by simp [hx0] at hx_sq; exact hx_sq.symm)
        have hy1_norm : ‖y 1‖ = 1 := norm_eq_one_of_sq (by simp [hy0] at hy_sq; exact hy_sq.symm)
        apply hnot (x 1 / y 1) (by rw [norm_div, hx1_norm, hy1_norm, div_one])
        ext i; fin_cases i
        · simp [hx0, hy0]
        · change x 1 = (x 1 / y 1) * y 1; exact (div_mul_cancel₀ _ hy1_ne).symm
      · have hxy_eq : x = (x 0 / y 0) • y := by
          ext i; fin_cases i
          · change x 0 = (x 0 / y 0) * y 0; exact (div_mul_cancel₀ _ hy0).symm
          · change x 1 = (x 0 / y 0) * y 1; field_simp [hy0]; exact hcross.symm
        have hω_norm : ‖x 0 / y 0‖ = 1 := by
          have h := congrArg norm hxy_eq; rw [hx, norm_smul, hy, mul_one] at h; exact h.symm
        exact hnot (x 0 / y 0) hω_norm hxy_eq
    obtain ⟨_, hz_mem, hmax₁⟩ := exists_mem_numericalRange_norm_eq_numericalRadius T
    obtain ⟨x₁, hx₁, rfl⟩ := mem_numericalRange_iff.mp hz_mem
    by_cases hall : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius → ∃ ω : ℂ, ‖ω‖ = 1 ∧ x = ω • x₁
    · exact ⟨x₁, x₁, hx₁, hx₁, hmax₁, hmax₁, Or.inl rfl,
        fun x hx hm ↦ let ⟨ω, hω, heq⟩ := hall x hx hm; ⟨ω, hω, Or.inl heq⟩⟩
    · push Not at hall
      obtain ⟨x₂, hx₂, hmax₂, hnot12⟩ := hall
      have hpt12 : pt x₂ ≠ pt x₁ := fun hpt ↦
        let ⟨ω, hω, heq⟩ := hray_of_pt x₂ x₁ hx₂ hx₁ hmax₂ hmax₁ hpt; hnot12 ω hω heq
      refine ⟨x₁, x₂, hx₁, hx₂, hmax₁, hmax₂, Or.inr (hdet_ne x₁ x₂ hx₁ hx₂ fun ω hω h12 ↦ ?_),
        fun x hx hm ↦ ?_⟩
      · apply hnot12 (ω⁻¹) (by rw [norm_inv, hω, inv_one])
        rw [h12, inv_smul_smul₀ (norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero))]
      · have htri := card_le_two_ellipse_max_points hA_ge (fun X Y h ↦ hR_ell X Y h.le) hne_ell
          ⟨hmax_bdry x₁ hx₁ hmax₁, by rw [hpt_rad x₁ hx₁, hmax₁]⟩
          ⟨hmax_bdry x₂ hx₂ hmax₂, by rw [hpt_rad x₂ hx₂, hmax₂]⟩
          ⟨hmax_bdry x hx hm, by rw [hpt_rad x hx, hm]⟩
        rcases htri with h12 | h1x | h2x
        · exact absurd h12.symm hpt12
        · obtain ⟨ω, hω, heq⟩ := hray_of_pt x x₁ hx hx₁ hm hmax₁ h1x.symm; exact ⟨ω, hω, Or.inl heq⟩
        · obtain ⟨ω, hω, heq⟩ := hray_of_pt x x₂ hx hx₂ hm hmax₂ h2x.symm; exact ⟨ω, hω, Or.inr heq⟩

private lemma exists_perturbation_numericalRadius_lt
    {T' B : Matrix (Fin 2) (Fin 2) ℂ} {δ : ℝ} (hw_pos : 0 < T'.numericalRadius) (hδ_pos : 0 < δ)
    (hre_neg : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
      ‖⟪x, T'.toEuclideanLin x⟫_ℂ‖ = T'.numericalRadius →
      (star ⟪x, T'.toEuclideanLin x⟫_ℂ * ⟪x, B.toEuclideanLin x⟫_ℂ).re ≤
        -(δ * T'.numericalRadius ^ 2)) :
    ∃ t : ℝ, 0 < t ∧ (T' + (t : ℂ) • B).numericalRadius < T'.numericalRadius := by
  set w : ℝ := T'.numericalRadius
  let f : EuclideanSpace ℂ (Fin 2) → ℝ := fun x ↦
    (star ⟪x, T'.toEuclideanLin x⟫_ℂ * ⟪x, B.toEuclideanLin x⟫_ℂ).re
  have hT_cont : Continuous fun x : EuclideanSpace ℂ (Fin 2) ↦ ⟪x, T'.toEuclideanLin x⟫_ℂ := by
    simpa only [toEuclideanCLM_apply, id_eq] using
      continuous_id.inner (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T').continuous
  have hB_cont : Continuous fun x : EuclideanSpace ℂ (Fin 2) ↦ ⟪x, B.toEuclideanLin x⟫_ℂ := by
    simpa only [toEuclideanCLM_apply, id_eq] using
      continuous_id.inner (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B).continuous
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((continuous_star.comp hT_cont).mul hB_cont)
  let K : Set (EuclideanSpace ℂ (Fin 2)) := Metric.sphere 0 1 ∩ {x | -(δ * w ^ 2) / 2 ≤ f x}
  have hK_comp : IsCompact K :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).of_isClosed_subset
      (Metric.isClosed_sphere.inter (isClosed_le continuous_const hf_cont)) Set.inter_subset_left
  let g : EuclideanSpace ℂ (Fin 2) → ℝ := fun x ↦ ‖⟪x, T'.toEuclideanLin x⟫_ℂ‖
  have hex_m0 : ∃ m₀ : ℝ, m₀ < w ∧ ∀ x ∈ K, g x ≤ m₀ := by
    by_cases hKe : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀max⟩ :=
        hK_comp.exists_isMaxOn hKe (continuous_norm.comp hT_cont).continuousOn
      have hx₀_sphere : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀K.1
      refine ⟨g x₀, lt_of_le_of_ne
        (norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x₀, hx₀_sphere, rfl⟩))
        fun heq ↦ ?_, fun x hx ↦ hx₀max hx⟩
      have hle1 := hre_neg x₀ hx₀_sphere heq
      have hge1 : -(δ * w ^ 2) / 2 ≤ f x₀ := hx₀K.2
      have hdw : 0 < δ * w ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hw_pos)
      change f x₀ ≤ -(δ * w ^ 2) at hle1
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      exact ⟨0, hw_pos, fun x hx ↦ by simp [hKe] at hx⟩
  obtain ⟨m₀, hm₀_lt, hm₀_bnd⟩ := hex_m0
  set M_B : ℝ := ‖B‖ + 1
  have hMB_pos : 0 < M_B := by positivity
  let t : ℝ := min 1 (min ((w - m₀) / (2 * M_B)) ((δ * w ^ 2) / (2 * M_B ^ 2)))
  have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ht_le1 : t ≤ (w - m₀) / (2 * M_B) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le2 : t ≤ (δ * w ^ 2) / (2 * M_B ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hlt_all : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
      ‖⟪x, (T' + (t : ℂ) • B).toEuclideanLin x⟫_ℂ‖ < w := by
    intro x hx
    have hlin : ⟪x, (T' + (t : ℂ) • B).toEuclideanLin x⟫_ℂ =
        ⟪x, T'.toEuclideanLin x⟫_ℂ + (t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right]
    rw [hlin]
    have hBx_bnd : ‖⟪x, B.toEuclideanLin x⟫_ℂ‖ ≤ M_B := by
      have h1 := norm_le_l2_opNorm_of_mem_numericalRange (A := B)
        (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
      dsimp only [M_B]; linarith
    by_cases hxK : x ∈ K
    · have hTx_le := hm₀_bnd x hxK
      calc ‖⟪x, T'.toEuclideanLin x⟫_ℂ + (t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ‖
          ≤ g x + t * ‖⟪x, B.toEuclideanLin x⟫_ℂ‖ :=
            (norm_add_le _ _).trans (by
              simp [g, Complex.norm_real, Real.norm_of_nonneg ht_pos.le])
        _ ≤ m₀ + ((w - m₀) / (2 * M_B)) * M_B :=
            add_le_add hTx_le (mul_le_mul ht_le1 hBx_bnd (norm_nonneg _) (by positivity))
        _ = m₀ + (w - m₀) / 2 := by field_simp [hMB_pos.ne']
        _ < w := by linarith
    · have hf_lt : f x < -(δ * w ^ 2) / 2 := by
        by_contra hge; push Not at hge
        exact hxK ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hx, hge⟩
      have hTx_le : g x ≤ w :=
        norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
      have hsq_lt :
          ‖⟪x, T'.toEuclideanLin x⟫_ℂ + (t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ‖ ^ 2 < w ^ 2 := by
        rw [norm_add_sq_complex]
        have hre_term :
            (star ⟪x, T'.toEuclideanLin x⟫_ℂ * ((t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ)).re =
              t * f x := by
          have h1 : star ⟪x, T'.toEuclideanLin x⟫_ℂ * ((t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ) =
              (t : ℂ) * (star ⟪x, T'.toEuclideanLin x⟫_ℂ * ⟪x, B.toEuclideanLin x⟫_ℂ) := by ring
          rw [h1]; simp [f]
        have hnorm_term : ‖(t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ‖ ^ 2 ≤ t ^ 2 * M_B ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBx_bnd 2) (sq_nonneg t)
        have ht_quad : t ^ 2 * M_B ^ 2 ≤ t * (δ * w ^ 2 / 2) := by
          calc t ^ 2 * M_B ^ 2 = t * (t * M_B ^ 2) := by ring
            _ ≤ t * (((δ * w ^ 2) / (2 * M_B ^ 2)) * M_B ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht_le2 (sq_nonneg M_B)) ht_pos.le
            _ = t * (δ * w ^ 2 / 2) := by field_simp [hMB_pos.ne']
        have hgx_sq : g x ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTx_le 2
        have hdw : 0 < t * (δ * w ^ 2 / 2) :=
          mul_pos ht_pos (div_pos (mul_pos hδ_pos (sq_pos_of_pos hw_pos)) two_pos)
        dsimp only [g] at hgx_sq; nlinarith
      nlinarith [norm_nonneg (⟪x, T'.toEuclideanLin x⟫_ℂ + (t : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ),
        hw_pos]
  obtain ⟨_, hz_mem, hmax_pert⟩ :=
    exists_mem_numericalRange_norm_eq_numericalRadius (T' + (t : ℂ) • B)
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz_mem
  exact ⟨t, ht_pos, hmax_pert ▸ hlt_all x hx⟩

private lemma inner_mul_toEuclideanLin_finTwo (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (y : EuclideanSpace ℂ (Fin 2)) :
    ⟪y, (M * N).toEuclideanLin y⟫_ℂ =
      star ((Mᴴ *ᵥ y.ofLp) 0) * (N *ᵥ y.ofLp) 0 +
        star ((Mᴴ *ᵥ y.ofLp) 1) * (N *ᵥ y.ofLp) 1 := by
  simp only [inner_toEuclideanLin_finTwo, Matrix.mul_apply, mulVec, dotProduct,
    Fin.sum_univ_two, conjTranspose_apply, star_add, star_mul', star_star]
  ring

/-- Characterization of strong numerical radius orthogonality `T ⊥_w^s A` in
`Matrix (Fin 2) (Fin 2) ℂ` when `T ^ 2 ≠ 0`: `T ⊥_w^s A` holds if and only if some
numerical-radius-attaining unit vector `x` satisfies `Aᴴ *ᵥ x.ofLp = 0`. -/
theorem isStrongNumericalRadiusOrthogonal_finTwo_of_sq_ne_zero
    {T A : Matrix (Fin 2) (Fin 2) ℂ} (hT2 : T ^ 2 ≠ 0) :
    IsStrongNumericalRadiusOrthogonal T A ↔
      ∃ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧
        ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius ∧ Aᴴ *ᵥ x.ofLp = 0 := by
  simp only [isStrongNumericalRadiusOrthogonal_def]
  refine ⟨fun horth ↦ ?_, fun ⟨x, hx, hmax, hAx⟩ C ↦ ?_⟩
  · by_contra hno; push Not at hno
    obtain ⟨U, hU, l₁, b, l₂, hUT⟩ := exists_unitary_conj_upperTriangular_finTwo T
    have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hUU' : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    set T' : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * T * U
    set A' : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * A * U
    have horth' : ∀ C : Matrix (Fin 2) (Fin 2) ℂ,
        T'.numericalRadius ≤ (T' + A' * C).numericalRadius := by
      simpa [isStrongNumericalRadiusOrthogonal_def] using
        (isStrongNumericalRadiusOrthogonal_conjTranspose_mul_mul_unitary hU T A).mpr
          (by simpa [isStrongNumericalRadiusOrthogonal_def] using horth)
    have hT'2 : T' ^ 2 ≠ 0 := by
      intro h0; apply hT2
      have hsq : T' ^ 2 = Uᴴ * T ^ 2 * U := by
        simp only [T', sq]
        calc (Uᴴ * T * U) * (Uᴴ * T * U) = Uᴴ * T * (U * Uᴴ) * T * U := by
              simp only [Matrix.mul_assoc]
          _ = Uᴴ * T * 1 * T * U := by rw [hUU']
          _ = Uᴴ * (T * T) * U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [hsq] at h0
      calc T ^ 2 = (U * Uᴴ) * T ^ 2 * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * T ^ 2 * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hno' : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        ‖⟪x, T'.toEuclideanLin x⟫_ℂ‖ = T'.numericalRadius → A'ᴴ *ᵥ x.ofLp ≠ 0 := by
      intro x hx hmax hA'x
      let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (U *ᵥ x.ofLp)
      have hy : ‖y‖ = 1 := by
        apply norm_eq_one_of_sq
        have h := inner_self_finTwo_eq y
        have hinner_y : star (y 0) * y 0 + star (y 1) * y 1 = 1 := by
          have hx_sq : star (x 0) * x 0 + star (x 1) * x 1 = 1 := by
            rw [inner_self_finTwo_eq, hx, one_pow, Complex.ofReal_one]
          simp only [y, mulVec, dotProduct, Fin.sum_univ_two]
          have h00 := congrFun (congrFun hU'U 0) 0
          have h01 := congrFun (congrFun hU'U 0) 1
          have h10 := congrFun (congrFun hU'U 1) 0
          have h11 := congrFun (congrFun hU'U 1) 1
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
            Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
          calc _ = (star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0) * (star (x.ofLp 0) * x.ofLp 0) +
                (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) * (star (x.ofLp 0) * x.ofLp 1) +
                (star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0) * (star (x.ofLp 1) * x.ofLp 0) +
                (star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1) * (star (x.ofLp 1) * x.ofLp 1) := by
                  simp only [star_add, star_mul']; ring
            _ = 1 := by rw [h00, h01, h10, h11]; linear_combination hx_sq
        rw [hinner_y] at h
        exact Complex.ofReal_injective (by simpa using h.symm)
      have hquad_y : ⟪y, T.toEuclideanLin y⟫_ℂ = ⟪x, T'.toEuclideanLin x⟫_ℂ := by
        simp only [y, T', inner_toEuclideanLin_finTwo, mulVec, dotProduct,
          Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul']
        ring
      have hmax_y : ‖⟪y, T.toEuclideanLin y⟫_ℂ‖ = T.numericalRadius := by
        rw [hquad_y, hmax, numericalRadius_conjTranspose_mul_mul_unitary hU]
      have hAy : Aᴴ *ᵥ y.ofLp = 0 := by
        have h1 : A'ᴴ *ᵥ x.ofLp = Uᴴ *ᵥ (Aᴴ *ᵥ y.ofLp) := by
          dsimp only [A', y]
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
            ← Matrix.mul_assoc, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
        rw [h1] at hA'x
        calc Aᴴ *ᵥ y.ofLp = (U * Uᴴ) *ᵥ (Aᴴ *ᵥ y.ofLp) := by rw [hUU', Matrix.one_mulVec]
          _ = U *ᵥ (Uᴴ *ᵥ (Aᴴ *ᵥ y.ofLp)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hA'x, Matrix.mulVec_zero]
      exact hno y hy hmax_y hAy
    have hw'_pos : 0 < T'.numericalRadius :=
      lt_of_le_of_ne T'.numericalRadius_nonneg
        (Ne.symm (mt numericalRadius_eq_zero_iff.mp fun h0 ↦
          hT'2 (by rw [h0, zero_pow (by decide)])))
    by_cases hscal : ∃ μ : ℂ, T' = μ • 1
    · obtain ⟨μ, hμ⟩ := hscal
      have hw_scal : T'.numericalRadius = ‖μ‖ := by
        have h1 : T' = (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + μ • 1 := by simp [hμ]
        have hrng := numericalRange_smul_add_smul_one (0 : ℂ) μ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        rw [← h1] at hrng
        have hw1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).numericalRange = {1} := by
          ext z; simp only [mem_numericalRange_iff, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
            Set.mem_singleton_iff]
          refine ⟨fun ⟨x, hx, hz⟩ ↦ hz.symm.trans (inner_self_unit hx), fun hz ↦ ?_⟩
          refine ⟨!₂[1, 0], norm_eq_one_of_sq (by rw [norm_sq_finTwo]; simp), ?_⟩
          rw [inner_finTwo_eq]; simp [hz]
        rw [hw1, Set.image_singleton, zero_mul, zero_add] at hrng
        simp [numericalRadius_def, hrng]
      have hA'_unit : IsUnit A' := by
        refine isUnit_of_conjTranspose_mulVec_ne_zero_finTwo fun x hx ↦ hno' x hx ?_
        have hqx : ⟪x, T'.toEuclideanLin x⟫_ℂ = μ := by
          rw [hμ, map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin, toLpLin_one,
            LinearMap.id_apply, inner_self_unit hx, mul_one]
        rw [hqx, hw_scal]
      have h0_le := horth' (-A'⁻¹ * T')
      have hcancel : T' + A' * (-A'⁻¹ * T') = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv A' ((Matrix.isUnit_iff_isUnit_det A').mp hA'_unit),
          Matrix.one_mul, add_neg_cancel]
      rw [hcancel, numericalRadius_zero] at h0_le
      linarith
    · push Not at hscal
      have hT2_tri : (Matrix.of ![![l₁, b], ![0, l₂]]) ^ 2 ≠ 0 := by rwa [← hUT]
      have hnonscal_tri : ∀ μ : ℂ, Matrix.of ![![l₁, b], ![0, l₂]] ≠ μ • 1 := by
        intro μ hmeq; rw [← hUT] at hmeq; exact hscal μ hmeq
      obtain ⟨x₁, x₂, hx₁, hx₂, hmax₁, hmax₂, hor, hcover⟩ :=
        exists_finTwo_maximizer_rays hT2_tri hnonscal_tri
      rw [← hUT] at hmax₁ hmax₂ hcover
      let v₁ : Fin 2 → ℂ := (-⟪x₁, T'.toEuclideanLin x₁⟫_ℂ) • (A'ᴴ *ᵥ x₁.ofLp)
      let v₂ : Fin 2 → ℂ := (-⟪x₂, T'.toEuclideanLin x₂⟫_ℂ) • (A'ᴴ *ᵥ x₂.ofLp)
      have hexC : ∃ C : Matrix (Fin 2) (Fin 2) ℂ, C *ᵥ x₁.ofLp = v₁ ∧ C *ᵥ x₂.ofLp = v₂ := by
        rcases hor with heq | hdet
        · have hself : rankOne ℂ (WithLp.toLp 2 v₁) x₁ *ᵥ x₁.ofLp = v₁ := by
            ext i
            have hcomp : (rankOne ℂ (WithLp.toLp 2 v₁) x₁ *ᵥ x₁.ofLp) i = v₁ i * ⟪x₁, x₁⟫_ℂ := by
              simp only [rankOne_def, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply,
                Fin.sum_univ_two, inner_finTwo_eq]
              ring
            rw [hcomp, inner_self_unit hx₁, mul_one]
          have hself2 : rankOne ℂ (WithLp.toLp 2 v₁) x₁ *ᵥ x₂.ofLp = v₂ := by
            simpa [v₁, v₂, heq] using hself
          exact ⟨rankOne ℂ (WithLp.toLp 2 v₁) x₁, hself, hself2⟩
        · set d : ℂ := x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0
          refine ⟨Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]] *
            (d⁻¹ • Matrix.of ![![x₂ 1, -x₂ 0], ![-x₁ 1, x₁ 0]]), ?_, ?_⟩
          · ext i; fin_cases i <;>
              (simp only [Matrix.mul_apply, mulVec, dotProduct, of_apply, Matrix.smul_apply,
                smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Fin.zero_eta, Fin.mk_one, Fin.isValue]
               field_simp [hdet]; dsimp only [d]; ring)
          · ext i; fin_cases i <;>
              (simp only [Matrix.mul_apply, mulVec, dotProduct, of_apply, Matrix.smul_apply,
                smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Fin.zero_eta, Fin.mk_one, Fin.isValue]
               field_simp [hdet]; dsimp only [d]; ring)
      obtain ⟨C, hCx₁, hCx₂⟩ := hexC
      set B : Matrix (Fin 2) (Fin 2) ℂ := A' * C
      set w : ℝ := T'.numericalRadius
      set n₁ : ℝ := ‖WithLp.toLp 2 (A'ᴴ *ᵥ x₁.ofLp)‖ ^ 2
      set n₂ : ℝ := ‖WithLp.toLp 2 (A'ᴴ *ᵥ x₂.ofLp)‖ ^ 2
      have hn₁_pos : 0 < n₁ := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hno' x₁ hx₁ hmax₁ (congrArg WithLp.ofLp h0))
      have hn₂_pos : 0 < n₂ := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hno' x₂ hx₂ hmax₂ (congrArg WithLp.ofLp h0))
      set δ : ℝ := min n₁ n₂
      have hδ_pos : 0 < δ := lt_min hn₁_pos hn₂_pos
      have hre_neg : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
          ‖⟪x, T'.toEuclideanLin x⟫_ℂ‖ = w →
          (star ⟪x, T'.toEuclideanLin x⟫_ℂ * ⟪x, B.toEuclideanLin x⟫_ℂ).re ≤ -(δ * w ^ 2) := by
        have hray_calc : ∀ (y : EuclideanSpace ℂ (Fin 2)) (ny : ℝ),
            ‖⟪y, T'.toEuclideanLin y⟫_ℂ‖ = w →
            C *ᵥ y.ofLp = (-⟪y, T'.toEuclideanLin y⟫_ℂ) • (A'ᴴ *ᵥ y.ofLp) →
            ny = ‖WithLp.toLp 2 (A'ᴴ *ᵥ y.ofLp)‖ ^ 2 → δ ≤ ny →
            ∀ ω : ℂ, ‖ω‖ = 1 →
            (star ⟪ω • y, T'.toEuclideanLin (ω • y)⟫_ℂ *
              ⟪ω • y, B.toEuclideanLin (ω • y)⟫_ℂ).re ≤ -(δ * w ^ 2) := by
          intro y ny hmy hCy hny hδy ω hω
          have hω_mul := star_mul_self_of_norm_one hω
          have hTy : ⟪ω • y, T'.toEuclideanLin (ω • y)⟫_ℂ = ⟪y, T'.toEuclideanLin y⟫_ℂ := by
            rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.star_def,
              hω_mul, one_mul]
          have hBy0 : ⟪y, B.toEuclideanLin y⟫_ℂ = (-⟪y, T'.toEuclideanLin y⟫_ℂ) * (ny : ℂ) := by
            rw [hny, ← inner_self_finTwo_eq]
            dsimp only [B]
            rw [inner_mul_toEuclideanLin_finTwo, hCy]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          have hBy : ⟪ω • y, B.toEuclideanLin (ω • y)⟫_ℂ = ⟪y, B.toEuclideanLin y⟫_ℂ := by
            rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.star_def,
              hω_mul, one_mul]
          rw [hTy, hBy, hBy0]
          have h1 : star ⟪y, T'.toEuclideanLin y⟫_ℂ * ⟪y, T'.toEuclideanLin y⟫_ℂ =
              ((w ^ 2 : ℝ) : ℂ) := by
            have h1' : star ⟪y, T'.toEuclideanLin y⟫_ℂ * ⟪y, T'.toEuclideanLin y⟫_ℂ =
                ((‖⟪y, T'.toEuclideanLin y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
            rw [h1', hmy]
          have hprod :
              star ⟪y, T'.toEuclideanLin y⟫_ℂ * ((-⟪y, T'.toEuclideanLin y⟫_ℂ) * (ny : ℂ)) =
                ((-(ny * w ^ 2) : ℝ) : ℂ) := by
            calc _ = -(star ⟪y, T'.toEuclideanLin y⟫_ℂ * ⟪y, T'.toEuclideanLin y⟫_ℂ) *
                    (ny : ℂ) := by ring
              _ = -((w ^ 2 : ℝ) : ℂ) * (ny : ℂ) := by rw [h1]
              _ = ((-(ny * w ^ 2) : ℝ) : ℂ) := by push_cast; ring
          rw [hprod, Complex.ofReal_re]; nlinarith [sq_nonneg w]
        intro x hx hm
        obtain ⟨ω, hω, rfl | rfl⟩ := hcover x hx hm
        · exact hray_calc x₁ n₁ hmax₁ hCx₁ rfl (min_le_left _ _) ω hω
        · exact hray_calc x₂ n₂ hmax₂ hCx₂ rfl (min_le_right _ _) ω hω
      obtain ⟨t, ht_pos, hpert_lt⟩ := exists_perturbation_numericalRadius_lt hw'_pos hδ_pos hre_neg
      have hAC : A' * ((t : ℂ) • C) = (t : ℂ) • B := by dsimp only [B]; rw [Matrix.mul_smul]
      rw [← hAC] at hpert_lt
      have hpert_ge := horth' ((t : ℂ) • C)
      linarith
  · have hinner_eq : ⟪x, (T + A * C).toEuclideanLin x⟫_ℂ = ⟪x, T.toEuclideanLin x⟫_ℂ := by
      have hAC : ⟪x, (A * C).toEuclideanLin x⟫_ℂ = 0 := by
        rw [inner_mul_toEuclideanLin_finTwo, hAx]; simp
      rw [map_add, LinearMap.add_apply, inner_add_right, hAC, add_zero]
    calc T.numericalRadius = ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ := hmax.symm
      _ = ‖⟪x, (T + A * C).toEuclideanLin x⟫_ℂ‖ := by rw [hinner_eq]
      _ ≤ (T + A * C).numericalRadius :=
        norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)

end Matrix
