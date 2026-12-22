module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerPaving

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic

/-!
# Multi-Element Central-Corner Paving in Diffuse Finite Tracial Algebras

This module proves Popa's multi-element equal-trace paving theorem in any diffuse finite
von Neumann algebra `M` with a faithful ultraweak-norm-limit tracial state `τ` (without
assuming `M` is a factor), producing a nonzero central subprojection `c ≤ z₀` and an `N`-equal
mutually Murray–von Neumann equivalent partition of `c` whose first projection paves a finite
family `F : Fin d → M` relative to the central trace scalar `τ (c * F l) / τ c`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section FinitePavingHelpers

private def rademacherSignF {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) : ℂ :=
  if s a then 1 else -1

private lemma rademacherSignF_mul_self {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) :
    rademacherSignF s a * rademacherSignF s a = 1 := by
  dsimp only [rademacherSignF]; cases s a <;> norm_num

private lemma rademacherSignF_star {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) :
    star (rademacherSignF s a) = rademacherSignF s a := by
  dsimp only [rademacherSignF]; cases s a <;> simp

private lemma rademacherSignF_norm {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) :
    ‖rademacherSignF s a‖ = 1 := by
  dsimp only [rademacherSignF]; cases s a <;> simp

private lemma sum_rademacherF_four_eq_zero {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {k a b : ZMod N} (hk : k ≠ 0) (hab : a ≠ b) :
    ∑ s : ZMod N → Bool,
      rademacherSignF s a * rademacherSignF s (a + k) *
        rademacherSignF s b * rademacherSignF s (b + k) = 0 := by
  have h2k : k + k ≠ 0 := by
    intro h0
    rcases hN_odd with ⟨t, ht⟩
    have hinv : ((t + 1 : ℕ) : ZMod N) * (2 : ZMod N) = 1 := by
      have h1 : (t + 1) * 2 = N + 1 := by omega
      have h2 : (((t + 1) * 2 : ℕ) : ZMod N) = ((N + 1 : ℕ) : ZMod N) := by rw [h1]
      simpa using h2
    have hk0 : k = 0 := by
      calc k = 1 * k := (one_mul k).symm
        _ = ((t + 1 : ℕ) : ZMod N) * (2 : ZMod N) * k := by rw [hinv]
        _ = ((t + 1 : ℕ) : ZMod N) * (k + k) := by rw [mul_assoc, two_mul]
        _ = 0 := by rw [h0, mul_zero]
    exact hk hk0
  have hflip_ex : ∃ i₀ : ZMod N,
      ∀ s : ZMod N → Bool,
        let s' := Function.update s i₀ (!s i₀)
        rademacherSignF s' a * rademacherSignF s' (a + k) *
          rademacherSignF s' b * rademacherSignF s' (b + k) =
        -(rademacherSignF s a * rademacherSignF s (a + k) *
          rademacherSignF s b * rademacherSignF s (b + k)) := by
    have hneg : ∀ (s : ZMod N → Bool) (i₀ : ZMod N),
        rademacherSignF (Function.update s i₀ (!s i₀)) i₀ = -rademacherSignF s i₀ := fun s i₀ ↦ by
      dsimp only [rademacherSignF]
      rw [Function.update_self]
      cases s i₀ <;> norm_num
    have hsame : ∀ (s : ZMod N → Bool) (i₀ j : ZMod N), j ≠ i₀ →
        rademacherSignF (Function.update s i₀ (!s i₀)) j = rademacherSignF s j :=
      fun s i₀ j hj ↦ by
        dsimp only [rademacherSignF]
        rw [Function.update_of_ne hj]
    by_cases h1 : a = b + k
    · refine ⟨b, fun s ↦ ?_⟩
      have hb_ak : a + k ≠ b := fun h ↦ h2k (by
        have : b + (k + k) = b := by rw [← add_assoc, ← h1, h]
        exact add_left_cancel (this.trans (add_zero b).symm))
      have hb_bk : b + k ≠ b := fun h ↦ hk (add_left_cancel (h.trans (add_zero b).symm))
      dsimp only
      rw [hsame s b a hab, hsame s b (a + k) hb_ak, hneg s b, hsame s b (b + k) hb_bk]
      ring
    · refine ⟨a, fun s ↦ ?_⟩
      have ha_ak : a + k ≠ a := fun h ↦ hk (add_left_cancel (h.trans (add_zero a).symm))
      have ha_bk : b + k ≠ a := Ne.symm h1
      dsimp only
      rw [hneg s a, hsame s a (a + k) ha_ak, hsame s a b hab.symm, hsame s a (b + k) ha_bk]
      ring
  obtain ⟨i₀, hflip⟩ := hflip_ex
  let φ : (ZMod N → Bool) ≃ (ZMod N → Bool) :=
    { toFun := fun s ↦ Function.update s i₀ (!s i₀)
      invFun := fun s ↦ Function.update s i₀ (!s i₀)
      left_inv := fun s ↦ by
        ext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun s ↦ by
        ext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  set S : ℂ := ∑ s : ZMod N → Bool,
    rademacherSignF s a * rademacherSignF s (a + k) *
      rademacherSignF s b * rademacherSignF s (b + k)
  have hS_neg : S = -S := by
    calc S = ∑ s : ZMod N → Bool,
            rademacherSignF (φ s) a * rademacherSignF (φ s) (a + k) *
              rademacherSignF (φ s) b * rademacherSignF (φ s) (b + k) :=
          (Equiv.sum_comp φ _).symm
      _ = ∑ s : ZMod N → Bool,
            -(rademacherSignF s a * rademacherSignF s (a + k) *
              rademacherSignF s b * rademacherSignF s (b + k)) :=
          Finset.sum_congr rfl fun s _ ↦ hflip s
      _ = -S := by rw [Finset.sum_neg_distrib]
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hS_neg
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

private lemma sum_rademacherF_norm_sq {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ZMod N} (hm : m ≠ 0) (v : ZMod N → E) :
    ∑ s : ZMod N → Bool,
      ‖∑ a : ZMod N, (rademacherSignF s a * rademacherSignF s (a + m)) • v a‖ ^ 2 =
    (Fintype.card (ZMod N → Bool) : ℝ) * ∑ a : ZMod N, ‖v a‖ ^ 2 := by
  have hsq : ∀ s : ZMod N → Bool,
      ‖∑ a : ZMod N, (rademacherSignF s a * rademacherSignF s (a + m)) • v a‖ ^ 2 =
        (∑ a : ZMod N, ∑ b : ZMod N,
          (rademacherSignF s a * rademacherSignF s (a + m) *
            rademacherSignF s b * rademacherSignF s (b + m)) *
            ⟪v a, v b⟫_ℂ).re := fun s ↦ by
    rw [← RCLike.re_eq_complex_re, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← Complex.star_def, star_mul, rademacherSignF_star,
      rademacherSignF_star]
    ring
  simp_rw [hsq, ← Complex.re_sum]
  have hswap : ∑ s : ZMod N → Bool, ∑ a : ZMod N, ∑ b : ZMod N,
        (rademacherSignF s a * rademacherSignF s (a + m) *
          rademacherSignF s b * rademacherSignF s (b + m)) * ⟪v a, v b⟫_ℂ =
      (Fintype.card (ZMod N → Bool) : ℂ) * ∑ a : ZMod N, ⟪v a, v a⟫_ℂ := by
    rw [Finset.sum_comm]
    calc ∑ a : ZMod N, ∑ s : ZMod N → Bool, ∑ b : ZMod N, _
        = ∑ a : ZMod N, ∑ b : ZMod N,
            (∑ s : ZMod N → Bool,
              rademacherSignF s a * rademacherSignF s (a + m) *
                rademacherSignF s b * rademacherSignF s (b + m)) * ⟪v a, v b⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ a : ZMod N, (Fintype.card (ZMod N → Bool) : ℂ) * ⟪v a, v a⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · have h1 : ∀ s : ZMod N → Bool,
                rademacherSignF s a * rademacherSignF s (a + m) *
                  rademacherSignF s a * rademacherSignF s (a + m) = 1 := fun s ↦ by
              calc rademacherSignF s a * rademacherSignF s (a + m) *
                      rademacherSignF s a * rademacherSignF s (a + m)
                  = (rademacherSignF s a * rademacherSignF s a) *
                      (rademacherSignF s (a + m) * rademacherSignF s (a + m)) := by ring
                _ = 1 := by rw [rademacherSignF_mul_self, rademacherSignF_mul_self, mul_one]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          · intro b _ hba
            rw [sum_rademacherF_four_eq_zero hN_odd hm hba.symm, zero_mul]
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma sum_zmod_fourier_norm_sqF {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ZMod N → E) :
    ∑ j : ZMod N,
      ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • v k‖ ^ 2 =
    ((N : ℝ)⁻¹) * ∑ k : ZMod N, ‖v k‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  have hsq : ∀ j : ZMod N,
      ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • v k‖ ^ 2 =
        ((N : ℝ)⁻¹ ^ 2) *
          (∑ k₁ : ZMod N, ∑ k₂ : ZMod N,
            zmodChar N (j * (k₂ - k₁)) * ⟪v k₁, v k₂⟫_ℂ).re := fun j ↦ by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1
    rw [← RCLike.re_eq_complex_re, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← Complex.star_def, zmodChar_star, ← mul_assoc,
      ← zmodChar_add]
    congr 2; ring
  simp_rw [hsq, ← Finset.mul_sum, ← Complex.re_sum]
  have hswap : ∑ j : ZMod N, ∑ k₁ : ZMod N, ∑ k₂ : ZMod N,
        zmodChar N (j * (k₂ - k₁)) * ⟪v k₁, v k₂⟫_ℂ =
      (N : ℂ) * ∑ k : ZMod N, ⟪v k, v k⟫_ℂ := by
    rw [Finset.sum_comm]
    calc ∑ k₁ : ZMod N, ∑ j : ZMod N, ∑ k₂ : ZMod N, _
        = ∑ k₁ : ZMod N, ∑ k₂ : ZMod N,
            (∑ j : ZMod N, zmodChar N (j * (k₂ - k₁))) * ⟪v k₁, v k₂⟫_ℂ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k₂ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k₁ : ZMod N, (N : ℂ) * ⟪v k₁, v k₁⟫_ℂ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_eq_single k₁]
          · rw [sub_self, sum_zmodChar_mul]; simp only [↓reduceIte]
          · intro k₂ _ hk21
            rw [sum_zmodChar_mul]; simp only [sub_ne_zero.mpr hk21, ↓reduceIte, zero_mul]
          · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
  have hnorm : ∀ k : ZMod N, (⟪v k, v k⟫_ℂ).re = ‖v k‖ ^ 2 := fun k ↦ by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp_rw [hnorm, ← mul_assoc]
  congr 1; field_simp

private noncomputable def saDecompF {A : Type*} [NonUnitalCStarAlgebra A]
    {d : ℕ} (F : Fin d → A) : Fin (2 * d) → A := fun idx ↦
  if h : idx.val < d then
    (((2⁻¹ : ℝ) : ℂ) • (F ⟨idx.val, h⟩ + star (F ⟨idx.val, h⟩)))
  else
    (((-(2⁻¹ : ℝ) : ℂ) * Complex.I) •
      (F ⟨idx.val - d, by omega⟩ - star (F ⟨idx.val - d, by omega⟩)))

private lemma saDecompF_isSelfAdjoint {A : Type*} [NonUnitalCStarAlgebra A]
    {d : ℕ} (F : Fin d → A) (idx : Fin (2 * d)) :
    IsSelfAdjoint (saDecompF F idx) := by
  dsimp only [saDecompF]
  split_ifs with h
  · change star _ = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_star, add_comm]
  · change star _ = _
    rw [star_smul, star_mul, Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal,
      star_sub, star_star, ← neg_sub (F _), smul_neg, ← neg_smul]
    congr 1; ring

private lemma saDecompF_recombine {A : Type*} [NonUnitalCStarAlgebra A]
    {d : ℕ} (F : Fin d → A) (l : Fin d) :
    F l = saDecompF F ⟨l.val, by omega⟩ + Complex.I • saDecompF F ⟨l.val + d, by omega⟩ := by
  have h1 : l.val < d := l.isLt
  have h2 : ¬ (l.val + d < d) := by omega
  have hsub : (⟨l.val + d - d, by omega⟩ : Fin d) = l := Fin.ext (by dsimp; omega)
  dsimp only [saDecompF]
  simp only [h1, h2, ↓reduceDIte, hsub, smul_smul]
  have hI : Complex.I * (-(2⁻¹ : ℝ) * Complex.I) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    linear_combination -(2⁻¹ : ℂ) * Complex.I_mul_I
  rw [hI, ← smul_add]
  have h2F : F l + star (F l) + (F l - star (F l)) = (2 : ℂ) • F l := by
    rw [two_smul]; abel
  rw [h2F, smul_smul]
  norm_num

private lemma saDecompF_central_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {c : M}
    (hc : StarProjection.IsCentralStarProjection c) {d : ℕ} (F : Fin d → M) (idx : Fin (2 * d)) :
    c * saDecompF F idx = saDecompF (fun l ↦ c * F l) idx := by
  dsimp only [saDecompF]
  split_ifs with h
  · rw [mul_smul_comm, mul_add, star_mul, hc.isStarProjection.isSelfAdjoint.star_eq,
      hc.mul_comm (star (F ⟨idx.val, h⟩))]
  · rw [mul_smul_comm, mul_sub, star_mul, hc.isStarProjection.isSelfAdjoint.star_eq,
      hc.mul_comm (star (F ⟨idx.val - d, _⟩))]

private lemma rademacher_fourier_conj_eqF {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} [NeZero N] (e : ZMod N → ZMod N → A)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (X : A) (s : ZMod N → Bool) (j : ZMod N) :
    let e_s : ZMod N → ZMod N → A :=
      fun a b ↦ (rademacherSignF s a * rademacherSignF s b) • e a b
    let x : ZMod N → ZMod N → A := fun a b ↦ e 0 a * X * e b 0
    let Z : ZMod N → A := fun k ↦
      ∑ b : ZMod N, (rademacherSignF s b * rademacherSignF s (b + k)) • x b (b + k)
    let Y : A := (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • Z k
    let fp : A := (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
      zmodChar N (j * (a - b)) • e_s a b
    fp * X * fp =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ d : ZMod N,
        (zmodChar N (j * (a - d)) * rademacherSignF s a * rademacherSignF s d) •
          (e a 0 * Y * e 0 d) := by
  intro e_s x Z Y fp
  have hY_sum : Y = (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : ZMod N, ∑ c : ZMod N,
      (zmodChar N (j * (c - b)) * rademacherSignF s b * rademacherSignF s c) • x b c := by
    dsimp only [Y, Z]
    congr 1
    calc ∑ k : ZMod N, zmodChar N (j * k) •
            ∑ b : ZMod N, (rademacherSignF s b * rademacherSignF s (b + k)) • x b (b + k)
        = ∑ k : ZMod N, ∑ b : ZMod N,
            (zmodChar N (j * k) * rademacherSignF s b * rademacherSignF s (b + k)) •
              x b (b + k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul, mul_assoc]
      _ = ∑ b : ZMod N, ∑ k : ZMod N,
            (zmodChar N (j * k) * rademacherSignF s b * rademacherSignF s (b + k)) •
              x b (b + k) := Finset.sum_comm
      _ = ∑ b : ZMod N, ∑ c : ZMod N,
            (zmodChar N (j * (c - b)) * rademacherSignF s b * rademacherSignF s c) • x b c := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          refine (Equiv.sum_comp (Equiv.addLeft b).symm (fun k ↦
            (zmodChar N (j * k) * rademacherSignF s b * rademacherSignF s (b + k)) •
              x b (b + k))).symm.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
          have hcb : -b + c = c - b := by ring
          have hbc : b + (c - b) = c := by ring
          dsimp only [Equiv.addLeft_symm_apply]
          rw [hcb, hbc]
  have he_X_e : ∀ a b c d : ZMod N, e a b * X * e c d = e a 0 * x b c * e 0 d := fun a b c d ↦ by
    dsimp only [x]
    calc e a b * X * e c d = (e a 0 * e 0 b) * X * (e c 0 * e 0 d) := by
          rw [he_mul a 0 0 b, he_mul c 0 0 d]; simp only [↓reduceIte]
      _ = e a 0 * (e 0 b * X * e c 0) * e 0 d := by simp only [mul_assoc]
  dsimp only [fp, e_s]
  rw [smul_mul_assoc, smul_mul_smul_comm]
  have hRHS : (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ d : ZMod N,
        (zmodChar N (j * (a - d)) * rademacherSignF s a * rademacherSignF s d) •
          (e a 0 * Y * e 0 d) =
      ((((N : ℝ)⁻¹ : ℝ) : ℂ) * (((N : ℝ)⁻¹ : ℝ) : ℂ)) •
        ∑ a : ZMod N, ∑ d : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
          (zmodChar N (j * (a - b)) * (rademacherSignF s a * rademacherSignF s b) *
            (zmodChar N (j * (c - d)) * (rademacherSignF s c * rademacherSignF s d))) •
            (e a b * X * e c d) := by
    rw [mul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hY_sum, mul_smul_comm, smul_mul_assoc, smul_comm, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, he_X_e a b c d]
    congr 1
    have hz : zmodChar N (j * (a - d)) * zmodChar N (j * (c - b)) =
        zmodChar N (j * (a - b)) * zmodChar N (j * (c - d)) := by
      rw [← zmodChar_add, ← zmodChar_add]; congr 1; ring
    linear_combination (rademacherSignF s a * rademacherSignF s d *
      rademacherSignF s b * rademacherSignF s c) * hz
  rw [hRHS]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  calc ∑ b : ZMod N,
          ((zmodChar N (j * (a - b)) • (rademacherSignF s a * rademacherSignF s b) • e a b) *
            X) * ∑ c : ZMod N, ∑ d : ZMod N,
              zmodChar N (j * (c - d)) • (rademacherSignF s c * rademacherSignF s d) • e c d
      = ∑ b : ZMod N, ∑ c : ZMod N, ∑ d : ZMod N,
          (zmodChar N (j * (a - b)) * (rademacherSignF s a * rademacherSignF s b) *
            (zmodChar N (j * (c - d)) * (rademacherSignF s c * rademacherSignF s d))) •
            (e a b * X * e c d) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [smul_smul, smul_smul, smul_mul_assoc, smul_mul_smul_comm]
    _ = ∑ d : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
          (zmodChar N (j * (a - b)) * (rademacherSignF s a * rademacherSignF s b) *
            (zmodChar N (j * (c - d)) * (rademacherSignF s c * rademacherSignF s d))) •
            (e a b * X * e c d) := by
        calc ∑ b : ZMod N, ∑ c : ZMod N, ∑ d : ZMod N, _
            = ∑ b : ZMod N, ∑ d : ZMod N, ∑ c : ZMod N, _ :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm

private lemma trace_corner_transport_sqF {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {N : ℕ} {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (e : ZMod N → ZMod N → A) (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (a d : ZMod N) (Y : A) (hY : e 0 0 * Y * e 0 0 = Y) :
    τ (star (e a 0 * Y * e 0 d) * (e a 0 * Y * e 0 d)) = τ (star Y * Y) := by
  have hY0 : e 0 0 * Y = Y := by
    calc e 0 0 * Y = e 0 0 * (e 0 0 * Y * e 0 0) := by rw [hY]
      _ = e 0 0 * Y * e 0 0 := by
          rw [← mul_assoc, ← mul_assoc, he_mul 0 0 0 0]; simp only [↓reduceIte]
      _ = Y := hY
  have hYs : e 0 0 * star Y = star Y := by
    have h := congrArg star hY
    rw [star_mul, star_mul, he_star 0 0, ← mul_assoc] at h
    calc e 0 0 * star Y = e 0 0 * (e 0 0 * star Y * e 0 0) := by conv_lhs => rw [← h]
      _ = e 0 0 * star Y * e 0 0 := by
          rw [← mul_assoc, ← mul_assoc, he_mul 0 0 0 0]; simp only [↓reduceIte]
      _ = star Y := h
  rw [star_mul, star_mul, he_star, he_star]
  calc τ (e d 0 * (star Y * e 0 a) * (e a 0 * Y * e 0 d))
      = τ (e d 0 * star Y * (e 0 a * e a 0) * Y * e 0 d) := by simp only [mul_assoc]
    _ = τ (e d 0 * star Y * e 0 0 * Y * e 0 d) := by
        rw [he_mul 0 a a 0]; simp only [↓reduceIte]
    _ = τ ((e 0 d * e d 0) * star Y * e 0 0 * Y) := by
        rw [hτ_comm _ (e 0 d)]; simp only [mul_assoc]
    _ = τ (e 0 0 * star Y * (e 0 0 * Y)) := by
        rw [he_mul 0 d d 0]; simp only [↓reduceIte, mul_assoc]
    _ = τ (star Y * Y) := by rw [hY0, hYs]

private lemma norm_toGNS_corner_block_sumF {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (e : ZMod N → ZMod N → A)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (c : ZMod N → ZMod N → ℂ) (hc : ∀ a d, ‖c a d‖ = 1)
    (Y : A) (hY : e 0 0 * Y * e 0 0 = Y) :
    ‖τ.toGNS ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ d : ZMod N,
        c a d • (e a 0 * Y * e 0 d))‖ ^ 2 = ‖τ.toGNS Y‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod : ∑ a : ZMod N, ∑ d : ZMod N, c a d • (e a 0 * Y * e 0 d) =
      ∑ p : ZMod N × ZMod N, c p.1 p.2 • (e p.1 0 * Y * e 0 p.2) :=
    (Fintype.sum_prod_type (fun p : ZMod N × ZMod N ↦ c p.1 p.2 • (e p.1 0 * Y * e 0 p.2))).symm
  rw [hprod, map_sum, norm_sum_sq_of_orth Finset.univ]
  · have hterm : ∀ p : ZMod N × ZMod N,
        ‖τ.toGNS (c p.1 p.2 • (e p.1 0 * Y * e 0 p.2))‖ ^ 2 = ‖τ.toGNS Y‖ ^ 2 := fun p ↦ by
      rw [map_smul, norm_smul, hc p.1 p.2, one_mul,
        norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu,
        trace_corner_transport_sqF hτ_comm e he_star he_mul p.1 p.2 Y hY]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, Nat.cast_mul, ← mul_assoc]
    have hcancel : (N : ℝ)⁻¹ ^ 2 * (N : ℝ) * (N : ℝ) = 1 := by field_simp
    rw [hcancel, one_mul]
  · intro p _ q _ hpq
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toGNS_nu, star_mul,
      star_mul, he_star, he_star]
    have h0 : τ (e p.2 0 * (star Y * e 0 p.1) * (e q.1 0 * Y * e 0 q.2)) = 0 := by
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        calc τ (e p.2 0 * (star Y * e 0 p.1) * (e q.1 0 * Y * e 0 q.2))
            = τ ((e 0 q.2 * e p.2 0) * (star Y * e 0 p.1) * (e q.1 0 * Y)) := by
              simp only [← mul_assoc]; rw [hτ_comm _ (e 0 q.2)]; simp only [mul_assoc]
          _ = 0 := by
              rw [he_mul 0 q.2 p.2 0]; simp only [Ne.symm h2, ↓reduceIte, zero_mul, map_zero]
      · calc τ (e p.2 0 * (star Y * e 0 p.1) * (e q.1 0 * Y * e 0 q.2))
            = τ (e p.2 0 * star Y * (e 0 p.1 * e q.1 0) * (Y * e 0 q.2)) := by
              simp only [mul_assoc]
          _ = 0 := by
              rw [he_mul 0 p.1 q.1 0]; simp only [h1, ↓reduceIte, mul_zero, zero_mul, map_zero]
    rw [h0, mul_zero, mul_zero]

private lemma norm_toGNS_matrix_entries_sum_sqF {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (one : A) (hone : IsStarProjection one)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0) (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (T₀ : A) (h1T : one * T₀ = T₀) (hT1 : T₀ * one = T₀) :
    ∑ a : ZMod N, ∑ b : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e b 0)‖ ^ 2 = ‖τ.toGNS T₀‖ ^ 2 := by
  have h1T_star : one * star T₀ = star T₀ := by
    calc one * star T₀ = star one * star T₀ := by rw [hone.isSelfAdjoint.star_eq]
      _ = star (T₀ * one) := (star_mul T₀ one).symm
      _ = star T₀ := by rw [hT1]
  have hnorm_x : ∀ a b : ZMod N,
      ‖τ.toGNS (e 0 a * T₀ * e b 0)‖ ^ 2 = ‖τ.toGNS (q a * T₀ * q b)‖ ^ 2 := fun a b ↦ by
    rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_mul, star_mul, star_mul, star_mul,
      he_star, he_star, (hqp a).isSelfAdjoint.star_eq, (hqp b).isSelfAdjoint.star_eq]
    have htr : τ (e 0 b * (star T₀ * e a 0) * (e 0 a * T₀ * e b 0)) =
        τ (q b * (star T₀ * q a) * (q a * T₀ * q b)) := by
      calc τ (e 0 b * (star T₀ * e a 0) * (e 0 a * T₀ * e b 0))
          = τ ((e b 0 * e 0 b) * star T₀ * (e a 0 * e 0 a) * T₀) := by
            simp only [← mul_assoc]; rw [hτ_comm _ (e b 0)]; simp only [mul_assoc]
        _ = τ (q b * star T₀ * q a * T₀) := by
            rw [he_mul b 0 0 b, he_mul a 0 0 a]
            simp only [↓reduceIte, he_diag b, he_diag a]
        _ = τ ((q b * q b) * star T₀ * (q a * q a) * T₀) := by
            rw [(hqp b).isIdempotentElem.eq, (hqp a).isIdempotentElem.eq]
        _ = τ (q b * (star T₀ * q a) * (q a * T₀ * q b)) := by
            simp only [mul_assoc]; rw [hτ_comm (q b)]; simp only [mul_assoc]
    rw [htr]
  simp_rw [hnorm_x]
  have hstar : ∀ z : A, ‖τ.toGNS (star z)‖ ^ 2 = ‖τ.toGNS z‖ ^ 2 := fun z ↦ by
    rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_star, hτ_comm]
  have hb : ∀ a, ∑ b : ZMod N, ‖τ.toGNS (q a * T₀ * q b)‖ ^ 2 = ‖τ.toGNS (q a * T₀)‖ ^ 2 :=
    fun a ↦ by
      have h1 : ∀ b : ZMod N, ‖τ.toGNS (q a * T₀ * q b)‖ ^ 2 =
          ‖τ.toGNS (q b * star (q a * T₀))‖ ^ 2 := fun b ↦ by
        rw [← hstar (q a * T₀ * q b), star_mul, (hqp b).isSelfAdjoint.star_eq]
      have h1_qa : one * star (q a * T₀) = star (q a * T₀) := by
        rw [star_mul, (hqp a).isSelfAdjoint.star_eq, ← mul_assoc, h1T_star]
      simp_rw [h1]
      rw [← norm_toGNS_sum_sq_left τ Finset.univ q (fun b _ ↦ hqp b)
        (fun b _ c _ hbc ↦ hqo b c hbc) (star (q a * T₀)), hqsum, h1_qa, hstar]
  simp_rw [hb]
  rw [← norm_toGNS_sum_sq_left τ Finset.univ q (fun a _ ↦ hqp a)
    (fun a _ b _ hab ↦ hqo a b hab) T₀, hqsum, h1T]

private lemma rademacher_fourier_parsevalF {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (e : ZMod N → ZMod N → A)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (X : A) (s : ZMod N → Bool) :
    let fp : ZMod N → A := fun j ↦
      (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)
    ∑ j : ZMod N, ‖τ.toGNS (fp j * X * fp j)‖ ^ 2 =
      ((N : ℝ)⁻¹) * ∑ k : ZMod N,
        ‖τ.toGNS (∑ b : ZMod N,
          (rademacherSignF s b * rademacherSignF s (b + k)) •
            (e 0 b * X * e (b + k) 0))‖ ^ 2 := by
  intro fp
  let Z : ZMod N → A := fun k ↦
    ∑ b : ZMod N, (rademacherSignF s b * rademacherSignF s (b + k)) • (e 0 b * X * e (b + k) 0)
  have hZ_corner : ∀ k, e 0 0 * Z k * e 0 0 = Z k := fun k ↦ by
    dsimp only [Z]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, he_mul 0 0 0 b]
    simp only [↓reduceIte]
    rw [mul_assoc, he_mul (b + k) 0 0 0]
    simp only [↓reduceIte]
  have hnorm_eq : ∀ j : ZMod N,
      ‖τ.toGNS (fp j * X * fp j)‖ ^ 2 =
        ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • τ.toGNS (Z k)‖ ^ 2 :=
    fun j ↦ by
      have hY_corner : e 0 0 *
            ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • Z k) * e 0 0 =
          (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • Z k := by
        rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hZ_corner k]
      dsimp only [fp]
      rw [rademacher_fourier_conj_eqF e he_mul X s j]
      rw [norm_toGNS_corner_block_sumF hτ_comm e he_star he_mul
        (fun a d ↦ zmodChar N (j * (a - d)) * rademacherSignF s a * rademacherSignF s d)
        (fun a d ↦ by
          rw [norm_mul, norm_mul, zmodChar_norm, rademacherSignF_norm, rademacherSignF_norm,
            mul_one, mul_one])
        _ hY_corner]
      rw [map_smul, map_sum]
      simp_rw [map_smul]
  simp_rw [hnorm_eq]
  exact sum_zmod_fourier_norm_sqF (fun k ↦ τ.toGNS (Z k))

private lemma rademacher_zero_mode_boundF {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (one : A) (h1S : ∀ _S₀ : A, True → True) (hτ1 : τ one = 1)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0)
    (hτq : ∀ a, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ)) (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (S₀ : A) (h1S₀ : one * S₀ = S₀) (hS₀1 : S₀ * one = S₀) :
    (N : ℝ)⁻¹ * ‖τ.toGNS (∑ a : ZMod N, e 0 a * (S₀ - τ S₀ • one) * e a 0)‖ ^ 2 ≤
      ∑ a : ZMod N,
        ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2 := by
  let _ := h1S
  set T₀ : A := S₀ - τ S₀ • one
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hτq_ne : ∀ a : ZMod N, τ (q a) ≠ 0 := fun a ↦ by
    rw [hτq a]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hN_posR.ne')
  have hq_one : ∀ a : ZMod N, q a * one = q a := fun a ↦ by
    rw [← hqsum, Finset.mul_sum, Finset.sum_eq_single a]
    · exact (hqp a).isIdempotentElem.eq
    · intro b _ hba; exact hqo a b hba.symm
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hT_tr : τ T₀ = 0 := by
    dsimp only [T₀]; rw [map_sub, map_smul, hτ1, smul_eq_mul, mul_one, sub_self]
  let α : ZMod N → ℂ := fun a ↦ τ (q a * T₀ * q a) / τ (q a)
  have hα_sum : ∑ a : ZMod N, α a = 0 := by
    dsimp only [α]
    simp_rw [hτq, ← Finset.sum_div]
    have hnum : ∑ a : ZMod N, τ (q a * T₀ * q a) = 0 := by
      have hterm : ∀ a, τ (q a * T₀ * q a) = τ (q a * T₀) := fun a ↦ by
        rw [hτ_comm (q a * T₀), ← mul_assoc, (hqp a).isIdempotentElem.eq]
      have h1T : one * T₀ = T₀ := by
        have h11 : one * one = one := by
          calc one * one = ∑ a : ZMod N, q a * one := by rw [← hqsum, Finset.sum_mul]
            _ = ∑ a : ZMod N, q a := Finset.sum_congr rfl fun a _ ↦ hq_one a
            _ = one := hqsum
        dsimp only [T₀]; rw [mul_sub, h1S₀, mul_smul_comm, h11]
      simp_rw [hterm, ← map_sum, ← Finset.sum_mul, hqsum, h1T, hT_tr]
    rw [hnum, zero_div]
  have hZ0 : ∑ a : ZMod N, e 0 a * T₀ * e a 0 =
      ∑ a : ZMod N, (e 0 a * T₀ * e a 0 - α a • q 0) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum, zero_smul, sub_zero]
  have hcs : ‖τ.toGNS (∑ a : ZMod N, e 0 a * T₀ * e a 0)‖ ^ 2 ≤
      (N : ℝ) * ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e a 0 - α a • q 0)‖ ^ 2 := by
    rw [hZ0, map_sum]
    calc ‖∑ a : ZMod N, τ.toGNS (e 0 a * T₀ * e a 0 - α a • q 0)‖ ^ 2
        ≤ (∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e a 0 - α a • q 0)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.univ : Finset (ZMod N)).card : ℝ) *
            ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e a 0 - α a • q 0)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (N : ℝ) * ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e a 0 - α a • q 0)‖ ^ 2 := by
          rw [Finset.card_univ, ZMod.card]
  have hiso : ∀ a : ZMod N,
      ‖τ.toGNS (e 0 a * T₀ * e a 0 - α a • q 0)‖ ^ 2 =
        ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2 := fun a ↦ by
    have hT_eq : q a * T₀ * q a - α a • q a =
        q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a := by
      have h1a : q a * one * q a = q a := by
        rw [hq_one a, (hqp a).isIdempotentElem.eq]
      dsimp only [T₀, α]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1a,
        map_sub, map_smul, smul_eq_mul, sub_div, mul_div_cancel_right₀ _ (hτq_ne a), sub_smul]
      abel
    have hW0 : e 0 0 * (e 0 a * T₀ * e a 0 - α a • q 0) * e 0 0 =
        e 0 a * T₀ * e a 0 - α a • q 0 := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
        he_mul 0 0 0 a]
      simp only [↓reduceIte]
      rw [mul_assoc, he_mul a 0 0 0]
      simp only [↓reduceIte]
      rw [he_diag 0, (hqp 0).isIdempotentElem.eq, (hqp 0).isIdempotentElem.eq]
    have hWconj : e a 0 * (e 0 a * T₀ * e a 0 - α a • q 0) * e 0 a =
        q a * T₀ * q a - α a • q a := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
        he_mul a 0 0 a]
      simp only [↓reduceIte]
      rw [he_diag a, mul_assoc, mul_assoc, he_mul a 0 0 a]
      simp only [↓reduceIte]
      rw [he_diag a, ← he_diag 0, he_mul a 0 0 0]
      simp only [↓reduceIte]
      rw [he_mul a 0 0 a]
      simp only [↓reduceIte, he_diag a, mul_assoc]
    rw [← hT_eq, ← hWconj, norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu,
      trace_corner_transport_sqF hτ_comm e he_star he_mul a a _ hW0]
  have _ := hS₀1
  have hdiv := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hN_posR.le)
  rw [← mul_assoc, inv_mul_cancel₀ hN_posR.ne', one_mul] at hdiv
  simpa only [hiso] using hdiv

private lemma rademacher_average_boundF {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {N : ℕ} [NeZero N] (hN_odd : Odd N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (one : A) (hone : IsStarProjection one)
    (hτ1 : τ one = 1) {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0) (hτq : ∀ a, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ))
    (hqsum : ∑ a : ZMod N, q a = one) {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (S₀ : A) (h1S₀ : one * S₀ = S₀) (hS₀1 : S₀ * one = S₀) :
    let T₀ : A := S₀ - τ S₀ • one
    let fp : (ZMod N → Bool) → ZMod N → A := fun s j ↦
      (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)
    ∑ s : ZMod N → Bool, ∑ j : ZMod N, ‖τ.toGNS (fp s j * T₀ * fp s j)‖ ^ 2 ≤
      ((Fintype.card (ZMod N → Bool) : ℝ)) *
        ((∑ a : ZMod N,
            ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2) +
          (N : ℝ)⁻¹ * ‖τ.toGNS T₀‖ ^ 2) := by
  intro T₀ fp
  have h1T : one * T₀ = T₀ := by
    dsimp only [T₀]; rw [mul_sub, mul_smul_comm, hone.isIdempotentElem.eq, h1S₀]
  have hT1 : T₀ * one = T₀ := by
    dsimp only [T₀]; rw [sub_mul, smul_mul_assoc, hone.isIdempotentElem.eq, hS₀1]
  let Z : (ZMod N → Bool) → ZMod N → A := fun s m ↦
    ∑ b : ZMod N, (rademacherSignF s b * rademacherSignF s (b + m)) • (e 0 b * T₀ * e (b + m) 0)
  have hparseval : ∀ s, ∑ j : ZMod N, ‖τ.toGNS (fp s j * T₀ * fp s j)‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ m : ZMod N, ‖τ.toGNS (Z s m)‖ ^ 2 := fun s ↦
    rademacher_fourier_parsevalF hτ_comm e he_star he_mul T₀ s
  simp_rw [hparseval]
  have hsplit : ∀ s, ∑ m : ZMod N, ‖τ.toGNS (Z s m)‖ ^ 2 =
      ‖τ.toGNS (Z s 0)‖ ^ 2 + ∑ m ∈ Finset.univ.erase (0 : ZMod N), ‖τ.toGNS (Z s m)‖ ^ 2 :=
    fun s ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hZ0_eq : ∀ s, Z s 0 = ∑ a : ZMod N, e 0 a * T₀ * e a 0 := fun s ↦ by
    dsimp only [Z]; simp_rw [add_zero, rademacherSignF_mul_self, one_smul]
  have hzero_sum : ∑ s : ZMod N → Bool, (N : ℝ)⁻¹ * ‖τ.toGNS (Z s 0)‖ ^ 2 ≤
      (Fintype.card (ZMod N → Bool) : ℝ) *
        ∑ a : ZMod N,
          ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2 := by
    calc ∑ s : ZMod N → Bool, (N : ℝ)⁻¹ * ‖τ.toGNS (Z s 0)‖ ^ 2
        ≤ ∑ _s : ZMod N → Bool,
            ∑ a : ZMod N,
              ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [hZ0_eq s]
            exact rademacher_zero_mode_boundF hτ_comm one (fun _ _ ↦ trivial) hτ1 hqp hqo hτq
              hqsum he_diag he_star he_mul S₀ h1S₀ hS₀1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnonzero_sum : ∑ s : ZMod N → Bool, (N : ℝ)⁻¹ *
        ∑ m ∈ Finset.univ.erase (0 : ZMod N), ‖τ.toGNS (Z s m)‖ ^ 2 ≤
      (Fintype.card (ZMod N → Bool) : ℝ) * ((N : ℝ)⁻¹ * ‖τ.toGNS T₀‖ ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hterm_m : ∀ m ∈ Finset.univ.erase (0 : ZMod N),
        ∑ s : ZMod N → Bool, ‖τ.toGNS (Z s m)‖ ^ 2 =
          (Fintype.card (ZMod N → Bool) : ℝ) *
            ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2 := fun m hm ↦ by
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hmap : ∀ s : ZMod N → Bool, τ.toGNS (Z s m) =
          ∑ a : ZMod N,
            (rademacherSignF s a * rademacherSignF s (a + m)) •
              τ.toGNS (e 0 a * T₀ * e (a + m) 0) := fun s ↦ by
        dsimp only [Z]; rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
      simp_rw [hmap]
      exact sum_rademacherF_norm_sq hN_odd hm0 (fun a ↦ τ.toGNS (e 0 a * T₀ * e (a + m) 0))
    rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum]
    have htot : ∑ m ∈ Finset.univ.erase (0 : ZMod N), ∑ a : ZMod N,
          ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2 ≤ ‖τ.toGNS T₀‖ ^ 2 := by
      calc ∑ m ∈ Finset.univ.erase (0 : ZMod N), ∑ a : ZMod N,
              ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2
          ≤ ∑ m : ZMod N, ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun m ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _
        _ = ∑ a : ZMod N, ∑ b : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e b 0)‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦
              Equiv.sum_comp (Equiv.addLeft a) (fun b ↦ ‖τ.toGNS (e 0 a * T₀ * e b 0)‖ ^ 2)
        _ = ‖τ.toGNS T₀‖ ^ 2 :=
            norm_toGNS_matrix_entries_sum_sqF hτ_comm one hone hqp hqo hqsum he_diag he_star
              he_mul T₀ h1T hT1
    calc (N : ℝ)⁻¹ * ((Fintype.card (ZMod N → Bool) : ℝ) *
            ∑ m ∈ Finset.univ.erase (0 : ZMod N), ∑ a : ZMod N,
              ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2)
        = (Fintype.card (ZMod N → Bool) : ℝ) *
            ((N : ℝ)⁻¹ * ∑ m ∈ Finset.univ.erase (0 : ZMod N),
              ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2) := by ring
      _ ≤ (Fintype.card (ZMod N → Bool) : ℝ) * ((N : ℝ)⁻¹ * ‖τ.toGNS T₀‖ ^ 2) := by gcongr
  linarith

private lemma paving_recombine_boundF {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (one : A) {d : ℕ} (F : Fin d → A)
    (S : Fin (2 * d) → A)
    (hrecomb : ∀ l : Fin d,
      one * F l * one = S ⟨l.val, by omega⟩ + Complex.I • S ⟨l.val + d, by omega⟩)
    {q : A} (hq : IsStarProjection q) (hq1 : q * one = q) (h1q : one * q = q) :
    ∑ l : Fin d, ‖τ.toGNS (q * F l * q - τ (one * F l * one) • q)‖ ^ 2 ≤
      2 * ∑ idx : Fin (2 * d), ‖τ.toGNS (q * (S idx - τ (S idx) • one) * q)‖ ^ 2 := by
  have hq_eq : ∀ idx : Fin (2 * d),
      q * (S idx - τ (S idx) • one) * q = q * S idx * q - τ (S idx) • q := fun idx ↦ by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hq1, hq.isIdempotentElem.eq]
  have hqFq : ∀ l : Fin d, q * F l * q = q * (one * F l * one) * q := fun l ↦ by
    calc q * F l * q = (q * one) * F l * (one * q) := by rw [hq1, h1q]
      _ = q * (one * F l * one) * q := by simp only [mul_assoc]
  have hterm : ∀ l : Fin d,
      ‖τ.toGNS (q * F l * q - τ (one * F l * one) • q)‖ ^ 2 ≤
        2 * ‖τ.toGNS (q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q)‖ ^ 2 +
          2 * ‖τ.toGNS (q * (S ⟨l.val + d, by omega⟩ -
            τ (S ⟨l.val + d, by omega⟩) • one) * q)‖ ^ 2 := fun l ↦ by
    have hsplit : q * F l * q - τ (one * F l * one) • q =
        q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q +
          Complex.I • (q * (S ⟨l.val + d, by omega⟩ -
            τ (S ⟨l.val + d, by omega⟩) • one) * q) := by
      rw [hq_eq, hq_eq, hqFq l, hrecomb l, map_add, map_smul, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, add_smul, smul_eq_mul, mul_smul, smul_sub]
      abel
    rw [hsplit, map_add, map_smul]
    set u := τ.toGNS (q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q)
    set v := τ.toGNS (q * (S ⟨l.val + d, by omega⟩ - τ (S ⟨l.val + d, by omega⟩) • one) * q)
    have htr := norm_add_le u (Complex.I • v)
    rw [norm_smul, Complex.norm_I, one_mul] at htr
    nlinarith [norm_nonneg (u + Complex.I • v), norm_nonneg u, norm_nonneg v,
      sq_nonneg (‖u‖ - ‖v‖)]
  have hsum_k : ∑ idx : Fin (2 * d), ‖τ.toGNS (q * (S idx - τ (S idx) • one) * q)‖ ^ 2 =
      (∑ l : Fin d, ‖τ.toGNS (q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q)‖ ^ 2) +
        ∑ l : Fin d, ‖τ.toGNS (q * (S ⟨l.val + d, by omega⟩ -
          τ (S ⟨l.val + d, by omega⟩) • one) * q)‖ ^ 2 := by
    let f : Fin (2 * d) → ℝ := fun idx ↦ ‖τ.toGNS (q * (S idx - τ (S idx) • one) * q)‖ ^ 2
    change ∑ idx : Fin (2 * d), f idx =
      (∑ l : Fin d, f ⟨l.val, by omega⟩) + ∑ l : Fin d, f ⟨l.val + d, by omega⟩
    rw [← Equiv.sum_comp (finCongr (two_mul d)).symm f, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun l _ ↦ congrArg f (Fin.ext rfl)
    · exact Finset.sum_congr rfl fun l _ ↦ congrArg f (Fin.ext (by dsimp; omega))
  calc ∑ l : Fin d, ‖τ.toGNS (q * F l * q - τ (one * F l * one) • q)‖ ^ 2
      ≤ ∑ l : Fin d,
          (2 * ‖τ.toGNS (q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q)‖ ^ 2 +
            2 * ‖τ.toGNS (q * (S ⟨l.val + d, by omega⟩ -
              τ (S ⟨l.val + d, by omega⟩) • one) * q)‖ ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 2 * ((∑ l : Fin d,
            ‖τ.toGNS (q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q)‖ ^ 2) +
          ∑ l : Fin d, ‖τ.toGNS (q * (S ⟨l.val + d, by omega⟩ -
            τ (S ⟨l.val + d, by omega⟩) • one) * q)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    _ = _ := by rw [hsum_k]

private lemma exists_paving_from_within_blockF {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (one : A) (hone : IsStarProjection one) (hτ1 : τ one = 1)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0)
    (hτq : ∀ a, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ))
    (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    {d : ℕ} (hd : 0 < d) (F : Fin d → A) (S : Fin (2 * d) → A)
    (hS1 : ∀ idx, one * S idx = S idx) (hS2 : ∀ idx, S idx * one = S idx)
    (hrecomb : ∀ l : Fin d,
      one * F l * one = S ⟨l.val, by omega⟩ + Complex.I • S ⟨l.val + d, by omega⟩)
    {ε : ℝ}
    (hqbound : ∀ idx : Fin (2 * d),
      ∑ a : ZMod N, ‖τ.toGNS (q a * S idx * q a -
        (τ (q a * S idx * q a) / τ (q a)) • q a)‖ ^ 2 <
        (ε / 2) / (2 * ((2 * d : ℕ) : ℝ)))
    (hB_div_lt : (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d),
        (τ (star (S idx - τ (S idx) • one) * (S idx - τ (S idx) • one))).re < (ε / 2) / 2)
    (hfp_p : ∀ (s : ZMod N → Bool) (j : ZMod N),
      IsStarProjection ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)))
    (hfp_le1 : ∀ (s : ZMod N → Bool) (j : ZMod N),
      ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) * one =
      ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)))
    (hfp_le2 : ∀ (s : ZMod N → Bool) (j : ZMod N),
      one * ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) =
      ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)))
    (hfp_τ : ∀ (s : ZMod N → Bool) (j : ZMod N),
      τ ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ)) :
    ∃ s : ZMod N → Bool,
      ∑ l : Fin d, ‖τ.toGNS (
        ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
          zmodChar N (0 * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) *
          F l *
        ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
          zmodChar N (0 * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) -
        τ (one * F l * one) •
        ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
          zmodChar N (0 * (a - b)) •
            ((rademacherSignF s a * rademacherSignF s b) • e a b)))‖ ^ 2 <
        ε * (N : ℝ)⁻¹ ∨
      ∃ j : ZMod N,
        ∑ l : Fin d, ‖τ.toGNS (
          ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
            zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) *
            F l *
          ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
            zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)) -
          τ (one * F l * one) •
          ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
            zmodChar N (j * (a - b)) •
              ((rademacherSignF s a * rademacherSignF s b) • e a b)))‖ ^ 2 <
          ε * (N : ℝ)⁻¹ := by
  have hk_pos : 0 < 2 * d := by omega
  set ε' : ℝ := ε / 2
  let T : Fin (2 * d) → A := fun idx ↦ S idx - τ (S idx) • one
  have hB_gns_lt : (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d), ‖τ.toGNS (T idx)‖ ^ 2 < ε' / 2 := by
    have hrew : ∀ idx : Fin (2 * d), ‖τ.toGNS (T idx)‖ ^ 2 = (τ (star (T idx) * T idx)).re :=
      fun idx ↦ norm_toGNS_sq_eq_re_nu τ (T idx)
    simp_rw [hrew]
    exact hB_div_lt
  let qT : (ZMod N → Bool) → ZMod N → A := fun s j ↦
    (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
      zmodChar N (j * (a - b)) • ((rademacherSignF s a * rademacherSignF s b) • e a b)
  have htotal_lt :
      ∑ p : (ZMod N → Bool) × ZMod N, ∑ idx : Fin (2 * d),
          ‖τ.toGNS (qT p.1 p.2 * T idx * qT p.1 p.2)‖ ^ 2 <
        ∑ p : (ZMod N → Bool) × ZMod N, ε' * (τ (qT p.1 p.2)).re := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod N → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hLHS : ∑ p : (ZMod N → Bool) × ZMod N,
          ∑ idx : Fin (2 * d), ‖τ.toGNS (qT p.1 p.2 * T idx * qT p.1 p.2)‖ ^ 2 =
        ∑ idx : Fin (2 * d), ∑ s : ZMod N → Bool, ∑ j : ZMod N,
          ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2 := by
      calc ∑ p : (ZMod N → Bool) × ZMod N, ∑ idx : Fin (2 * d),
              ‖τ.toGNS (qT p.1 p.2 * T idx * qT p.1 p.2)‖ ^ 2
          = ∑ s : ZMod N → Bool, ∑ j : ZMod N, ∑ idx : Fin (2 * d),
              ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2 := Fintype.sum_prod_type _
        _ = ∑ s : ZMod N → Bool, ∑ idx : Fin (2 * d), ∑ j : ZMod N,
              ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ idx : Fin (2 * d), ∑ s : ZMod N → Bool, ∑ j : ZMod N,
              ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2 := Finset.sum_comm
    have hRHS : ∑ p : (ZMod N → Bool) × ZMod N, ε' * (τ (qT p.1 p.2)).re =
        (Fintype.card (ZMod N → Bool) : ℝ) * ε' := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ s : ZMod N → Bool, ∑ j : ZMod N, ε' * (τ (qT s j)).re = ε' := fun s ↦ by
        dsimp only [qT]
        simp_rw [hfp_τ, Complex.ofReal_re, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
        field_simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hwithin_sum : ∑ idx : Fin (2 * d), ∑ a : ZMod N,
          ‖τ.toGNS (q a * S idx * q a - (τ (q a * S idx * q a) / τ (q a)) • q a)‖ ^ 2 <
        ε' / 2 := by
      calc ∑ idx : Fin (2 * d), ∑ a : ZMod N,
              ‖τ.toGNS (q a * S idx * q a - (τ (q a * S idx * q a) / τ (q a)) • q a)‖ ^ 2
          < ∑ _idx : Fin (2 * d), (ε' / (2 * ((2 * d : ℕ) : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
              fun idx _ ↦ hqbound idx
        _ = ε' / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hk_ne : ((2 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
            field_simp
    rw [hLHS, hRHS]
    calc ∑ idx : Fin (2 * d), ∑ s : ZMod N → Bool, ∑ j : ZMod N,
            ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2
        ≤ ∑ idx : Fin (2 * d), (Fintype.card (ZMod N → Bool) : ℝ) *
            ((∑ a : ZMod N,
                ‖τ.toGNS (q a * S idx * q a - (τ (q a * S idx * q a) / τ (q a)) • q a)‖ ^ 2) +
              (N : ℝ)⁻¹ * ‖τ.toGNS (T idx)‖ ^ 2) :=
          Finset.sum_le_sum fun idx _ ↦
            rademacher_average_boundF hN_odd hτ_comm one hone hτ1 hqp hqo hτq hqsum
              he_diag he_star he_mul (S idx) (hS1 idx) (hS2 idx)
      _ = (Fintype.card (ZMod N → Bool) : ℝ) *
            ((∑ idx : Fin (2 * d), ∑ a : ZMod N,
                ‖τ.toGNS (q a * S idx * q a - (τ (q a * S idx * q a) / τ (q a)) • q a)‖ ^ 2) +
              (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d), ‖τ.toGNS (T idx)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ < (Fintype.card (ZMod N → Bool) : ℝ) * (ε' / 2 + ε' / 2) :=
          mul_lt_mul_of_pos_left (add_lt_add hwithin_sum hB_gns_lt) hcard_pos
      _ = (Fintype.card (ZMod N → Bool) : ℝ) * ε' := by ring
  obtain ⟨⟨s, j⟩, _, hpig⟩ := Finset.exists_lt_of_sum_lt htotal_lt
  refine ⟨s, Or.inr ⟨j, ?_⟩⟩
  have hτ_val : (τ (qT s j)).re = (N : ℝ)⁻¹ := by
    rw [hfp_τ s j, Complex.ofReal_re]
  calc ∑ l : Fin d, ‖τ.toGNS (qT s j * F l * qT s j - τ (one * F l * one) • qT s j)‖ ^ 2
      ≤ 2 * ∑ idx : Fin (2 * d), ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2 :=
        paving_recombine_boundF τ one F S hrecomb (hfp_p s j) (hfp_le1 s j) (hfp_le2 s j)
    _ < 2 * (ε' * (τ (qT s j)).re) := by linarith
    _ = ε * (N : ℝ)⁻¹ := by rw [hτ_val]; dsimp only [ε']; ring

end FinitePavingHelpers

section CentralPaving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Normalized tracial slice state `x ↦ (τ c).re⁻¹ * τ (c * x)` on a nonzero central
projection `c`. -/
noncomputable def centralSliceMap {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re) :
    M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add, mul_add]
      map_smul' := fun α x ↦ by
        rw [mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
    fun x hx ↦ by
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      have hcx : c * x = star (y * c) * (y * c) := by
        rw [star_mul, hc.isStarProjection.isSelfAdjoint.star_eq, mul_assoc,
          ← mul_assoc (star y) y c, ← hy, hc.mul_comm x, ← mul_assoc,
          hc.isStarProjection.isIdempotentElem.eq]
      exact mul_nonneg (Complex.zero_le_real.mpr (by positivity))
        (map_nonneg τ (by rw [hcx]; exact star_mul_self_nonneg (y * c)))


theorem centralSliceMap_apply {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re) (x : M) :
    centralSliceMap hc hc_pos x = (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * x) := rfl

private lemma centralSliceMap_comm {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re)
    (x y : M) :
    centralSliceMap hc hc_pos (x * y) = centralSliceMap hc hc_pos (y * x) := by
  change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (x * y)) =
    (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (y * x))
  congr 1
  calc τ (c * (x * y)) = τ ((c * x) * y) := by rw [mul_assoc]
    _ = τ (y * (c * x)) := hτ_tr.map_mul_comm _ _
    _ = τ (c * (y * x)) := by rw [← mul_assoc, hc.mul_comm y, mul_assoc]

private lemma centralSliceMap_apply_eq {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re) (x : M) :
    centralSliceMap hc hc_pos x = (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * x) := rfl

private lemma centralSliceMap_apply_c {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re) :
    centralSliceMap hc hc_pos c = 1 := by
  have hτc_real : τ c = ((τ c).re : ℂ) :=
    Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ hc.isStarProjection).2
  change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * c) = 1
  rw [hc.isStarProjection.isIdempotentElem.eq]
  conv_lhs => rhs; rw [hτc_real]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]

private lemma norm_toGNS_centralSliceMap_sq {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re)
    (x : M) (hcx : c * x = x) :
    ‖(centralSliceMap hc hc_pos).toGNS x‖ ^ 2 = (τ c).re⁻¹ * ‖τ.toGNS x‖ ^ 2 := by
  rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, centralSliceMap_apply_eq]
  have hcsx : c * (star x * x) = star x * x := by
    rw [← mul_assoc, (hc.mul_comm (star x)).symm, mul_assoc, hcx]
  rw [hcsx, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma exists_central_paving_empty
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {z₀ : M} (hz₀ : StarProjection.IsCentralStarProjection z₀) (hz₀0 : z₀ ≠ 0)
    (F : Fin 0 → M) {ε τ_max : ℝ} (hε : 0 < ε) (hτ_max : 0 < τ_max) :
    ∃ (c : M) (N : ℕ) (_ : NeZero N) (q_part : Fin N → M),
      StarProjection.IsCentralStarProjection c ∧ c ≠ 0 ∧ StarProjection.ProjLe c z₀ ∧
      (∀ i, IsStarProjection (q_part i)) ∧
      (∀ i j, i ≠ j → q_part i * q_part j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (q_part i) (q_part j)) ∧
      (∑ i : Fin N, q_part i = c) ∧
      ((N : ℝ)⁻¹ ≤ τ_max) ∧
      (0 < (τ (q_part 0)).re) ∧
      ∑ l : Fin 0,
        ‖τ.toGNS (q_part 0 * F l * q_part 0 - (τ (c * F l) / τ c) • q_part 0)‖ ^ 2 <
        ε * (τ (q_part 0)).re := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / τ_max)
  have hN_pos : 0 < N := by
    by_contra h0
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero] at hN_gt
    linarith [div_pos one_pos hτ_max]
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_inv_le : (N : ℝ)⁻¹ ≤ τ_max := by
    have h1 : 1 / τ_max < (N : ℝ) := hN_gt
    rw [div_lt_iff₀ hτ_max] at h1
    exact (inv_le_iff_one_le_mul₀ hN_posR).mpr (by linarith)
  obtain ⟨q_part, hqp, hqo, hqeq, hqsum⟩ :=
    exists_equal_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul hN_pos hz₀.isStarProjection
  have hz₀_pos : 0 < (τ z₀).re :=
    re_pos_of_isStarProjection_ne_zero hfaith hz₀.isStarProjection hz₀0
  let eqZ : ZMod N ≃ Fin N := (ZMod.finEquiv N).toEquiv.symm
  have hq0_pos : 0 < (τ (q_part 0)).re := by
    have htr := equiv_partition_central_trace hτ_tr hz₀
      (fun a b ↦ hqeq (eqZ a) (eqZ b))
      ((Equiv.sum_comp eqZ q_part).trans hqsum) hz₀
      (StarProjection.projLe_refl hz₀.isStarProjection) (eqZ.symm 0)
    have heq0 : q_part (eqZ (eqZ.symm 0)) = q_part 0 := by rw [eqZ.apply_symm_apply]
    rw [heq0] at htr
    have hle : StarProjection.ProjLe (q_part 0) z₀ := by
      rw [← hqsum]
      exact projLe_finset_sum (fun i _ ↦ hqp i) (fun i _ j _ hij ↦ hqo i j hij)
        (Finset.mem_univ 0)
    rw [← hle.mul_eq_right (hqp 0) hz₀.isStarProjection, htr]
    positivity
  exact ⟨z₀, N, inferInstance, q_part, hz₀, hz₀0,
    StarProjection.projLe_refl hz₀.isStarProjection, hqp, hqo, hqeq, hqsum, hN_inv_le,
    hq0_pos, by simp [mul_pos hε hq0_pos]⟩

private lemma central_paving_Sc_var_lt
    (τc : M →ₚ[ℂ] ℂ) {c : M} (hc_p : IsStarProjection c) (hτc_c : τc c = 1)
    {d : ℕ} (F S_c : Fin (2 * d) → M) (hSc1 : ∀ idx, c * S_c idx = S_c idx)
    (hnorm_Sc : ∀ idx, ‖τc.toGNS (S_c idx)‖ ^ 2 ≤ ‖F idx‖ ^ 2)
    {N : ℕ} [NeZero N] {ε' : ℝ}
    (hN_ge : ∑ idx : Fin (2 * d), ‖F idx‖ ^ 2 + 1 < ((ε' / 2) / 2) * (N : ℝ)) :
    (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d),
      (τc (star (S_c idx - τc (S_c idx) • c) * (S_c idx - τc (S_c idx) • c))).re <
      (ε' / 2) / 2 := by
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hidx_le : ∀ idx : Fin (2 * d),
      (τc (star (S_c idx - τc (S_c idx) • c) * (S_c idx - τc (S_c idx) • c))).re ≤
        ‖F idx‖ ^ 2 := fun idx ↦ by
    set Tidx : M := S_c idx - τc (S_c idx) • c
    have h1 : (τc (star Tidx * Tidx)).re = ‖τc.toGNS Tidx‖ ^ 2 :=
      (norm_toGNS_sq_eq_re_nu τc Tidx).symm
    have hc_gns_inner : ⟪τc.toGNS c, τc.toGNS Tidx⟫_ℂ = 0 := by
      rw [inner_toGNS_nu, hc_p.isSelfAdjoint.star_eq]
      dsimp only [Tidx]
      rw [mul_sub, hSc1 idx, mul_smul_comm, hc_p.isIdempotentElem.eq,
        map_sub, map_smul, hτc_c, smul_eq_mul, mul_one, sub_self]
    have hpyth : ‖τc.toGNS (S_c idx)‖ ^ 2 =
        ‖τc.toGNS Tidx‖ ^ 2 + ‖τc.toGNS (τc (S_c idx) • c)‖ ^ 2 := by
      have hsum : τc.toGNS (S_c idx) = τc.toGNS Tidx + τc.toGNS (τc (S_c idx) • c) := by
        rw [← map_add]; congr 1; dsimp only [Tidx]; abel
      have horth : ⟪τc.toGNS Tidx, τc.toGNS (τc (S_c idx) • c)⟫_ℂ = 0 := by
        rw [map_smul, inner_smul_right, ← inner_conj_symm, hc_gns_inner, map_zero, mul_zero]
      have hpyth_raw := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      simp only [← sq] at hpyth_raw
      rw [hsum, hpyth_raw]
    have hle := hnorm_Sc idx
    linarith [sq_nonneg ‖τc.toGNS (τc (S_c idx) • c)‖]
  have hsum_le : ∑ idx : Fin (2 * d),
      (τc (star (S_c idx - τc (S_c idx) • c) * (S_c idx - τc (S_c idx) • c))).re <
      ∑ idx : Fin (2 * d), ‖F idx‖ ^ 2 + 1 := by
    calc ∑ idx : Fin (2 * d), _ ≤ ∑ idx : Fin (2 * d), ‖F idx‖ ^ 2 :=
          Finset.sum_le_sum fun idx _ ↦ hidx_le idx
      _ < _ := by linarith
  have hB_lt : (N : ℝ)⁻¹ * (∑ idx : Fin (2 * d), ‖F idx‖ ^ 2 + 1) < (ε' / 2) / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_posR]; linarith
  calc (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d), _
      < (N : ℝ)⁻¹ * (∑ idx : Fin (2 * d), ‖F idx‖ ^ 2 + 1) :=
        mul_lt_mul_of_pos_left hsum_le (inv_pos.mpr hN_posR)
    _ < (ε' / 2) / 2 := hB_lt

private lemma central_paving_Sc_spec
    {τ : M →ₚ[ℂ] ℂ} {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re)
    {d : ℕ} (F : Fin d → M) {N : ℕ} [NeZero N] {q : ZMod N → M}
    (hqp : ∀ a, IsStarProjection (q a)) (hq_le_c : ∀ a, StarProjection.ProjLe (q a) c)
    {ε' : ℝ}
    (hN_ge : ∑ idx : Fin (2 * d), ‖saDecompF F idx‖ ^ 2 + 1 < ((ε' / 2) / 2) * (N : ℝ))
    (hqbound : ∀ l : Fin (2 * d),
      ∑ a : ZMod N, ‖τ.toGNS (q a * saDecompF F l * q a -
        (τ (q a * saDecompF F l * q a) / τ (q a)) • q a)‖ ^ 2 <
        (ε' / 2) / (2 * ((2 * d : ℕ) : ℝ)) * (τ c).re) :
    let τc := centralSliceMap hc hc_pos
    let S_c : Fin (2 * d) → M := fun idx ↦ c * saDecompF F idx
    (∀ idx, c * S_c idx = S_c idx) ∧
    (∀ idx, S_c idx * c = S_c idx) ∧
    (∀ l : Fin d, c * F l * c = S_c ⟨l.val, by omega⟩ + Complex.I • S_c ⟨l.val + d, by omega⟩) ∧
    (∀ idx, ∑ a : ZMod N, ‖τc.toGNS (q a * S_c idx * q a -
      (τc (q a * S_c idx * q a) / τc (q a)) • q a)‖ ^ 2 <
      (ε' / 2) / (2 * ((2 * d : ℕ) : ℝ))) ∧
    ((N : ℝ)⁻¹ * ∑ idx : Fin (2 * d),
      (τc (star (S_c idx - τc (S_c idx) • c) * (S_c idx - τc (S_c idx) • c))).re <
      (ε' / 2) / 2) := by
  intro τc S_c
  have hτc_c : τc c = 1 := centralSliceMap_apply_c hc hc_pos
  have hSc1 : ∀ idx, c * S_c idx = S_c idx := fun idx ↦ by
    dsimp only [S_c]; rw [← mul_assoc, hc.isStarProjection.isIdempotentElem.eq]
  have hnorm_Sc : ∀ idx, ‖τc.toGNS (S_c idx)‖ ^ 2 ≤ ‖saDecompF F idx‖ ^ 2 := fun idx ↦ by
    rw [norm_toGNS_centralSliceMap_sq hc hc_pos _ (hSc1 idx)]
    have hbound : ‖τ.toGNS (S_c idx)‖ ≤ ‖saDecompF F idx‖ * ‖τ.toGNS c‖ := by
      dsimp only [S_c]; rw [(hc.mul_comm (saDecompF F idx)).symm]
      exact norm_toGNS_mul_le_left τ (saDecompF F idx) c
    have hτc_gns : ‖τ.toGNS c‖ ^ 2 = (τ c).re := by
      rw [norm_toGNS_sq_eq_re_nu, hc.isStarProjection.isSelfAdjoint.star_eq,
        hc.isStarProjection.isIdempotentElem.eq]
    have hsq : ‖τ.toGNS (S_c idx)‖ ^ 2 ≤ ‖saDecompF F idx‖ ^ 2 * (τ c).re := by
      calc ‖τ.toGNS (S_c idx)‖ ^ 2
          ≤ (‖saDecompF F idx‖ * ‖τ.toGNS c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖saDecompF F idx‖ ^ 2 * ‖τ.toGNS c‖ ^ 2 := by ring
        _ = ‖saDecompF F idx‖ ^ 2 * (τ c).re := by rw [hτc_gns]
    calc (τ c).re⁻¹ * ‖τ.toGNS (S_c idx)‖ ^ 2
        ≤ (τ c).re⁻¹ * (‖saDecompF F idx‖ ^ 2 * (τ c).re) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hc_pos.le)
      _ = ‖saDecompF F idx‖ ^ 2 := by field_simp [hc_pos.ne']
  refine ⟨hSc1, ?_, ?_, ?_,
    central_paving_Sc_var_lt τc hc.isStarProjection hτc_c (saDecompF F) S_c hSc1 hnorm_Sc hN_ge⟩
  · intro idx; dsimp only [S_c]
    rw [mul_assoc, hc.mul_comm (saDecompF F idx), ← mul_assoc,
      hc.isStarProjection.isIdempotentElem.eq]
  · intro l; dsimp only [S_c]
    rw [mul_assoc, hc.mul_comm (F l), ← mul_assoc, hc.isStarProjection.isIdempotentElem.eq,
      saDecompF_recombine F l, mul_add, mul_smul_comm]
  · intro idx
    have hnorm_eq : ∀ a : ZMod N,
        ‖τc.toGNS (q a * S_c idx * q a - (τc (q a * S_c idx * q a) / τc (q a)) • q a)‖ ^ 2 =
        (τ c).re⁻¹ * ‖τ.toGNS (q a * saDecompF F idx * q a -
          (τ (q a * saDecompF F idx * q a) / τ (q a)) • q a)‖ ^ 2 := fun a ↦ by
      have hqS : q a * S_c idx * q a = q a * saDecompF F idx * q a := by
        dsimp only [S_c]; rw [← mul_assoc (q a), (hq_le_c a).mul_eq]
      have hcX : c * (q a * saDecompF F idx * q a) = q a * saDecompF F idx * q a := by
        rw [← mul_assoc, ← mul_assoc, (hq_le_c a).mul_eq_right (hqp a) hc.isStarProjection]
      have hτc_re : (((τ c).re⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne')
      have hdiv : τc (q a * S_c idx * q a) / τc (q a) =
          τ (q a * saDecompF F idx * q a) / τ (q a) := by
        change ((((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (q a * S_c idx * q a))) /
            ((((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * q a)) = _
        rw [hqS, hcX, (hq_le_c a).mul_eq_right (hqp a) hc.isStarProjection,
          mul_div_mul_left _ _ hτc_re]
      rw [hdiv, hqS]
      refine norm_toGNS_centralSliceMap_sq hc hc_pos _ ?_
      rw [mul_sub, ← mul_assoc, ← mul_assoc,
        (hq_le_c a).mul_eq_right (hqp a) hc.isStarProjection, mul_smul_comm,
        (hq_le_c a).mul_eq_right (hqp a) hc.isStarProjection]
    simp_rw [hnorm_eq, ← Finset.mul_sum]
    calc (τ c).re⁻¹ * ∑ a : ZMod N,
            ‖τ.toGNS (q a * saDecompF F idx * q a -
              (τ (q a * saDecompF F idx * q a) / τ (q a)) • q a)‖ ^ 2
        < (τ c).re⁻¹ * (((ε' / 2) / (2 * ((2 * d : ℕ) : ℝ))) * (τ c).re) :=
          mul_lt_mul_of_pos_left (hqbound idx) (inv_pos.mpr hc_pos)
      _ = (ε' / 2) / (2 * ((2 * d : ℕ) : ℝ)) := by field_simp [hc_pos.ne']

private lemma central_paving_fourier_step
    (τc : M →ₚ[ℂ] ℂ) (hτc_comm : ∀ x y : M, τc (x * y) = τc (y * x))
    {c : M} (hc_p : IsStarProjection c) (hτc_c : τc c = 1)
    {d : ℕ} (hd_pos : 0 < d) (F : Fin d → M) {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {q : ZMod N → M} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0)
    (hqeq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q a) (q b))
    (hqsum : ∑ a : ZMod N, q a = c) (hq_le_c : ∀ a, StarProjection.ProjLe (q a) c)
    (hτc_q : ∀ a : ZMod N, τc (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ))
    {ε : ℝ} (hε : 0 < ε) (S_c : Fin (2 * d) → M)
    (hSc1 : ∀ idx, c * S_c idx = S_c idx) (hSc2 : ∀ idx, S_c idx * c = S_c idx)
    (hrecomb : ∀ l : Fin d,
      c * F l * c = S_c ⟨l.val, by omega⟩ + Complex.I • S_c ⟨l.val + d, by omega⟩)
    (hqbound_c : ∀ idx, ∑ a : ZMod N, ‖τc.toGNS (q a * S_c idx * q a -
        (τc (q a * S_c idx * q a) / τc (q a)) • q a)‖ ^ 2 <
        ((ε / 2) / 2) / (2 * ((2 * d : ℕ) : ℝ)))
    (hB_div_lt : (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d),
      (τc (star (S_c idx - τc (S_c idx) • c) * (S_c idx - τc (S_c idx) • c))).re <
      ((ε / 2) / 2) / 2) :
    ∃ (qz : ZMod N → M) (j₀ : ZMod N),
      (∀ j, IsStarProjection (qz j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → qz j₁ * qz j₂ = 0) ∧
      (∀ j₁ j₂, StarProjection.MurrayVonNeumannEquiv (qz j₁) (qz j₂)) ∧
      (∑ j : ZMod N, qz j = c) ∧
      (∀ j, qz j * c = qz j ∧ c * qz j = qz j) ∧
      (∀ j, τc (qz j) = (((N : ℝ)⁻¹ : ℝ) : ℂ)) ∧
      ∑ l : Fin d, ‖τc.toGNS (qz j₀ * F l * qz j₀ - τc (c * F l * c) • qz j₀)‖ ^ 2 <
        ε * (N : ℝ)⁻¹ := by
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨e, he_diag, he_star, he_mul⟩ :=
    exists_matrixUnits_of_equiv_proj (0 : ZMod N) q hqp hqo (fun a ↦ hqeq a 0)
  have he_c : ∀ a b : ZMod N, c * e a b = e a b ∧ e a b * c = e a b := fun a b ↦ by
    have h1 : e a b = q a * e a b * q b := by
      calc e a b = (e a a * e a b) * e b b := by
            rw [he_mul a a a b, ite_eq_left rfl, he_mul a b b b, ite_eq_left rfl]
        _ = q a * e a b * q b := by rw [he_diag a, he_diag b]
    constructor
    · conv_lhs => rw [h1]
      rw [← mul_assoc, ← mul_assoc, (hq_le_c a).mul_eq_right (hqp a) hc_p, ← h1]
    · conv_lhs => rw [h1]
      rw [mul_assoc, (hq_le_c b).mul_eq, ← h1]
  let e_s : (ZMod N → Bool) → ZMod N → ZMod N → M :=
    fun s a b ↦ (rademacherSignF s a * rademacherSignF s b) • e a b
  have he_s_star : ∀ s a b, star (e_s s a b) = e_s s b a := fun s a b ↦ by
    dsimp only [e_s]
    rw [star_smul, star_mul, rademacherSignF_star, rademacherSignF_star, he_star a b, mul_comm]
  have he_s_mul : ∀ s a b c d, e_s s a b * e_s s c d = if b = c then e_s s a d else 0 :=
    fun s a b c d ↦ by
      dsimp only [e_s]
      rw [smul_mul_smul_comm, he_mul a b c d]
      by_cases hbc : b = c
      · subst hbc; simp only [↓reduceIte]; congr 1
        calc rademacherSignF s a * rademacherSignF s b *
                (rademacherSignF s b * rademacherSignF s d)
            = rademacherSignF s a * (rademacherSignF s b * rademacherSignF s b) *
                rademacherSignF s d := by ring
          _ = rademacherSignF s a * rademacherSignF s d := by
              rw [rademacherSignF_mul_self, mul_one]
      · simp [hbc]
  let fp : (ZMod N → Bool) → ZMod N → M := fun s j ↦ fourierProj (e_s s) j
  have hfp_p : ∀ s j, IsStarProjection (fp s j) := fun s j ↦
    fourierProj_isStarProjection (e_s s) (he_s_star s) (he_s_mul s) j
  have hfp_le : ∀ s j, fp s j * c = fp s j ∧ c * fp s j = fp s j := fun s j ↦ by
    have hfp_def : ∀ j', fp s j' = (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j' * (a - b)) • e_s s a b := fun _ ↦ rfl
    rw [hfp_def j]; dsimp only [e_s]
    constructor
    · rw [smul_mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_mul_assoc, smul_mul_assoc, (he_c a b).2]
    · rw [mul_smul_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_smul_comm, mul_smul_comm, (he_c a b).1]
  have hfp_τ : ∀ s j, τc (fp s j) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := fun s j ↦ by
    have hfp_def : fp s j = (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ b : ZMod N,
        zmodChar N (j * (a - b)) • e_s s a b := rfl
    rw [hfp_def, map_smul, map_sum]
    have hdiag : ∀ a : ZMod N,
        τc (∑ b : ZMod N, zmodChar N (j * (a - b)) • e_s s a b) = τc (q a) := fun a ↦ by
      rw [map_sum, Finset.sum_eq_single a]
      · simp only [sub_self, mul_zero, zmodChar_zero, one_smul, e_s, rademacherSignF_mul_self,
          he_diag a]
      · intro b _ hba; rw [map_smul]
        have h0 : τc (e_s s a b) = 0 := by
          have heq : e_s s a b = e_s s a a * e_s s a b := by
            rw [he_s_mul s a a a b]; simp only [↓reduceIte]
          have heq0 : e_s s a b * e_s s a a = 0 := by
            rw [he_s_mul s a b a a]; simp [hba]
          calc τc (e_s s a b) = τc (e_s s a a * e_s s a b) := by rw [← heq]
            _ = τc (e_s s a b * e_s s a a) := hτc_comm _ _
            _ = 0 := by rw [heq0, map_zero]
        rw [h0, smul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdiag, hτc_q, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1; field_simp [hN_posR.ne']
  have hfp_sum : ∀ s, ∑ j : ZMod N, fp s j = c := fun s ↦ by
    calc ∑ j : ZMod N, fp s j
        = ∑ a : ZMod N, e_s s a a := sum_fourierProj (e_s s)
      _ = ∑ a : ZMod N, q a := Finset.sum_congr rfl fun a _ ↦ by
            dsimp only [e_s]; rw [rademacherSignF_mul_self, one_smul, he_diag a]
      _ = c := hqsum
  have hres := exists_paving_from_within_blockF hN_odd hτc_comm c hc_p hτc_c
    hqp hqo hτc_q hqsum he_diag he_star he_mul hd_pos F S_c hSc1 hSc2 hrecomb hqbound_c
    hB_div_lt hfp_p (fun s j ↦ (hfp_le s j).1) (fun s j ↦ (hfp_le s j).2) hfp_τ
  obtain ⟨s, hs⟩ := hres
  have hj_ex : ∃ j₀ : ZMod N,
      ∑ l : Fin d, ‖τc.toGNS (fp s j₀ * F l * fp s j₀ - τc (c * F l * c) • fp s j₀)‖ ^ 2 <
        ε * (N : ℝ)⁻¹ := by
    have hhalf : (ε / 2) * (N : ℝ)⁻¹ < ε * (N : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_right (half_lt_self hε) (inv_pos.mpr hN_posR)
    rcases hs with h0 | ⟨j, hj⟩
    · exact ⟨0, hhalf.trans' h0⟩
    · exact ⟨j, hhalf.trans' hj⟩
  obtain ⟨j₀, hj₀⟩ := hj_ex
  exact ⟨fp s, j₀, hfp_p s,
    fun j₁ j₂ hne ↦ by rw [fourierProj_mul (e_s s) (he_s_mul s) j₁ j₂]; simp [hne],
    fun j₁ j₂ ↦ fourierProj_murrayVonNeumannEquiv (e_s s) (he_s_star s) (he_s_mul s) j₁ j₂,
    hfp_sum s, hfp_le s, hfp_τ s, hj₀⟩

private lemma central_paving_recombine_trace
    {τ τc : M →ₚ[ℂ] ℂ} {c q₀ : M} (_hc : StarProjection.IsCentralStarProjection c)
    (hc_pos : 0 < (τ c).re) (hc_q0 : c * q₀ = q₀)
    (hτc_Fl : ∀ x : M, τc (c * x * c) = τ (c * x) / τ c)
    (hnorm_τc : ∀ x : M, c * x = x →
      ‖τc.toGNS x‖ ^ 2 = (τ c).re⁻¹ * ‖τ.toGNS x‖ ^ 2)
    {d N : ℕ} {F : Fin d → M} {ε : ℝ}
    (hq0_τ : (τ q₀).re = (N : ℝ)⁻¹ * (τ c).re)
    (hj₀ : ∑ l : Fin d, ‖τc.toGNS (q₀ * F l * q₀ - τc (c * F l * c) • q₀)‖ ^ 2 <
      ε * (N : ℝ)⁻¹) :
    ∑ l : Fin d, ‖τ.toGNS (q₀ * F l * q₀ - (τ (c * F l) / τ c) • q₀)‖ ^ 2 <
      ε * (τ q₀).re := by
  have hnorm_back : ∀ l : Fin d,
      ‖τ.toGNS (q₀ * F l * q₀ - (τ (c * F l) / τ c) • q₀)‖ ^ 2 =
      (τ c).re * ‖τc.toGNS (q₀ * F l * q₀ - τc (c * F l * c) • q₀)‖ ^ 2 := fun l ↦ by
    rw [hτc_Fl (F l)]
    have hc_err : c * (q₀ * F l * q₀ - (τ (c * F l) / τ c) • q₀) =
        q₀ * F l * q₀ - (τ (c * F l) / τ c) • q₀ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hc_q0, mul_smul_comm, hc_q0]
    rw [hnorm_τc _ hc_err, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  simp_rw [hnorm_back, ← Finset.mul_sum]
  calc (τ c).re * ∑ l : Fin d,
          ‖τc.toGNS (q₀ * F l * q₀ - τc (c * F l * c) • q₀)‖ ^ 2
      < (τ c).re * (ε * (N : ℝ)⁻¹) := mul_lt_mul_of_pos_left hj₀ hc_pos
    _ = ε * (τ q₀).re := by rw [hq0_τ]; ring

/-- **Popa multi-element equal-trace central-corner paving theorem** in a diffuse finite von
Neumann algebra `M` with faithful ultraweak-norm-limit tracial state `τ`: given a nonzero central
projection `z₀`, finitely many elements `F : Fin d → M`, `ε > 0`, and `τ_max > 0`, there exist a
nonzero central subprojection `c ≤ z₀`, `N ≥ 1`, and an `N`-tuple of mutually Murray–von Neumann
equivalent pairwise orthogonal projections `q_part` summing to `c` such that `q := q_part 0`
satisfies `0 < τ q`, `τ q ≤ τ_max * τ c`, and
`∑ l, ‖q * F l * q - (τ (c * F l) / τ c) • q‖₂² < ε * τ q`. -/
theorem exists_central_paving_proj_tracial
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {z₀ : M} (hz₀ : StarProjection.IsCentralStarProjection z₀) (hz₀0 : z₀ ≠ 0)
    {d : ℕ} (F : Fin d → M) {ε τ_max : ℝ} (hε : 0 < ε) (hτ_max : 0 < τ_max) :
    ∃ (c : M) (N : ℕ) (_ : NeZero N) (q_part : Fin N → M),
      StarProjection.IsCentralStarProjection c ∧ c ≠ 0 ∧ StarProjection.ProjLe c z₀ ∧
      (∀ i, IsStarProjection (q_part i)) ∧
      (∀ i j, i ≠ j → q_part i * q_part j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (q_part i) (q_part j)) ∧
      (∑ i : Fin N, q_part i = c) ∧
      ((N : ℝ)⁻¹ ≤ τ_max) ∧
      (0 < (τ (q_part 0)).re) ∧
      ∑ l : Fin d,
        ‖τ.toGNS (q_part 0 * F l * q_part 0 - (τ (c * F l) / τ c) • q_part 0)‖ ^ 2 <
        ε * (τ (q_part 0)).re := by
  by_cases hd : d = 0
  · subst hd
    exact exists_central_paving_empty hno_ab hτ_tr hfaith hτ_ul hz₀ hz₀0 F hε hτ_max
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε
  set B_bnd : ℝ := ∑ idx : Fin (2 * d), ‖saDecompF F idx‖ ^ 2 + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / τ_max)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * B_bnd / ε')
  obtain ⟨c, N, hN_nz, q, hc, hc0, hc_le, hN_odd, hN_ge, hqp, hqo, hqeq, hqsum, hqbound⟩ :=
    exists_within_block_paving_central hno_ab hτ_tr hfaith hτ_ul hz₀ hz₀0 (saDecompF F)
      (saDecompF_isSelfAdjoint F)
      (show 0 < (ε' / 2) / (2 * ((2 * d : ℕ) : ℝ)) by positivity)
      (max N₁ N₂)
  have hc_pos : 0 < (τ c).re :=
    re_pos_of_isStarProjection_ne_zero hfaith hc.isStarProjection hc0
  have hN_pos : 0 < N := NeZero.pos N
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_inv_le : (N : ℝ)⁻¹ ≤ τ_max := by
    have h1 : 1 / τ_max < (N : ℝ) :=
      hN₁.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hN_ge))
    rw [div_lt_iff₀ hτ_max] at h1
    exact (inv_le_iff_one_le_mul₀ hN_posR).mpr (by linarith)
  have hN_ge_B : B_bnd < ((ε' / 2) / 2) * (N : ℝ) := by
    have h1 : 4 * B_bnd / ε' < (N : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hN_ge))
    rw [div_lt_iff₀ hε'_pos] at h1
    linarith
  have hq_le_c : ∀ a : ZMod N, StarProjection.ProjLe (q a) c := fun a ↦ by
    rw [← hqsum]
    exact projLe_finset_sum (fun b _ ↦ hqp b) (fun b _ e _ hbe ↦ hqo b e hbe)
      (Finset.mem_univ a)
  have hτq_raw : ∀ a : ZMod N, (τ (q a)).re = (N : ℝ)⁻¹ * (τ c).re := fun a ↦ by
    have htr := equiv_partition_central_trace hτ_tr hc hqeq hqsum hc
      (StarProjection.projLe_refl hc.isStarProjection) a
    rwa [(hq_le_c a).mul_eq_right (hqp a) hc.isStarProjection] at htr
  have hτc_q : ∀ a : ZMod N, centralSliceMap hc hc_pos (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ) :=
    fun a ↦ by
      have hqa_real : τ (q a) = ((τ (q a)).re : ℂ) :=
        Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ (hqp a)).2
      change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * q a) = _
      rw [(hq_le_c a).mul_eq_right (hqp a) hc.isStarProjection, hqa_real, hτq_raw a,
        ← Complex.ofReal_mul]
      congr 1
      field_simp [hc_pos.ne']
  obtain ⟨hSc1, hSc2, hrecomb, hqbound_c, hB_div_lt⟩ :=
    central_paving_Sc_spec hc hc_pos F hqp hq_le_c hN_ge_B hqbound
  obtain ⟨qz, j₀, hqz_p, hqz_o, hqz_eq, hqz_sum, hqz_le, hqz_τ, hj₀⟩ :=
    central_paving_fourier_step (centralSliceMap hc hc_pos) (centralSliceMap_comm hτ_tr hc hc_pos)
      hc.isStarProjection (centralSliceMap_apply_c hc hc_pos) hd_pos F hN_odd hqp hqo hqeq hqsum
      hq_le_c hτc_q hε (fun idx ↦ c * saDecompF F idx) hSc1 hSc2 hrecomb hqbound_c hB_div_lt
  let eqZ : ZMod N ≃ Fin N := (ZMod.finEquiv N).toEquiv.symm
  let σ : ZMod N ≃ ZMod N := Equiv.swap (eqZ.symm 0) j₀
  let q_part : Fin N → M := fun i ↦ qz (σ (eqZ.symm i))
  have hq0_val : q_part 0 = qz j₀ := by
    dsimp only [q_part, σ]
    rw [Equiv.swap_apply_left]
  have hqp_part : ∀ i : Fin N, IsStarProjection (q_part i) := fun i ↦ hqz_p _
  have hqo_part : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → q_part i₁ * q_part i₂ = 0 := fun i₁ i₂ hne ↦
    hqz_o _ _ fun h ↦ hne (eqZ.symm.injective (σ.injective h))
  have hqeq_part : ∀ i₁ i₂ : Fin N,
      StarProjection.MurrayVonNeumannEquiv (q_part i₁) (q_part i₂) := fun i₁ i₂ ↦
    hqz_eq _ _
  have hqsum_part : ∑ i : Fin N, q_part i = c := by
    dsimp only [q_part]
    calc ∑ i : Fin N, qz (σ (eqZ.symm i))
        = ∑ k : ZMod N, qz (σ k) := Equiv.sum_comp eqZ.symm (fun k ↦ qz (σ k))
      _ = ∑ j : ZMod N, qz j := Equiv.sum_comp σ (fun j ↦ qz j)
      _ = c := hqz_sum
  have hq0_τ : (τ (q_part 0)).re = (N : ℝ)⁻¹ * (τ c).re := by
    have hc_q0 : c * q_part 0 = q_part 0 := by rw [hq0_val]; exact (hqz_le j₀).2
    have hq0_real : τ (q_part 0) = ((τ (q_part 0)).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ (hqp_part 0)).2
    have hτc_q0 := hqz_τ j₀
    rw [← hq0_val] at hτc_q0
    change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * q_part 0) = (((N : ℝ)⁻¹ : ℝ) : ℂ) at hτc_q0
    rw [hc_q0, hq0_real, ← Complex.ofReal_mul] at hτc_q0
    have hre := congrArg Complex.re hτc_q0
    simp only [Complex.ofReal_re] at hre
    rw [← hre]; field_simp [hc_pos.ne']
  have hq0_pos : 0 < (τ (q_part 0)).re := by
    rw [hq0_τ]; exact mul_pos (inv_pos.mpr hN_posR) hc_pos
  have hτc_Fl : ∀ x : M, centralSliceMap hc hc_pos (c * x * c) = τ (c * x) / τ c := fun x ↦ by
    have hτc_real : τ c = ((τ c).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ hc.isStarProjection).2
    change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (c * x * c)) = _
    have hcFc : c * (c * x * c) = c * x := by
      rw [← mul_assoc c (c * x) c, ← mul_assoc c c x, hc.isStarProjection.isIdempotentElem.eq,
        mul_assoc c x c, hc.mul_comm x, ← mul_assoc c c x,
        hc.isStarProjection.isIdempotentElem.eq]
    rw [hcFc, Complex.ofReal_inv]
    conv_rhs => rw [hτc_real, div_eq_inv_mul]
  refine ⟨c, N, inferInstance, q_part, hc, hc0, hc_le, hqp_part, hqo_part, hqeq_part, hqsum_part,
    hN_inv_le, hq0_pos, ?_⟩
  rw [hq0_val]
  exact central_paving_recombine_trace hc hc_pos (hqz_le j₀).2 hτc_Fl
    (norm_toGNS_centralSliceMap_sq hc hc_pos) (hq0_val ▸ hq0_τ) hj₀

end CentralPaving

end VonNeumannAlgebra

