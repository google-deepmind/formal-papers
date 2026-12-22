module

public import PaperLib.Analysis.OperatorAlgebraClassification.FourierPaving

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic

/-!
# Popa Multi-Element Equal-Trace Paving in Type $\mathrm{II}_1$ Factors

This module proves Popa's multi-element equal-trace paving lemma in any concrete Type
$\mathrm{II}_1$ factor $(M, D)$ with unique tracial state $\tau$ via Rademacher–Fourier
averaging over odd cyclic groups $\mathbb{Z}/N\mathbb{Z}$.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section RademacherCore

/-- Sign function `±1` in `ℂ` associated to `s : ZMod N → Bool`. -/
private def rademacherSign {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) : ℂ :=
  if s a then 1 else -1

private lemma rademacherSign_mul_self {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) :
    rademacherSign s a * rademacherSign s a = 1 := by
  dsimp only [rademacherSign]; cases s a <;> norm_num

private lemma rademacherSign_star {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) :
    star (rademacherSign s a) = rademacherSign s a := by
  dsimp only [rademacherSign]; cases s a <;> simp

private lemma rademacherSign_norm {N : ℕ} (s : ZMod N → Bool) (a : ZMod N) :
    ‖rademacherSign s a‖ = 1 := by
  dsimp only [rademacherSign]; cases s a <;> simp

private lemma sum_rademacher_four_eq_zero {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {k a b : ZMod N} (hk : k ≠ 0) (hab : a ≠ b) :
    ∑ s : ZMod N → Bool,
      rademacherSign s a * rademacherSign s (a + k) *
        rademacherSign s b * rademacherSign s (b + k) = 0 := by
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
        rademacherSign s' a * rademacherSign s' (a + k) *
          rademacherSign s' b * rademacherSign s' (b + k) =
        -(rademacherSign s a * rademacherSign s (a + k) *
          rademacherSign s b * rademacherSign s (b + k)) := by
    have hneg : ∀ (s : ZMod N → Bool) (i₀ : ZMod N),
        rademacherSign (Function.update s i₀ (!s i₀)) i₀ = -rademacherSign s i₀ := fun s i₀ ↦ by
      dsimp only [rademacherSign]
      rw [Function.update_self]
      cases s i₀ <;> norm_num
    have hsame : ∀ (s : ZMod N → Bool) (i₀ j : ZMod N), j ≠ i₀ →
        rademacherSign (Function.update s i₀ (!s i₀)) j = rademacherSign s j :=
      fun s i₀ j hj ↦ by
        dsimp only [rademacherSign]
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
    rademacherSign s a * rademacherSign s (a + k) *
      rademacherSign s b * rademacherSign s (b + k)
  have hS_neg : S = -S := by
    calc S = ∑ s : ZMod N → Bool,
            rademacherSign (φ s) a * rademacherSign (φ s) (a + k) *
              rademacherSign (φ s) b * rademacherSign (φ s) (b + k) :=
          (Equiv.sum_comp φ _).symm
      _ = ∑ s : ZMod N → Bool,
            -(rademacherSign s a * rademacherSign s (a + k) *
              rademacherSign s b * rademacherSign s (b + k)) :=
          Finset.sum_congr rfl fun s _ ↦ hflip s
      _ = -S := by rw [Finset.sum_neg_distrib]
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hS_neg
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

/-- Generic Hilbert-space Rademacher orthogonality for nonzero shift `m ≠ 0` in odd `ZMod N`. -/
private lemma sum_rademacher_norm_sq {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ZMod N} (hm : m ≠ 0) (v : ZMod N → E) :
    ∑ s : ZMod N → Bool,
      ‖∑ a : ZMod N, (rademacherSign s a * rademacherSign s (a + m)) • v a‖ ^ 2 =
    (Fintype.card (ZMod N → Bool) : ℝ) * ∑ a : ZMod N, ‖v a‖ ^ 2 := by
  have hsq : ∀ s : ZMod N → Bool,
      ‖∑ a : ZMod N, (rademacherSign s a * rademacherSign s (a + m)) • v a‖ ^ 2 =
        (∑ a : ZMod N, ∑ b : ZMod N,
          (rademacherSign s a * rademacherSign s (a + m) *
            rademacherSign s b * rademacherSign s (b + m)) *
            ⟪v a, v b⟫_ℂ).re := fun s ↦ by
    rw [← RCLike.re_eq_complex_re, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← Complex.star_def, star_mul, rademacherSign_star,
      rademacherSign_star]
    ring
  simp_rw [hsq, ← Complex.re_sum]
  have hswap : ∑ s : ZMod N → Bool, ∑ a : ZMod N, ∑ b : ZMod N,
        (rademacherSign s a * rademacherSign s (a + m) *
          rademacherSign s b * rademacherSign s (b + m)) * ⟪v a, v b⟫_ℂ =
      (Fintype.card (ZMod N → Bool) : ℂ) * ∑ a : ZMod N, ⟪v a, v a⟫_ℂ := by
    rw [Finset.sum_comm]
    calc ∑ a : ZMod N, ∑ s : ZMod N → Bool, ∑ b : ZMod N, _
        = ∑ a : ZMod N, ∑ b : ZMod N,
            (∑ s : ZMod N → Bool,
              rademacherSign s a * rademacherSign s (a + m) *
                rademacherSign s b * rademacherSign s (b + m)) * ⟪v a, v b⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ a : ZMod N, (Fintype.card (ZMod N → Bool) : ℂ) * ⟪v a, v a⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · have h1 : ∀ s : ZMod N → Bool,
                rademacherSign s a * rademacherSign s (a + m) *
                  rademacherSign s a * rademacherSign s (a + m) = 1 := fun s ↦ by
              calc rademacherSign s a * rademacherSign s (a + m) *
                      rademacherSign s a * rademacherSign s (a + m)
                  = (rademacherSign s a * rademacherSign s a) *
                      (rademacherSign s (a + m) * rademacherSign s (a + m)) := by ring
                _ = 1 := by rw [rademacherSign_mul_self, rademacherSign_mul_self, mul_one]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          · intro b _ hba
            rw [sum_rademacher_four_eq_zero hN_odd hm hba.symm, zero_mul]
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Generic Hilbert-space finite Fourier Parseval identity over `ZMod N`. -/
private lemma sum_zmod_fourier_norm_sq {N : ℕ} [NeZero N]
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

end RademacherCore

section SelfAdjointDecomp

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Self-adjoint real/imaginary decomposition of a finite family `F : Fin d → A`. -/
private noncomputable def saDecomp {d : ℕ} (F : Fin d → A) : Fin (2 * d) → A := fun idx ↦
  if h : idx.val < d then
    (((2⁻¹ : ℝ) : ℂ) • (F ⟨idx.val, h⟩ + star (F ⟨idx.val, h⟩)))
  else
    (((-(2⁻¹ : ℝ) : ℂ) * Complex.I) •
      (F ⟨idx.val - d, by omega⟩ - star (F ⟨idx.val - d, by omega⟩)))

private lemma saDecomp_isSelfAdjoint {d : ℕ} (F : Fin d → A) (idx : Fin (2 * d)) :
    IsSelfAdjoint (saDecomp F idx) := by
  dsimp only [saDecomp]
  split_ifs with h
  · change star _ = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_star, add_comm]
  · change star _ = _
    rw [star_smul, star_mul, Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal,
      star_sub, star_star, ← neg_sub (F _), smul_neg, ← neg_smul]
    congr 1; ring

private lemma saDecomp_recombine {d : ℕ} (F : Fin d → A) (l : Fin d) :
    F l = saDecomp F ⟨l.val, by omega⟩ + Complex.I • saDecomp F ⟨l.val + d, by omega⟩ := by
  have h1 : l.val < d := l.isLt
  have h2 : ¬ (l.val + d < d) := by omega
  have hsub : (⟨l.val + d - d, by omega⟩ : Fin d) = l := Fin.ext (by dsimp; omega)
  dsimp only [saDecomp]
  simp only [h1, h2, ↓reduceDIte, hsub, smul_smul]
  have hI : Complex.I * (-(2⁻¹ : ℝ) * Complex.I) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    linear_combination -(2⁻¹ : ℂ) * Complex.I_mul_I
  rw [hI, ← smul_add]
  have h2F : F l + star (F l) + (F l - star (F l)) = (2 : ℂ) • F l := by
    rw [two_smul]; abel
  rw [h2F, smul_smul]
  norm_num

/-- Nonunital abstract version of `fourierProj` (definitionally equal to `fourierProj` on `M`). -/
private noncomputable def fourierProjAbs {L : ℕ} [NeZero L] (u : ZMod L → ZMod L → A)
    (j : ZMod L) : A :=
  (((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod L, ∑ b : ZMod L, zmodChar L (j * (a - b)) • u a b

/-- Explicit matrix-unit expansion of `fourierProjAbs e_s j * X * fourierProjAbs e_s j`. -/
private lemma rademacher_fourier_conj_eq {N : ℕ} [NeZero N]
    (e : ZMod N → ZMod N → A)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (X : A) (s : ZMod N → Bool) (j : ZMod N) :
    let e_s : ZMod N → ZMod N → A :=
      fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b
    let x : ZMod N → ZMod N → A := fun a b ↦ e 0 a * X * e b 0
    let Z : ZMod N → A := fun k ↦
      ∑ b : ZMod N, (rademacherSign s b * rademacherSign s (b + k)) • x b (b + k)
    let Y : A := (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • Z k
    fourierProjAbs e_s j * X * fourierProjAbs e_s j =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ d : ZMod N,
        (zmodChar N (j * (a - d)) * rademacherSign s a * rademacherSign s d) •
          (e a 0 * Y * e 0 d) := by
  intro e_s x Z Y
  have hY_sum : Y = (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : ZMod N, ∑ c : ZMod N,
      (zmodChar N (j * (c - b)) * rademacherSign s b * rademacherSign s c) • x b c := by
    dsimp only [Y, Z]
    congr 1
    calc ∑ k : ZMod N, zmodChar N (j * k) •
            ∑ b : ZMod N, (rademacherSign s b * rademacherSign s (b + k)) • x b (b + k)
        = ∑ k : ZMod N, ∑ b : ZMod N,
            (zmodChar N (j * k) * rademacherSign s b * rademacherSign s (b + k)) •
              x b (b + k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul, mul_assoc]
      _ = ∑ b : ZMod N, ∑ k : ZMod N,
            (zmodChar N (j * k) * rademacherSign s b * rademacherSign s (b + k)) •
              x b (b + k) := Finset.sum_comm
      _ = ∑ b : ZMod N, ∑ c : ZMod N,
            (zmodChar N (j * (c - b)) * rademacherSign s b * rademacherSign s c) • x b c := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          refine (Equiv.sum_comp (Equiv.addLeft b).symm (fun k ↦
            (zmodChar N (j * k) * rademacherSign s b * rademacherSign s (b + k)) •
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
  dsimp only [fourierProjAbs, e_s]
  rw [smul_mul_assoc, smul_mul_smul_comm]
  have hRHS : (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod N, ∑ d : ZMod N,
        (zmodChar N (j * (a - d)) * rademacherSign s a * rademacherSign s d) •
          (e a 0 * Y * e 0 d) =
      ((((N : ℝ)⁻¹ : ℝ) : ℂ) * (((N : ℝ)⁻¹ : ℝ) : ℂ)) •
        ∑ a : ZMod N, ∑ d : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
          (zmodChar N (j * (a - b)) * (rademacherSign s a * rademacherSign s b) *
            (zmodChar N (j * (c - d)) * (rademacherSign s c * rademacherSign s d))) •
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
    linear_combination (rademacherSign s a * rademacherSign s d *
      rademacherSign s b * rademacherSign s c) * hz
  rw [hRHS]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  calc ∑ b : ZMod N,
          ((zmodChar N (j * (a - b)) • (rademacherSign s a * rademacherSign s b) • e a b) * X) *
            ∑ c : ZMod N, ∑ d : ZMod N,
              zmodChar N (j * (c - d)) • (rademacherSign s c * rademacherSign s d) • e c d
      = ∑ b : ZMod N, ∑ c : ZMod N, ∑ d : ZMod N,
          (zmodChar N (j * (a - b)) * (rademacherSign s a * rademacherSign s b) *
            (zmodChar N (j * (c - d)) * (rademacherSign s c * rademacherSign s d))) •
            (e a b * X * e c d) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [smul_smul, smul_smul, smul_mul_assoc, smul_mul_smul_comm]
    _ = ∑ d : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
          (zmodChar N (j * (a - b)) * (rademacherSign s a * rademacherSign s b) *
            (zmodChar N (j * (c - d)) * (rademacherSign s c * rademacherSign s d))) •
            (e a b * X * e c d) := by
        calc ∑ b : ZMod N, ∑ c : ZMod N, ∑ d : ZMod N, _
            = ∑ b : ZMod N, ∑ d : ZMod N, ∑ c : ZMod N, _ :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm

end SelfAdjointDecomp

section AbstractRademacherPaving

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
/-- Corner isometry for matrix-unit transport `Y ↦ e a 0 * Y * e 0 d`. -/
private lemma trace_corner_transport_sq {N : ℕ} {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (e : ZMod N → ZMod N → A)
    (he_star : ∀ a b, star (e a b) = e b a)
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

/-- Norm preservation for a uniformly unimodular matrix-unit block sum over `ZMod N × ZMod N`. -/
private lemma norm_toGNS_corner_block_sum {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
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
        trace_corner_transport_sq hτ_comm e he_star he_mul p.1 p.2 Y hY]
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
              rw [he_mul 0 q.2 p.2 0]
              simp only [Ne.symm h2, ↓reduceIte, zero_mul, map_zero]
      · calc τ (e p.2 0 * (star Y * e 0 p.1) * (e q.1 0 * Y * e 0 q.2))
            = τ (e p.2 0 * star Y * (e 0 p.1 * e q.1 0) * (Y * e 0 q.2)) := by
              simp only [mul_assoc]
          _ = 0 := by
              rw [he_mul 0 p.1 q.1 0]
              simp only [h1, ↓reduceIte, mul_zero, zero_mul, map_zero]
    rw [h0, mul_zero, mul_zero]

/-- Exact finite Parseval identity for Rademacher-twisted Fourier projections. -/
private lemma rademacher_fourier_parseval {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (e : ZMod N → ZMod N → A)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (X : A) (s : ZMod N → Bool) :
    ∑ j : ZMod N,
        ‖τ.toGNS (fourierProjAbs (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j *
          X *
          fourierProjAbs (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j)‖ ^ 2 =
      ((N : ℝ)⁻¹) * ∑ k : ZMod N,
        ‖τ.toGNS (∑ b : ZMod N,
          (rademacherSign s b * rademacherSign s (b + k)) • (e 0 b * X * e (b + k) 0))‖ ^ 2 := by
  let Z : ZMod N → A := fun k ↦
    ∑ b : ZMod N, (rademacherSign s b * rademacherSign s (b + k)) • (e 0 b * X * e (b + k) 0)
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
      ‖τ.toGNS (fourierProjAbs (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j *
          X *
          fourierProjAbs (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j)‖ ^ 2 =
        ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • τ.toGNS (Z k)‖ ^ 2 :=
    fun j ↦ by
      have hY_corner : e 0 0 *
            ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • Z k) * e 0 0 =
          (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : ZMod N, zmodChar N (j * k) • Z k := by
        rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hZ_corner k]
      rw [rademacher_fourier_conj_eq e he_mul X s j]
      rw [norm_toGNS_corner_block_sum hτ_comm e he_star he_mul
        (fun a d ↦ zmodChar N (j * (a - d)) * rademacherSign s a * rademacherSign s d)
        (fun a d ↦ by
          rw [norm_mul, norm_mul, zmodChar_norm, rademacherSign_norm, rademacherSign_norm,
            mul_one, mul_one])
        _ hY_corner]
      rw [map_smul, map_sum]
      simp_rw [map_smul]
  simp_rw [hnorm_eq]
  exact sum_zmod_fourier_norm_sq (fun k ↦ τ.toGNS (Z k))

/-- Sum of squared GNS norms of matrix-unit entries `e 0 a * T₀ * e b 0` equals `‖τ.toGNS T₀‖²`. -/
private lemma norm_toGNS_matrix_entries_sum_sq {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (one : A) (h1_mul : ∀ x : A, one * x = x)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0) (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0) (T₀ : A) :
    ∑ a : ZMod N, ∑ b : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e b 0)‖ ^ 2 = ‖τ.toGNS T₀‖ ^ 2 := by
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
      simp_rw [h1]
      rw [← norm_toGNS_sum_sq_left τ Finset.univ q (fun b _ ↦ hqp b)
        (fun b _ c _ hbc ↦ hqo b c hbc) (star (q a * T₀)), hqsum, h1_mul, hstar]
  simp_rw [hb]
  rw [← norm_toGNS_sum_sq_left τ Finset.univ q (fun a _ ↦ hqp a)
    (fun a _ b _ hab ↦ hqo a b hab) T₀, hqsum, h1_mul]

/-- Bound on the zero-shift (`k = 0`) Rademacher mode in terms of within-block variance. -/
private lemma rademacher_zero_mode_bound {N : ℕ} [NeZero N] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (one : A) (h1_mul : ∀ x : A, one * x = x) (hmul_1 : ∀ x : A, x * one = x)
    (hτ1 : τ one = 1)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hτq : ∀ a, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ)) (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (S₀ : A) :
    (N : ℝ)⁻¹ * ‖τ.toGNS (∑ a : ZMod N, e 0 a * (S₀ - τ S₀ • one) * e a 0)‖ ^ 2 ≤
      ∑ a : ZMod N,
        ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2 := by
  set T₀ : A := S₀ - τ S₀ • one
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hτq_ne : ∀ a : ZMod N, τ (q a) ≠ 0 := fun a ↦ by
    rw [hτq a]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hN_posR.ne')
  have hT_tr : τ T₀ = 0 := by
    dsimp only [T₀]; rw [map_sub, map_smul, hτ1, smul_eq_mul, mul_one, sub_self]
  let α : ZMod N → ℂ := fun a ↦ τ (q a * T₀ * q a) / τ (q a)
  have hα_sum : ∑ a : ZMod N, α a = 0 := by
    dsimp only [α]
    simp_rw [hτq, ← Finset.sum_div]
    have hnum : ∑ a : ZMod N, τ (q a * T₀ * q a) = 0 := by
      have hterm : ∀ a, τ (q a * T₀ * q a) = τ (q a * T₀) := fun a ↦ by
        rw [hτ_comm (q a * T₀), ← mul_assoc, (hqp a).isIdempotentElem.eq]
      simp_rw [hterm, ← map_sum, ← Finset.sum_mul, hqsum, h1_mul, hT_tr]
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
      dsimp only [T₀, α]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hmul_1,
        (hqp a).isIdempotentElem.eq, map_sub, map_smul, smul_eq_mul, sub_div,
        mul_div_cancel_right₀ _ (hτq_ne a), sub_smul]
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
      trace_corner_transport_sq hτ_comm e he_star he_mul a a _ hW0]
  have hdiv := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hN_posR.le)
  rw [← mul_assoc, inv_mul_cancel₀ hN_posR.ne', one_mul] at hdiv
  simpa only [hiso] using hdiv

/-- Average over all Rademacher sign vectors `s : ZMod N → Bool` of the Parseval diagonal energy
of `T = S - τ(S) • one` relative to the twisted Fourier projections `fourierProjAbs (e_s s)`. -/
private lemma rademacher_average_bound {N : ℕ} [NeZero N] (hN_odd : Odd N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (one : A) (h1_mul : ∀ x : A, one * x = x) (hmul_1 : ∀ x : A, x * one = x)
    (hτ1 : τ one = 1)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0)
    (hτq : ∀ a, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ))
    (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (S₀ : A) :
    let T₀ : A := S₀ - τ S₀ • one
    let e_s : (ZMod N → Bool) → ZMod N → ZMod N → A :=
      fun s a b ↦ (rademacherSign s a * rademacherSign s b) • e a b
    ∑ s : ZMod N → Bool, ∑ j : ZMod N,
        ‖τ.toGNS (fourierProjAbs (e_s s) j * T₀ * fourierProjAbs (e_s s) j)‖ ^ 2 ≤
      ((Fintype.card (ZMod N → Bool) : ℝ)) *
        ((∑ a : ZMod N,
            ‖τ.toGNS (q a * S₀ * q a - (τ (q a * S₀ * q a) / τ (q a)) • q a)‖ ^ 2) +
          (N : ℝ)⁻¹ * ‖τ.toGNS T₀‖ ^ 2) := by
  intro T₀ e_s
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let Z : (ZMod N → Bool) → ZMod N → A := fun s m ↦
    ∑ b : ZMod N, (rademacherSign s b * rademacherSign s (b + m)) • (e 0 b * T₀ * e (b + m) 0)
  have hparseval : ∀ s, ∑ j : ZMod N,
        ‖τ.toGNS (fourierProjAbs (e_s s) j * T₀ * fourierProjAbs (e_s s) j)‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ m : ZMod N, ‖τ.toGNS (Z s m)‖ ^ 2 := fun s ↦
    rademacher_fourier_parseval hτ_comm e he_star he_mul T₀ s
  simp_rw [hparseval]
  have hsplit : ∀ s, ∑ m : ZMod N, ‖τ.toGNS (Z s m)‖ ^ 2 =
      ‖τ.toGNS (Z s 0)‖ ^ 2 + ∑ m ∈ Finset.univ.erase (0 : ZMod N), ‖τ.toGNS (Z s m)‖ ^ 2 :=
    fun s ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hZ0_eq : ∀ s, Z s 0 = ∑ a : ZMod N, e 0 a * T₀ * e a 0 := fun s ↦ by
    dsimp only [Z]; simp_rw [add_zero, rademacherSign_mul_self, one_smul]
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
            exact rademacher_zero_mode_bound hτ_comm one h1_mul hmul_1 hτ1 hqp hτq hqsum
              he_diag he_star he_mul S₀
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
            (rademacherSign s a * rademacherSign s (a + m)) •
              τ.toGNS (e 0 a * T₀ * e (a + m) 0) := fun s ↦ by
        dsimp only [Z]; rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
      simp_rw [hmap]
      exact sum_rademacher_norm_sq hN_odd hm0 (fun a ↦ τ.toGNS (e 0 a * T₀ * e (a + m) 0))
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
            norm_toGNS_matrix_entries_sum_sq hτ_comm one h1_mul hqp hqo hqsum he_diag he_star
              he_mul T₀
    calc (N : ℝ)⁻¹ * ((Fintype.card (ZMod N → Bool) : ℝ) *
            ∑ m ∈ Finset.univ.erase (0 : ZMod N), ∑ a : ZMod N,
              ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2)
        = (Fintype.card (ZMod N → Bool) : ℝ) *
            ((N : ℝ)⁻¹ * ∑ m ∈ Finset.univ.erase (0 : ZMod N),
              ∑ a : ZMod N, ‖τ.toGNS (e 0 a * T₀ * e (a + m) 0)‖ ^ 2) := by ring
      _ ≤ (Fintype.card (ZMod N → Bool) : ℝ) * ((N : ℝ)⁻¹ * ‖τ.toGNS T₀‖ ^ 2) := by gcongr
  linarith

private lemma paving_recombine_bound (τ : A →ₚ[ℂ] ℂ)
    (one : A) (hmul_1 : ∀ x : A, x * one = x) {d : ℕ} (F : Fin d → A)
    (S : Fin (2 * d) → A)
    (hrecomb : ∀ l : Fin d, F l = S ⟨l.val, by omega⟩ + Complex.I • S ⟨l.val + d, by omega⟩)
    {q : A} (hq : IsStarProjection q) :
    ∑ l : Fin d, ‖τ.toGNS (q * F l * q - τ (F l) • q)‖ ^ 2 ≤
      2 * ∑ idx : Fin (2 * d), ‖τ.toGNS (q * (S idx - τ (S idx) • one) * q)‖ ^ 2 := by
  have hq_eq : ∀ idx : Fin (2 * d),
      q * (S idx - τ (S idx) • one) * q = q * S idx * q - τ (S idx) • q := fun idx ↦ by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hmul_1, hq.isIdempotentElem.eq]
  have hterm : ∀ l : Fin d,
      ‖τ.toGNS (q * F l * q - τ (F l) • q)‖ ^ 2 ≤
        2 * ‖τ.toGNS (q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q)‖ ^ 2 +
          2 * ‖τ.toGNS (q * (S ⟨l.val + d, by omega⟩ -
            τ (S ⟨l.val + d, by omega⟩) • one) * q)‖ ^ 2 := fun l ↦ by
    have hsplit : q * F l * q - τ (F l) • q =
        q * (S ⟨l.val, by omega⟩ - τ (S ⟨l.val, by omega⟩) • one) * q +
          Complex.I • (q * (S ⟨l.val + d, by omega⟩ -
            τ (S ⟨l.val + d, by omega⟩) • one) * q) := by
      rw [hq_eq, hq_eq, hrecomb l, map_add, map_smul, mul_add, add_mul, mul_smul_comm,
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
  calc ∑ l : Fin d, ‖τ.toGNS (q * F l * q - τ (F l) • q)‖ ^ 2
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

/-- Abstract pigeonhole step: given an odd-`N` equal-trace within-block paving of `S = saDecomp F`,
produces a twisted Fourier projection satisfying Popa's multi-element paving inequality for `F`. -/
private lemma exists_paving_from_within_block {N : ℕ} [NeZero N] (hN_odd : Odd N)
    {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (one : A) (h1_mul : ∀ x : A, one * x = x) (hmul_1 : ∀ x : A, x * one = x)
    (hτ1 : τ one = 1)
    {q : ZMod N → A} (hqp : ∀ a, IsStarProjection (q a))
    (hqo : ∀ a b, a ≠ b → q a * q b = 0)
    (hτq : ∀ a, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ))
    (hqsum : ∑ a : ZMod N, q a = one)
    {e : ZMod N → ZMod N → A} (he_diag : ∀ a, e a a = q a)
    (he_star : ∀ a b, star (e a b) = e b a)
    (he_mul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    {d : ℕ} (hd : 0 < d) (F : Fin d → A) {ε τ_max : ℝ}
    (hqbound : ∀ idx : Fin (2 * d),
      ∑ a : ZMod N, ‖τ.toGNS (q a * saDecomp F idx * q a -
        (τ (q a * saDecomp F idx * q a) / τ (q a)) • q a)‖ ^ 2 <
        (ε / 2) / (2 * ((2 * d : ℕ) : ℝ)))
    (hB_div_lt : (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d),
        (τ (star (saDecomp F idx - τ (saDecomp F idx) • one) *
          (saDecomp F idx - τ (saDecomp F idx) • one))).re < (ε / 2) / 2)
    (hN_inv_le : (N : ℝ)⁻¹ ≤ τ_max)
    (hqTp : ∀ (s : ZMod N → Bool) (j : ZMod N),
      IsStarProjection (fourierProjAbs
        (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j))
    (hqTτ : ∀ (s : ZMod N → Bool) (j : ZMod N),
      τ (fourierProjAbs (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ)) :
    ∃ p : A, IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re ≤ τ_max ∧
      ∑ l : Fin d, ‖τ.toGNS (p * F l * p - τ (F l) • p)‖ ^ 2 < ε * (τ p).re := by
  have hk_pos : 0 < 2 * d := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set ε' : ℝ := ε / 2
  let S : Fin (2 * d) → A := saDecomp F
  let T : Fin (2 * d) → A := fun idx ↦ S idx - τ (S idx) • one
  have hB_gns_lt : (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d), ‖τ.toGNS (T idx)‖ ^ 2 < ε' / 2 := by
    have hrew : ∀ idx : Fin (2 * d), ‖τ.toGNS (T idx)‖ ^ 2 = (τ (star (T idx) * T idx)).re :=
      fun idx ↦ norm_toGNS_sq_eq_re_nu τ (T idx)
    simp_rw [hrew]
    exact hB_div_lt
  let qT : (ZMod N → Bool) → ZMod N → A := fun s j ↦
    fourierProjAbs (fun a b ↦ (rademacherSign s a * rademacherSign s b) • e a b) j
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
        simp_rw [hqTτ, Complex.ofReal_re, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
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
            rademacher_average_bound hN_odd hτ_comm one h1_mul hmul_1 hτ1 hqp hqo hτq hqsum
              he_diag he_star he_mul (S idx)
      _ = (Fintype.card (ZMod N → Bool) : ℝ) *
            ((∑ idx : Fin (2 * d), ∑ a : ZMod N,
                ‖τ.toGNS (q a * S idx * q a - (τ (q a * S idx * q a) / τ (q a)) • q a)‖ ^ 2) +
              (N : ℝ)⁻¹ * ∑ idx : Fin (2 * d), ‖τ.toGNS (T idx)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ < (Fintype.card (ZMod N → Bool) : ℝ) * (ε' / 2 + ε' / 2) :=
          mul_lt_mul_of_pos_left (add_lt_add hwithin_sum hB_gns_lt) hcard_pos
      _ = (Fintype.card (ZMod N → Bool) : ℝ) * ε' := by ring
  obtain ⟨⟨s, j⟩, _, hpig⟩ := Finset.exists_lt_of_sum_lt htotal_lt
  refine ⟨qT s j, hqTp s j, ?_, ?_, ?_⟩
  · rw [hqTτ s j, Complex.ofReal_re]; exact inv_pos.mpr hN_posR
  · rw [hqTτ s j, Complex.ofReal_re]; exact hN_inv_le
  · calc ∑ l : Fin d, ‖τ.toGNS (qT s j * F l * qT s j - τ (F l) • qT s j)‖ ^ 2
        ≤ 2 * ∑ idx : Fin (2 * d), ‖τ.toGNS (qT s j * T idx * qT s j)‖ ^ 2 :=
          paving_recombine_bound τ one hmul_1 F S (saDecomp_recombine F) (hqTp s j)
      _ < 2 * (ε' * (τ (qT s j)).re) := by linarith
      _ = ε * (τ (qT s j)).re := by dsimp only [ε']; ring

end AbstractRademacherPaving

section ConcreteRademacherPaving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Popa multi-element equal-trace paving theorem**: for any finite family $F_0, \dots, F_{d-1}$
in a concrete Type $\mathrm{II}_1$ factor $(M, D)$ with unique tracial state $\tau$,
$\varepsilon > 0$, and $\tau_{\max} > 0$, there exists a nonzero projection $q \in \mathcal{P}(M)$
with $\tau(q) \le \tau_{\max}$ such that
$$\sum_{l=0}^{d-1} \|q F_l q - \tau(F_l) q\|_2^2 < \varepsilon \tau(q).$$ -/
theorem exists_paving_projection {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {d : ℕ} (F : Fin d → M) {ε τ_max : ℝ} (hε : 0 < ε) (hτ_max : 0 < τ_max) :
    ∃ q : M, IsStarProjection q ∧ 0 < (τ q).re ∧ (τ q).re ≤ τ_max ∧
      ∑ l : Fin d, ‖τ.toGNS (q * F l * q - τ (F l) • q)‖ ^ 2 < ε * (τ q).re := by
  by_cases hd : d = 0
  · subst hd
    set r : ℝ := min τ_max 1
    have hr_pos : 0 < r := lt_min hτ_max one_pos
    have hr_le1 : ENNReal.ofReal r ≤ D (1 : M) := by
      rw [hT.apply_one_eq_one]
      exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)
    obtain ⟨q, hqp, _, hDq⟩ := exists_projLe_with_dimension hT isStarProjection_one_mem hr_le1
    have hτq : (τ q).re = r := by
      rw [hτ_proj q hqp, hDq, Complex.ofReal_re, ENNReal.toReal_ofReal hr_pos.le]
    exact ⟨q, hqp, hτq.symm ▸ hr_pos, hτq.symm ▸ min_le_left _ _, by
      simp [hτq, mul_pos hε hr_pos]⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε
  set B : ℝ := ∑ idx : Fin (2 * d),
    (τ (star (saDecomp F idx - τ (saDecomp F idx) • (1 : M)) *
      (saDecomp F idx - τ (saDecomp F idx) • (1 : M)))).re
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / τ_max)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * B / ε')
  obtain ⟨N, hN_nz, q, hN_odd, hN_ge, hqp, hqo, hqD, hqsum, hqbound⟩ :=
    exists_within_block_paving hT hτ hτ_proj (saDecomp F) (saDecomp_isSelfAdjoint F)
      (show 0 < ε' / (2 * ((2 * d : ℕ) : ℝ)) by positivity) (max N₁ N₂)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hτq : ∀ a : ZMod N, τ (q a) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := fun a ↦ by
    rw [hτ_proj (q a) (hqp a), hqD a, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hN_inv_le : (N : ℝ)⁻¹ ≤ τ_max := by
    have h1 : 1 / τ_max < (N : ℝ) :=
      hN₁.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hN_ge))
    rw [div_lt_iff₀ hτ_max] at h1
    exact (inv_le_iff_one_le_mul₀ hN_posR).mpr (by linarith)
  have hB_div_lt : (N : ℝ)⁻¹ * B < ε' / 2 := by
    have h1 : 2 * B / ε' < (N : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hN_ge))
    rw [div_lt_iff₀ hε'_pos] at h1
    rw [inv_mul_eq_div, div_lt_iff₀ hN_posR]; linarith
  obtain ⟨e, he_diag, he_star, he_mul⟩ :=
    exists_matrixUnits_on_equal_proj hT (0 : ZMod N) q hqp hqo (fun a ↦ by rw [hqD a, hqD 0])
  let e_s : (ZMod N → Bool) → ZMod N → ZMod N → M :=
    fun s a b ↦ (rademacherSign s a * rademacherSign s b) • e a b
  have he_s_star : ∀ s a b, star (e_s s a b) = e_s s b a := fun s a b ↦ by
    dsimp only [e_s]
    rw [star_smul, star_mul, rademacherSign_star, rademacherSign_star, he_star a b, mul_comm]
  have he_s_mul : ∀ s a b c d, e_s s a b * e_s s c d = if b = c then e_s s a d else 0 :=
    fun s a b c d ↦ by
      dsimp only [e_s]
      rw [smul_mul_smul_comm, he_mul a b c d]
      by_cases hbc : b = c
      · subst hbc; simp only [↓reduceIte]; congr 1
        calc rademacherSign s a * rademacherSign s b * (rademacherSign s b * rademacherSign s d)
            = rademacherSign s a * (rademacherSign s b * rademacherSign s b) *
                rademacherSign s d := by ring
          _ = rademacherSign s a * rademacherSign s d := by rw [rademacherSign_mul_self, mul_one]
      · simp [hbc]
  have hqTp : ∀ (s : ZMod N → Bool) (j : ZMod N),
      IsStarProjection (fourierProjAbs (e_s s) j) := fun s j ↦
    fourierProj_isStarProjection (e_s s) (he_s_star s) (he_s_mul s) j
  have hqTτ : ∀ (s : ZMod N → Bool) (j : ZMod N),
      τ (fourierProjAbs (e_s s) j) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := fun s j ↦ by
    change τ (fourierProj (e_s s) j) = _
    rw [trace_fourierProj hτ (e_s s) (he_s_mul s) j]
    have hdiag : ∀ a, e_s s a a = q a := fun a ↦ by
      dsimp only [e_s]; rw [rademacherSign_mul_self, one_smul, he_diag a]
    simp_rw [hdiag, ← map_sum, hqsum, hτ.map_one, mul_one]
  exact exists_paving_from_within_block hN_odd hτ.map_mul_comm (1 : M) one_mul mul_one hτ.map_one
    hqp hqo hτq hqsum he_diag he_star he_mul hd_pos F hqbound hB_div_lt hN_inv_le hqTp hqTτ

end ConcreteRademacherPaving

end VonNeumannAlgebra
