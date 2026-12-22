module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.O2CommutantPath

/-!
# Elementary `O₂` Commutant Path

This module constructs `exists_o2CommutantPath`: given an `O₂` corner `IsO2Corner p t₁ t₂` in any
unital complex C*-algebra `E` and a unitary `z : unitary E` commuting with
`p, t₁, star t₁, t₂, star t₂`, it produces an explicit, `cfc`-free continuous unitary path
`γ : I → unitary E` with `γ 0 = 1`, `(γ 1 : E) = (1 - p) + (z : E) * p`, and for every `x : E`
commuting with `p, t₁, star t₁, t₂, star t₂`,
`‖(γ t : E) * x - x * (γ t : E)‖ ≤ 16 * ‖(z : E) * x - x * (z : E)‖`.
-/

@[expose] public section

open unitInterval

namespace CStarAlgebra.Kirchberg

section CornerRotation

variable {E : Type*} [CStarAlgebra E]

/-- Elementary planar rotation on two orthogonal partial isometries `w₁, w₂` plus an orthogonal
complement projection `rest`. -/
noncomputable def cornerRot (w₁ w₂ rest : E) (t : I) : E :=
  ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) • (w₁ * star w₁ + w₂ * star w₂) +
  ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) • (w₂ * star w₁ - w₁ * star w₂) +
  rest

lemma continuous_cornerRot (w₁ w₂ rest : E) : Continuous (cornerRot w₁ w₂ rest) := by
  unfold cornerRot
  have hθ : Continuous fun t : I ↦ Real.pi * (t : ℝ) / 2 :=
    (continuous_const.mul continuous_subtypeVal).div_const 2
  have hc : Continuous fun t : I ↦ ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
  have hs : Continuous fun t : I ↦ ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)
  exact ((hc.smul continuous_const).add (hs.smul continuous_const)).add continuous_const

lemma cornerRot_zero {w₁ w₂ rest q : E}
    (hsum : w₁ * star w₁ + w₂ * star w₂ + rest = q) :
    cornerRot w₁ w₂ rest 0 = q := by
  simp [cornerRot, hsum]

lemma cornerRot_one (w₁ w₂ rest : E) :
    cornerRot w₁ w₂ rest 1 = w₂ * star w₁ - w₁ * star w₂ + rest := by
  simp [cornerRot, Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma cornerRot_props {p q w₁ w₂ rest : E}
    (hw₁ : star w₁ * w₁ = p) (hw₂ : star w₂ * w₂ = p) (horth : star w₁ * w₂ = 0)
    (hw₁p : w₁ * p = w₁) (hw₂p : w₂ * p = w₂)
    (hrest_sa : star rest = rest) (hrest_sq : rest * rest = rest)
    (hrest_w₁ : rest * w₁ = 0) (hrest_w₂ : rest * w₂ = 0)
    (hsum : w₁ * star w₁ + w₂ * star w₂ + rest = q) :
    ∀ t : I,
      star (cornerRot w₁ w₂ rest t) * cornerRot w₁ w₂ rest t = q ∧
      cornerRot w₁ w₂ rest t * star (cornerRot w₁ w₂ rest t) = q := by
  intro t
  have horth' : star w₂ * w₁ = 0 := by
    have := congrArg star horth; simpa [star_mul] using this
  have hw₁_rest : star w₁ * rest = 0 := by
    have := congrArg star hrest_w₁; simpa [star_mul, hrest_sa] using this
  have hw₂_rest : star w₂ * rest = 0 := by
    have := congrArg star hrest_w₂; simpa [star_mul, hrest_sa] using this
  set e₁ := w₁ * star w₁
  set e₂ := w₂ * star w₂
  set a := e₁ + e₂
  set b := w₂ * star w₁ - w₁ * star w₂
  set c : ℂ := ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)
  have ha_sa : star a = a := by simp [a, e₁, e₂, star_mul]
  have hb_sa : star b = -b := by simp [b, star_mul]
  have ha_sq : a * a = a := by
    simp only [a, e₁, e₂, add_mul, mul_add]
    have h11 : w₁ * star w₁ * (w₁ * star w₁) = w₁ * star w₁ := by
      calc w₁ * star w₁ * (w₁ * star w₁)
          = w₁ * (star w₁ * w₁) * star w₁ := by simp only [mul_assoc]
        _ = w₁ * star w₁ := by rw [hw₁, hw₁p]
    have h12 : w₁ * star w₁ * (w₂ * star w₂) = 0 := by
      calc w₁ * star w₁ * (w₂ * star w₂)
          = w₁ * (star w₁ * w₂) * star w₂ := by simp only [mul_assoc]
        _ = 0 := by rw [horth, mul_zero, zero_mul]
    have h21 : w₂ * star w₂ * (w₁ * star w₁) = 0 := by
      calc w₂ * star w₂ * (w₁ * star w₁)
          = w₂ * (star w₂ * w₁) * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [horth', mul_zero, zero_mul]
    have h22 : w₂ * star w₂ * (w₂ * star w₂) = w₂ * star w₂ := by
      calc w₂ * star w₂ * (w₂ * star w₂)
          = w₂ * (star w₂ * w₂) * star w₂ := by simp only [mul_assoc]
        _ = w₂ * star w₂ := by rw [hw₂, hw₂p]
    rw [h11, h12, h21, h22, add_zero, zero_add]
  have hb_sq : b * b = -a := by
    simp only [b, sub_mul, mul_sub]
    have h1 : w₂ * star w₁ * (w₂ * star w₁) = 0 := by
      calc w₂ * star w₁ * (w₂ * star w₁)
          = w₂ * (star w₁ * w₂) * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [horth, mul_zero, zero_mul]
    have h2 : w₂ * star w₁ * (w₁ * star w₂) = e₂ := by
      calc w₂ * star w₁ * (w₁ * star w₂)
          = w₂ * (star w₁ * w₁) * star w₂ := by simp only [mul_assoc]
        _ = w₂ * star w₂ := by rw [hw₁, hw₂p]
    have h3 : w₁ * star w₂ * (w₂ * star w₁) = e₁ := by
      calc w₁ * star w₂ * (w₂ * star w₁)
          = w₁ * (star w₂ * w₂) * star w₁ := by simp only [mul_assoc]
        _ = w₁ * star w₁ := by rw [hw₂, hw₁p]
    have h4 : w₁ * star w₂ * (w₁ * star w₂) = 0 := by
      calc w₁ * star w₂ * (w₁ * star w₂)
          = w₁ * (star w₂ * w₁) * star w₂ := by simp only [mul_assoc]
        _ = 0 := by rw [horth', mul_zero, zero_mul]
    rw [h1, h2, h3, h4]; simp only [a]; abel
  have hab : a * b = b := by
    simp only [a, b, e₁, e₂, add_mul, mul_sub]
    have h1 : w₁ * star w₁ * (w₂ * star w₁) = 0 := by
      calc w₁ * star w₁ * (w₂ * star w₁)
          = w₁ * (star w₁ * w₂) * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [horth, mul_zero, zero_mul]
    have h2 : w₁ * star w₁ * (w₁ * star w₂) = w₁ * star w₂ := by
      calc w₁ * star w₁ * (w₁ * star w₂)
          = w₁ * (star w₁ * w₁) * star w₂ := by simp only [mul_assoc]
        _ = w₁ * star w₂ := by rw [hw₁, hw₁p]
    have h3 : w₂ * star w₂ * (w₂ * star w₁) = w₂ * star w₁ := by
      calc w₂ * star w₂ * (w₂ * star w₁)
          = w₂ * (star w₂ * w₂) * star w₁ := by simp only [mul_assoc]
        _ = w₂ * star w₁ := by rw [hw₂, hw₂p]
    have h4 : w₂ * star w₂ * (w₁ * star w₂) = 0 := by
      calc w₂ * star w₂ * (w₁ * star w₂)
          = w₂ * (star w₂ * w₁) * star w₂ := by simp only [mul_assoc]
        _ = 0 := by rw [horth', mul_zero, zero_mul]
    rw [h1, h2, h3, h4]; abel
  have hba : b * a = b := by
    have := congrArg star hab
    simp only [star_mul, ha_sa, hb_sa, neg_mul] at this
    exact neg_injective this
  have hrest_a : rest * a = 0 := by
    simp only [a, e₁, e₂, mul_add, ← mul_assoc, hrest_w₁, hrest_w₂, zero_mul, add_zero]
  have ha_rest : a * rest = 0 := by
    simp only [a, e₁, e₂, add_mul, mul_assoc, hw₁_rest, hw₂_rest, mul_zero, add_zero]
  have hrest_b : rest * b = 0 := by
    simp only [b, mul_sub, ← mul_assoc, hrest_w₁, hrest_w₂, zero_mul, sub_zero]
  have hb_rest : b * rest = 0 := by
    simp only [b, sub_mul, mul_assoc, hw₁_rest, hw₂_rest, mul_zero, sub_zero]
  have hcs : c * c + s * s = 1 := by
    simp only [c, s, ← sq]
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ) / 2)
  have hsc : star c = c := by simp only [c, Complex.star_def, Complex.conj_ofReal]
  have hss : star s = s := by simp only [s, Complex.star_def, Complex.conj_ofReal]
  have hrot_eq : cornerRot w₁ w₂ rest t = c • a + s • b + rest := rfl
  have hsrot_eq : star (cornerRot w₁ w₂ rest t) = c • a - s • b + rest := by
    rw [hrot_eq, star_add, star_add, star_smul, star_smul, hsc, hss, ha_sa, hb_sa, hrest_sa,
      smul_neg, ← sub_eq_add_neg]
  have hprod : ∀ (ε₁ ε₂ : ℂ), ε₁ * ε₂ = -1 → ε₁ + ε₂ = 0 →
      (c • a + (ε₁ * s) • b + rest) * (c • a + (ε₂ * s) • b + rest) = q := by
    intro ε₁ ε₂ hmul hadd
    have hexp : (c • a + (ε₁ * s) • b + rest) * (c • a + (ε₂ * s) • b + rest) =
        (c * c - (ε₁ * ε₂) * (s * s)) • a + ((ε₁ + ε₂) * (c * s)) • b + rest := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        ha_sq, hb_sq, hab, hba, hrest_sq, hrest_a, ha_rest, hrest_b, hb_rest,
        smul_zero, add_zero, zero_add]
      module
    rw [hexp, hmul, hadd, zero_mul, zero_smul, add_zero, neg_one_mul, sub_neg_eq_add, hcs,
      one_smul]
    exact hsum
  refine ⟨?_, ?_⟩
  · rw [hsrot_eq, hrot_eq]
    have h1 : c • a - s • b + rest = c • a + ((-1 : ℂ) * s) • b + rest := by
      rw [neg_one_mul, neg_smul, sub_eq_add_neg]
    have h2 : c • a + s • b + rest = c • a + ((1 : ℂ) * s) • b + rest := by rw [one_mul]
    rw [h1, h2]
    exact hprod (-1) 1 (by norm_num) (by norm_num)
  · rw [hsrot_eq, hrot_eq]
    have h1 : c • a + s • b + rest = c • a + ((1 : ℂ) * s) • b + rest := by rw [one_mul]
    have h2 : c • a - s • b + rest = c • a + ((-1 : ℂ) * s) • b + rest := by
      rw [neg_one_mul, neg_smul, sub_eq_add_neg]
    rw [h1, h2]
    exact hprod 1 (-1) (by norm_num) (by norm_num)

lemma commute_cornerRot {w₁ w₂ rest x : E}
    (hw₁ : Commute w₁ x) (hsw₁ : Commute (star w₁) x)
    (hw₂ : Commute w₂ x) (hsw₂ : Commute (star w₂) x)
    (hrest : Commute rest x) (hrest_sa : star rest = rest) (t : I) :
    Commute (cornerRot w₁ w₂ rest t) x ∧ Commute (star (cornerRot w₁ w₂ rest t)) x := by
  have ha : Commute (w₁ * star w₁ + w₂ * star w₂) x :=
    (hw₁.mul_left hsw₁).add_left (hw₂.mul_left hsw₂)
  have hb : Commute (w₂ * star w₁ - w₁ * star w₂) x :=
    (hw₂.mul_left hsw₁).sub_left (hw₁.mul_left hsw₂)
  have h1 : Commute (cornerRot w₁ w₂ rest t) x :=
    ((ha.smul_left _).add_left (hb.smul_left _)).add_left hrest
  have h2 : Commute (star (cornerRot w₁ w₂ rest t)) x := by
    have hst : star (cornerRot w₁ w₂ rest t) =
        ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) • (w₁ * star w₁ + w₂ * star w₂) -
        ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) • (w₂ * star w₁ - w₁ * star w₂) +
        rest := by
      have ha_sa : star (w₁ * star w₁ + w₂ * star w₂) = w₁ * star w₁ + w₂ * star w₂ := by
        simp [star_mul]
      have hb_sa : star (w₂ * star w₁ - w₁ * star w₂) = -(w₂ * star w₁ - w₁ * star w₂) := by
        simp [star_mul]
      simp only [cornerRot, star_add, star_smul, ha_sa, hb_sa, hrest_sa,
        RCLike.star_def, Complex.conj_ofReal, smul_neg, ← sub_eq_add_neg]
    rw [hst]
    exact ((ha.smul_left _).sub_left (hb.smul_left _)).add_left hrest
  exact ⟨h1, h2⟩

end CornerRotation

section O2Commutant

variable {E : Type*} [CStarAlgebra E]

private lemma corner_invol_path_props {p s : E}
    (hp_sa : star p = p) (hp_sq : p * p = p)
    (hs_sa : star s = s) (hs_sq : s * s = p) (hps : p * s = s) (hsp : s * p = s) :
    let invP : I → E := fun t ↦
      ((1 : ℂ) / 2) • (p + s) +
      (Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) / 2) • (p - s)
    Continuous invP ∧ invP 0 = p ∧ invP 1 = s ∧
    (∀ t : I, p * invP t = invP t ∧ invP t * p = invP t ∧
      star (invP t) * invP t = p ∧ invP t * star (invP t) = p) := by
  intro invP
  have hcont : Continuous invP := by
    unfold invP
    have hθ : Continuous fun t : I ↦ ((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtypeVal)).mul
        continuous_const
    have hexp : Continuous fun t : I ↦
        Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) / 2 :=
      (Complex.continuous_exp.comp hθ).div_const 2
    exact continuous_const.add (hexp.smul continuous_const)
  have h0 : invP 0 = p := by
    simp only [invP, Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [← smul_add]
    have : (p + s) + (p - s) = (2 : ℂ) • p := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have h1 : invP 1 = s := by
    simp only [invP, Set.Icc.coe_one, mul_one, Complex.exp_pi_mul_I]
    have hneg : ((-1 : ℂ) / 2) • (p - s) = ((1 : ℂ) / 2) • (s - p) := by
      have : (-1 : ℂ) / 2 = -((1 : ℂ) / 2) := by ring
      rw [this, neg_smul, ← smul_neg, neg_sub]
    rw [hneg, ← smul_add]
    have : (p + s) + (s - p) = (2 : ℂ) • s := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hplus_sa : star (p + s) = p + s := by rw [star_add, hp_sa, hs_sa]
  have hminus_sa : star (p - s) = p - s := by rw [star_sub, hp_sa, hs_sa]
  have hplus_sq : (p + s) * (p + s) = (2 : ℂ) • (p + s) := by
    rw [add_mul, mul_add, mul_add, hp_sq, hps, hsp, hs_sq, two_smul]; abel
  have hminus_sq : (p - s) * (p - s) = (2 : ℂ) • (p - s) := by
    rw [sub_mul, mul_sub, mul_sub, hp_sq, hps, hsp, hs_sq, two_smul]; abel
  have hpm : (p + s) * (p - s) = 0 := by
    rw [add_mul, mul_sub, mul_sub, hp_sq, hps, hsp, hs_sq]; abel
  have hmp : (p - s) * (p + s) = 0 := by
    rw [sub_mul, mul_add, mul_add, hp_sq, hps, hsp, hs_sq]; abel
  refine ⟨hcont, h0, h1, fun t ↦ ?_⟩
  set ζ : ℂ := Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_norm : star ζ * ζ = 1 := by
    simp only [ζ, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hζ_norm' : ζ * star ζ = 1 := by rw [mul_comm, hζ_norm]
  have hstar_inv : star (invP t) = ((1 : ℂ) / 2) • (p + s) + (star ζ / 2) • (p - s) := by
    simp only [invP, ζ, star_add, star_smul, hplus_sa, hminus_sa, star_div₀, star_one]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
  have hp_inv : p * invP t = invP t := by
    simp only [invP, mul_add, mul_smul_comm, mul_sub, hp_sq, hps]
  have hinv_p : invP t * p = invP t := by
    simp only [invP, add_mul, smul_mul_assoc, sub_mul, hp_sq, hsp]
  have hprod : ∀ a b : ℂ, a * b = 1 →
      (((1 : ℂ) / 2) • (p + s) + (a / 2) • (p - s)) *
      (((1 : ℂ) / 2) • (p + s) + (b / 2) • (p - s)) = p := by
    intro a b hab
    set q₁ := p + s
    set q₂ := p - s
    have hmul : (((1 : ℂ) / 2) • q₁ + (a / 2) • q₂) *
        (((1 : ℂ) / 2) • q₁ + (b / 2) • q₂) =
        ((1 : ℂ) / 2 * (1 / 2) * 2) • q₁ + (a / 2 * (b / 2) * 2) • q₂ := by
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, hplus_sq, hminus_sq, hpm, hmp,
        smul_zero, add_zero, zero_add]
      simp only [smul_smul, mul_assoc]
      congr 2; ring
    rw [hmul]
    have hc1 : (1 : ℂ) / 2 * (1 / 2) * 2 = 1 / 2 := by ring
    have hc2 : a / 2 * (b / 2) * 2 = 1 / 2 := by
      calc a / 2 * (b / 2) * 2 = (a * b) / 2 := by ring
        _ = 1 / 2 := by rw [hab]
    rw [hc1, hc2, ← smul_add]
    have : q₁ + q₂ = (2 : ℂ) • p := by simp only [q₁, q₂, two_smul]; abel
    rw [this, smul_smul]; norm_num
  exact ⟨hp_inv, hinv_p, by rw [hstar_inv]; exact hprod (star ζ) ζ hζ_norm,
    by rw [hstar_inv]; exact hprod ζ (star ζ) hζ_norm'⟩

/-- Corner-unitary closure under multiplication. -/
private lemma corner_unitary_mul {p x y : E} (hp_sa : star p = p)
    (hx : p * x = x ∧ x * p = x ∧ star x * x = p ∧ x * star x = p)
    (hy : p * y = y ∧ y * p = y ∧ star y * y = p ∧ y * star y = p) :
    p * (x * y) = x * y ∧ (x * y) * p = x * y ∧
    star (x * y) * (x * y) = p ∧ (x * y) * star (x * y) = p := by
  refine ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2.1], ?_, ?_⟩
  · rw [star_mul]
    calc star y * star x * (x * y) = star y * (star x * x) * y := by simp only [mul_assoc]
      _ = star y * (p * y) := by rw [hx.2.2.1, mul_assoc]
      _ = p := by rw [hy.1, hy.2.2.1]
  · rw [star_mul]
    calc x * y * (star y * star x) = x * (y * star y) * star x := by simp only [mul_assoc]
      _ = x * (p * star x) := by rw [hy.2.2.2, mul_assoc]
      _ = p := by
        have : p * star x = star x := by
          have := congrArg star hx.2.1; simpa [star_mul, hp_sa] using this
        rw [this, hx.2.2.2]

/-- Corner-unitary closure under adjoint. -/
private lemma corner_unitary_star {p x : E} (hp_sa : star p = p)
    (hx : p * x = x ∧ x * p = x ∧ star x * x = p ∧ x * star x = p) :
    p * star x = star x ∧ star x * p = star x ∧
    star (star x) * star x = p ∧ star x * star (star x) = p := by
  refine ⟨?_, ?_, by rw [star_star]; exact hx.2.2.2, by rw [star_star]; exact hx.2.2.1⟩
  · have := congrArg star hx.2.1; simpa [star_mul, hp_sa] using this
  · have := congrArg star hx.1; simpa [star_mul, hp_sa] using this

/-- Self-adjoint swap symmetry `wa * star wb + wb * star wa + ec + ed` exchanging
`wb * star wb` and `wa * star wa`. -/
private lemma swap_symm_props {p wa wb ec ed : E} (hp_sa : star p = p)
    (hwa : star wa * wa = p) (hwb : star wb * wb = p) (hab : star wa * wb = 0)
    (hpwa : p * wa = wa) (hwap : wa * p = wa) (hpwb : p * wb = wb) (hwbp : wb * p = wb)
    (hsec : star ec = ec) (hsed : star ed = ed)
    (hec2 : ec * ec = ec) (hed2 : ed * ed = ed) (hecd : ec * ed = 0)
    (hec_wa : ec * wa = 0) (hec_wb : ec * wb = 0)
    (hed_wa : ed * wa = 0) (hed_wb : ed * wb = 0)
    (hpec : p * ec = ec) (hped : p * ed = ed)
    (hsum : wa * star wa + wb * star wb + ec + ed = p) :
    let P := wa * star wb + wb * star wa + ec + ed
    star P = P ∧ P * P = p ∧ p * P = P ∧ P * p = P ∧
    P * (wb * star wb) * P = wa * star wa := by
  intro P
  have hba : star wb * wa = 0 := by have := congrArg star hab; simpa [star_mul] using this
  have hed_ec : ed * ec = 0 := by
    have := congrArg star hecd; simpa [star_mul, hsec, hsed] using this
  have hswa_ec : star wa * ec = 0 := by
    have := congrArg star hec_wa; simpa [star_mul, hsec] using this
  have hswb_ec : star wb * ec = 0 := by
    have := congrArg star hec_wb; simpa [star_mul, hsec] using this
  have hswa_ed : star wa * ed = 0 := by
    have := congrArg star hed_wa; simpa [star_mul, hsed] using this
  have hswb_ed : star wb * ed = 0 := by
    have := congrArg star hed_wb; simpa [star_mul, hsed] using this
  have hPsa : star P = P := by
    simp only [P, star_add, star_mul, star_star, hsec, hsed]; abel
  have hpP : p * P = P := by
    simp only [P, mul_add, ← mul_assoc, hpwa, hpwb, hpec, hped]
  have hPp : P * p = P := by
    have := congrArg star hpP; simpa [star_mul, hp_sa, hPsa] using this
  have hPP : P * P = p := by
    simp only [P, add_mul, mul_add]
    have m11 : wa * star wb * (wa * star wb) = 0 := by
      calc _ = wa * (star wb * wa) * star wb := by simp only [mul_assoc]
        _ = 0 := by rw [hba, mul_zero, zero_mul]
    have m12 : wa * star wb * (wb * star wa) = wa * star wa := by
      calc _ = wa * (star wb * wb) * star wa := by simp only [mul_assoc]
        _ = wa * star wa := by rw [hwb, hwap]
    have m13 : wa * star wb * ec = 0 := by rw [mul_assoc, hswb_ec, mul_zero]
    have m14 : wa * star wb * ed = 0 := by rw [mul_assoc, hswb_ed, mul_zero]
    have m21 : wb * star wa * (wa * star wb) = wb * star wb := by
      calc _ = wb * (star wa * wa) * star wb := by simp only [mul_assoc]
        _ = wb * star wb := by rw [hwa, hwbp]
    have m22 : wb * star wa * (wb * star wa) = 0 := by
      calc _ = wb * (star wa * wb) * star wa := by simp only [mul_assoc]
        _ = 0 := by rw [hab, mul_zero, zero_mul]
    have m23 : wb * star wa * ec = 0 := by rw [mul_assoc, hswa_ec, mul_zero]
    have m24 : wb * star wa * ed = 0 := by rw [mul_assoc, hswa_ed, mul_zero]
    have m31 : ec * (wa * star wb) = 0 := by rw [← mul_assoc, hec_wa, zero_mul]
    have m32 : ec * (wb * star wa) = 0 := by rw [← mul_assoc, hec_wb, zero_mul]
    have m41 : ed * (wa * star wb) = 0 := by rw [← mul_assoc, hed_wa, zero_mul]
    have m42 : ed * (wb * star wa) = 0 := by rw [← mul_assoc, hed_wb, zero_mul]
    rw [m11, m12, m13, m14, m21, m22, m23, m24, m31, m32, m41, m42,
      hec2, hecd, hed_ec, hed2]
    simp only [add_zero, zero_add]
    rw [← hsum]; abel
  have hconj : P * (wb * star wb) * P = wa * star wa := by
    have hL : P * (wb * star wb) = wa * star wb := by
      simp only [P, add_mul]
      have l1 : wa * star wb * (wb * star wb) = wa * star wb := by
        calc _ = wa * (star wb * wb) * star wb := by simp only [mul_assoc]
          _ = wa * star wb := by rw [hwb, hwap]
      have l2 : wb * star wa * (wb * star wb) = 0 := by
        calc _ = wb * (star wa * wb) * star wb := by simp only [mul_assoc]
          _ = 0 := by rw [hab, mul_zero, zero_mul]
      have l3 : ec * (wb * star wb) = 0 := by rw [← mul_assoc, hec_wb, zero_mul]
      have l4 : ed * (wb * star wb) = 0 := by rw [← mul_assoc, hed_wb, zero_mul]
      rw [l1, l2, l3, l4, add_zero, add_zero, add_zero]
    rw [hL]
    simp only [P, mul_add]
    have r1 : wa * star wb * (wa * star wb) = 0 := by
      calc _ = wa * (star wb * wa) * star wb := by simp only [mul_assoc]
        _ = 0 := by rw [hba, mul_zero, zero_mul]
    have r2 : wa * star wb * (wb * star wa) = wa * star wa := by
      calc _ = wa * (star wb * wb) * star wa := by simp only [mul_assoc]
        _ = wa * star wa := by rw [hwb, hwap]
    have r3 : wa * star wb * ec = 0 := by rw [mul_assoc, hswb_ec, mul_zero]
    have r4 : wa * star wb * ed = 0 := by rw [mul_assoc, hswb_ed, mul_zero]
    rw [r1, r2, r3, r4, zero_add, add_zero, add_zero]
  exact ⟨hPsa, hPP, hpP, hPp, hconj⟩

/-- Commutation of `star z` from commutation of a unitary `z`. -/
private lemma commute_star_of_unitary (z : unitary E) {y : E} (hy : Commute (z : E) y) :
    Commute (star (z : E)) y := by
  rw [Commute, SemiconjBy]
  calc star (z : E) * y = star (z : E) * y * 1 := (mul_one _).symm
    _ = star (z : E) * y * ((z : E) * star (z : E)) := by
        rw [Unitary.mul_star_self_of_mem z.property]
    _ = star (z : E) * (y * (z : E)) * star (z : E) := by simp only [mul_assoc]
    _ = star (z : E) * ((z : E) * y) * star (z : E) := by rw [hy.eq]
    _ = (star (z : E) * (z : E)) * y * star (z : E) := by simp only [mul_assoc]
    _ = y * star (z : E) := by rw [Unitary.coe_star_mul_self, one_mul]

private def o2W1 (t₁ : E) : E := t₁ * t₁

private def o2W2 (t₁ t₂ : E) : E := t₁ * t₂

private def o2W3 (t₁ t₂ : E) : E := t₂ * t₁

private def o2W4 (t₂ : E) : E := t₂ * t₂

private def o2E1 (t₁ : E) : E := o2W1 t₁ * star (o2W1 t₁)

private def o2E2 (t₁ t₂ : E) : E := o2W2 t₁ t₂ * star (o2W2 t₁ t₂)

private def o2E3 (t₁ t₂ : E) : E := o2W3 t₁ t₂ * star (o2W3 t₁ t₂)

private def o2E4 (t₂ : E) : E := o2W4 t₂ * star (o2W4 t₂)

private def o2U (t₁ t₂ : E) : E :=
  o2W2 t₁ t₂ * star t₁ * star (o2W1 t₁) + o2W3 t₁ t₂ * star t₂ * star (o2W1 t₁)

private def o2S (t₁ t₂ : E) : E := o2U t₁ t₂ + star (o2U t₁ t₂) + o2E4 t₂

/-- Algebraic `Prop` package of the four length-2 Cuntz words `w₁..w₄`, range projections `e₁..e₄`,
and the `e₁ ↔ e₂ + e₃` involution `S` for an `O₂` corner `IsO2Corner p t₁ t₂`. -/
private structure O2Quad (p t₁ t₂ : E) : Prop where
  hsu : star (o2U t₁ t₂) =
    o2W1 t₁ * t₁ * star (o2W2 t₁ t₂) + o2W1 t₁ * t₂ * star (o2W3 t₁ t₂)
  hw₁_s : star (o2W1 t₁) * o2W1 t₁ = p
  hw₂_s : star (o2W2 t₁ t₂) * o2W2 t₁ t₂ = p
  hw₃_s : star (o2W3 t₁ t₂) * o2W3 t₁ t₂ = p
  hw₄_s : star (o2W4 t₂) * o2W4 t₂ = p
  hw12 : star (o2W1 t₁) * o2W2 t₁ t₂ = 0
  hw13 : star (o2W1 t₁) * o2W3 t₁ t₂ = 0
  hw14 : star (o2W1 t₁) * o2W4 t₂ = 0
  hw21 : star (o2W2 t₁ t₂) * o2W1 t₁ = 0
  hw23 : star (o2W2 t₁ t₂) * o2W3 t₁ t₂ = 0
  hw24 : star (o2W2 t₁ t₂) * o2W4 t₂ = 0
  hw31 : star (o2W3 t₁ t₂) * o2W1 t₁ = 0
  hw32 : star (o2W3 t₁ t₂) * o2W2 t₁ t₂ = 0
  hw34 : star (o2W3 t₁ t₂) * o2W4 t₂ = 0
  hw41 : star (o2W4 t₂) * o2W1 t₁ = 0
  hw42 : star (o2W4 t₂) * o2W2 t₁ t₂ = 0
  hw43 : star (o2W4 t₂) * o2W3 t₁ t₂ = 0
  hw₁p : o2W1 t₁ * p = o2W1 t₁
  hw₂p : o2W2 t₁ t₂ * p = o2W2 t₁ t₂
  hw₃p : o2W3 t₁ t₂ * p = o2W3 t₁ t₂
  hw₄p : o2W4 t₂ * p = o2W4 t₂
  hpw₁ : p * o2W1 t₁ = o2W1 t₁
  hpw₂ : p * o2W2 t₁ t₂ = o2W2 t₁ t₂
  hpw₃ : p * o2W3 t₁ t₂ = o2W3 t₁ t₂
  hpw₄ : p * o2W4 t₂ = o2W4 t₂
  he_sum : o2E1 t₁ + o2E2 t₁ t₂ + o2E3 t₁ t₂ + o2E4 t₂ = p
  he1_sa : star (o2E1 t₁) = o2E1 t₁
  he2_sa : star (o2E2 t₁ t₂) = o2E2 t₁ t₂
  he3_sa : star (o2E3 t₁ t₂) = o2E3 t₁ t₂
  he4_sa : star (o2E4 t₂) = o2E4 t₂
  he11 : o2E1 t₁ * o2E1 t₁ = o2E1 t₁
  he22 : o2E2 t₁ t₂ * o2E2 t₁ t₂ = o2E2 t₁ t₂
  he33 : o2E3 t₁ t₂ * o2E3 t₁ t₂ = o2E3 t₁ t₂
  he44 : o2E4 t₂ * o2E4 t₂ = o2E4 t₂
  he12 : o2E1 t₁ * o2E2 t₁ t₂ = 0
  he13 : o2E1 t₁ * o2E3 t₁ t₂ = 0
  he14 : o2E1 t₁ * o2E4 t₂ = 0
  he21 : o2E2 t₁ t₂ * o2E1 t₁ = 0
  he23 : o2E2 t₁ t₂ * o2E3 t₁ t₂ = 0
  he24 : o2E2 t₁ t₂ * o2E4 t₂ = 0
  he31 : o2E3 t₁ t₂ * o2E1 t₁ = 0
  he32 : o2E3 t₁ t₂ * o2E2 t₁ t₂ = 0
  he34 : o2E3 t₁ t₂ * o2E4 t₂ = 0
  he41 : o2E4 t₂ * o2E1 t₁ = 0
  he42 : o2E4 t₂ * o2E2 t₁ t₂ = 0
  he43 : o2E4 t₂ * o2E3 t₁ t₂ = 0
  he1p : p * o2E1 t₁ = o2E1 t₁ ∧ o2E1 t₁ * p = o2E1 t₁
  he2p : p * o2E2 t₁ t₂ = o2E2 t₁ t₂ ∧ o2E2 t₁ t₂ * p = o2E2 t₁ t₂
  he3p : p * o2E3 t₁ t₂ = o2E3 t₁ t₂ ∧ o2E3 t₁ t₂ * p = o2E3 t₁ t₂
  he4p : p * o2E4 t₂ = o2E4 t₂ ∧ o2E4 t₂ * p = o2E4 t₂
  hS_sa : star (o2S t₁ t₂) = o2S t₁ t₂
  hS_sq : o2S t₁ t₂ * o2S t₁ t₂ = p
  hp_S : p * o2S t₁ t₂ = o2S t₁ t₂
  hS_p : o2S t₁ t₂ * p = o2S t₁ t₂
  hS_e1_S : o2S t₁ t₂ * o2E1 t₁ * o2S t₁ t₂ = o2E2 t₁ t₂ + o2E3 t₁ t₂

private abbrev O2Quad.w₁ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2W1 t₁

private abbrev O2Quad.w₂ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2W2 t₁ t₂

private abbrev O2Quad.w₃ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2W3 t₁ t₂

private abbrev O2Quad.w₄ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2W4 t₂

private abbrev O2Quad.e₁ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2E1 t₁

private abbrev O2Quad.e₂ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2E2 t₁ t₂

private abbrev O2Quad.e₃ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2E3 t₁ t₂

private abbrev O2Quad.e₄ {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2E4 t₂

private abbrev O2Quad.u {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2U t₁ t₂

private abbrev O2Quad.S {p t₁ t₂ : E} (_ : O2Quad p t₁ t₂) : E := o2S t₁ t₂

private lemma O2Quad.hw₁_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.w₁ = t₁ * t₁ := rfl

private lemma O2Quad.hw₂_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.w₂ = t₁ * t₂ := rfl

private lemma O2Quad.hw₃_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.w₃ = t₂ * t₁ := rfl

private lemma O2Quad.hw₄_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.w₄ = t₂ * t₂ := rfl

private lemma O2Quad.he₁_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.e₁ = q.w₁ * star q.w₁ := rfl

private lemma O2Quad.he₂_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.e₂ = q.w₂ * star q.w₂ := rfl

private lemma O2Quad.he₃_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.e₃ = q.w₃ * star q.w₃ := rfl

private lemma O2Quad.he₄_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) : q.e₄ = q.w₄ * star q.w₄ := rfl

private lemma O2Quad.hu_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) :
    q.u = q.w₂ * star t₁ * star q.w₁ + q.w₃ * star t₂ * star q.w₁ := rfl

private lemma O2Quad.hS_def {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) :
    q.S = q.u + star q.u + q.e₄ := rfl

private lemma mkO2Quad {p t₁ t₂ : E} (h : IsO2Corner p t₁ t₂) : O2Quad p t₁ t₂ := by
  let w₁ : E := t₁ * t₁
  let w₂ : E := t₁ * t₂
  let w₃ : E := t₂ * t₁
  let w₄ : E := t₂ * t₂
  let e₁ : E := w₁ * star w₁
  let e₂ : E := w₂ * star w₂
  let e₃ : E := w₃ * star w₃
  let e₄ : E := w₄ * star w₄
  have hw₁_s : star w₁ * w₁ = p := by
    simp only [w₁, star_mul]
    calc star t₁ * star t₁ * (t₁ * t₁) = star t₁ * (star t₁ * t₁) * t₁ := by simp only [mul_assoc]
      _ = star t₁ * (p * t₁) := by rw [h.star_t₁_mul_t₁, mul_assoc]
      _ = p := by rw [h.p_mul_t₁, h.star_t₁_mul_t₁]
  have hw₂_s : star w₂ * w₂ = p := by
    simp only [w₂, star_mul]
    calc star t₂ * star t₁ * (t₁ * t₂) = star t₂ * (star t₁ * t₁) * t₂ := by simp only [mul_assoc]
      _ = star t₂ * (p * t₂) := by rw [h.star_t₁_mul_t₁, mul_assoc]
      _ = p := by rw [h.p_mul_t₂, h.star_t₂_mul_t₂]
  have hw₃_s : star w₃ * w₃ = p := by
    simp only [w₃, star_mul]
    calc star t₁ * star t₂ * (t₂ * t₁) = star t₁ * (star t₂ * t₂) * t₁ := by simp only [mul_assoc]
      _ = star t₁ * (p * t₁) := by rw [h.star_t₂_mul_t₂, mul_assoc]
      _ = p := by rw [h.p_mul_t₁, h.star_t₁_mul_t₁]
  have hw₄_s : star w₄ * w₄ = p := by
    simp only [w₄, star_mul]
    calc star t₂ * star t₂ * (t₂ * t₂) = star t₂ * (star t₂ * t₂) * t₂ := by simp only [mul_assoc]
      _ = star t₂ * (p * t₂) := by rw [h.star_t₂_mul_t₂, mul_assoc]
      _ = p := by rw [h.p_mul_t₂, h.star_t₂_mul_t₂]
  have hw12 : star w₁ * w₂ = 0 := by
    simp only [w₁, w₂, star_mul]
    calc star t₁ * star t₁ * (t₁ * t₂) = star t₁ * (star t₁ * t₁) * t₂ := by simp only [mul_assoc]
      _ = star t₁ * (p * t₂) := by rw [h.star_t₁_mul_t₁, mul_assoc]
      _ = 0 := by rw [h.p_mul_t₂, h.star_t₁_mul_t₂]
  have hw13 : star w₁ * w₃ = 0 := by
    simp only [w₁, w₃, star_mul]
    calc star t₁ * star t₁ * (t₂ * t₁) = star t₁ * (star t₁ * t₂) * t₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h.star_t₁_mul_t₂, mul_zero, zero_mul]
  have hw14 : star w₁ * w₄ = 0 := by
    simp only [w₁, w₄, star_mul]
    calc star t₁ * star t₁ * (t₂ * t₂) = star t₁ * (star t₁ * t₂) * t₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h.star_t₁_mul_t₂, mul_zero, zero_mul]
  have hw23 : star w₂ * w₃ = 0 := by
    simp only [w₂, w₃, star_mul]
    calc star t₂ * star t₁ * (t₂ * t₁) = star t₂ * (star t₁ * t₂) * t₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h.star_t₁_mul_t₂, mul_zero, zero_mul]
  have hw24 : star w₂ * w₄ = 0 := by
    simp only [w₂, w₄, star_mul]
    calc star t₂ * star t₁ * (t₂ * t₂) = star t₂ * (star t₁ * t₂) * t₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h.star_t₁_mul_t₂, mul_zero, zero_mul]
  have hw34 : star w₃ * w₄ = 0 := by
    simp only [w₃, w₄, star_mul]
    calc star t₁ * star t₂ * (t₂ * t₂) = star t₁ * (star t₂ * t₂) * t₂ := by simp only [mul_assoc]
      _ = star t₁ * (p * t₂) := by rw [h.star_t₂_mul_t₂, mul_assoc]
      _ = 0 := by rw [h.p_mul_t₂, h.star_t₁_mul_t₂]
  have hw21 : star w₂ * w₁ = 0 := by have := congrArg star hw12; simpa [star_mul] using this
  have hw31 : star w₃ * w₁ = 0 := by have := congrArg star hw13; simpa [star_mul] using this
  have hw41 : star w₄ * w₁ = 0 := by have := congrArg star hw14; simpa [star_mul] using this
  have hw32 : star w₃ * w₂ = 0 := by have := congrArg star hw23; simpa [star_mul] using this
  have hw42 : star w₄ * w₂ = 0 := by have := congrArg star hw24; simpa [star_mul] using this
  have hw43 : star w₄ * w₃ = 0 := by have := congrArg star hw34; simpa [star_mul] using this
  have hw₁p : w₁ * p = w₁ := by simp only [w₁, mul_assoc, h.t₁_mul_p]
  have hw₂p : w₂ * p = w₂ := by simp only [w₂, mul_assoc, h.t₂_mul_p]
  have hw₃p : w₃ * p = w₃ := by simp only [w₃, mul_assoc, h.t₁_mul_p]
  have hw₄p : w₄ * p = w₄ := by simp only [w₄, mul_assoc, h.t₂_mul_p]
  have hpw₁ : p * w₁ = w₁ := by simp only [w₁, ← mul_assoc, h.p_mul_t₁]
  have hpw₂ : p * w₂ = w₂ := by simp only [w₂, ← mul_assoc, h.p_mul_t₁]
  have hpw₃ : p * w₃ = w₃ := by simp only [w₃, ← mul_assoc, h.p_mul_t₂]
  have hpw₄ : p * w₄ = w₄ := by simp only [w₄, ← mul_assoc, h.p_mul_t₂]
  have he_sum : e₁ + e₂ + e₃ + e₄ = p := by
    have h12 : e₁ + e₂ = t₁ * star t₁ := by
      simp only [e₁, e₂, w₁, w₂, star_mul]
      calc t₁ * t₁ * (star t₁ * star t₁) + t₁ * t₂ * (star t₂ * star t₁)
          = t₁ * (t₁ * star t₁ + t₂ * star t₂) * star t₁ := by noncomm_ring
        _ = t₁ * star t₁ := by rw [h.range_sum, h.t₁_mul_p]
    have h34 : e₃ + e₄ = t₂ * star t₂ := by
      simp only [e₃, e₄, w₃, w₄, star_mul]
      calc t₂ * t₁ * (star t₁ * star t₂) + t₂ * t₂ * (star t₂ * star t₂)
          = t₂ * (t₁ * star t₁ + t₂ * star t₂) * star t₂ := by noncomm_ring
        _ = t₂ * star t₂ := by rw [h.range_sum, h.t₂_mul_p]
    calc e₁ + e₂ + e₃ + e₄ = (e₁ + e₂) + (e₃ + e₄) := by abel
      _ = t₁ * star t₁ + t₂ * star t₂ := by rw [h12, h34]
      _ = p := h.range_sum
  have he_sq : ∀ w : E, star w * w = p → w * p = w →
      (w * star w) * (w * star w) = w * star w := fun w hws hwp ↦ by
    calc w * star w * (w * star w) = w * (star w * w) * star w := by simp only [mul_assoc]
      _ = w * star w := by rw [hws, hwp]
  have he_orth : ∀ v w : E, star v * w = 0 → (v * star v) * (w * star w) = 0 := fun v w hvw ↦ by
    calc v * star v * (w * star w) = v * (star v * w) * star w := by simp only [mul_assoc]
      _ = 0 := by rw [hvw, mul_zero, zero_mul]
  have he_p : ∀ w : E, p * w = w →
      p * (w * star w) = w * star w ∧ (w * star w) * p = w * star w := fun w hpw ↦
    ⟨by rw [← mul_assoc, hpw], by
      have : star w * p = star w := by
        have := congrArg star hpw; simpa [star_mul, h.star_p] using this
      rw [mul_assoc, this]⟩
  have he11 : e₁ * e₁ = e₁ := he_sq w₁ hw₁_s hw₁p
  have he22 : e₂ * e₂ = e₂ := he_sq w₂ hw₂_s hw₂p
  have he33 : e₃ * e₃ = e₃ := he_sq w₃ hw₃_s hw₃p
  have he44 : e₄ * e₄ = e₄ := he_sq w₄ hw₄_s hw₄p
  have he12 : e₁ * e₂ = 0 := he_orth w₁ w₂ hw12
  have he13 : e₁ * e₃ = 0 := he_orth w₁ w₃ hw13
  have he14 : e₁ * e₄ = 0 := he_orth w₁ w₄ hw14
  have he21 : e₂ * e₁ = 0 := he_orth w₂ w₁ hw21
  have he23 : e₂ * e₃ = 0 := he_orth w₂ w₃ hw23
  have he24 : e₂ * e₄ = 0 := he_orth w₂ w₄ hw24
  have he31 : e₃ * e₁ = 0 := he_orth w₃ w₁ hw31
  have he32 : e₃ * e₂ = 0 := he_orth w₃ w₂ hw32
  have he34 : e₃ * e₄ = 0 := he_orth w₃ w₄ hw34
  have he41 : e₄ * e₁ = 0 := he_orth w₄ w₁ hw41
  have he42 : e₄ * e₂ = 0 := he_orth w₄ w₂ hw42
  have he43 : e₄ * e₃ = 0 := he_orth w₄ w₃ hw43
  have he1p : p * e₁ = e₁ ∧ e₁ * p = e₁ := he_p w₁ hpw₁
  have he2p : p * e₂ = e₂ ∧ e₂ * p = e₂ := he_p w₂ hpw₂
  have he3p : p * e₃ = e₃ ∧ e₃ * p = e₃ := he_p w₃ hpw₃
  have he4p : p * e₄ = e₄ ∧ e₄ * p = e₄ := he_p w₄ hpw₄
  let u : E := w₂ * star t₁ * star w₁ + w₃ * star t₂ * star w₁
  have hsu : star u = w₁ * t₁ * star w₂ + w₁ * t₂ * star w₃ := by
    simp only [u, star_add, star_mul, star_star, mul_assoc]
  have hsu_u : star u * u = e₁ := by
    rw [hsu]; simp only [u, add_mul, mul_add]
    have h11 : w₁ * t₁ * star w₂ * (w₂ * star t₁ * star w₁) =
        w₁ * (t₁ * star t₁) * star w₁ := by
      calc _ = w₁ * t₁ * (star w₂ * w₂) * star t₁ * star w₁ := by simp only [mul_assoc]
        _ = w₁ * t₁ * (p * star t₁) * star w₁ := by rw [hw₂_s]; simp only [mul_assoc]
        _ = w₁ * (t₁ * star t₁) * star w₁ := by rw [h.p_mul_star_t₁]; simp only [mul_assoc]
    have h12 : w₁ * t₁ * star w₂ * (w₃ * star t₂ * star w₁) = 0 := by
      calc _ = w₁ * t₁ * (star w₂ * w₃) * star t₂ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw23, mul_zero, zero_mul, zero_mul]
    have h21 : w₁ * t₂ * star w₃ * (w₂ * star t₁ * star w₁) = 0 := by
      calc _ = w₁ * t₂ * (star w₃ * w₂) * star t₁ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw32, mul_zero, zero_mul, zero_mul]
    have h22 : w₁ * t₂ * star w₃ * (w₃ * star t₂ * star w₁) =
        w₁ * (t₂ * star t₂) * star w₁ := by
      calc _ = w₁ * t₂ * (star w₃ * w₃) * star t₂ * star w₁ := by simp only [mul_assoc]
        _ = w₁ * t₂ * (p * star t₂) * star w₁ := by rw [hw₃_s]; simp only [mul_assoc]
        _ = w₁ * (t₂ * star t₂) * star w₁ := by rw [h.p_mul_star_t₂]; simp only [mul_assoc]
    rw [h11, h12, h21, h22, add_zero, zero_add, ← add_mul, ← mul_add, h.range_sum, hw₁p]
  have hu_su : u * star u = e₂ + e₃ := by
    rw [hsu]; simp only [u, add_mul, mul_add]
    have h11 : w₂ * star t₁ * star w₁ * (w₁ * t₁ * star w₂) = e₂ := by
      calc _ = w₂ * star t₁ * (star w₁ * w₁) * t₁ * star w₂ := by simp only [mul_assoc]
        _ = w₂ * (star t₁ * (p * t₁)) * star w₂ := by rw [hw₁_s]; simp only [mul_assoc]
        _ = e₂ := by rw [h.p_mul_t₁, h.star_t₁_mul_t₁, hw₂p]
    have h12 : w₂ * star t₁ * star w₁ * (w₁ * t₂ * star w₃) = 0 := by
      calc _ = w₂ * star t₁ * (star w₁ * w₁) * t₂ * star w₃ := by simp only [mul_assoc]
        _ = w₂ * (star t₁ * (p * t₂)) * star w₃ := by rw [hw₁_s]; simp only [mul_assoc]
        _ = 0 := by rw [h.p_mul_t₂, h.star_t₁_mul_t₂, mul_zero, zero_mul]
    have h21 : w₃ * star t₂ * star w₁ * (w₁ * t₁ * star w₂) = 0 := by
      calc _ = w₃ * star t₂ * (star w₁ * w₁) * t₁ * star w₂ := by simp only [mul_assoc]
        _ = w₃ * (star t₂ * (p * t₁)) * star w₂ := by rw [hw₁_s]; simp only [mul_assoc]
        _ = 0 := by rw [h.p_mul_t₁, h.star_t₂_mul_t₁, mul_zero, zero_mul]
    have h22 : w₃ * star t₂ * star w₁ * (w₁ * t₂ * star w₃) = e₃ := by
      calc _ = w₃ * star t₂ * (star w₁ * w₁) * t₂ * star w₃ := by simp only [mul_assoc]
        _ = w₃ * (star t₂ * (p * t₂)) * star w₃ := by rw [hw₁_s]; simp only [mul_assoc]
        _ = e₃ := by rw [h.p_mul_t₂, h.star_t₂_mul_t₂, hw₃p]
    rw [h11, h12, h21, h22, add_zero, zero_add]
  have hu_u : u * u = 0 := by
    simp only [u, add_mul, mul_add]
    have h1 : w₂ * star t₁ * star w₁ * (w₂ * star t₁ * star w₁) = 0 := by
      calc _ = w₂ * star t₁ * (star w₁ * w₂) * star t₁ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw12, mul_zero, zero_mul, zero_mul]
    have h2 : w₂ * star t₁ * star w₁ * (w₃ * star t₂ * star w₁) = 0 := by
      calc _ = w₂ * star t₁ * (star w₁ * w₃) * star t₂ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw13, mul_zero, zero_mul, zero_mul]
    have h3 : w₃ * star t₂ * star w₁ * (w₂ * star t₁ * star w₁) = 0 := by
      calc _ = w₃ * star t₂ * (star w₁ * w₂) * star t₁ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw12, mul_zero, zero_mul, zero_mul]
    have h4 : w₃ * star t₂ * star w₁ * (w₃ * star t₂ * star w₁) = 0 := by
      calc _ = w₃ * star t₂ * (star w₁ * w₃) * star t₂ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw13, mul_zero, zero_mul, zero_mul]
    rw [h1, h2, h3, h4, add_zero, add_zero]
  have hsu_su : star u * star u = 0 := by have := congrArg star hu_u; simpa [star_mul] using this
  have hu_e4 : u * e₄ = 0 := by
    simp only [u, e₄, add_mul]
    have h1 : w₂ * star t₁ * star w₁ * (w₄ * star w₄) = 0 := by
      calc _ = w₂ * star t₁ * (star w₁ * w₄) * star w₄ := by simp only [mul_assoc]
        _ = 0 := by rw [hw14, mul_zero, zero_mul]
    have h2 : w₃ * star t₂ * star w₁ * (w₄ * star w₄) = 0 := by
      calc _ = w₃ * star t₂ * (star w₁ * w₄) * star w₄ := by simp only [mul_assoc]
        _ = 0 := by rw [hw14, mul_zero, zero_mul]
    rw [h1, h2, add_zero]
  have he4_u : e₄ * u = 0 := by
    simp only [u, e₄, mul_add]
    have h1 : w₄ * star w₄ * (w₂ * star t₁ * star w₁) = 0 := by
      calc _ = w₄ * (star w₄ * w₂) * star t₁ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw42, mul_zero, zero_mul, zero_mul]
    have h2 : w₄ * star w₄ * (w₃ * star t₂ * star w₁) = 0 := by
      calc _ = w₄ * (star w₄ * w₃) * star t₂ * star w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hw43, mul_zero, zero_mul, zero_mul]
    rw [h1, h2, add_zero]
  have hsu_e4 : star u * e₄ = 0 := by have := congrArg star he4_u; simpa [e₄, star_mul] using this
  have he4_su : e₄ * star u = 0 := by have := congrArg star hu_e4; simpa [e₄, star_mul] using this
  let S : E := u + star u + e₄
  have hS_sa : star S = S := by simp only [S, e₄, star_add, star_star, star_mul]; abel
  have hS_sq : S * S = p := by
    simp only [S, add_mul, mul_add, hu_u, hu_su, hu_e4, hsu_u, hsu_su, hsu_e4,
      he4_u, he4_su, he44, zero_add, add_zero]
    rw [← he_sum]; abel
  have hp_S : p * S = S := by
    have hpu : p * u = u := by simp only [u, mul_add, ← mul_assoc, hpw₂, hpw₃]
    have hpsu : p * star u = star u := by rw [hsu]; simp only [mul_add, ← mul_assoc, hpw₁]
    simp only [S, mul_add, hpu, hpsu, he4p.1]
  have hS_p : S * p = S := by
    have := congrArg star hp_S; simpa [star_mul, h.star_p, hS_sa] using this
  have hS_e1_S : S * e₁ * S = e₂ + e₃ := by
    have hpsw₁ : p * star w₁ = star w₁ := by
      have := congrArg star hw₁p; simpa [star_mul, h.star_p] using this
    have hu_e1 : u * e₁ = u := by
      simp only [u, e₁, add_mul]
      have h1 : w₂ * star t₁ * star w₁ * (w₁ * star w₁) = w₂ * star t₁ * star w₁ := by
        calc _ = w₂ * star t₁ * (star w₁ * w₁) * star w₁ := by simp only [mul_assoc]
          _ = w₂ * star t₁ * (p * star w₁) := by rw [hw₁_s, mul_assoc]
          _ = w₂ * star t₁ * star w₁ := by rw [hpsw₁]
      have h2 : w₃ * star t₂ * star w₁ * (w₁ * star w₁) = w₃ * star t₂ * star w₁ := by
        calc _ = w₃ * star t₂ * (star w₁ * w₁) * star w₁ := by simp only [mul_assoc]
          _ = w₃ * star t₂ * (p * star w₁) := by rw [hw₁_s, mul_assoc]
          _ = w₃ * star t₂ * star w₁ := by rw [hpsw₁]
      rw [h1, h2]
    have hsu_e1 : star u * e₁ = 0 := by
      rw [hsu]; simp only [e₁, add_mul]
      have h1 : w₁ * t₁ * star w₂ * (w₁ * star w₁) = 0 := by
        calc _ = w₁ * t₁ * (star w₂ * w₁) * star w₁ := by simp only [mul_assoc]
          _ = 0 := by rw [hw21, mul_zero, zero_mul]
      have h2 : w₁ * t₂ * star w₃ * (w₁ * star w₁) = 0 := by
        calc _ = w₁ * t₂ * (star w₃ * w₁) * star w₁ := by simp only [mul_assoc]
          _ = 0 := by rw [hw31, mul_zero, zero_mul]
      rw [h1, h2, add_zero]
    have hS_e1 : S * e₁ = u := by simp only [S, add_mul, hu_e1, hsu_e1, he41, add_zero]
    rw [hS_e1]; simp only [S, mul_add, hu_u, hu_su, hu_e4, zero_add, add_zero]
  have he1_sa : star e₁ = e₁ := by simp [e₁, star_mul]
  have he2_sa : star e₂ = e₂ := by simp [e₂, star_mul]
  have he3_sa : star e₃ = e₃ := by simp [e₃, star_mul]
  have he4_sa : star e₄ = e₄ := by simp [e₄, star_mul]
  exact
    { hsu, hw₁_s, hw₂_s, hw₃_s, hw₄_s, hw12, hw13, hw14, hw21, hw23, hw24,
      hw31, hw32, hw34, hw41, hw42, hw43, hw₁p, hw₂p, hw₃p, hw₄p,
      hpw₁, hpw₂, hpw₃, hpw₄, he_sum, he1_sa, he2_sa, he3_sa, he4_sa,
      he11, he22, he33, he44, he12, he13, he14, he21, he23, he24,
      he31, he32, he34, he41, he42, he43, he1p, he2p, he3p, he4p,
      hS_sa, hS_sq, hp_S, hS_p, hS_e1_S }

/-- Product of two diagonal combinations on four pairwise orthogonal projections. -/
private lemma diag4_mul {e₁ e₂ e₃ e₄ : E}
    (he11 : e₁ * e₁ = e₁) (he12 : e₁ * e₂ = 0) (he13 : e₁ * e₃ = 0) (he14 : e₁ * e₄ = 0)
    (he21 : e₂ * e₁ = 0) (he22 : e₂ * e₂ = e₂) (he23 : e₂ * e₃ = 0) (he24 : e₂ * e₄ = 0)
    (he31 : e₃ * e₁ = 0) (he32 : e₃ * e₂ = 0) (he33 : e₃ * e₃ = e₃) (he34 : e₃ * e₄ = 0)
    (he41 : e₄ * e₁ = 0) (he42 : e₄ * e₂ = 0) (he43 : e₄ * e₃ = 0) (he44 : e₄ * e₄ = e₄)
    {u1 u2 u3 u4 v1 v2 v3 v4 : E}
    (hv11 : Commute v1 e₁) (hv12 : Commute v1 e₂) (hv13 : Commute v1 e₃) (hv14 : Commute v1 e₄)
    (hv21 : Commute v2 e₁) (hv22 : Commute v2 e₂) (hv23 : Commute v2 e₃) (hv24 : Commute v2 e₄)
    (hv31 : Commute v3 e₁) (hv32 : Commute v3 e₂) (hv33 : Commute v3 e₃) (hv34 : Commute v3 e₄)
    (hv41 : Commute v4 e₁) (hv42 : Commute v4 e₂) (hv43 : Commute v4 e₃) (hv44 : Commute v4 e₄) :
    (u1 * e₁ + u2 * e₂ + u3 * e₃ + u4 * e₄) * (v1 * e₁ + v2 * e₂ + v3 * e₃ + v4 * e₄) =
    (u1 * v1) * e₁ + (u2 * v2) * e₂ + (u3 * v3) * e₃ + (u4 * v4) * e₄ := by
  have ht : ∀ (a b ea eb : E), Commute b ea → (a * ea) * (b * eb) = (a * b) * (ea * eb) := by
    intro a b ea eb hba
    calc (a * ea) * (b * eb) = a * (ea * b) * eb := by simp only [mul_assoc]
      _ = (a * b) * (ea * eb) := by rw [hba.symm.eq]; simp only [mul_assoc]
  simp only [add_mul, mul_add]
  rw [ht u1 v1 e₁ e₁ hv11, ht u1 v2 e₁ e₂ hv21, ht u1 v3 e₁ e₃ hv31, ht u1 v4 e₁ e₄ hv41,
    ht u2 v1 e₂ e₁ hv12, ht u2 v2 e₂ e₂ hv22, ht u2 v3 e₂ e₃ hv32, ht u2 v4 e₂ e₄ hv42,
    ht u3 v1 e₃ e₁ hv13, ht u3 v2 e₃ e₂ hv23, ht u3 v3 e₃ e₃ hv33, ht u3 v4 e₃ e₄ hv43,
    ht u4 v1 e₄ e₁ hv14, ht u4 v2 e₄ e₂ hv24, ht u4 v3 e₄ e₃ hv34, ht u4 v4 e₄ e₄ hv44,
    he11, he12, he13, he14, he21, he22, he23, he24, he31, he32, he33, he34,
    he41, he42, he43, he44]
  simp only [mul_zero, add_zero, zero_add]

/-- Commutation properties derived from `Commute y t₁, star t₁, t₂, star t₂` for an `O2Quad`. -/
private lemma o2Quad_comm {p t₁ t₂ : E} (q : O2Quad p t₁ t₂) {y : E}
    (ht1 : Commute y t₁) (hst1 : Commute y (star t₁))
    (ht2 : Commute y t₂) (hst2 : Commute y (star t₂)) :
    Commute y q.w₁ ∧ Commute y q.w₂ ∧ Commute y q.w₃ ∧ Commute y q.w₄ ∧
    Commute y (star q.w₁) ∧ Commute y (star q.w₂) ∧ Commute y (star q.w₃) ∧
    Commute y (star q.w₄) ∧
    Commute y q.e₁ ∧ Commute y q.e₂ ∧ Commute y q.e₃ ∧ Commute y q.e₄ ∧
    Commute y q.S := by
  have hw1 : Commute y q.w₁ := by rw [q.hw₁_def]; exact ht1.mul_right ht1
  have hw2 : Commute y q.w₂ := by rw [q.hw₂_def]; exact ht1.mul_right ht2
  have hw3 : Commute y q.w₃ := by rw [q.hw₃_def]; exact ht2.mul_right ht1
  have hw4 : Commute y q.w₄ := by rw [q.hw₄_def]; exact ht2.mul_right ht2
  have hsw1 : Commute y (star q.w₁) := by
    rw [q.hw₁_def, star_mul]; exact hst1.mul_right hst1
  have hsw2 : Commute y (star q.w₂) := by
    rw [q.hw₂_def, star_mul]; exact hst2.mul_right hst1
  have hsw3 : Commute y (star q.w₃) := by
    rw [q.hw₃_def, star_mul]; exact hst1.mul_right hst2
  have hsw4 : Commute y (star q.w₄) := by
    rw [q.hw₄_def, star_mul]; exact hst2.mul_right hst2
  have he1 : Commute y q.e₁ := by rw [q.he₁_def]; exact hw1.mul_right hsw1
  have he2 : Commute y q.e₂ := by rw [q.he₂_def]; exact hw2.mul_right hsw2
  have he3 : Commute y q.e₃ := by rw [q.he₃_def]; exact hw3.mul_right hsw3
  have he4 : Commute y q.e₄ := by rw [q.he₄_def]; exact hw4.mul_right hsw4
  have hS : Commute y q.S := by
    have hu : Commute y q.u := by
      rw [q.hu_def]
      exact ((hw2.mul_right hst1).mul_right hsw1).add_right
        ((hw3.mul_right hst2).mul_right hsw1)
    have hsu : Commute y (star q.u) := by
      rw [q.hsu]
      exact ((hw1.mul_right ht1).mul_right hsw2).add_right
        ((hw1.mul_right ht2).mul_right hsw3)
    rw [q.hS_def]; exact (hu.add_right hsu).add_right he4
  exact ⟨hw1, hw2, hw3, hw4, hsw1, hsw2, hsw3, hsw4, he1, he2, he3, he4, hS⟩

/-- Step 1 of the 4-factor `O₂` commutant path: constructs a continuous corner-unitary path
`γ₃ : I → E` from `p` to `z * e₃ + (p - e₃)` with commutator bound `≤ 4 * ‖[z, x]‖`. -/
private lemma exists_o2_single_diag_path {p t₁ t₂ : E} (h : IsO2Corner p t₁ t₂)
    (q : O2Quad p t₁ t₂) (z : unitary E)
    (hz_p : Commute (z : E) p) (hz_t₁ : Commute (z : E) t₁)
    (hz_st₁ : Commute (z : E) (star t₁)) (hz_t₂ : Commute (z : E) t₂)
    (hz_st₂ : Commute (z : E) (star t₂)) :
    ∃ γ₃ : I → E, Continuous γ₃ ∧ γ₃ 0 = p ∧ γ₃ 1 = (z : E) * q.e₃ + (p - q.e₃) ∧
      (∀ t : I, p * γ₃ t = γ₃ t ∧ γ₃ t * p = γ₃ t ∧
        star (γ₃ t) * γ₃ t = p ∧ γ₃ t * star (γ₃ t) = p) ∧
      (∀ (x : E), Commute p x → Commute t₁ x → Commute (star t₁) x →
        Commute t₂ x → Commute (star t₂) x →
        ∀ t : I, ‖γ₃ t * x - x * γ₃ t‖ ≤ 4 * ‖(z : E) * x - x * (z : E)‖) := by
  obtain ⟨hzw1, hzw2, _, _, hzsw1, hzsw2, _, _, hz_e1, hz_e2, hz_e3, hz_e4, hz_S⟩ :=
    o2Quad_comm q hz_t₁ hz_st₁ hz_t₂ hz_st₂
  -- Path `invP` from `p` to `q.S`
  let invP : I → E := fun t ↦
    ((1 : ℂ) / 2) • (p + q.S) +
    (Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) / 2) • (p - q.S)
  obtain ⟨hinv_cont, hinv0, hinv1, hinv_u⟩ :=
    corner_invol_path_props h.star_p h.p_mul_p q.hS_sa q.hS_sq q.hp_S q.hS_p
  have hinv0' : invP 0 = p := hinv0
  have hinv1' : invP 1 = q.S := hinv1
  -- Rotation `R` on `(q.w₁, q.w₂)` with `rest = q.e₃ + q.e₄`
  let R : I → E := cornerRot q.w₁ q.w₂ (q.e₃ + q.e₄)
  have hR_cont : Continuous R := continuous_cornerRot q.w₁ q.w₂ (q.e₃ + q.e₄)
  have hR_sum : q.w₁ * star q.w₁ + q.w₂ * star q.w₂ + (q.e₃ + q.e₄) = p := by
    rw [← q.he₁_def, ← q.he₂_def]
    exact (by abel : q.e₁ + q.e₂ + (q.e₃ + q.e₄) = q.e₁ + q.e₂ + q.e₃ + q.e₄).trans q.he_sum
  have hR0 : R 0 = p := cornerRot_zero hR_sum
  have hrest_sa : star (q.e₃ + q.e₄) = q.e₃ + q.e₄ := by rw [star_add, q.he3_sa, q.he4_sa]
  have hrest_sq : (q.e₃ + q.e₄) * (q.e₃ + q.e₄) = q.e₃ + q.e₄ := by
    rw [add_mul, mul_add, mul_add, q.he33, q.he34, q.he43, q.he44, add_zero, zero_add]
  have hrest_w1 : (q.e₃ + q.e₄) * q.w₁ = 0 := by
    rw [add_mul, q.he₃_def, q.he₄_def, mul_assoc, mul_assoc, q.hw31, q.hw41, mul_zero, mul_zero,
      add_zero]
  have hrest_w2 : (q.e₃ + q.e₄) * q.w₂ = 0 := by
    rw [add_mul, q.he₃_def, q.he₄_def, mul_assoc, mul_assoc, q.hw32, q.hw42, mul_zero, mul_zero,
      add_zero]
  have hR_u : ∀ t : I, star (R t) * R t = p ∧ R t * star (R t) = p :=
    cornerRot_props q.hw₁_s q.hw₂_s q.hw12 q.hw₁p q.hw₂p hrest_sa hrest_sq hrest_w1 hrest_w2 hR_sum
  have hpR : ∀ t : I, p * R t = R t := fun t ↦ by
    simp only [R, cornerRot, mul_add, mul_smul_comm, mul_sub, ← mul_assoc,
      q.hpw₁, q.hpw₂, q.he3p.1, q.he4p.1]
  have hRp : ∀ t : I, R t * p = R t := fun t ↦ by
    have h1 : R t * p = R t * (star (R t) * R t) := by rw [(hR_u t).1]
    rw [h1, ← mul_assoc, (hR_u t).2, hpR t]
  have hR1_e1 : R 1 * q.e₁ * star (R 1) = q.e₂ := by
    have hR1 : R 1 = q.w₂ * star q.w₁ - q.w₁ * star q.w₂ + (q.e₃ + q.e₄) := cornerRot_one _ _ _
    have hsR1 : star (R 1) = q.w₁ * star q.w₂ - q.w₂ * star q.w₁ + (q.e₃ + q.e₄) := by
      simp only [hR1, star_add, star_sub, star_mul, star_star, hrest_sa]
    have hleft : R 1 * q.e₁ = q.w₂ * star q.w₁ := by
      rw [hR1, add_mul, sub_mul, q.he₁_def]
      have h1 : q.w₂ * star q.w₁ * (q.w₁ * star q.w₁) = q.w₂ * star q.w₁ := by
        calc _ = q.w₂ * (star q.w₁ * q.w₁) * star q.w₁ := by simp only [mul_assoc]
          _ = q.w₂ * star q.w₁ := by rw [q.hw₁_s, q.hw₂p]
      have h2 : q.w₁ * star q.w₂ * (q.w₁ * star q.w₁) = 0 := by
        calc _ = q.w₁ * (star q.w₂ * q.w₁) * star q.w₁ := by simp only [mul_assoc]
          _ = 0 := by rw [q.hw21, mul_zero, zero_mul]
      have h3 : (q.e₃ + q.e₄) * (q.w₁ * star q.w₁) = 0 := by rw [← mul_assoc, hrest_w1, zero_mul]
      rw [h1, h2, h3, sub_zero, add_zero]
    rw [hleft, hsR1, mul_add, mul_sub]
    have h1 : q.w₂ * star q.w₁ * (q.w₁ * star q.w₂) = q.e₂ := by
      calc _ = q.w₂ * (star q.w₁ * q.w₁) * star q.w₂ := by simp only [mul_assoc]
        _ = q.e₂ := by rw [q.hw₁_s, q.hw₂p, q.he₂_def]
    have h2 : q.w₂ * star q.w₁ * (q.w₂ * star q.w₁) = 0 := by
      calc _ = q.w₂ * (star q.w₁ * q.w₂) * star q.w₁ := by simp only [mul_assoc]
        _ = 0 := by rw [q.hw12, mul_zero, zero_mul]
    have h3 : q.w₂ * star q.w₁ * (q.e₃ + q.e₄) = 0 := by
      have : star q.w₁ * (q.e₃ + q.e₄) = 0 := by
        have := congrArg star hrest_w1; simpa [star_mul, hrest_sa] using this
      rw [mul_assoc, this, mul_zero]
    rw [h1, h2, h3, sub_zero, add_zero]
  have hz_R1 : Commute (z : E) (R 1) := by
    change Commute (z : E) (cornerRot q.w₁ q.w₂ (q.e₃ + q.e₄) 1)
    rw [cornerRot_one]
    exact ((hzw2.mul_right hzsw1).sub_right (hzw1.mul_right hzsw2)).add_right
      (hz_e3.add_right hz_e4)
  -- `a₁ = z * e₁ + (p - e₁)`
  let a₁ : E := (z : E) * q.e₁ + (p - q.e₁)
  have hsz_e1 := commute_star_of_unitary z hz_e1
  have hsz_e2 := commute_star_of_unitary z hz_e2
  have hsz_e3 := commute_star_of_unitary z hz_e3
  have hsz_e4 := commute_star_of_unitary z hz_e4
  have hsa1 : star a₁ = star (z : E) * q.e₁ + (p - q.e₁) := by
    simp only [a₁, star_add, star_mul, star_sub, q.he1_sa, h.star_p, hsz_e1.eq]
  have ha₁ : p * a₁ = a₁ ∧ a₁ * p = a₁ ∧ star a₁ * a₁ = p ∧ a₁ * star a₁ = p := by
    have hpe_sq : (p - q.e₁) * (p - q.e₁) = p - q.e₁ := by
      rw [sub_mul, mul_sub, mul_sub, h.p_mul_p, q.he1p.1, q.he1p.2, q.he11]; abel
    have hpe_e : (p - q.e₁) * q.e₁ = 0 := by rw [sub_mul, q.he1p.1, q.he11, sub_self]
    have he_pe : q.e₁ * (p - q.e₁) = 0 := by rw [mul_sub, q.he1p.2, q.he11, sub_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [a₁, mul_add, mul_sub, h.p_mul_p, q.he1p.1]
      rw [← mul_assoc, hz_p.symm.eq, mul_assoc, q.he1p.1]
    · simp only [a₁, add_mul, mul_assoc, q.he1p.2, sub_mul, h.p_mul_p]
    · rw [hsa1]; simp only [a₁, add_mul, mul_add]
      have h11 : star (z : E) * q.e₁ * ((z : E) * q.e₁) = q.e₁ := by
        calc _ = star (z : E) * (q.e₁ * (z : E)) * q.e₁ := by simp only [mul_assoc]
          _ = (star (z : E) * (z : E)) * (q.e₁ * q.e₁) := by
              rw [hz_e1.symm.eq]; simp only [mul_assoc]
          _ = q.e₁ := by rw [Unitary.coe_star_mul_self, one_mul, q.he11]
      have h12 : star (z : E) * q.e₁ * (p - q.e₁) = 0 := by rw [mul_assoc, he_pe, mul_zero]
      have h21 : (p - q.e₁) * ((z : E) * q.e₁) = 0 := by
        rw [← mul_assoc, (hz_p.sub_right hz_e1).symm.eq, mul_assoc, hpe_e, mul_zero]
      rw [h11, h12, h21, hpe_sq, add_zero, zero_add, add_sub_cancel]
    · rw [hsa1]; simp only [a₁, add_mul, mul_add]
      have h11 : (z : E) * q.e₁ * (star (z : E) * q.e₁) = q.e₁ := by
        calc _ = (z : E) * (q.e₁ * star (z : E)) * q.e₁ := by simp only [mul_assoc]
          _ = ((z : E) * star (z : E)) * (q.e₁ * q.e₁) := by
              rw [hsz_e1.symm.eq]; simp only [mul_assoc]
          _ = q.e₁ := by rw [Unitary.mul_star_self_of_mem z.property, one_mul, q.he11]
      have h12 : (z : E) * q.e₁ * (p - q.e₁) = 0 := by rw [mul_assoc, he_pe, mul_zero]
      have h21 : (p - q.e₁) * (star (z : E) * q.e₁) = 0 := by
        rw [← mul_assoc, (commute_star_of_unitary z (hz_p.sub_right hz_e1)).symm.eq,
          mul_assoc, hpe_e, mul_zero]
      rw [h11, h12, h21, hpe_sq, add_zero, zero_add, add_sub_cancel]
  -- Define `α₁`, `β₁₂`, `γ₃`
  let α₁ : I → E := fun t ↦ star a₁ * invP t * a₁ * star (invP t)
  let β₁₂ : I → E := fun t ↦ a₁ * R t * star a₁ * star (R t)
  let γ₃ : I → E := fun t ↦ β₁₂ t * α₁ t
  have hpe1 : p - q.e₁ = q.e₂ + q.e₃ + q.e₄ :=
    (congrArg (· - q.e₁) q.he_sum.symm).trans (by abel)
  have hα₁1 : α₁ 1 = star (z : E) * q.e₁ + (z : E) * q.e₂ + (z : E) * q.e₃ + q.e₄ := by
    have hSa1S : q.S * a₁ * q.S = (z : E) * (q.e₂ + q.e₃) + (p - (q.e₂ + q.e₃)) := by
      simp only [a₁]; rw [mul_add, add_mul, mul_sub, sub_mul]
      have h1 : q.S * ((z : E) * q.e₁) * q.S = (z : E) * (q.e₂ + q.e₃) := by
        calc _ = (q.S * (z : E)) * q.e₁ * q.S := by simp only [mul_assoc]
          _ = (z : E) * (q.S * q.e₁ * q.S) := by rw [hz_S.symm.eq]; simp only [mul_assoc]
          _ = (z : E) * (q.e₂ + q.e₃) := by rw [q.hS_e1_S]
      have h2 : q.S * p * q.S = p := by rw [q.hS_p, q.hS_sq]
      rw [h1, h2, q.hS_e1_S]
    have hpe23 : p - (q.e₂ + q.e₃) = q.e₁ + q.e₄ :=
      (congrArg (· - (q.e₂ + q.e₃)) q.he_sum.symm).trans (by abel)
    have hα_rew : α₁ 1 = star a₁ * (q.S * a₁ * q.S) := by
      change star a₁ * invP 1 * a₁ * star (invP 1) = _
      rw [hinv1', q.hS_sa]; simp only [mul_assoc]
    rw [hα_rew, hSa1S, hsa1, hpe1, hpe23]
    have h11 : star (z : E) * q.e₁ * ((z : E) * (q.e₂ + q.e₃)) = 0 := by
      rw [mul_assoc (star (z : E)), ← mul_assoc q.e₁, hz_e1.symm.eq, mul_assoc,
        mul_add, q.he12, q.he13, add_zero, mul_zero, mul_zero]
    have h12 : star (z : E) * q.e₁ * (q.e₁ + q.e₄) = star (z : E) * q.e₁ := by
      rw [mul_assoc, mul_add, q.he11, q.he14, add_zero]
    have h21 : (q.e₂ + q.e₃ + q.e₄) * ((z : E) * (q.e₂ + q.e₃)) = (z : E) * (q.e₂ + q.e₃) := by
      rw [← mul_assoc, ((hz_e2.add_right hz_e3).add_right hz_e4).symm.eq, mul_assoc]
      have : (q.e₂ + q.e₃ + q.e₄) * (q.e₂ + q.e₃) = q.e₂ + q.e₃ := by
        simp only [add_mul, mul_add, q.he22, q.he23, q.he32, q.he33, q.he42, q.he43,
          add_zero, zero_add]
      rw [this]
    have h22 : (q.e₂ + q.e₃ + q.e₄) * (q.e₁ + q.e₄) = q.e₄ := by
      simp only [add_mul, mul_add, q.he21, q.he24, q.he31, q.he34, q.he41, q.he44,
        add_zero, zero_add]
    rw [add_mul, mul_add (star (z : E) * q.e₁), mul_add (q.e₂ + q.e₃ + q.e₄),
      h11, h12, h21, h22, zero_add, mul_add]; abel
  have hβ₁₂1 : β₁₂ 1 = (z : E) * q.e₁ + star (z : E) * q.e₂ + q.e₃ + q.e₄ := by
    have hRsa1R : R 1 * star a₁ * star (R 1) = star (z : E) * q.e₂ + (p - q.e₂) := by
      rw [hsa1, mul_add, add_mul, mul_sub, sub_mul]
      have h1 : R 1 * (star (z : E) * q.e₁) * star (R 1) = star (z : E) * q.e₂ := by
        calc _ = (R 1 * star (z : E)) * q.e₁ * star (R 1) := by simp only [mul_assoc]
          _ = star (z : E) * (R 1 * q.e₁ * star (R 1)) := by
              rw [(commute_star_of_unitary z hz_R1).symm.eq]; simp only [mul_assoc]
          _ = star (z : E) * q.e₂ := by rw [hR1_e1]
      have h2 : R 1 * p * star (R 1) = p := by rw [hRp 1, (hR_u 1).2]
      rw [h1, h2, hR1_e1]
    have hpe2 : p - q.e₂ = q.e₁ + q.e₃ + q.e₄ :=
      (congrArg (· - q.e₂) q.he_sum.symm).trans (by abel)
    have hβ_rew : β₁₂ 1 = a₁ * (R 1 * star a₁ * star (R 1)) := by
      change a₁ * R 1 * star a₁ * star (R 1) = _; simp only [mul_assoc]
    rw [hβ_rew, hRsa1R]
    simp only [a₁, hpe1, hpe2]
    rw [add_mul, mul_add ((z : E) * q.e₁), mul_add (q.e₂ + q.e₃ + q.e₄)]
    have h11 : (z : E) * q.e₁ * (star (z : E) * q.e₂) = 0 := by
      rw [mul_assoc (z : E), ← mul_assoc q.e₁, hsz_e1.symm.eq, mul_assoc, q.he12,
        mul_zero, mul_zero]
    have h12 : (z : E) * q.e₁ * (q.e₁ + q.e₃ + q.e₄) = (z : E) * q.e₁ := by
      simp only [mul_assoc, mul_add, q.he11, q.he13, q.he14, mul_zero, add_zero]
    have h21 : (q.e₂ + q.e₃ + q.e₄) * (star (z : E) * q.e₂) = star (z : E) * q.e₂ := by
      rw [← mul_assoc,
        (commute_star_of_unitary z ((hz_e2.add_right hz_e3).add_right hz_e4)).symm.eq, mul_assoc]
      have : (q.e₂ + q.e₃ + q.e₄) * q.e₂ = q.e₂ := by
        simp only [add_mul, q.he22, q.he32, q.he42, add_zero]
      rw [this]
    have h22 : (q.e₂ + q.e₃ + q.e₄) * (q.e₁ + q.e₃ + q.e₄) = q.e₃ + q.e₄ := by
      simp only [add_mul, mul_add, q.he21, q.he23, q.he24, q.he31, q.he33, q.he34,
        q.he41, q.he43, q.he44, add_zero, zero_add]
    rw [h11, h12, h21, h22, zero_add]; abel
  have hγ₃1 : γ₃ 1 = (z : E) * q.e₃ + (p - q.e₃) := by
    change β₁₂ 1 * α₁ 1 = _
    rw [hβ₁₂1, hα₁1]
    have hL : (z : E) * q.e₁ + star (z : E) * q.e₂ + q.e₃ + q.e₄ =
        (z : E) * q.e₁ + star (z : E) * q.e₂ + 1 * q.e₃ + 1 * q.e₄ := by simp only [one_mul]
    have hR' : star (z : E) * q.e₁ + (z : E) * q.e₂ + (z : E) * q.e₃ + q.e₄ =
        star (z : E) * q.e₁ + (z : E) * q.e₂ + (z : E) * q.e₃ + 1 * q.e₄ := by simp only [one_mul]
    rw [hL, hR', diag4_mul q.he11 q.he12 q.he13 q.he14 q.he21 q.he22 q.he23 q.he24
      q.he31 q.he32 q.he33 q.he34 q.he41 q.he42 q.he43 q.he44
      hsz_e1 hsz_e2 hsz_e3 hsz_e4 hz_e1 hz_e2 hz_e3 hz_e4 hz_e1 hz_e2 hz_e3 hz_e4
      (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)]
    rw [Unitary.mul_star_self_of_mem z.property, Unitary.coe_star_mul_self]
    have hpe3 : p - q.e₃ = q.e₁ + q.e₂ + q.e₄ :=
      (congrArg (· - q.e₃) q.he_sum.symm).trans (by abel)
    simp only [one_mul, hpe3]; abel
  have hα_cu : ∀ t : I, p * α₁ t = α₁ t ∧ α₁ t * p = α₁ t ∧
      star (α₁ t) * α₁ t = p ∧ α₁ t * star (α₁ t) = p := fun t ↦
    corner_unitary_mul h.star_p
      (corner_unitary_mul h.star_p
        (corner_unitary_mul h.star_p (corner_unitary_star h.star_p ha₁) (hinv_u t)) ha₁)
      (corner_unitary_star h.star_p (hinv_u t))
  have hβ_cu : ∀ t : I, p * β₁₂ t = β₁₂ t ∧ β₁₂ t * p = β₁₂ t ∧
      star (β₁₂ t) * β₁₂ t = p ∧ β₁₂ t * star (β₁₂ t) = p := fun t ↦ by
    have hRcu : p * R t = R t ∧ R t * p = R t ∧ star (R t) * R t = p ∧ R t * star (R t) = p :=
      ⟨hpR t, hRp t, (hR_u t).1, (hR_u t).2⟩
    exact corner_unitary_mul h.star_p
      (corner_unitary_mul h.star_p
        (corner_unitary_mul h.star_p ha₁ hRcu) (corner_unitary_star h.star_p ha₁))
      (corner_unitary_star h.star_p hRcu)
  have hγ₃_cu : ∀ t : I, p * γ₃ t = γ₃ t ∧ γ₃ t * p = γ₃ t ∧
      star (γ₃ t) * γ₃ t = p ∧ γ₃ t * star (γ₃ t) = p := fun t ↦
    corner_unitary_mul h.star_p (hβ_cu t) (hα_cu t)
  have hγ₃_cont : Continuous γ₃ := by
    have hα_c : Continuous α₁ :=
      ((continuous_const.mul hinv_cont).mul continuous_const).mul
        (continuous_star.comp hinv_cont)
    have hβ_c : Continuous β₁₂ :=
      ((continuous_const.mul hR_cont).mul continuous_const).mul (continuous_star.comp hR_cont)
    exact hβ_c.mul hα_c
  have hγ₃0 : γ₃ 0 = p := by
    have hα0 : α₁ 0 = p := by
      dsimp only [α₁]
      rw [hinv0', h.star_p, (corner_unitary_star h.star_p ha₁).2.1, ha₁.2.2.1, h.p_mul_p]
    have hβ0 : β₁₂ 0 = p := by
      dsimp only [β₁₂]
      rw [hR0, h.star_p, ha₁.2.1, ha₁.2.2.2, h.p_mul_p]
    dsimp only [γ₃]; rw [hβ0, hα0, h.p_mul_p]
  refine ⟨γ₃, hγ₃_cont, hγ₃0, hγ₃1, hγ₃_cu, fun x hpx ht1x hst1x ht2x hst2x t ↦ ?_⟩
  obtain ⟨hw1x, hw2x, _, _, hsw1x, hsw2x, _, _, he1x, _, he3x, he4x, hSx⟩ :=
    o2Quad_comm q ht1x.symm hst1x.symm ht2x.symm hst2x.symm
  have hinvx : Commute (invP t) x :=
    ((hpx.add_left hSx.symm).smul_left _).add_left ((hpx.sub_left hSx.symm).smul_left _)
  have hsinvx : Commute (star (invP t)) x := by
    have hst : star (invP t) = ((1 : ℂ) / 2) • (p + q.S) +
        (star (Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) / 2) • (p - q.S) := by
      simp only [invP, star_add, star_smul, star_sub, h.star_p, q.hS_sa, star_div₀, star_one]
      have h2 : star (2 : ℂ) = 2 := by simp
      rw [h2]
    rw [hst]
    exact ((hpx.add_left hSx.symm).smul_left _).add_left ((hpx.sub_left hSx.symm).smul_left _)
  have hRx := commute_cornerRot hw1x.symm hsw1x.symm hw2x.symm hsw2x.symm
    (he3x.symm.add_left he4x.symm) hrest_sa t
  have he1_le : ‖q.e₁‖ ≤ 1 := norm_le_one_of_isStarProjection q.he1_sa q.he11
  have ha1_comm : ‖a₁ * x - x * a₁‖ ≤ ‖(z : E) * x - x * (z : E)‖ := by
    have hid : a₁ * x - x * a₁ = ((z : E) * x - x * (z : E)) * q.e₁ := by
      simp only [a₁]; rw [add_mul, mul_add, sub_mul, mul_sub, sub_mul]
      rw [mul_assoc (z : E) q.e₁ x, he1x.symm.eq, ← mul_assoc (z : E) x q.e₁,
        ← mul_assoc x (z : E) q.e₁, hpx.eq]; abel
    rw [hid]
    calc ‖((z : E) * x - x * (z : E)) * q.e₁‖
        ≤ ‖(z : E) * x - x * (z : E)‖ * ‖q.e₁‖ := norm_mul_le _ _
      _ ≤ ‖(z : E) * x - x * (z : E)‖ * 1 := mul_le_mul_of_nonneg_left he1_le (norm_nonneg _)
      _ = ‖(z : E) * x - x * (z : E)‖ := mul_one _
  have hsa1_comm : ‖star a₁ * x - x * star a₁‖ ≤ ‖(z : E) * x - x * (z : E)‖ := by
    have hid : star a₁ * x - x * star a₁ = (star (z : E) * x - x * star (z : E)) * q.e₁ := by
      rw [hsa1, add_mul, mul_add, sub_mul, mul_sub, sub_mul]
      rw [mul_assoc (star (z : E)) q.e₁ x, he1x.symm.eq, ← mul_assoc (star (z : E)) x q.e₁,
        ← mul_assoc x (star (z : E)) q.e₁, hpx.eq]; abel
    rw [hid]
    calc ‖(star (z : E) * x - x * star (z : E)) * q.e₁‖
        ≤ ‖star (z : E) * x - x * star (z : E)‖ * ‖q.e₁‖ := norm_mul_le _ _
      _ ≤ ‖star (z : E) * x - x * star (z : E)‖ * 1 :=
          mul_le_mul_of_nonneg_left he1_le (norm_nonneg _)
      _ = ‖star (z : E) * x - x * star (z : E)‖ := mul_one _
      _ ≤ ‖(z : E) * x - x * (z : E)‖ := norm_comm_star_unitary z x
  have ha1_le : ‖a₁‖ ≤ 1 := norm_le_one_of_partial_isometry ha₁.2.2.1 h.norm_p_le_one
  have hsa1_le : ‖star a₁‖ ≤ 1 := by rwa [norm_star]
  have hinv_le : ‖invP t‖ ≤ 1 :=
    norm_le_one_of_partial_isometry (hinv_u t).2.2.1 h.norm_p_le_one
  have hR_le : ‖R t‖ ≤ 1 := norm_le_one_of_partial_isometry (hR_u t).1 h.norm_p_le_one
  have hα_comm : ‖α₁ t * x - x * α₁ t‖ ≤ 2 * ‖(z : E) * x - x * (z : E)‖ := by
    have h1 := norm_comm_conj_le hsa1_le hinv_le hinvx hsinvx
    simp only [star_star] at h1
    change ‖(star a₁ * invP t * a₁ * star (invP t)) * x -
      x * (star a₁ * invP t * a₁ * star (invP t))‖ ≤ _
    linarith
  have hβ_comm : ‖β₁₂ t * x - x * β₁₂ t‖ ≤ 2 * ‖(z : E) * x - x * (z : E)‖ := by
    have h1 := norm_comm_conj_le ha1_le hR_le hRx.1 hRx.2
    change ‖(a₁ * R t * star a₁ * star (R t)) * x -
      x * (a₁ * R t * star a₁ * star (R t))‖ ≤ _
    linarith
  have hα_le : ‖α₁ t‖ ≤ 1 := norm_le_one_of_partial_isometry (hα_cu t).2.2.1 h.norm_p_le_one
  have hβ_le : ‖β₁₂ t‖ ≤ 1 := norm_le_one_of_partial_isometry (hβ_cu t).2.2.1 h.norm_p_le_one
  have h1 := norm_comm_mul_le (x := x) hβ_le hα_le
  change ‖(β₁₂ t * α₁ t) * x - x * (β₁₂ t * α₁ t)‖ ≤ _
  linarith

/-- **Elementary 4-Factor `O₂` Commutant Path**:
given `IsO2Corner p t₁ t₂` and a unitary `z : unitary E` commuting with
`p, t₁, star t₁, t₂, star t₂`, constructs a continuous unitary path `γ : I → unitary E` with
`γ 0 = 1`, `(γ 1 : E) = (1 - p) + (z : E) * p`, and for EVERY `x : E` commuting with
`p, t₁, star t₁, t₂, star t₂`,
`‖(γ t : E) * x - x * (γ t : E)‖ ≤ 16 * ‖(z : E) * x - x * (z : E)‖`. -/
theorem exists_o2CommutantPath {p t₁ t₂ : E} (h : IsO2Corner p t₁ t₂)
    (z : unitary E)
    (hz_p : Commute (z : E) p) (hz_t₁ : Commute (z : E) t₁)
    (hz_st₁ : Commute (z : E) (star t₁)) (hz_t₂ : Commute (z : E) t₂)
    (hz_st₂ : Commute (z : E) (star t₂)) :
    ∃ γ : I → unitary E, Continuous γ ∧ γ 0 = 1 ∧ (γ 1 : E) = (1 - p) + (z : E) * p ∧
      (∀ t : I, (γ t : E) * (1 - p) = 1 - p ∧ (1 - p) * (γ t : E) = 1 - p) ∧
      ∀ (x : E), Commute p x → Commute t₁ x → Commute (star t₁) x →
        Commute t₂ x → Commute (star t₂) x →
        ∀ t : I,
          ‖(γ t : E) * x - x * (γ t : E)‖ ≤ 16 * ‖(z : E) * x - x * (z : E)‖ := by
  let q := mkO2Quad h
  obtain ⟨γ₃, hγ3_cont, hγ30, hγ31, hγ3_cu, hγ3_comm⟩ :=
    exists_o2_single_diag_path h q z hz_p hz_t₁ hz_st₁ hz_t₂ hz_st₂
  obtain ⟨hzw1, hzw2, hzw3, hzw4, hzsw1, hzsw2, hzsw3, hzsw4,
    hz_e1, hz_e2, hz_e3, hz_e4, _⟩ := o2Quad_comm q hz_t₁ hz_st₁ hz_t₂ hz_st₂
  -- Swap symmetries `P₁, P₂, P₄` conjugating `q.e₃` to `q.e₁, q.e₂, q.e₄`
  let P₁ : E := q.w₁ * star q.w₃ + q.w₃ * star q.w₁ + q.e₂ + q.e₄
  let P₂ : E := q.w₂ * star q.w₃ + q.w₃ * star q.w₂ + q.e₁ + q.e₄
  let P₄ : E := q.w₄ * star q.w₃ + q.w₃ * star q.w₄ + q.e₁ + q.e₂
  have hP₁ := swap_symm_props h.star_p q.hw₁_s q.hw₃_s q.hw13 q.hpw₁ q.hw₁p q.hpw₃ q.hw₃p
    q.he2_sa q.he4_sa q.he22 q.he44 q.he24
    (by rw [o2E2, mul_assoc, q.hw21, mul_zero])
    (by rw [o2E2, mul_assoc, q.hw23, mul_zero])
    (by rw [o2E4, mul_assoc, q.hw41, mul_zero])
    (by rw [o2E4, mul_assoc, q.hw43, mul_zero])
    q.he2p.1 q.he4p.1
    (by
      rw [← q.he₁_def, ← q.he₃_def]
      exact (by abel : _ = q.e₁ + q.e₂ + q.e₃ + q.e₄).trans q.he_sum)
  have hP₂ := swap_symm_props h.star_p q.hw₂_s q.hw₃_s q.hw23 q.hpw₂ q.hw₂p q.hpw₃ q.hw₃p
    q.he1_sa q.he4_sa q.he11 q.he44 q.he14
    (by rw [o2E1, mul_assoc, q.hw12, mul_zero])
    (by rw [o2E1, mul_assoc, q.hw13, mul_zero])
    (by rw [o2E4, mul_assoc, q.hw42, mul_zero])
    (by rw [o2E4, mul_assoc, q.hw43, mul_zero])
    q.he1p.1 q.he4p.1
    (by
      rw [← q.he₂_def, ← q.he₃_def]
      exact (by abel : _ = q.e₁ + q.e₂ + q.e₃ + q.e₄).trans q.he_sum)
  have hP₄ := swap_symm_props h.star_p q.hw₄_s q.hw₃_s q.hw43 q.hpw₄ q.hw₄p q.hpw₃ q.hw₃p
    q.he1_sa q.he2_sa q.he11 q.he22 q.he12
    (by rw [o2E1, mul_assoc, q.hw14, mul_zero])
    (by rw [o2E1, mul_assoc, q.hw13, mul_zero])
    (by rw [o2E2, mul_assoc, q.hw24, mul_zero])
    (by rw [o2E2, mul_assoc, q.hw23, mul_zero])
    q.he1p.1 q.he2p.1
    (by
      rw [← q.he₄_def, ← q.he₃_def]
      exact (by abel : _ = q.e₁ + q.e₂ + q.e₃ + q.e₄).trans q.he_sum)
  have hP_cu : ∀ {P : E}, star P = P → P * P = p → p * P = P → P * p = P →
      p * P = P ∧ P * p = P ∧ star P * P = p ∧ P * star P = p :=
    fun h1 h2 h3 h4 ↦ ⟨h3, h4, by rw [h1, h2], by rw [h1, h2]⟩
  have hP1_cu := hP_cu hP₁.1 hP₁.2.1 hP₁.2.2.1 hP₁.2.2.2.1
  have hP2_cu := hP_cu hP₂.1 hP₂.2.1 hP₂.2.2.1 hP₂.2.2.2.1
  have hP4_cu := hP_cu hP₄.1 hP₄.2.1 hP₄.2.2.1 hP₄.2.2.2.1
  let γ₁ : I → E := fun t ↦ P₁ * γ₃ t * P₁
  let γ₂ : I → E := fun t ↦ P₂ * γ₃ t * P₂
  let γ₄ : I → E := fun t ↦ P₄ * γ₃ t * P₄
  let U : I → E := fun t ↦ γ₁ t * γ₂ t * γ₃ t * γ₄ t
  have hγ1_cu : ∀ t : I, p * γ₁ t = γ₁ t ∧ γ₁ t * p = γ₁ t ∧
      star (γ₁ t) * γ₁ t = p ∧ γ₁ t * star (γ₁ t) = p := fun t ↦
    corner_unitary_mul h.star_p (corner_unitary_mul h.star_p hP1_cu (hγ3_cu t)) hP1_cu
  have hγ2_cu : ∀ t : I, p * γ₂ t = γ₂ t ∧ γ₂ t * p = γ₂ t ∧
      star (γ₂ t) * γ₂ t = p ∧ γ₂ t * star (γ₂ t) = p := fun t ↦
    corner_unitary_mul h.star_p (corner_unitary_mul h.star_p hP2_cu (hγ3_cu t)) hP2_cu
  have hγ4_cu : ∀ t : I, p * γ₄ t = γ₄ t ∧ γ₄ t * p = γ₄ t ∧
      star (γ₄ t) * γ₄ t = p ∧ γ₄ t * star (γ₄ t) = p := fun t ↦
    corner_unitary_mul h.star_p (corner_unitary_mul h.star_p hP4_cu (hγ3_cu t)) hP4_cu
  have hU_cu : ∀ t : I, p * U t = U t ∧ U t * p = U t ∧
      star (U t) * U t = p ∧ U t * star (U t) = p := fun t ↦
    corner_unitary_mul h.star_p
      (corner_unitary_mul h.star_p
        (corner_unitary_mul h.star_p (hγ1_cu t) (hγ2_cu t)) (hγ3_cu t))
      (hγ4_cu t)
  let γ : I → unitary E := fun t ↦
    ⟨(1 - p) + U t,
      h.corner_extend_mem_unitary (hU_cu t).2.2.1 (hU_cu t).2.2.2 (hU_cu t).1 (hU_cu t).2.1⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have hγ1_c : Continuous γ₁ := (continuous_const.mul hγ3_cont).mul continuous_const
    have hγ2_c : Continuous γ₂ := (continuous_const.mul hγ3_cont).mul continuous_const
    have hγ4_c : Continuous γ₄ := (continuous_const.mul hγ3_cont).mul continuous_const
    exact continuous_const.add (((hγ1_c.mul hγ2_c).mul hγ3_cont).mul hγ4_c)
  have hγ0 : γ 0 = 1 := by
    apply Subtype.ext
    have h10 : γ₁ 0 = p := by dsimp only [γ₁]; rw [hγ30, hP₁.2.2.2.1, hP₁.2.1]
    have h20 : γ₂ 0 = p := by dsimp only [γ₂]; rw [hγ30, hP₂.2.2.2.1, hP₂.2.1]
    have h40 : γ₄ 0 = p := by dsimp only [γ₄]; rw [hγ30, hP₄.2.2.2.1, hP₄.2.1]
    change (1 - p) + γ₁ 0 * γ₂ 0 * γ₃ 0 * γ₄ 0 = 1
    rw [h10, h20, hγ30, h40, h.p_mul_p, h.p_mul_p, h.p_mul_p, sub_add_cancel]
  have hγ1 : (γ 1 : E) = (1 - p) + (z : E) * p := by
    have hP_a : ∀ {P e : E}, P * P = p → P * p = P → P * q.e₃ * P = e → Commute (z : E) P →
        P * ((z : E) * q.e₃ + (p - q.e₃)) * P = (z : E) * e + (p - e) := by
      intro P e hPP hPp hPe hzP
      rw [mul_add, add_mul, mul_sub, sub_mul]
      have h1 : P * ((z : E) * q.e₃) * P = (z : E) * e := by
        calc _ = (P * (z : E)) * q.e₃ * P := by simp only [mul_assoc]
          _ = (z : E) * (P * q.e₃ * P) := by rw [hzP.symm.eq]; simp only [mul_assoc]
          _ = (z : E) * e := by rw [hPe]
      have h2 : P * p * P = p := by rw [hPp, hPP]
      rw [h1, h2, hPe]
    have hzP1 : Commute (z : E) P₁ :=
      (((hzw1.mul_right hzsw3).add_right (hzw3.mul_right hzsw1)).add_right hz_e2).add_right hz_e4
    have hzP2 : Commute (z : E) P₂ :=
      (((hzw2.mul_right hzsw3).add_right (hzw3.mul_right hzsw2)).add_right hz_e1).add_right hz_e4
    have hzP4 : Commute (z : E) P₄ :=
      (((hzw4.mul_right hzsw3).add_right (hzw3.mul_right hzsw4)).add_right hz_e1).add_right hz_e2
    have h11 : γ₁ 1 = (z : E) * q.e₁ + (p - q.e₁) := by
      dsimp only [γ₁]; rw [hγ31]
      exact hP_a hP₁.2.1 hP₁.2.2.2.1
        (by simpa [q.he₁_def, q.he₃_def] using hP₁.2.2.2.2) hzP1
    have h21 : γ₂ 1 = (z : E) * q.e₂ + (p - q.e₂) := by
      dsimp only [γ₂]; rw [hγ31]
      exact hP_a hP₂.2.1 hP₂.2.2.2.1
        (by simpa [q.he₂_def, q.he₃_def] using hP₂.2.2.2.2) hzP2
    have h41 : γ₄ 1 = (z : E) * q.e₄ + (p - q.e₄) := by
      dsimp only [γ₄]; rw [hγ31]
      exact hP_a hP₄.2.1 hP₄.2.2.2.1
        (by simpa [q.he₄_def, q.he₃_def] using hP₄.2.2.2.2) hzP4
    have ha_prod : ((z : E) * q.e₁ + (p - q.e₁)) * ((z : E) * q.e₂ + (p - q.e₂)) *
        ((z : E) * q.e₃ + (p - q.e₃)) * ((z : E) * q.e₄ + (p - q.e₄)) = (z : E) * p := by
      have ha1' : (z : E) * q.e₁ + (p - q.e₁) =
          (z : E) * q.e₁ + 1 * q.e₂ + 1 * q.e₃ + 1 * q.e₄ := by
        have : p - q.e₁ = q.e₂ + q.e₃ + q.e₄ :=
          (congrArg (· - q.e₁) q.he_sum.symm).trans (by abel)
        rw [this]; simp only [one_mul]; abel
      have ha2' : (z : E) * q.e₂ + (p - q.e₂) =
          1 * q.e₁ + (z : E) * q.e₂ + 1 * q.e₃ + 1 * q.e₄ := by
        have : p - q.e₂ = q.e₁ + q.e₃ + q.e₄ :=
          (congrArg (· - q.e₂) q.he_sum.symm).trans (by abel)
        rw [this]; simp only [one_mul]; abel
      have ha3' : (z : E) * q.e₃ + (p - q.e₃) =
          1 * q.e₁ + 1 * q.e₂ + (z : E) * q.e₃ + 1 * q.e₄ := by
        have : p - q.e₃ = q.e₁ + q.e₂ + q.e₄ :=
          (congrArg (· - q.e₃) q.he_sum.symm).trans (by abel)
        rw [this]; simp only [one_mul]; abel
      have ha4' : (z : E) * q.e₄ + (p - q.e₄) =
          1 * q.e₁ + 1 * q.e₂ + 1 * q.e₃ + (z : E) * q.e₄ := by
        have : p - q.e₄ = q.e₁ + q.e₂ + q.e₃ :=
          (congrArg (· - q.e₄) q.he_sum.symm).trans (by abel)
        rw [this]; simp only [one_mul]; abel
      rw [ha1', ha2', ha3', ha4']
      rw [diag4_mul q.he11 q.he12 q.he13 q.he14 q.he21 q.he22 q.he23 q.he24
        q.he31 q.he32 q.he33 q.he34 q.he41 q.he42 q.he43 q.he44
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        hz_e1 hz_e2 hz_e3 hz_e4
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)]
      rw [diag4_mul q.he11 q.he12 q.he13 q.he14 q.he21 q.he22 q.he23 q.he24
        q.he31 q.he32 q.he33 q.he34 q.he41 q.he42 q.he43 q.he44
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        hz_e1 hz_e2 hz_e3 hz_e4
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)]
      rw [diag4_mul q.he11 q.he12 q.he13 q.he14 q.he21 q.he22 q.he23 q.he24
        q.he31 q.he32 q.he33 q.he34 q.he41 q.he42 q.he43 q.he44
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)
        hz_e1 hz_e2 hz_e3 hz_e4]
      simp only [mul_one, one_mul]
      rw [← mul_add, ← mul_add, ← mul_add, q.he_sum]
    change (1 - p) + γ₁ 1 * γ₂ 1 * γ₃ 1 * γ₄ 1 = (1 - p) + (z : E) * p
    rw [h11, h21, hγ31, h41, ha_prod]
  have hγ_fix : ∀ t : I, (γ t : E) * (1 - p) = 1 - p ∧ (1 - p) * (γ t : E) = 1 - p := by
    intro t
    have h1p : (1 - p) * (1 - p) = 1 - p := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, h.p_mul_p]; abel
    have hUr : U t * (1 - p) = 0 := by rw [mul_sub, mul_one, (hU_cu t).2.1, sub_self]
    have hUl : (1 - p) * U t = 0 := by rw [sub_mul, one_mul, (hU_cu t).1, sub_self]
    exact ⟨by change ((1 - p) + U t) * (1 - p) = 1 - p; rw [add_mul, h1p, hUr, add_zero],
      by change (1 - p) * ((1 - p) + U t) = 1 - p; rw [mul_add, h1p, hUl, add_zero]⟩
  refine ⟨γ, hγ_cont, hγ0, hγ1, hγ_fix, fun x hpx ht1x hst1x ht2x hst2x t ↦ ?_⟩
  obtain ⟨hw1x, hw2x, hw3x, hw4x, hsw1x, hsw2x, hsw3x, hsw4x,
    he1x, he2x, _, he4x, _⟩ := o2Quad_comm q ht1x.symm hst1x.symm ht2x.symm hst2x.symm
  have hP1x : Commute P₁ x :=
    ((((hw1x.symm.mul_left hsw3x.symm).add_left (hw3x.symm.mul_left hsw1x.symm)).add_left
      he2x.symm).add_left he4x.symm)
  have hP2x : Commute P₂ x :=
    ((((hw2x.symm.mul_left hsw3x.symm).add_left (hw3x.symm.mul_left hsw2x.symm)).add_left
      he1x.symm).add_left he4x.symm)
  have hP4x : Commute P₄ x :=
    ((((hw4x.symm.mul_left hsw3x.symm).add_left (hw3x.symm.mul_left hsw4x.symm)).add_left
      he1x.symm).add_left he2x.symm)
  have hγ3_c := hγ3_comm x hpx ht1x hst1x ht2x hst2x t
  have hP_conj_comm : ∀ {P : E}, ‖P‖ ≤ 1 → Commute P x →
      ‖(P * γ₃ t * P) * x - x * (P * γ₃ t * P)‖ ≤ 4 * ‖(z : E) * x - x * (z : E)‖ := by
    intro P hP hPx
    have hid : (P * γ₃ t * P) * x - x * (P * γ₃ t * P) = P * (γ₃ t * x - x * γ₃ t) * P := by
      calc (P * γ₃ t * P) * x - x * (P * γ₃ t * P)
          = P * γ₃ t * (P * x) - (x * P) * γ₃ t * P := by simp only [mul_assoc]
        _ = P * γ₃ t * (x * P) - (P * x) * γ₃ t * P := by rw [hPx.eq]
        _ = P * (γ₃ t * x - x * γ₃ t) * P := by noncomm_ring
    rw [hid]
    calc ‖P * (γ₃ t * x - x * γ₃ t) * P‖
        ≤ ‖P‖ * ‖γ₃ t * x - x * γ₃ t‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖γ₃ t * x - x * γ₃ t‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) hP (norm_nonneg _)
            (by positivity)
      _ = ‖γ₃ t * x - x * γ₃ t‖ := by ring
      _ ≤ 4 * ‖(z : E) * x - x * (z : E)‖ := hγ3_c
  have hP1_le : ‖P₁‖ ≤ 1 := norm_le_one_of_partial_isometry hP1_cu.2.2.1 h.norm_p_le_one
  have hP2_le : ‖P₂‖ ≤ 1 := norm_le_one_of_partial_isometry hP2_cu.2.2.1 h.norm_p_le_one
  have hP4_le : ‖P₄‖ ≤ 1 := norm_le_one_of_partial_isometry hP4_cu.2.2.1 h.norm_p_le_one
  have hγ1_c : ‖γ₁ t * x - x * γ₁ t‖ ≤ 4 * ‖(z : E) * x - x * (z : E)‖ :=
    hP_conj_comm hP1_le hP1x
  have hγ2_c : ‖γ₂ t * x - x * γ₂ t‖ ≤ 4 * ‖(z : E) * x - x * (z : E)‖ :=
    hP_conj_comm hP2_le hP2x
  have hγ4_c : ‖γ₄ t * x - x * γ₄ t‖ ≤ 4 * ‖(z : E) * x - x * (z : E)‖ :=
    hP_conj_comm hP4_le hP4x
  have hγ1_le : ‖γ₁ t‖ ≤ 1 := norm_le_one_of_partial_isometry (hγ1_cu t).2.2.1 h.norm_p_le_one
  have hγ2_le : ‖γ₂ t‖ ≤ 1 := norm_le_one_of_partial_isometry (hγ2_cu t).2.2.1 h.norm_p_le_one
  have hγ3_le : ‖γ₃ t‖ ≤ 1 := norm_le_one_of_partial_isometry (hγ3_cu t).2.2.1 h.norm_p_le_one
  have hγ4_le : ‖γ₄ t‖ ≤ 1 := norm_le_one_of_partial_isometry (hγ4_cu t).2.2.1 h.norm_p_le_one
  have h12_le : ‖γ₁ t * γ₂ t‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (γ₁ t), norm_nonneg (γ₂ t)])
  have h123_le : ‖γ₁ t * γ₂ t * γ₃ t‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (γ₁ t * γ₂ t), norm_nonneg (γ₃ t)])
  have hU_comm : ‖U t * x - x * U t‖ ≤ 16 * ‖(z : E) * x - x * (z : E)‖ := by
    have c1 := norm_comm_mul_le (x := x) hγ1_le hγ2_le
    have c2 := norm_comm_mul_le (x := x) h12_le hγ3_le
    have c3 := norm_comm_mul_le (x := x) h123_le hγ4_le
    change ‖(γ₁ t * γ₂ t * γ₃ t * γ₄ t) * x - x * (γ₁ t * γ₂ t * γ₃ t * γ₄ t)‖ ≤ _
    linarith
  have hfinal : ((γ t : E) * x - x * (γ t : E)) = U t * x - x * U t := by
    change ((1 - p) + U t) * x - x * ((1 - p) + U t) = U t * x - x * U t
    rw [add_mul, mul_add, ((Commute.one_left x).sub_left hpx).eq]; abel
  rw [hfinal]
  exact hU_comm

end O2Commutant

end CStarAlgebra.Kirchberg
