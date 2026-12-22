module

public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.PellFour
public import TauCeti.NumberTheory.QuadraticOrder.NormOne

/-!
# Radical Element, Trace/Norm Identities, and Quadratic Order Unit Isomorphisms

This module defines the radical generator `δ_D = 2 ω - D` in
`QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D`, proves the trace and `4 N(z) = u ^ 2 - D * v ^ 2`
identities on both the integral quadratic model and `TauCeti.QuadraticOrder.toSubalgebra D hD`,
and constructs explicit multiplicative isomorphisms and norm-`-1` bijections between signed `±4`
Pell solutions and quadratic order units.

## Main declarations

* `TauCeti.QuadraticOrder.radicalGen`, `TauCeti.QuadraticOrder.radicalGen_sq`,
  `TauCeti.QuadraticOrder.trace_eq`,
  `TauCeti.QuadraticOrder.two_mul_eq_trace_add_im_mul_radicalGen`,
  `TauCeti.QuadraticOrder.four_mul_norm_eq_trace_sq_sub`,
  `TauCeti.QuadraticOrder.trace_equivToSubalgebra`, `TauCeti.QuadraticOrder.trace_toSubalgebra`,
  `TauCeti.QuadraticOrder.four_mul_norm_toSubalgebra`,
  `TauCeti.QuadraticOrder.isUnit_model_iff_norm_eq_one_or_neg_one`,
  `TauCeti.QuadraticOrder.isUnit_toSubalgebra_iff_norm_eq_one_or_neg_one`:
  the radical generator `δ_D`, trace/norm identities, and unit characterizations.
* `TauCeti.QuadraticOrder.pellFourMulEquivModelUnits`,
  `TauCeti.QuadraticOrder.pellFourMulEquivOrderUnits`,
  `TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits`,
  `TauCeti.QuadraticOrder.negPellFourEquivModelNegOneNormUnits`,
  `TauCeti.QuadraticOrder.negPellFourEquivNegOneNormUnits`:
  explicit `MulEquiv`s and norm-`-1` bijections between signed `±4` Pell solutions and quadratic
  order units with coordinate and norm `simp` APIs.
-/

@[expose] public section

open QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- The radical element `δ_D = 2 ω - D = ⟨-D, 2⟩` in `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D`. -/
def radicalGen (D : ℤ) : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D := ⟨-D, 2⟩

/-- Definitional unfolding of `radicalGen D`. -/
lemma radicalGen_def (D : ℤ) :
    radicalGen D = (⟨-D, 2⟩ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) := rfl

/-- The real coordinate of `radicalGen D` is `-D`. -/
@[simp, grind =] lemma re_radicalGen (D : ℤ) : (radicalGen D).re = -D := rfl

/-- The imaginary coordinate of `radicalGen D` is `2`. -/
@[simp, grind =] lemma im_radicalGen (D : ℤ) : (radicalGen D).im = 2 := rfl

/-- Expression of `radicalGen D` as `2 • ω - D` in `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D`. -/
lemma radicalGen_eq_two_smul_omega_sub (D : ℤ) :
    radicalGen D = (2 : ℤ) • (ω : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) - algebraMap ℤ _ D := by
  ext <;> simp

/-- For `D ≡ 0` or `1 (mod 4)`, `δ_D ^ 2 = D` in `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D`. -/
theorem radicalGen_sq (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    radicalGen D ^ 2 = algebraMap ℤ _ D := by
  have hp := parameter_discr D hD
  rw [QuadraticAlgebra.discr_def] at hp; rw [sq (radicalGen D)]
  ext
  · simp only [re_radicalGen, im_radicalGen, re_mul, algebraMap_re]; linear_combination hp
  · simp only [re_radicalGen, im_radicalGen, im_mul, algebraMap_im]; ring

/-- Trace formula `z.trace = 2 * z.re + D * z.im` on `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D`. -/
theorem trace_eq (D : ℤ) (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    z.trace = 2 * z.re + D * z.im := rfl

/-- For every `z ∈ QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D`, `2 * z = Tr(z) + z.im * δ_D`. -/
theorem two_mul_eq_trace_add_im_mul_radicalGen (D : ℤ)
    (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    2 * z = algebraMap ℤ _ z.trace + algebraMap ℤ _ z.im * radicalGen D := by
  ext <;> simp [trace_eq] <;> ring

/-- For `D ≡ 0` or `1 (mod 4)`, `4 * z.norm = (2 * z.re + D * z.im) ^ 2 - D * z.im ^ 2`. -/
theorem four_mul_norm_eq_trace_sq_sub (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    4 * z.norm = (2 * z.re + D * z.im) ^ 2 - D * z.im ^ 2 := by
  have hp := parameter_discr D hD
  rw [QuadraticAlgebra.discr_def] at hp; rw [QuadraticAlgebra.norm_def]
  linear_combination -z.im ^ 2 * hp

/-- `Algebra.trace ℤ` on `toSubalgebra D hD` matches `QuadraticAlgebra.trace` across
`equivToSubalgebra D hD`. -/
@[simp]
theorem trace_equivToSubalgebra (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    _root_.Algebra.trace ℤ (toSubalgebra D hD) (equivToSubalgebra D hD z) = z.trace := by
  rw [_root_.Algebra.trace_eq_of_algEquiv, _root_.Algebra.trace_quadraticAlgebra_apply]

/-- For `z ∈ toSubalgebra D hD`, `(Algebra.trace ℤ (toSubalgebra D hD) z : ℚ) = 2 * z.re`. -/
theorem trace_toSubalgebra (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (z : toSubalgebra D hD) :
    (_root_.Algebra.trace ℤ (toSubalgebra D hD) z : ℚ) =
      2 * (z : QuadraticAlgebra ℚ (D : ℚ) 0).re := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra D hD).surjective z
  rw [trace_equivToSubalgebra, trace_eq, coe_equivToSubalgebra_apply, lift_apply]
  simp [zsmul_eq_mul]; ring

/-- On `toSubalgebra D hD`, `4 * Algebra.norm ℤ z = Tr(z) ^ 2 - D * (2 * z.im) ^ 2` in `ℚ`. -/
theorem four_mul_norm_toSubalgebra (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (z : toSubalgebra D hD) :
    ((4 * _root_.Algebra.norm ℤ z : ℤ) : ℚ) =
      (_root_.Algebra.trace ℤ (toSubalgebra D hD) z : ℚ) ^ 2 -
        (D : ℚ) * (2 * (z : QuadraticAlgebra ℚ (D : ℚ) 0).im) ^ 2 := by
  have hn := norm_coe D hD z
  rw [QuadraticAlgebra.norm_def] at hn; simp only [zero_mul, add_zero] at hn
  rw [trace_toSubalgebra]; push_cast; linear_combination -4 * hn

/-- `z ∈ QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D` is a unit iff `z.norm = 1 ∨ z.norm = -1`. -/
theorem isUnit_model_iff_norm_eq_one_or_neg_one (D : ℤ)
    (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    IsUnit z ↔ z.norm = 1 ∨ z.norm = -1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]

/-- `z ∈ toSubalgebra D hD` is a unit iff `Algebra.norm ℤ z = 1 ∨ Algebra.norm ℤ z = -1`. -/
theorem isUnit_toSubalgebra_iff_norm_eq_one_or_neg_one (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (z : toSubalgebra D hD) :
    IsUnit z ↔ _root_.Algebra.norm ℤ z = 1 ∨ _root_.Algebra.norm ℤ z = -1 := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra D hD).surjective z
  have hu : IsUnit (equivToSubalgebra D hD w) ↔ IsUnit w :=
    ⟨fun h ↦ by simpa using h.map (equivToSubalgebra D hD).symm.toMonoidHom,
      fun h ↦ h.map (equivToSubalgebra D hD).toMonoidHom⟩
  rw [hu, isUnit_model_iff_norm_eq_one_or_neg_one, norm_equivToSubalgebra]

/-- Right-inverse identity in `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D` for the image of a signed
`±4` Pell solution `p`. -/
lemma pellFour_star_mul_eq_one (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    let x : ℤ := (p.val.1 - D * p.val.2) / 2
    let s : ℤ := (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4
    (⟨x, p.val.2⟩ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) *
      ⟨s * ((p.val.1 + D * p.val.2) / 2), -s * p.val.2⟩ = 1 := by
  dsimp only
  set x : ℤ := (p.val.1 - D * p.val.2) / 2
  set s : ℤ := (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4
  have hx : 2 * x + D * p.val.2 = p.val.1 := p.property.two_mul_ediv_two_add
  have hy : (p.val.1 + D * p.val.2) / 2 = x + D * p.val.2 := by
    rw [show p.val.1 + D * p.val.2 = 2 * (x + D * p.val.2) by linarith]; omega
  rw [hy, show (⟨s * (x + D * p.val.2), -s * p.val.2⟩ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) =
      s • star (⟨x, p.val.2⟩ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) by ext <;> simp,
    mul_smul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hnorm4 := four_mul_norm_eq_trace_sq_sub D hD ⟨x, p.val.2⟩
  dsimp only at hnorm4; rw [hx] at hnorm4
  ext
  · simp only [re_smul, algebraMap_re, smul_eq_mul, re_one]
    rcases Pell.isSignedPellFourSol_iff.mp p.property with hp | hp
    · rw [show s = 1 by dsimp [s]; rw [hp]; rfl,
        show (⟨x, p.val.2⟩ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm = 1 by
          rw [hp] at hnorm4; omega]; rfl
    · rw [show s = -1 by dsimp [s]; rw [hp]; rfl,
        show (⟨x, p.val.2⟩ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm = -1 by
          rw [hp] at hnorm4; omega]; rfl
  · simp

/-- Forward map sending `(u, v)` to `((u - D * v) / 2) + v * ω` in model units. -/
def pellFourToModelUnits (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ where
  val := ⟨(p.val.1 - D * p.val.2) / 2, p.val.2⟩
  inv :=
    let s : ℤ := (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4
    ⟨s * ((p.val.1 + D * p.val.2) / 2), -s * p.val.2⟩
  val_inv := pellFour_star_mul_eq_one D hD p
  inv_val := by rw [mul_comm]; exact pellFour_star_mul_eq_one D hD p

/-- Inverse map sending a model unit `ε` to `(2 * ε.re + D * ε.im, ε.im)`. -/
def modelUnitsToPellFour (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ) : Pell.PellFourGroup D :=
  ⟨(2 * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).re +
      D * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im,
    (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im), by
    rw [Pell.isSignedPellFourSol_iff, ← four_mul_norm_eq_trace_sq_sub D hD]
    rcases (isUnit_model_iff_norm_eq_one_or_neg_one D _).mp ε.isUnit with h | h <;>
      rw [h] <;> decide⟩

/-- Multiplicative isomorphism `Φ_D` between `Pell.PellFourGroup D` and
`(QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ`. -/
def pellFourMulEquivModelUnits (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Pell.PellFourGroup D ≃* (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ where
  toFun := pellFourToModelUnits D hD
  invFun := modelUnitsToPellFour D hD
  left_inv p := by ext; exacts [p.property.two_mul_ediv_two_add, rfl]
  right_inv ε := Units.ext <| by
    ext
    · change (2 * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).re +
          D * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im -
          D * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im) / 2 =
        (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).re; omega
    · rfl
  map_mul' p q := by
    apply Units.ext
    set z₁ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D := (pellFourToModelUnits D hD p).val
    set z₂ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D := (pellFourToModelUnits D hD q).val
    set z₁₂ : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D := (pellFourToModelUnits D hD (p * q)).val
    have h2z₁ : 2 * z₁ = algebraMap ℤ _ p.val.1 + algebraMap ℤ _ p.val.2 * radicalGen D := by
      rw [two_mul_eq_trace_add_im_mul_radicalGen,
        show z₁.trace = p.val.1 from p.property.two_mul_ediv_two_add]; rfl
    have h2z₂ : 2 * z₂ = algebraMap ℤ _ q.val.1 + algebraMap ℤ _ q.val.2 * radicalGen D := by
      rw [two_mul_eq_trace_add_im_mul_radicalGen,
        show z₂.trace = q.val.1 from q.property.two_mul_ediv_two_add]; rfl
    have h2z₁₂ : 2 * z₁₂ =
        algebraMap ℤ _ (p * q).val.1 + algebraMap ℤ _ (p * q).val.2 * radicalGen D := by
      rw [two_mul_eq_trace_add_im_mul_radicalGen,
        show z₁₂.trace = (p * q).val.1 from (p * q).property.two_mul_ediv_two_add]; rfl
    obtain ⟨hU, hV⟩ := p.property.brahmagupta_dvd q.property
    have h4 : (4 : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) * z₁₂ =
        (4 : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) * (z₁ * z₂) := by
      calc (4 : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) * z₁₂
          = algebraMap ℤ _ (2 * (p * q).val.1) +
              algebraMap ℤ _ (2 * (p * q).val.2) * radicalGen D := by
            rw [show (4 : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) * z₁₂ = 2 * (2 * z₁₂) by ring,
              h2z₁₂, map_mul, map_mul, map_ofNat]; ring
        _ = algebraMap ℤ _ (p.val.1 * q.val.1 + D * p.val.2 * q.val.2) +
              algebraMap ℤ _ (p.val.1 * q.val.2 + q.val.1 * p.val.2) * radicalGen D := by
            rw [Pell.PellFourGroup.fst_mul, Pell.PellFourGroup.snd_mul,
              Int.mul_ediv_cancel' hU, Int.mul_ediv_cancel' hV]
        _ = (2 * z₁) * (2 * z₂) := by
            rw [h2z₁, h2z₂]; simp only [map_add, map_mul]
            linear_combination -algebraMap ℤ _ p.val.2 * algebraMap ℤ _ q.val.2 * radicalGen_sq D hD
        _ = 4 * (z₁ * z₂) := by ring
    change z₁₂ = z₁ * z₂
    ext
    · have hr : 4 * z₁₂.re = 4 * (z₁ * z₂).re := by
        simpa only [re_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero] using congrArg re h4
      omega
    · have hi : 4 * z₁₂.im = 4 * (z₁ * z₂).im := by
        simpa only [im_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero] using congrArg im h4
      omega

/-- Underlying element formula for `pellFourMulEquivModelUnits D hD p`. -/
lemma coe_pellFourMulEquivModelUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    (pellFourMulEquivModelUnits D hD p : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) =
      ⟨(p.val.1 - D * p.val.2) / 2, p.val.2⟩ := rfl

/-- Real coordinate of `pellFourMulEquivModelUnits D hD p`. -/
@[simp]
theorem re_pellFourMulEquivModelUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    (pellFourMulEquivModelUnits D hD p : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).re =
      (p.val.1 - D * p.val.2) / 2 := rfl

/-- Imaginary coordinate of `pellFourMulEquivModelUnits D hD p`. -/
@[simp]
theorem im_pellFourMulEquivModelUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    (pellFourMulEquivModelUnits D hD p : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im =
      p.val.2 := rfl

/-- First Pell coordinate of `(pellFourMulEquivModelUnits D hD).symm ε`. -/
@[simp]
theorem pellFourMulEquivModelUnits_symm_apply_fst (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ) :
    ((pellFourMulEquivModelUnits D hD).symm ε).val.1 =
      2 * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).re +
        D * (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im := rfl

/-- Second Pell coordinate of `(pellFourMulEquivModelUnits D hD).symm ε`. -/
@[simp]
theorem pellFourMulEquivModelUnits_symm_apply_snd (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ) :
    ((pellFourMulEquivModelUnits D hD).symm ε).val.2 =
      (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im := rfl

/-- Norm of `pellFourMulEquivModelUnits D hD p` equals `(u ^ 2 - D * v ^ 2) / 4`. -/
theorem norm_pellFourMulEquivModelUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    (pellFourMulEquivModelUnits D hD p : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm =
      (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 := by
  have h4 := four_mul_norm_eq_trace_sq_sub D hD (pellFourMulEquivModelUnits D hD p)
  rw [re_pellFourMulEquivModelUnits_apply, im_pellFourMulEquivModelUnits_apply,
    p.property.two_mul_ediv_two_add] at h4; omega

/-- Multiplicative isomorphism between `Pell.PellFourGroup D` and `(toSubalgebra D hD)ˣ`. -/
noncomputable def pellFourMulEquivOrderUnits (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Pell.PellFourGroup D ≃* (toSubalgebra D hD)ˣ :=
  (pellFourMulEquivModelUnits D hD).trans (Units.mapEquiv (equivToSubalgebra D hD).toMulEquiv)

/-- Coercing `pellFourMulEquivOrderUnits D hD p` to `QuadraticAlgebra ℚ (D : ℚ) 0` yields
`⟨u / 2, v / 2⟩`. -/
@[simp]
theorem coe_pellFourMulEquivOrderUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    ((pellFourMulEquivOrderUnits D hD p : toSubalgebra D hD) :
        QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨(p.val.1 : ℚ) / 2, (p.val.2 : ℚ) / 2⟩ := by
  change (equivToSubalgebra D hD (pellFourMulEquivModelUnits D hD p) :
      QuadraticAlgebra ℚ (D : ℚ) 0) = _
  rw [coe_equivToSubalgebra_apply, lift_apply, re_pellFourMulEquivModelUnits_apply,
    im_pellFourMulEquivModelUnits_apply]
  have hx : 2 * (((p.val.1 - D * p.val.2) / 2 : ℤ) : ℚ) + (D : ℚ) * (p.val.2 : ℚ) =
      (p.val.1 : ℚ) := by
    exact_mod_cast p.property.two_mul_ediv_two_add
  ext <;> [simp [zsmul_eq_mul]; simp [zsmul_eq_mul, div_eq_mul_inv]]
  linarith

/-- First Pell coordinate of `(pellFourMulEquivOrderUnits D hD).symm ε` cast to `ℚ`. -/
@[simp]
theorem pellFourMulEquivOrderUnits_symm_apply_fst (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : (toSubalgebra D hD)ˣ) :
    (((pellFourMulEquivOrderUnits D hD).symm ε).val.1 : ℚ) =
      2 * ((ε : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).re := by
  have h := congrArg (fun u : (toSubalgebra D hD)ˣ ↦
    ((u : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).re)
    ((pellFourMulEquivOrderUnits D hD).apply_symm_apply ε)
  rw [coe_pellFourMulEquivOrderUnits_apply] at h; dsimp only at h; linarith

/-- Second Pell coordinate of `(pellFourMulEquivOrderUnits D hD).symm ε` cast to `ℚ`. -/
@[simp]
theorem pellFourMulEquivOrderUnits_symm_apply_snd (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : (toSubalgebra D hD)ˣ) :
    (((pellFourMulEquivOrderUnits D hD).symm ε).val.2 : ℚ) =
      2 * ((ε : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).im := by
  have h := congrArg (fun u : (toSubalgebra D hD)ˣ ↦
    ((u : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).im)
    ((pellFourMulEquivOrderUnits D hD).apply_symm_apply ε)
  rw [coe_pellFourMulEquivOrderUnits_apply] at h; dsimp only at h; linarith

/-- Norm formula for `pellFourMulEquivOrderUnits D hD p`. -/
theorem norm_pellFourMulEquivOrderUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PellFourGroup D) :
    _root_.Algebra.norm ℤ (pellFourMulEquivOrderUnits D hD p : toSubalgebra D hD) =
      (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 := by
  change _root_.Algebra.norm ℤ (equivToSubalgebra D hD (pellFourMulEquivModelUnits D hD p)) = _
  rw [norm_equivToSubalgebra, norm_pellFourMulEquivModelUnits_apply]

/-- Inverse map from `normOneUnits D hD` to `Pell.PosPellFourGroup D`. -/
noncomputable def normOneUnitsToPosPellFour (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (u : normOneUnits D hD) : Pell.PosPellFourGroup D :=
  ⟨((pellFourMulEquivOrderUnits D hD).symm (u : (toSubalgebra D hD)ˣ)).val, by
    rw [Pell.isPosSignedPellFourSol_iff]
    set p := (pellFourMulEquivOrderUnits D hD).symm (u : (toSubalgebra D hD)ˣ)
    have hn : _root_.Algebra.norm ℤ (pellFourMulEquivOrderUnits D hD p : toSubalgebra D hD) =
        1 := by rw [MulEquiv.apply_symm_apply]; exact (mem_normOneUnits_iff D hD _).mp u.property
    rw [norm_pellFourMulEquivOrderUnits_apply] at hn
    rcases Pell.isSignedPellFourSol_iff.mp p.property with hp | hp
    · exact hp
    · rw [hp] at hn; norm_num at hn⟩

/-- Multiplicative isomorphism between `Pell.PosPellFourGroup D` and `normOneUnits D hD`. -/
noncomputable def posPellFourMulEquivNormOneUnits (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Pell.PosPellFourGroup D ≃* normOneUnits D hD where
  toFun p := ⟨pellFourMulEquivOrderUnits D hD (Pell.posPellFourToGroup D p), by
    rw [mem_normOneUnits_iff, norm_pellFourMulEquivOrderUnits_apply]
    change (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 =
        1; rw [Pell.isPosSignedPellFourSol_iff.mp p.property]; rfl⟩
  invFun := normOneUnitsToPosPellFour D hD
  left_inv p := by
    ext <;> [change ((pellFourMulEquivOrderUnits D hD).symm
        (pellFourMulEquivOrderUnits D hD (Pell.posPellFourToGroup D p))).val.1 = p.val.1;
      change ((pellFourMulEquivOrderUnits D hD).symm
        (pellFourMulEquivOrderUnits D hD (Pell.posPellFourToGroup D p))).val.2 = p.val.2] <;>
      (rw [MulEquiv.symm_apply_apply]; rfl)
  right_inv u := Subtype.ext <| by
    have h : Pell.posPellFourToGroup D (normOneUnitsToPosPellFour D hD u) =
        (pellFourMulEquivOrderUnits D hD).symm (u : (toSubalgebra D hD)ˣ) := by ext <;> rfl
    change pellFourMulEquivOrderUnits D hD
      (Pell.posPellFourToGroup D (normOneUnitsToPosPellFour D hD u)) = u.val
    rw [h, MulEquiv.apply_symm_apply]
  map_mul' p q := Subtype.ext <| by
    have hmul : Pell.posPellFourToGroup D (p * q) =
        Pell.posPellFourToGroup D p * Pell.posPellFourToGroup D q := by ext <;> rfl
    change pellFourMulEquivOrderUnits D hD (Pell.posPellFourToGroup D (p * q)) =
      pellFourMulEquivOrderUnits D hD (Pell.posPellFourToGroup D p) *
        pellFourMulEquivOrderUnits D hD (Pell.posPellFourToGroup D q)
    rw [hmul, map_mul]

/-- Coercing `posPellFourMulEquivNormOneUnits D hD p` to `QuadraticAlgebra ℚ (D : ℚ) 0` yields
`⟨u / 2, v / 2⟩`. -/
@[simp]
theorem coe_posPellFourMulEquivNormOneUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : Pell.PosPellFourGroup D) :
    (((posPellFourMulEquivNormOneUnits D hD p : (toSubalgebra D hD)ˣ) : toSubalgebra D hD) :
        QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨(p.val.1 : ℚ) / 2, (p.val.2 : ℚ) / 2⟩ :=
  coe_pellFourMulEquivOrderUnits_apply D hD (Pell.posPellFourToGroup D p)

/-- First Pell coordinate of `(posPellFourMulEquivNormOneUnits D hD).symm u` cast to `ℚ`. -/
@[simp]
theorem posPellFourMulEquivNormOneUnits_symm_apply_fst (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (u : normOneUnits D hD) :
    (((posPellFourMulEquivNormOneUnits D hD).symm u).val.1 : ℚ) =
      2 * (((u : (toSubalgebra D hD)ˣ) : toSubalgebra D hD) :
        QuadraticAlgebra ℚ (D : ℚ) 0).re :=
  pellFourMulEquivOrderUnits_symm_apply_fst D hD u.val

/-- Second Pell coordinate of `(posPellFourMulEquivNormOneUnits D hD).symm u` cast to `ℚ`. -/
@[simp]
theorem posPellFourMulEquivNormOneUnits_symm_apply_snd (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (u : normOneUnits D hD) :
    (((posPellFourMulEquivNormOneUnits D hD).symm u).val.2 : ℚ) =
      2 * (((u : (toSubalgebra D hD)ˣ) : toSubalgebra D hD) :
        QuadraticAlgebra ℚ (D : ℚ) 0).im :=
  pellFourMulEquivOrderUnits_symm_apply_snd D hD u.val

/-- Inverse map from norm-`-1` model units to `-4` Pell solutions. -/
def modelNegOneNormUnitsToNegPellFour (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : {ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ //
      (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm = -1}) :
    {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2} :=
  ⟨((pellFourMulEquivModelUnits D hD).symm ε.val).val, by
    set p := (pellFourMulEquivModelUnits D hD).symm ε.val
    have hn : (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 = -1 := by
      rw [← norm_pellFourMulEquivModelUnits_apply D hD p, MulEquiv.apply_symm_apply]; exact
          ε.property
    exact (Pell.isSignedPellFourSol_iff.mp p.property).resolve_left fun hp ↦ by
      rw [hp] at hn; norm_num at hn⟩

/-- Bijection between `-4` Pell solutions and norm-`-1` units of the integral quadratic model. -/
def negPellFourEquivModelNegOneNormUnits (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2} ≃
      {ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ //
        (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm = -1} where
  toFun p := ⟨pellFourMulEquivModelUnits D hD (Pell.negPellFourToGroup D p), by
    rw [norm_pellFourMulEquivModelUnits_apply]
    change (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 =
        -1; rw [Pell.isNegSignedPellFourSol_iff.mp p.property]; rfl⟩
  invFun := modelNegOneNormUnitsToNegPellFour D hD
  left_inv p := Subtype.ext <| by
    change ((pellFourMulEquivModelUnits D hD).symm
      (pellFourMulEquivModelUnits D hD (Pell.negPellFourToGroup D p))).val = p.val
    rw [MulEquiv.symm_apply_apply]; rfl
  right_inv ε := Subtype.ext <| by
    have h : Pell.negPellFourToGroup D (modelNegOneNormUnitsToNegPellFour D hD ε) =
        (pellFourMulEquivModelUnits D hD).symm ε.val := by ext <;> rfl
    change pellFourMulEquivModelUnits D hD
      (Pell.negPellFourToGroup D (modelNegOneNormUnitsToNegPellFour D hD ε)) = ε.val
    rw [h, MulEquiv.apply_symm_apply]

/-- Real coordinate of `negPellFourEquivModelNegOneNormUnits D hD p`. -/
@[simp]
theorem re_negPellFourEquivModelNegOneNormUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2}) :
    (((negPellFourEquivModelNegOneNormUnits D hD p).val :
        QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)).re = (p.val.1 - D * p.val.2) / 2 := rfl

/-- Imaginary coordinate of `negPellFourEquivModelNegOneNormUnits D hD p`. -/
@[simp]
theorem im_negPellFourEquivModelNegOneNormUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2}) :
    (((negPellFourEquivModelNegOneNormUnits D hD p).val :
        QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)).im = p.val.2 := rfl

/-- First Pell coordinate of `(negPellFourEquivModelNegOneNormUnits D hD).symm ε`. -/
@[simp]
theorem negPellFourEquivModelNegOneNormUnits_symm_apply_fst (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : {ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ //
      (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm = -1}) :
    ((negPellFourEquivModelNegOneNormUnits D hD).symm ε).val.1 =
      2 * (ε.val : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).re +
        D * (ε.val : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im := rfl

/-- Second Pell coordinate of `(negPellFourEquivModelNegOneNormUnits D hD).symm ε`. -/
@[simp]
theorem negPellFourEquivModelNegOneNormUnits_symm_apply_snd (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : {ε : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ //
      (ε : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).norm = -1}) :
    ((negPellFourEquivModelNegOneNormUnits D hD).symm ε).val.2 =
      (ε.val : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D).im := rfl

/-- Inverse map from norm-`-1` order units to `-4` Pell solutions. -/
noncomputable def negOneNormUnitsToNegPellFour (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : {ε : (toSubalgebra D hD)ˣ // _root_.Algebra.norm ℤ (ε : toSubalgebra D hD) = -1}) :
    {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2} :=
  ⟨((pellFourMulEquivOrderUnits D hD).symm ε.val).val, by
    set p := (pellFourMulEquivOrderUnits D hD).symm ε.val
    have hn : (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 = -1 := by
      rw [← norm_pellFourMulEquivOrderUnits_apply D hD p, MulEquiv.apply_symm_apply]; exact
          ε.property
    exact (Pell.isSignedPellFourSol_iff.mp p.property).resolve_left fun hp ↦ by
      rw [hp] at hn; norm_num at hn⟩

/-- Bijection between `-4` Pell solutions and norm-`-1` units of `toSubalgebra D hD`. -/
noncomputable def negPellFourEquivNegOneNormUnits (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2} ≃
      {ε : (toSubalgebra D hD)ˣ // _root_.Algebra.norm ℤ (ε : toSubalgebra D hD) = -1} where
  toFun p := ⟨pellFourMulEquivOrderUnits D hD (Pell.negPellFourToGroup D p), by
    rw [norm_pellFourMulEquivOrderUnits_apply]
    change (p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4 =
        -1; rw [Pell.isNegSignedPellFourSol_iff.mp p.property]; rfl⟩
  invFun := negOneNormUnitsToNegPellFour D hD
  left_inv p := Subtype.ext <| by
    change ((pellFourMulEquivOrderUnits D hD).symm
      (pellFourMulEquivOrderUnits D hD (Pell.negPellFourToGroup D p))).val = p.val
    rw [MulEquiv.symm_apply_apply]; rfl
  right_inv ε := Subtype.ext <| by
    have h : Pell.negPellFourToGroup D (negOneNormUnitsToNegPellFour D hD ε) =
        (pellFourMulEquivOrderUnits D hD).symm ε.val := by ext <;> rfl
    change pellFourMulEquivOrderUnits D hD
      (Pell.negPellFourToGroup D (negOneNormUnitsToNegPellFour D hD ε)) = ε.val
    rw [h, MulEquiv.apply_symm_apply]

/-- Coercing `negPellFourEquivNegOneNormUnits D hD p` to `QuadraticAlgebra ℚ (D : ℚ) 0` yields
`⟨u / 2, v / 2⟩`. -/
@[simp]
theorem coe_negPellFourEquivNegOneNormUnits_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (p : {p : ℤ × ℤ // Pell.IsNegSignedPellFourSol D p.1 p.2}) :
    (((negPellFourEquivNegOneNormUnits D hD p).val : toSubalgebra D hD) :
        QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨(p.val.1 : ℚ) / 2, (p.val.2 : ℚ) / 2⟩ :=
  coe_pellFourMulEquivOrderUnits_apply D hD (Pell.negPellFourToGroup D p)

/-- First Pell coordinate of `(negPellFourEquivNegOneNormUnits D hD).symm ε` cast to `ℚ`. -/
@[simp]
theorem negPellFourEquivNegOneNormUnits_symm_apply_fst (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : {ε : (toSubalgebra D hD)ˣ // _root_.Algebra.norm ℤ (ε : toSubalgebra D hD) = -1}) :
    (((negPellFourEquivNegOneNormUnits D hD).symm ε).val.1 : ℚ) =
      2 * ((ε.val : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).re :=
  pellFourMulEquivOrderUnits_symm_apply_fst D hD ε.val

/-- Second Pell coordinate of `(negPellFourEquivNegOneNormUnits D hD).symm ε` cast to `ℚ`. -/
@[simp]
theorem negPellFourEquivNegOneNormUnits_symm_apply_snd (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (ε : {ε : (toSubalgebra D hD)ˣ // _root_.Algebra.norm ℤ (ε : toSubalgebra D hD) = -1}) :
    (((negPellFourEquivNegOneNormUnits D hD).symm ε).val.2 : ℚ) =
      2 * ((ε.val : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).im :=
  pellFourMulEquivOrderUnits_symm_apply_snd D hD ε.val

end TauCeti.QuadraticOrder
