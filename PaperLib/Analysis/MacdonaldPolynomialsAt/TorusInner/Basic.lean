module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.TorusInner.Weight

/-!
# Macdonald Torus Inner Product, Sesquilinearity, and Positive-Definiteness

This module defines the normalized Macdonald torus inner product `TauCeti.macdonaldTorusInner` and
unweighted constant-term torus pairing `TauCeti.torusConstInner` on `MvPolynomial σ ℂ`, establishes
sesquilinearity and permutation invariance for both pairings, and proves Hermitian conjugate
symmetry and strict positive-definiteness of `TauCeti.macdonaldTorusInner` for real parameters
$q, t \in (-1, 1)$.

## Main declarations

- `TauCeti.macdonaldTorusInner`, `TauCeti.torusConstInner`: the normalized
  $(1 / \lvert\sigma\rvert!)$ Macdonald torus inner product and constant-term ($t = 1$) torus
  pairing on `MvPolynomial σ ℂ`.
- `TauCeti.macdonaldTorusInner_add_left`, `TauCeti.macdonaldTorusInner_add_right`,
  `TauCeti.macdonaldTorusInner_smul_left`, `TauCeti.macdonaldTorusInner_smul_right`,
  `TauCeti.macdonaldTorusInner_rename`, `TauCeti.torusConstInner_add_left`,
  `TauCeti.torusConstInner_add_right`, `TauCeti.torusConstInner_smul_left`,
  `TauCeti.torusConstInner_smul_right`, `TauCeti.torusConstInner_rename`: sesquilinearity and
  simultaneous variable-permutation invariance.
- `TauCeti.star_macdonaldTorusInner_ofReal`, `TauCeti.im_macdonaldTorusInner_self_ofReal`,
  `TauCeti.re_macdonaldTorusInner_self_ofReal_nonneg`,
  `TauCeti.macdonaldTorusInner_self_ofReal_eq_zero_iff`,
  `TauCeti.re_macdonaldTorusInner_self_ofReal_pos_iff`: Hermitian symmetry and strict
  positive-definiteness for real $q, t \in (-1, 1)$.

## Source correspondence

- `TauCeti.macdonaldTorusInner`,
  `TauCeti.macdonaldTorusInner_def`, `TauCeti.torusConstInner`, `TauCeti.torusConstInner_def`.
- `TauCeti.macdonaldTorusInner_add_left`,
  `TauCeti.macdonaldTorusInner_add_right`, `TauCeti.macdonaldTorusInner_smul_left`,
  `TauCeti.macdonaldTorusInner_smul_right`, `TauCeti.macdonaldTorusInner_rename`,
  `TauCeti.star_macdonaldTorusInner_ofReal`, `TauCeti.im_macdonaldTorusInner_self_ofReal`,
  `TauCeti.re_macdonaldTorusInner_self_ofReal_nonneg`,
  `TauCeti.macdonaldTorusInner_self_ofReal_eq_zero_iff`,
  `TauCeti.re_macdonaldTorusInner_self_ofReal_pos_iff`.
-/

@[expose] public section

namespace TauCeti

open MeasureTheory

/-! ### Private circle and measure-preserving helpers -/

private theorem norm_fourier_one_eq_one {T : ℝ} (x : AddCircle T) :
    ‖(AddCircle.fourier 1 x : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_one, Circle.norm_coe]

private theorem fourier_one_ne_zero {T : ℝ} (x : AddCircle T) :
    (AddCircle.fourier 1 x : ℂ) ≠ 0 := by
  have h := norm_fourier_one_eq_one x
  exact norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)

private theorem norm_fourier_one_mul_inv_eq_one (x y : UnitAddCircle) :
    ‖(AddCircle.fourier 1 x : ℂ) * (AddCircle.fourier 1 y : ℂ)⁻¹‖ = 1 := by
  rw [norm_mul, norm_inv, norm_fourier_one_eq_one, norm_fourier_one_eq_one, inv_one, mul_one]

private theorem continuous_fourier_ratio {σ : Type*} (i j : σ) :
    Continuous fun z : UnitAddTorus σ ↦ (AddCircle.fourier 1 (z i) : ℂ) * (AddCircle.fourier 1
        (z j) : ℂ)⁻¹ :=
  Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun z ↦ fourier_one_ne_zero (z j))

private theorem integral_comp_equiv_unitAddTorus {σ τ : Type*} [Fintype σ] [Fintype τ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : σ ≃ τ)
    (F : UnitAddTorus σ → E) :
    ∫ z : UnitAddTorus τ, F (z ∘ e) = ∫ w : UnitAddTorus σ, F w := by
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : σ ↦ UnitAddCircle) e.symm
  have heq : (fun z : UnitAddTorus τ ↦ F (z ∘ e)) =
      F ∘ MeasurableEquiv.piCongrLeft (fun _ : σ ↦ UnitAddCircle) e.symm := by
    ext z
    congr 1
    ext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [heq]
  exact hmp.integral_comp' F

/-! ### Macdonald torus inner product and constant-term pairing -/

section TorusInner

/-- The normalized Macdonald torus inner product
$\langle f, g \rangle_{q, t} = \frac{1}{\lvert\sigma\rvert!} \int_{\mathbb{T}^\sigma}
f(z) \overline{g(z)} \Delta_{q, t}(z)\, dz$ on `MvPolynomial σ ℂ`. -/
noncomputable def macdonaldTorusInner (σ : Type*) [Fintype σ] (q t : ℂ)
    (f g : MvPolynomial σ ℂ) : ℂ :=
  ((Fintype.card σ).factorial : ℂ)⁻¹ *
    ∫ z : UnitAddTorus σ, torusEval σ f z * star (torusEval σ g z) * macdonaldTorusWeight σ q t z

/-- Defining integral formula for `macdonaldTorusInner σ q t f g`. -/
theorem macdonaldTorusInner_def (σ : Type*) [Fintype σ] (q t : ℂ) (f g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t f g =
      ((Fintype.card σ).factorial : ℂ)⁻¹ *
        ∫ z : UnitAddTorus σ,
          torusEval σ f z * star (torusEval σ g z) * macdonaldTorusWeight σ q t z :=
  rfl

/-- The normalized unweighted constant-term ($t = 1$) torus pairing
$\langle f, g \rangle_1 = \frac{1}{\lvert\sigma\rvert!} \int_{\mathbb{T}^\sigma}
f(z) \overline{g(z)}\, dz$ on `MvPolynomial σ ℂ`. -/
noncomputable def torusConstInner (σ : Type*) [Fintype σ] (f g : MvPolynomial σ ℂ) : ℂ :=
  ((Fintype.card σ).factorial : ℂ)⁻¹ *
    ∫ z : UnitAddTorus σ, torusEval σ f z * star (torusEval σ g z)

/-- Defining integral formula for `torusConstInner σ f g`. -/
theorem torusConstInner_def (σ : Type*) [Fintype σ] (f g : MvPolynomial σ ℂ) :
    torusConstInner σ f g =
      ((Fintype.card σ).factorial : ℂ)⁻¹ *
        ∫ z : UnitAddTorus σ, torusEval σ f z * star (torusEval σ g z) :=
  rfl

/-- Pairing `0` on the left in `macdonaldTorusInner` yields `0`. -/
@[simp, grind =]
theorem macdonaldTorusInner_zero_left {σ : Type*} [Fintype σ] (q t : ℂ) (g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t 0 g = 0 := by
  simp [macdonaldTorusInner_def]

/-- Pairing `0` on the right in `macdonaldTorusInner` yields `0`. -/
@[simp, grind =]
theorem macdonaldTorusInner_zero_right {σ : Type*} [Fintype σ] (q t : ℂ) (f : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t f 0 = 0 := by
  simp [macdonaldTorusInner_def]

/-- Pairing `0` on the left in `torusConstInner` yields `0`. -/
@[simp, grind =]
theorem torusConstInner_zero_left {σ : Type*} [Fintype σ] (g : MvPolynomial σ ℂ) :
    torusConstInner σ 0 g = 0 := by
  simp [torusConstInner_def]

/-- Pairing `0` on the right in `torusConstInner` yields `0`. -/
@[simp, grind =]
theorem torusConstInner_zero_right {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    torusConstInner σ f 0 = 0 := by
  simp [torusConstInner_def]

private theorem integrable_macdonaldIntegrand {σ : Type*} [Fintype σ] {q t : ℂ}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (f g : MvPolynomial σ ℂ) :
    Integrable fun z : UnitAddTorus σ ↦
      torusEval σ f z * star (torusEval σ g z) * macdonaldTorusWeight σ q t z := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  exact ((torusEval σ f).continuous.mul
    (continuous_star.comp (torusEval σ g).continuous)).mul
    (continuous_macdonaldTorusWeight hq ht)

private theorem integrable_constIntegrand {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) :
    Integrable fun z : UnitAddTorus σ ↦ torusEval σ f z * star (torusEval σ g z) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  exact (torusEval σ f).continuous.mul (continuous_star.comp (torusEval σ g).continuous)

/-- Linearity of `macdonaldTorusInner` in its first argument when `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem macdonaldTorusInner_add_left {σ : Type*} [Fintype σ] {q t : ℂ}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (f₁ f₂ g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t (f₁ + f₂) g =
      macdonaldTorusInner σ q t f₁ g + macdonaldTorusInner σ q t f₂ g := by
  simp only [macdonaldTorusInner_def, map_add, add_apply, add_mul]
  rw [integral_add (integrable_macdonaldIntegrand hq ht f₁ g)
    (integrable_macdonaldIntegrand hq ht f₂ g), mul_add]

/-- Conjugate-additivity of `macdonaldTorusInner` in its second argument when `‖q‖ < 1` and
`‖t‖ < 1`. -/
theorem macdonaldTorusInner_add_right {σ : Type*} [Fintype σ] {q t : ℂ}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (f g₁ g₂ : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t f (g₁ + g₂) =
      macdonaldTorusInner σ q t f g₁ + macdonaldTorusInner σ q t f g₂ := by
  simp only [macdonaldTorusInner_def, map_add, add_apply, star_add, mul_add, add_mul]
  rw [integral_add (integrable_macdonaldIntegrand hq ht f g₁)
    (integrable_macdonaldIntegrand hq ht f g₂), mul_add]

/-- Scalar homogeneity of `macdonaldTorusInner` in its first argument. -/
theorem macdonaldTorusInner_smul_left {σ : Type*} [Fintype σ] (q t c : ℂ)
    (f g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t (c • f) g = c * macdonaldTorusInner σ q t f g := by
  simp only [macdonaldTorusInner_def, map_smul, smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  ring

/-- Conjugate-linear scalar homogeneity of `macdonaldTorusInner` in its second argument. -/
theorem macdonaldTorusInner_smul_right {σ : Type*} [Fintype σ] (q t c : ℂ)
    (f g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t f (c • g) = star c * macdonaldTorusInner σ q t f g := by
  rw [macdonaldTorusInner_def, macdonaldTorusInner_def]
  have heq : (fun z : UnitAddTorus σ ↦
      torusEval σ f z * star (torusEval σ (c • g) z) * macdonaldTorusWeight σ q t z) =
      fun z ↦ star c *
        (torusEval σ f z * star (torusEval σ g z) * macdonaldTorusWeight σ q t z) := by
    ext z
    simp only [map_smul, smul_apply, smul_eq_mul, star_mul']
    ring
  rw [heq, integral_const_mul]
  ring

/-- Simultaneous permutation of variables leaves `macdonaldTorusInner` invariant. -/
theorem macdonaldTorusInner_rename {σ : Type*} [Fintype σ] (e : Equiv.Perm σ) (q t : ℂ)
    (f g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t (MvPolynomial.rename e f) (MvPolynomial.rename e g) =
      macdonaldTorusInner σ q t f g := by
  rw [macdonaldTorusInner_def, macdonaldTorusInner_def]
  congr 1
  have heq : ∫ z : UnitAddTorus σ,
        torusEval σ (MvPolynomial.rename e f) z *
          star (torusEval σ (MvPolynomial.rename e g) z) * macdonaldTorusWeight σ q t z =
      ∫ z : UnitAddTorus σ,
        torusEval σ f (z ∘ e) * star (torusEval σ g (z ∘ e)) *
          macdonaldTorusWeight σ q t (z ∘ e) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [torusEval_rename, torusEval_rename, macdonaldTorusWeight_comp_equiv])
  rw [heq]
  exact integral_comp_equiv_unitAddTorus e
    (fun w ↦ torusEval σ f w * star (torusEval σ g w) * macdonaldTorusWeight σ q t w)

/-- Linearity of `torusConstInner` in its first argument. -/
theorem torusConstInner_add_left {σ : Type*} [Fintype σ] (f₁ f₂ g : MvPolynomial σ ℂ) :
    torusConstInner σ (f₁ + f₂) g = torusConstInner σ f₁ g + torusConstInner σ f₂ g := by
  simp only [torusConstInner_def, map_add, add_apply, add_mul]
  rw [integral_add (integrable_constIntegrand f₁ g) (integrable_constIntegrand f₂ g), mul_add]

/-- Conjugate-additivity of `torusConstInner` in its second argument. -/
theorem torusConstInner_add_right {σ : Type*} [Fintype σ] (f g₁ g₂ : MvPolynomial σ ℂ) :
    torusConstInner σ f (g₁ + g₂) = torusConstInner σ f g₁ + torusConstInner σ f g₂ := by
  simp only [torusConstInner_def, map_add, add_apply, star_add, mul_add]
  rw [integral_add (integrable_constIntegrand f g₁) (integrable_constIntegrand f g₂), mul_add]

/-- Scalar homogeneity of `torusConstInner` in its first argument. -/
theorem torusConstInner_smul_left {σ : Type*} [Fintype σ] (c : ℂ) (f g : MvPolynomial σ ℂ) :
    torusConstInner σ (c • f) g = c * torusConstInner σ f g := by
  simp only [torusConstInner_def, map_smul, smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  ring

/-- Conjugate-linear scalar homogeneity of `torusConstInner` in its second argument. -/
theorem torusConstInner_smul_right {σ : Type*} [Fintype σ] (c : ℂ) (f g : MvPolynomial σ ℂ) :
    torusConstInner σ f (c • g) = star c * torusConstInner σ f g := by
  rw [torusConstInner_def, torusConstInner_def]
  have heq : (fun z : UnitAddTorus σ ↦ torusEval σ f z * star (torusEval σ (c • g) z)) =
      fun z ↦ star c * (torusEval σ f z * star (torusEval σ g z)) := by
    ext z
    simp only [map_smul, smul_apply, smul_eq_mul, star_mul']
    ring
  rw [heq, integral_const_mul]
  ring

/-- Simultaneous permutation of variables leaves `torusConstInner` invariant. -/
theorem torusConstInner_rename {σ : Type*} [Fintype σ] (e : Equiv.Perm σ)
    (f g : MvPolynomial σ ℂ) :
    torusConstInner σ (MvPolynomial.rename e f) (MvPolynomial.rename e g) =
      torusConstInner σ f g := by
  rw [torusConstInner_def, torusConstInner_def]
  congr 1
  have heq : ∫ z : UnitAddTorus σ,
        torusEval σ (MvPolynomial.rename e f) z * star (torusEval σ (MvPolynomial.rename e g) z) =
      ∫ z : UnitAddTorus σ,
        torusEval σ f (z ∘ e) * star (torusEval σ g (z ∘ e)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [torusEval_rename, torusEval_rename])
  rw [heq]
  exact integral_comp_equiv_unitAddTorus e (fun w ↦ torusEval σ f w * star (torusEval σ g w))

/-! ### Hermitian symmetry and positive-definiteness for real parameters -/

/-- Hermitian conjugate symmetry of `macdonaldTorusInner` for real $q \in (-1, 1)$ and
$t \in \mathbb{R}$. -/
theorem star_macdonaldTorusInner_ofReal {σ : Type*} [Fintype σ] {q : ℝ} (hq : |q| < 1)
    (t : ℝ) (f g : MvPolynomial σ ℂ) :
    star (macdonaldTorusInner σ (q : ℂ) (t : ℂ) f g) =
      macdonaldTorusInner σ (q : ℂ) (t : ℂ) g f := by
  rw [macdonaldTorusInner_def, macdonaldTorusInner_def, star_mul', star_inv₀, star_natCast]
  congr 1
  change (starRingEnd ℂ) _ = _
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change star (torusEval σ f z * star (torusEval σ g z) *
    macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z) = _
  rw [star_mul', star_mul', star_star, star_macdonaldTorusWeight_ofReal hq t z]
  ring

/-- For real $q \in (-1, 1)$ and $t \in \mathbb{R}$, the self-pairing
`macdonaldTorusInner σ q t f f` is purely real. -/
theorem im_macdonaldTorusInner_self_ofReal {σ : Type*} [Fintype σ] {q : ℝ} (hq : |q| < 1)
    (t : ℝ) (f : MvPolynomial σ ℂ) :
    (macdonaldTorusInner σ (q : ℂ) (t : ℂ) f f).im = 0 := by
  have h := congrArg Complex.im (star_macdonaldTorusInner_ofReal hq t f f)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

private theorem macdonaldSelfIntegrand_eq_ofReal {σ : Type*} [Fintype σ] {q : ℝ} (hq : |q| < 1)
    (t : ℝ) (f : MvPolynomial σ ℂ) (z : UnitAddTorus σ) :
    torusEval σ f z * star (torusEval σ f z) * macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z =
      ((‖torusEval σ f z‖ ^ 2 * (macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z).re : ℝ) : ℂ) := by
  have hff : torusEval σ f z * star (torusEval σ f z) = ((‖torusEval σ f z‖ ^ 2 : ℝ) : ℂ) := by
    change torusEval σ f z * (starRingEnd ℂ) (torusEval σ f z) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hw : macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z =
      (((macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [im_macdonaldTorusWeight_ofReal_eq_zero hq t z]
  rw [hff, Complex.ofReal_mul, ← hw]

/-- Nonnegativity of `(macdonaldTorusInner σ q t f f).re` for real $q, t \in (-1, 1)$. -/
theorem re_macdonaldTorusInner_self_ofReal_nonneg {σ : Type*} [Fintype σ] {q t : ℝ}
    (hq : |q| < 1) (ht : |t| < 1) (f : MvPolynomial σ ℂ) :
    0 ≤ (macdonaldTorusInner σ (q : ℂ) (t : ℂ) f f).re := by
  have hq' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have ht' : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  rw [macdonaldTorusInner_def]
  have heq : (fun z : UnitAddTorus σ ↦
      torusEval σ f z * star (torusEval σ f z) * macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z) =
      fun z ↦ ((‖torusEval σ f z‖ ^ 2 *
        (macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z).re : ℝ) : ℂ) :=
    funext (macdonaldSelfIntegrand_eq_ofReal hq t f)
  rw [heq, integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun z ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (re_macdonaldTorusWeight_ofReal_nonneg hq t z)

private theorem macdonaldTorusWeight_ofReal_eq_alternant_mul_reduced {σ : Type*} [Fintype σ]
    {q t : ℝ} (hq : |q| < 1) (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z =
      ((‖torusEval σ
          (MvPolynomial.rename (Fintype.equivFin σ).symm
            (alternant (Fin (Fintype.card σ)) ℂ
              (fun j ↦ Fintype.card σ - 1 - (j : ℕ)))) z‖ ^ 2 *
        ∏ k : Fin (Fintype.card σ), ∏ l ∈ Finset.Ioi k,
          ‖qPochhammerInf
              ((AddCircle.fourier 1 (z ((Fintype.equivFin σ).symm k)) *
                (AddCircle.fourier 1 (z ((Fintype.equivFin σ).symm l)))⁻¹) * (q : ℂ)) (q : ℂ) /
            qPochhammerInf
              ((t : ℂ) * (AddCircle.fourier 1 (z ((Fintype.equivFin σ).symm k)) *
                (AddCircle.fourier 1 (z ((Fintype.equivFin σ).symm l)))⁻¹))
                    (q : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hq' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  rw [Complex.ofReal_mul, ← macdonaldTorusWeight_self_eq_norm_sq_alternant hq' z,
    macdonaldTorusWeight_ofReal_eq_prod_norm_sq hq z]
  let e := Fintype.equivFin σ
  have hself : macdonaldTorusWeight σ (q : ℂ) (q : ℂ) z =
      ((∏ k : Fin (Fintype.card σ), ∏ l ∈ Finset.Ioi k,
        ‖1 - (AddCircle.fourier 1 (z (e.symm k)) : ℂ) *
          (AddCircle.fourier 1 (z (e.symm l)) : ℂ)⁻¹‖ ^ 2 : ℝ) : ℂ) := by
    rw [macdonaldTorusWeight_ofReal_eq_prod_norm_sq hq z]
    simp only [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
    rw [macdonaldFactor_self_of_norm_le_one hq'
      (norm_fourier_one_mul_inv_eq_one (z (e.symm k)) (z (e.symm l))).le]
  rw [hself, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  set w : ℂ := AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z (e.symm l)))⁻¹
  have hshift : macdonaldFactor (q : ℂ) (t : ℂ) w =
      (1 - w) * (qPochhammerInf (w * (q : ℂ)) (q : ℂ) /
        qPochhammerInf ((t : ℂ) * w) (q : ℂ)) := by
    rw [macdonaldFactor_def, qPochhammerInf_eq_mul_shift hq' w, mul_div_assoc]
  rw [hshift, norm_mul, mul_pow]

/-- Strict positive-definiteness of `macdonaldTorusInner` for real $q, t \in (-1, 1)$:
`macdonaldTorusInner σ q t f f = 0` if and only if `f = 0`. -/
theorem macdonaldTorusInner_self_ofReal_eq_zero_iff {σ : Type*} [Fintype σ] {q t : ℝ}
    (hq : |q| < 1) (ht : |t| < 1) (f : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ (q : ℂ) (t : ℂ) f f = 0 ↔ f = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hf ↦ by simp [hf]⟩
  have hq' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have ht' : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  let e := Fintype.equivFin σ
  let aδ : MvPolynomial σ ℂ :=
    MvPolynomial.rename e.symm
      (alternant (Fin (Fintype.card σ)) ℂ (fun j ↦ Fintype.card σ - 1 - (j : ℕ)))
  let W : UnitAddTorus σ → ℝ := fun z ↦
    ∏ k : Fin (Fintype.card σ), ∏ l ∈ Finset.Ioi k,
      ‖qPochhammerInf
          ((AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z (e.symm l)))⁻¹) *
              (q : ℂ)) (q : ℂ) /
        qPochhammerInf
          ((t : ℂ) * (AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z
              (e.symm l)))⁻¹)) (q : ℂ)‖ ^ 2
  have hW_cont : Continuous W := by
    refine continuous_finsetProd _ fun k _ ↦ continuous_finsetProd _ fun l _ ↦ ?_
    have hrat := continuous_fourier_ratio (σ := σ) (e.symm k) (e.symm l)
    have hnum : Continuous fun z : UnitAddTorus σ ↦
        qPochhammerInf
          ((AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z (e.symm l)))⁻¹) *
              (q : ℂ)) (q : ℂ) :=
      (continuous_qPochhammerInf_left hq').comp (hrat.mul continuous_const)
    have hden : Continuous fun z : UnitAddTorus σ ↦
        qPochhammerInf
          ((t : ℂ) * (AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z
              (e.symm l)))⁻¹)) (q : ℂ) :=
      (continuous_qPochhammerInf_left hq').comp (continuous_const.mul hrat)
    have hden_ne : ∀ z : UnitAddTorus σ,
        qPochhammerInf
          ((t : ℂ) * (AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z
              (e.symm l)))⁻¹)) (q : ℂ) ≠ 0 := by
      intro z
      refine qPochhammerInf_ne_zero_of_norm_lt_one hq' ?_
      rw [norm_mul, norm_fourier_one_mul_inv_eq_one, mul_one]
      exact ht'
    exact ((hnum.div hden hden_ne).norm.pow 2)
  have hW_pos : ∀ z : UnitAddTorus σ, 0 < W z := by
    intro z
    refine Finset.prod_pos fun k _ ↦ Finset.prod_pos fun l _ ↦ pow_pos (norm_pos_iff.mpr ?_) 2
    refine div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq' ?_)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq' ?_)
    · rw [norm_mul, norm_fourier_one_mul_inv_eq_one, one_mul]
      exact hq'
    · rw [norm_mul, norm_fourier_one_mul_inv_eq_one, mul_one]
      exact ht'
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hW_cont.continuousOn
  have hc_pos : 0 < W z₀ := hW_pos z₀
  have hc_le : ∀ z : UnitAddTorus σ, W z₀ ≤ W z := fun z ↦ hz₀ (Set.mem_univ z)
  have hre_zero : (macdonaldTorusInner σ (q : ℂ) (t : ℂ) f f).re = 0 := by simp [hzero]
  have hint_eq : ((Fintype.card σ).factorial : ℝ) *
      (macdonaldTorusInner σ (q : ℂ) (t : ℂ) f f).re =
      ∫ z : UnitAddTorus σ, ‖torusEval σ (f * aδ) z‖ ^ 2 * W z := by
    rw [macdonaldTorusInner_def]
    have heq : (fun z : UnitAddTorus σ ↦
        torusEval σ f z * star (torusEval σ f z) * macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z) =
        fun z ↦ ((‖torusEval σ (f * aδ) z‖ ^ 2 * W z : ℝ) : ℂ) := by
      ext z
      rw [macdonaldSelfIntegrand_eq_ofReal hq t f z,
        macdonaldTorusWeight_ofReal_eq_alternant_mul_reduced hq z, Complex.ofReal_re,
        map_mul, mul_apply, norm_mul, mul_pow, mul_assoc]
    rw [heq, integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  rw [hre_zero, mul_zero] at hint_eq
  have hint_rhs : Integrable fun z : UnitAddTorus σ ↦ ‖torusEval σ (f * aδ) z‖ ^ 2 * W z :=
    (((torusEval σ (f * aδ)).continuous.norm.pow 2).mul hW_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lhs : Integrable fun z : UnitAddTorus σ ↦ W z₀ * ‖torusEval σ (f * aδ) z‖ ^ 2 :=
    (continuous_const.mul
      ((torusEval σ (f * aδ)).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle_int : W z₀ * ∫ z : UnitAddTorus σ, ‖torusEval σ (f * aδ) z‖ ^ 2 ≤ 0 := by
    rw [← integral_const_mul, hint_eq]
    refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
    rw [mul_comm (W z₀)]
    exact mul_le_mul_of_nonneg_left (hc_le z) (sq_nonneg _)
  have hnorm_nonneg : 0 ≤ ∫ z : UnitAddTorus σ, ‖torusEval σ (f * aδ) z‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnorm_zero : ∫ z : UnitAddTorus σ, ‖torusEval σ (f * aδ) z‖ ^ 2 = 0 := by
    nlinarith
  have hprod_zero : f * aδ = 0 := by
    by_contra hfa_ne
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hfa_ne
    rw [integral_norm_sq_torusEval] at hnorm_zero
    have hpos : 0 < ‖(f * aδ).coeff d‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hd)) 2
    have hle : ‖(f * aδ).coeff d‖ ^ 2 ≤ ∑ d' ∈ (f * aδ).support, ‖(f * aδ).coeff d'‖ ^ 2 :=
      Finset.single_le_sum (f := fun d' ↦ ‖(f * aδ).coeff d'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hd
    linarith
  have haδ_ne : aδ ≠ 0 := by
    intro ha
    have hinj : Function.Injective (fun j : Fin (Fintype.card σ) ↦ Fintype.card σ - 1 - (j : ℕ)) :=
      fun i j h ↦ Fin.ext (by dsimp only at h; have := i.isLt; have := j.isLt; omega)
    have h1 := alternant_ne_zero_of_injective (R := ℂ) hinj
    exact h1 ((MvPolynomial.rename_injective _ e.symm.injective) (ha.trans (map_zero _).symm))
  exact (mul_eq_zero.mp hprod_zero).resolve_right haδ_ne

/-- For real $q, t \in (-1, 1)$, `(macdonaldTorusInner σ q t f f).re > 0` if and only if
`f ≠ 0`. -/
theorem re_macdonaldTorusInner_self_ofReal_pos_iff {σ : Type*} [Fintype σ] {q t : ℝ}
    (hq : |q| < 1) (ht : |t| < 1) (f : MvPolynomial σ ℂ) :
    0 < (macdonaldTorusInner σ (q : ℂ) (t : ℂ) f f).re ↔ f ≠ 0 := by
  refine ⟨fun hpos hf ↦ by simp [hf] at hpos, fun hf ↦ ?_⟩
  have hnonneg := re_macdonaldTorusInner_self_ofReal_nonneg hq ht f
  refine lt_of_le_of_ne hnonneg fun hre ↦ hf ?_
  rw [← macdonaldTorusInner_self_ofReal_eq_zero_iff hq ht f]
  apply Complex.ext
  · exact hre.symm
  · exact im_macdonaldTorusInner_self_ofReal hq t f

end TorusInner

end TauCeti
