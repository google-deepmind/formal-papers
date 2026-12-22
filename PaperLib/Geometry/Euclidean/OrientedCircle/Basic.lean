module

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Oriented Circles and the Unit De Sitter Quadric

Normalized quadratic and de Sitter Minkowski representations of oriented circles and oriented
affine lines in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

* **De Sitter quadric and `EuclideanGeometry.OrientedCircle`**: normalized quadratic forms
  `N(x, y) = a(x² + y²) + 2bx + 2cy + d` with `b² + c² - ad = 1` embedded canonically into
  the unit spacelike hyperboloid `EuclideanGeometry.deSitterQuadric` of
  `ℝ × EuclideanSpace ℝ (Fin 3)` equipped with `TauCeti.lorentzForm`.
* **Orientation reversal and point-locus bridges**: orientation reversal `-C`, the Hermitian
  complex quadratic form `A z z̄ + B z - B̄ z̄ + D = i N(x, y)`, bridges to
  `EuclideanGeometry.Sphere` (`C.a ≠ 0`) and `AffineSubspace` (`C.a = 0`), signed distance
  `OrientedCircle.signedDist`, set-equality characterization up to reversal, and standard
  witnesses `OrientedCircle.unitCircle` and `OrientedCircle.xAxis`.

## Main declarations

* `EuclideanGeometry.deSitterQuadric`, `EuclideanGeometry.OrientedCircle`,
  `EuclideanGeometry.OrientedCircle.mkCoeffs`, `EuclideanGeometry.OrientedCircle.a`,
  `EuclideanGeometry.OrientedCircle.b`, `EuclideanGeometry.OrientedCircle.c`,
  `EuclideanGeometry.OrientedCircle.d`, `EuclideanGeometry.OrientedCircle.norm_eq`,
  `EuclideanGeometry.OrientedCircle.neg_ne_self`.
* `EuclideanGeometry.OrientedCircle.eval`, `EuclideanGeometry.OrientedCircle.eval_complex_eq`,
  `EuclideanGeometry.OrientedCircle.center`, `EuclideanGeometry.OrientedCircle.toSphere`,
  `EuclideanGeometry.OrientedCircle.toLine`, `EuclideanGeometry.OrientedCircle.signedDist`,
  `EuclideanGeometry.OrientedCircle.signedDist_of_ne_zero`,
  `EuclideanGeometry.OrientedCircle.signedDist_of_eq_zero`,
  `EuclideanGeometry.OrientedCircle.coe_eq_coe_iff`.
* `EuclideanGeometry.OrientedCircle.unitCircle`, `EuclideanGeometry.OrientedCircle.xAxis`.

## References

* Alexey Kurnosenko, *Apollonius problem in terms of oriented circles*, arXiv:2601.05795 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

/-! ### Section 1: De Sitter Minkowski Carrier and Oriented Circles -/

section OrientedCircleCarrier

private theorem fin3_inner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

/-- The unit spacelike de Sitter quadric in `ℝ × EuclideanSpace ℝ (Fin 3)` with respect to
`TauCeti.lorentzForm`. Coordinates `((a + d)/2, (b, c, (a - d)/2))` correspond to normalized
planar quadratic forms `a(x² + y²) + 2bx + 2cy + d` with `b² + c² - ad = 1`. -/
def deSitterQuadric : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {v | TauCeti.lorentzForm v v = 1}

/-- Definitional unfolding of `EuclideanGeometry.deSitterQuadric`. -/
theorem deSitterQuadric_def :
    deSitterQuadric = {v : ℝ × EuclideanSpace ℝ (Fin 3) | TauCeti.lorentzForm v v = 1} := by rfl

@[simp, grind =]
theorem mem_deSitterQuadric_iff {v : ℝ × EuclideanSpace ℝ (Fin 3)} :
    v ∈ deSitterQuadric ↔ TauCeti.lorentzForm v v = 1 := by rfl

/-- An oriented circle or oriented affine line in `EuclideanSpace ℝ (Fin 2)`, modeled as a point
of the unit de Sitter quadric `deSitterQuadric`. -/
@[ext]
structure OrientedCircle where
  /-- Underlying unit spacelike Minkowski vector `((a + d)/2, (b, c, (a - d)/2))`. -/
  toLorentz : deSitterQuadric

namespace OrientedCircle

/-- Signed curvature coefficient `a` in `a(x² + y²) + 2bx + 2cy + d = 0`. -/
def a (C : OrientedCircle) : ℝ := (C.toLorentz.val).1 + (C.toLorentz.val).2 2

/-- Linear `x`-half-coefficient `b` in `a(x² + y²) + 2bx + 2cy + d = 0`. -/
def b (C : OrientedCircle) : ℝ := (C.toLorentz.val).2 0

/-- Linear `y`-half-coefficient `c` in `a(x² + y²) + 2bx + 2cy + d = 0`. -/
def c (C : OrientedCircle) : ℝ := (C.toLorentz.val).2 1

/-- Constant coefficient `d` in `a(x² + y²) + 2bx + 2cy + d = 0`. -/
def d (C : OrientedCircle) : ℝ := (C.toLorentz.val).1 - (C.toLorentz.val).2 2

theorem a_def (C : OrientedCircle) : C.a = (C.toLorentz.val).1 + (C.toLorentz.val).2 2 := by rfl

theorem b_def (C : OrientedCircle) : C.b = (C.toLorentz.val).2 0 := by rfl

theorem c_def (C : OrientedCircle) : C.c = (C.toLorentz.val).2 1 := by rfl

theorem d_def (C : OrientedCircle) : C.d = (C.toLorentz.val).1 - (C.toLorentz.val).2 2 := by rfl

@[simp, grind =]
theorem toLorentz_fst (C : OrientedCircle) : (C.toLorentz.val).1 = (C.a + C.d) / 2 := by
  rw [a_def, d_def]; ring

@[simp, grind =]
theorem toLorentz_snd_zero (C : OrientedCircle) : (C.toLorentz.val).2 0 = C.b := by rfl

@[simp, grind =]
theorem toLorentz_snd_one (C : OrientedCircle) : (C.toLorentz.val).2 1 = C.c := by rfl

@[simp, grind =]
theorem toLorentz_snd_two (C : OrientedCircle) : (C.toLorentz.val).2 2 = (C.a - C.d) / 2 := by
  rw [a_def, d_def]; ring

@[grind =]
theorem lorentzForm_toLorentz (C : OrientedCircle) :
    TauCeti.lorentzForm C.toLorentz.val C.toLorentz.val = 1 := C.toLorentz.property

/-- Normalization identity `b² + c² - a d = 1` for every `OrientedCircle`. -/
theorem norm_eq (C : OrientedCircle) : C.b ^ 2 + C.c ^ 2 - C.a * C.d = 1 := by
  have h := C.lorentzForm_toLorentz
  rw [TauCeti.lorentzForm_apply, fin3_inner_eq, toLorentz_fst, toLorentz_snd_zero,
    toLorentz_snd_one, toLorentz_snd_two] at h
  linarith

/-- Two `OrientedCircle`s coincide iff their `(a, b, c, d)` coefficients match. -/
theorem ext_coeffs {C₁ C₂ : OrientedCircle} (ha : C₁.a = C₂.a) (hb : C₁.b = C₂.b)
    (hc : C₁.c = C₂.c) (hd : C₁.d = C₂.d) : C₁ = C₂ := by
  ext1; apply Subtype.ext; apply Prod.ext
  · rw [toLorentz_fst, toLorentz_fst, ha, hd]
  · ext i; fin_cases i
    · simp [hb]
    · simp [hc]
    · simp [toLorentz_snd_two, ha, hd]

/-- Construct an `OrientedCircle` from normalized quadratic coefficients `a, b, c, d` satisfying
`b² + c² - a d = 1`. -/
def mkCoeffs (a b c d : ℝ) (h : b ^ 2 + c ^ 2 - a * d = 1) : OrientedCircle where
  toLorentz := ⟨((a + d) / 2, WithLp.toLp 2 ![b, c, (a - d) / 2]), by
    rw [mem_deSitterQuadric_iff, TauCeti.lorentzForm_apply, fin3_inner_eq]
    have h0 : (WithLp.toLp 2 ![b, c, (a - d) / 2] : EuclideanSpace ℝ (Fin 3)) 0 = b := rfl
    have h1 : (WithLp.toLp 2 ![b, c, (a - d) / 2] : EuclideanSpace ℝ (Fin 3)) 1 = c := rfl
    have h2 : (WithLp.toLp 2 ![b, c, (a - d) / 2] : EuclideanSpace ℝ (Fin 3)) 2 = (a - d) / 2 :=
      rfl
    rw [h0, h1, h2]
    linarith⟩

@[simp, grind =]
theorem mkCoeffs_a (a b c d : ℝ) (h : b ^ 2 + c ^ 2 - a * d = 1) :
    (mkCoeffs a b c d h).a = a := by
  rw [a_def]; change (a + d) / 2 + (a - d) / 2 = a; ring

@[simp, grind =]
theorem mkCoeffs_b (a b c d : ℝ) (h : b ^ 2 + c ^ 2 - a * d = 1) :
    (mkCoeffs a b c d h).b = b := by rfl

@[simp, grind =]
theorem mkCoeffs_c (a b c d : ℝ) (h : b ^ 2 + c ^ 2 - a * d = 1) :
    (mkCoeffs a b c d h).c = c := by rfl

@[simp, grind =]
theorem mkCoeffs_d (a b c d : ℝ) (h : b ^ 2 + c ^ 2 - a * d = 1) :
    (mkCoeffs a b c d h).d = d := by
  rw [d_def]; change (a + d) / 2 - (a - d) / 2 = d; ring

@[simp]
theorem mkCoeffs_coeffs (C : OrientedCircle) :
    mkCoeffs C.a C.b C.c C.d C.norm_eq = C :=
  ext_coeffs (mkCoeffs_a ..) (mkCoeffs_b ..) (mkCoeffs_c ..) (mkCoeffs_d ..)

/-- Orientation reversal on `OrientedCircle`, negating `(a, b, c, d)` and the Minkowski vector. -/
instance instInvolutiveNeg : InvolutiveNeg OrientedCircle where
  neg C := ⟨⟨-C.toLorentz.val, by
    rw [mem_deSitterQuadric_iff]
    simp only [map_neg, neg_apply, neg_neg]
    exact C.lorentzForm_toLorentz⟩⟩
  neg_neg C := OrientedCircle.ext (Subtype.ext (neg_neg C.toLorentz.val))

@[simp, grind =]
theorem neg_toLorentz_val (C : OrientedCircle) :
    ((-C).toLorentz : ℝ × EuclideanSpace ℝ (Fin 3)) = -C.toLorentz.val := by rfl

@[simp, grind =] theorem neg_a (C : OrientedCircle) : (-C).a = -C.a := by
  rw [a_def, a_def, neg_toLorentz_val]; dsimp; ring

@[simp, grind =] theorem neg_b (C : OrientedCircle) : (-C).b = -C.b := by rfl

@[simp, grind =] theorem neg_c (C : OrientedCircle) : (-C).c = -C.c := by rfl

@[simp, grind =] theorem neg_d (C : OrientedCircle) : (-C).d = -C.d := by
  rw [d_def, d_def, neg_toLorentz_val]; dsimp; ring

/-- An oriented circle is never equal to its own orientation reversal. -/
theorem neg_ne_self (C : OrientedCircle) : -C ≠ C := by
  intro h
  have ha : (-C).a = C.a := congrArg a h
  have hb : (-C).b = C.b := congrArg b h
  have hc : (-C).c = C.c := congrArg c h
  have ha0 : C.a = 0 := by linarith [neg_a C]
  have hb0 : C.b = 0 := by linarith [neg_b C]
  have hc0 : C.c = 0 := by linarith [neg_c C]
  have hn := C.norm_eq
  rw [ha0, hb0, hc0] at hn
  norm_num at hn

end OrientedCircle

end OrientedCircleCarrier

/-! ### Section 2: Quadratic Form, Point Locus, Bridges, and Signed Distance -/

section LocusAndSignedDist

namespace OrientedCircle

private lemma fin2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private lemma fin2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq]; simp

/-- Normalized quadratic polynomial `N(p; C) = a(x² + y²) + 2bx + 2cy + d`. -/
def eval (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C.a * ‖p‖ ^ 2 + 2 * (C.b * p 0 + C.c * p 1) + C.d

theorem eval_def (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    C.eval p = C.a * ‖p‖ ^ 2 + 2 * (C.b * p 0 + C.c * p 1) + C.d := by rfl

@[simp, grind =]
theorem neg_eval (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    (-C).eval p = -C.eval p := by
  rw [eval_def, eval_def, neg_a, neg_b, neg_c, neg_d]; ring

instance instCoeSet : Coe OrientedCircle (Set (EuclideanSpace ℝ (Fin 2))) where
  coe C := {p | C.eval p = 0}

instance instMembership : Membership (EuclideanSpace ℝ (Fin 2)) OrientedCircle where
  mem C p := C.eval p = 0

@[simp, grind =]
theorem mem_iff_eval_eq_zero {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C ↔ C.eval p = 0 := by rfl

theorem mem_coe_iff {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) ↔ p ∈ C := by rfl

@[grind =]
theorem mem_neg_iff {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (-C : OrientedCircle) ↔ p ∈ C := by
  rw [mem_iff_eval_eq_zero, mem_iff_eval_eq_zero, neg_eval, neg_eq_zero]

/-- Complex Hermitian circle form `A z z̄ + B z - B̄ z̄ + D = i N(x, y)` for `z = x + i y`,
`A = i a`, `B = c + i b`, `D = i d`. -/
theorem eval_complex_eq (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    let z : ℂ := ⟨p 0, p 1⟩
    let A : ℂ := Complex.I * C.a
    let B : ℂ := ⟨C.c, C.b⟩
    let D : ℂ := Complex.I * C.d
    A * (z * star z) + B * z - star B * star z + D = Complex.I * C.eval p := by
  dsimp only
  have hzz : (⟨p 0, p 1⟩ : ℂ) * star ⟨p 0, p 1⟩ = ⟨p 0 ^ 2 + p 1 ^ 2, 0⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [hzz, eval_def, fin2_norm_sq]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    ring

/-- Center `(-b/a, -c/a)` of an oriented circle (for `a ≠ 0`). -/
def center (C : OrientedCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(C.b / C.a), -(C.c / C.a)]

theorem center_def (C : OrientedCircle) :
    C.center = WithLp.toLp 2 ![-(C.b / C.a), -(C.c / C.a)] := by rfl

@[simp, grind =]
theorem center_apply_zero (C : OrientedCircle) : C.center 0 = -(C.b / C.a) := by rfl

@[simp, grind =]
theorem center_apply_one (C : OrientedCircle) : C.center 1 = -(C.c / C.a) := by rfl

@[simp, grind =]
theorem neg_center (C : OrientedCircle) : (-C).center = C.center := by
  ext i; fin_cases i <;> simp [neg_div_neg_eq]

/-- Underlying `EuclideanGeometry.Sphere` of radius `|a|⁻¹` centered at `C.center`. -/
def toSphere (C : OrientedCircle) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨C.center, |C.a|⁻¹⟩

theorem toSphere_def (C : OrientedCircle) : C.toSphere = ⟨C.center, |C.a|⁻¹⟩ := by rfl

@[simp]
theorem neg_toSphere (C : OrientedCircle) : (-C).toSphere = C.toSphere := by
  simp [toSphere_def]

/-- For nonzero curvature `C.a ≠ 0`, `C.eval p = C.a * C.toSphere.power p`. -/
theorem eval_eq_curvature_mul_power {C : OrientedCircle} (ha : C.a ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) : C.eval p = C.a * C.toSphere.power p := by
  have hn := C.norm_eq
  have hsq : |C.a| ^ 2 = C.a ^ 2 := sq_abs C.a
  rw [eval_def, fin2_norm_sq, Sphere.power, toSphere_def, fin2_dist_sq]
  simp only [center_apply_zero, center_apply_one, inv_pow, hsq]
  field_simp [ha]
  linear_combination -hn

/-- For `C.a ≠ 0`, the point locus of `C` coincides with `C.toSphere`. -/
theorem coe_eq_toSphere_of_ne_zero {C : OrientedCircle} (ha : C.a ≠ 0) :
    (C : Set (EuclideanSpace ℝ (Fin 2))) = C.toSphere := by
  ext p
  rw [mem_coe_iff, mem_iff_eval_eq_zero, eval_eq_curvature_mul_power ha, mul_eq_zero,
    or_iff_right ha, Sphere.power, sub_eq_zero, Sphere.mem_coe, mem_sphere]
  exact sq_eq_sq₀ dist_nonneg (inv_nonneg.mpr (abs_nonneg _))

/-- Underlying affine line `{p | 2(b p₀ + c p₁) + d = 0}` when `C.a = 0`. -/
def toLine (C : OrientedCircle) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 2 * (C.b * p 0 + C.c * p 1) + C.d = 0}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change 2 * (C.b * p₁ 0 + C.c * p₁ 1) + C.d = 0 at hp₁
    change 2 * (C.b * p₂ 0 + C.c * p₂ 1) + C.d = 0 at hp₂
    change 2 * (C.b * p₃ 0 + C.c * p₃ 1) + C.d = 0 at hp₃
    change 2 * (C.b * (t • (p₁ -ᵥ p₂) +ᵥ p₃) 0 + C.c * (t • (p₁ -ᵥ p₂) +ᵥ p₃) 1) + C.d = 0
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    linear_combination t * (hp₁ - hp₂) + hp₃

@[simp, grind =]
theorem mem_toLine_iff {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.toLine ↔ 2 * (C.b * p 0 + C.c * p 1) + C.d = 0 := by rfl

/-- For `C.a = 0`, the point locus of `C` coincides with `C.toLine`. -/
theorem coe_eq_toLine_of_eq_zero {C : OrientedCircle} (ha : C.a = 0) :
    (C : Set (EuclideanSpace ℝ (Fin 2))) = C.toLine := by
  ext p
  rw [mem_coe_iff, mem_iff_eval_eq_zero, eval_def, ha, zero_mul, zero_add]
  rfl

/-- For `C.a = 0`, `C.toLine` is a nonempty one-dimensional affine line in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem toLine_nonempty_and_finrank_one {C : OrientedCircle} (ha : C.a = 0) :
    (C.toLine : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Module.finrank ℝ C.toLine.direction = 1 := by
  have hunit : C.b ^ 2 + C.c ^ 2 = 1 := by
    have hn := C.norm_eq
    rw [ha, zero_mul, sub_zero] at hn
    exact hn
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(C.d / 2) * C.b, -(C.d / 2) * C.c]
  have hp₀ : p₀ ∈ C.toLine := by
    rw [mem_toLine_iff]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -C.d * hunit
  refine ⟨⟨p₀, hp₀⟩, ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-C.c, C.b]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu0
    simp [u] at h0 h1
    nlinarith
  have hdir : C.toLine.direction = Submodule.span ℝ {u} := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp₀, Submodule.mem_span_singleton]
    constructor
    · intro hv
      rw [mem_toLine_iff] at hv hp₀
      simp only [vadd_eq_add, PiLp.add_apply] at hv
      have horth : C.b * v 0 + C.c * v 1 = 0 := by linarith
      refine ⟨C.b * v 1 - C.c * v 0, ?_⟩
      ext i; fin_cases i <;> simp [u, PiLp.smul_apply, smul_eq_mul]
      · linear_combination v 0 * hunit - C.b * horth
      · linear_combination v 1 * hunit - C.c * horth
    · rintro ⟨t, rfl⟩
      rw [mem_toLine_iff]
      rw [mem_toLine_iff] at hp₀
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hp₀
  rw [hdir, finrank_span_singleton hu_ne]

/-- Key algebraic identity `1 + a N(p) = (a x + b)² + (a y + c)²`. -/
theorem one_add_mul_eval_eq (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    1 + C.a * C.eval p = (C.a * p 0 + C.b) ^ 2 + (C.a * p 1 + C.c) ^ 2 := by
  have hn := C.norm_eq
  rw [eval_def, fin2_norm_sq]
  linear_combination -hn

/-- The discriminant `1 + a N(p)` is everywhere nonnegative. -/
theorem zero_le_one_add_mul_eval (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ 1 + C.a * C.eval p := by
  rw [one_add_mul_eval_eq]; positivity

/-- Signed distance `D(p; C) = N(p; C) / (1 + √(1 + a N(p; C)))` from `p` to `C`. -/
def signedDist (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C.eval p / (1 + Real.sqrt (1 + C.a * C.eval p))

theorem signedDist_def (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    C.signedDist p = C.eval p / (1 + Real.sqrt (1 + C.a * C.eval p)) := by rfl

private theorem one_add_sqrt_pos (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + Real.sqrt (1 + C.a * C.eval p) := by
  linarith [Real.sqrt_nonneg (1 + C.a * C.eval p)]

@[simp, grind =]
theorem neg_signedDist (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    (-C).signedDist p = -C.signedDist p := by
  rw [signedDist_def, signedDist_def, neg_a, neg_eval, neg_mul_neg, neg_div]

@[simp, grind =]
theorem signedDist_eq_zero_iff {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    C.signedDist p = 0 ↔ p ∈ C := by
  rw [signedDist_def, div_eq_zero_iff, or_iff_left (one_add_sqrt_pos C p).ne', mem_iff_eval_eq_zero]

theorem signedDist_lt_zero_iff {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    C.signedDist p < 0 ↔ C.eval p < 0 := by
  rw [signedDist_def, div_neg_iff]
  have hpos := one_add_sqrt_pos C p
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact h1
  · intro h; exact Or.inr ⟨h, hpos⟩

theorem signedDist_pos_iff {C : OrientedCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    0 < C.signedDist p ↔ 0 < C.eval p := by
  rw [signedDist_def, div_pos_iff]
  have hpos := one_add_sqrt_pos C p
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact h1
    · linarith
  · intro h; exact Or.inl ⟨h, hpos⟩

/-- For a circle (`C.a ≠ 0`), `C.signedDist p = (C.a / |C.a|) * (dist p C.center - |C.a|⁻¹)`. -/
theorem signedDist_of_ne_zero {C : OrientedCircle} (ha : C.a ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    C.signedDist p = (C.a / |C.a|) * (dist p C.center - |C.a|⁻¹) := by
  have habs : |C.a| ≠ 0 := abs_ne_zero.mpr ha
  have hsq : |C.a| ^ 2 = C.a ^ 2 := sq_abs C.a
  have h1 : 1 + C.a * C.eval p = (|C.a| * dist p C.center) ^ 2 := by
    rw [eval_eq_curvature_mul_power ha, Sphere.power, toSphere_def, mul_pow, hsq]
    dsimp only
    rw [inv_pow, hsq]
    field_simp [ha]
    ring
  have hsqrt : Real.sqrt (1 + C.a * C.eval p) = |C.a| * dist p C.center := by
    rw [h1, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (dist_nonneg (x := p) (y := C.center)))]
  rw [signedDist_def, hsqrt, eval_eq_curvature_mul_power ha, Sphere.power, toSphere_def]
  dsimp only
  rw [inv_pow, hsq]
  have hpos : 0 < 1 + |C.a| * dist p C.center := by
    linarith [mul_nonneg (abs_nonneg C.a) (dist_nonneg (x := p) (y := C.center))]
  field_simp [ha, habs, hpos.ne']
  rw [← hsq]
  ring

/-- For an oriented line (`C.a = 0`), `C.signedDist p = C.eval p / 2`. -/
theorem signedDist_of_eq_zero {C : OrientedCircle} (ha : C.a = 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    C.signedDist p = C.eval p / 2 := by
  rw [signedDist_def, ha, zero_mul, add_zero, Real.sqrt_one]
  norm_num

/-- Two oriented circles share the same underlying point set in `EuclideanSpace ℝ (Fin 2)` if and
only if they coincide up to orientation reversal. -/
theorem coe_eq_coe_iff (C₁ C₂ : OrientedCircle) :
    (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ ↔ C₁ = C₂ ∨ C₁ = -C₂ := by
  constructor
  · intro hset
    by_cases ha₁ : C₁.a = 0
    · have ha₂ : C₂.a = 0 := by
        by_contra hne2
        obtain ⟨⟨p₀, hp₀⟩, hfin⟩ := toLine_nonempty_and_finrank_one ha₁
        have hbdd : Bornology.IsBounded (C₂.toSphere : Set (EuclideanSpace ℝ (Fin 2))) := by
          exact Metric.isBounded_sphere
        rw [← coe_eq_toSphere_of_ne_zero hne2, ← hset, coe_eq_toLine_of_eq_zero ha₁] at hbdd
        have hne_bot : C₁.toLine.direction ≠ ⊥ := fun hbot ↦ by
          rw [hbot, finrank_bot] at hfin; omega
        obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall p₀
        have hmem : ∀ t : ℝ, (t • v +ᵥ p₀) ∈ C₁.toLine := fun t ↦
          AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv_dir) hp₀
        have hle := hR (hmem ((R + 1) / ‖v‖))
        rw [Metric.mem_closedBall, dist_vadd_left, norm_smul, Real.norm_of_nonneg (div_nonneg
          (by linarith [Metric.nonneg_of_mem_closedBall (hR hp₀)]) (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)] at hle
        linarith
      have hline : C₁.toLine = C₂.toLine := by
        apply SetLike.coe_injective
        rw [← coe_eq_toLine_of_eq_zero ha₁, ← coe_eq_toLine_of_eq_zero ha₂, hset]
      have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by
        have := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at this; exact this
      have hn₂ : C₂.b ^ 2 + C₂.c ^ 2 = 1 := by
        have := C₂.norm_eq; rw [ha₂, zero_mul, sub_zero] at this; exact this
      let p₀ : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![-(C₁.d / 2) * C₁.b, -(C₁.d / 2) * C₁.c]
      have hp₀₁ : p₀ ∈ C₁.toLine := by
        rw [mem_toLine_iff]; simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -C₁.d * hn₁
      have hp₀₂ : p₀ ∈ C₂.toLine := hline ▸ hp₀₁
      rw [mem_toLine_iff] at hp₀₁ hp₀₂
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-C₁.c, C₁.b]
      have hu_dir₁ : u ∈ C₁.toLine.direction := by
        rw [← AffineSubspace.vadd_mem_iff_mem_direction u hp₀₁, mem_toLine_iff]
        simp only [vadd_eq_add, PiLp.add_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      have hu_dir₂ : u ∈ C₂.toLine.direction := hline ▸ hu_dir₁
      rw [← AffineSubspace.vadd_mem_iff_mem_direction u hp₀₂, mem_toLine_iff] at hu_dir₂
      simp only [vadd_eq_add, PiLp.add_apply, u, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hu_dir₂
      have hdet0 : C₁.b * C₂.c - C₁.c * C₂.b = 0 := by linarith
      have hcross_sq : (C₁.b * C₂.b + C₁.c * C₂.c) ^ 2 = 1 := by
        linear_combination (C₂.b ^ 2 + C₂.c ^ 2) * hn₁ + hn₂ -
          (C₁.b * C₂.c - C₁.c * C₂.b) * hdet0
      rcases sq_eq_one_iff.mp hcross_sq with hdot | hdot
      · have hsq0 : (C₁.b - C₂.b) ^ 2 + (C₁.c - C₂.c) ^ 2 = 0 := by linarith
        have hb_eq : C₁.b = C₂.b := by
          nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
        have hc_eq : C₁.c = C₂.c := by
          nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
        left; apply ext_coeffs (ha₁.trans ha₂.symm) hb_eq hc_eq
        rw [hb_eq, hc_eq] at hp₀₁; linarith
      · have hsq0 : (C₁.b + C₂.b) ^ 2 + (C₁.c + C₂.c) ^ 2 = 0 := by linarith
        have hb_eq : C₁.b = -C₂.b := by
          nlinarith [sq_nonneg (C₁.b + C₂.b), sq_nonneg (C₁.c + C₂.c)]
        have hc_eq : C₁.c = -C₂.c := by
          nlinarith [sq_nonneg (C₁.b + C₂.b), sq_nonneg (C₁.c + C₂.c)]
        right; apply ext_coeffs (by rw [ha₁, neg_a, ha₂, neg_zero]) (by rw [neg_b, hb_eq])
          (by rw [neg_c, hc_eq])
        rw [hb_eq, hc_eq] at hp₀₁
        rw [neg_d]
        linear_combination hp₀₁ + hp₀₂
    · have ha₂ : C₂.a ≠ 0 := by
        intro h0
        have hbdd : Bornology.IsBounded (C₁.toSphere : Set (EuclideanSpace ℝ (Fin 2))) := by
          exact Metric.isBounded_sphere
        rw [← coe_eq_toSphere_of_ne_zero ha₁, hset, coe_eq_toLine_of_eq_zero h0] at hbdd
        obtain ⟨⟨p₀, hp₀⟩, hfin⟩ := toLine_nonempty_and_finrank_one h0
        have hne_bot : C₂.toLine.direction ≠ ⊥ := fun hbot ↦ by
          rw [hbot, finrank_bot] at hfin; omega
        obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall p₀
        have hle := hR (AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ((R + 1) / ‖v‖) hv_dir) hp₀)
        rw [Metric.mem_closedBall, dist_vadd_left, norm_smul, Real.norm_of_nonneg (div_nonneg
          (by linarith [Metric.nonneg_of_mem_closedBall (hR hp₀)]) (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)] at hle
        linarith
      have hsph : (C₁.toSphere : Set (EuclideanSpace ℝ (Fin 2))) = C₂.toSphere := by
        rw [← coe_eq_toSphere_of_ne_zero ha₁, ← coe_eq_toSphere_of_ne_zero ha₂, hset]
      have hr₁ : 0 < C₁.toSphere.radius := inv_pos.mpr (abs_pos.mpr ha₁)
      let e₁ := C₁.toSphere.center + WithLp.toLp 2 ![C₁.toSphere.radius, 0]
      let e₂ := C₁.toSphere.center + WithLp.toLp 2 ![-C₁.toSphere.radius, 0]
      let e₃ := C₁.toSphere.center + WithLp.toLp 2 ![0, C₁.toSphere.radius]
      let e₄ := C₁.toSphere.center + WithLp.toLp 2 ![0, -C₁.toSphere.radius]
      have he_mem : ∀ w ∈ ({e₁, e₂, e₃, e₄} : Set (EuclideanSpace ℝ (Fin 2))),
          w ∈ (C₂.toSphere : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro w hw
        rw [← hsph, Sphere.mem_coe, mem_sphere]
        have hnorm_lp : ∀ x y : ℝ, ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
          rw [fin2_norm_sq]; rfl
        rcases hw with rfl | rfl | rfl | rfl <;>
          (rw [dist_eq_norm, add_sub_cancel_left, ← Real.sqrt_sq (norm_nonneg _), hnorm_lp];
           simp [Real.sqrt_sq hr₁.le])
      have h_d1 := mem_sphere.mp (he_mem e₁ (by simp))
      have h_d2 := mem_sphere.mp (he_mem e₂ (by simp))
      have h_d3 := mem_sphere.mp (he_mem e₃ (by simp))
      have h_d4 := mem_sphere.mp (he_mem e₄ (by simp))
      have h_sq1 : dist e₁ C₂.toSphere.center ^ 2 = dist e₂ C₂.toSphere.center ^ 2 := by
        rw [h_d1, h_d2]
      have h_sq3 : dist e₃ C₂.toSphere.center ^ 2 = dist e₄ C₂.toSphere.center ^ 2 := by
        rw [h_d3, h_d4]
      rw [fin2_dist_sq, fin2_dist_sq] at h_sq1 h_sq3
      simp only [e₁, e₂, e₃, e₄, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h_sq1 h_sq3
      have hcx : C₁.toSphere.center 0 = C₂.toSphere.center 0 := by nlinarith [hr₁]
      have hcy : C₁.toSphere.center 1 = C₂.toSphere.center 1 := by nlinarith [hr₁]
      have hcen : C₁.center = C₂.center := by ext i; fin_cases i <;> assumption
      have hr_eq : C₁.toSphere.radius = C₂.toSphere.radius := by
        have hsub : e₁ - C₂.toSphere.center = WithLp.toLp 2 ![C₁.toSphere.radius, 0] := by
          dsimp only [e₁]
          rw [show C₁.toSphere.center = C₂.toSphere.center from hcen, add_sub_cancel_left]
        rw [← h_d1, dist_eq_norm, hsub, ← Real.sqrt_sq (norm_nonneg _), fin2_norm_sq]
        simp [Real.sqrt_sq hr₁.le]
      have ha_abs : |C₁.a| = |C₂.a| := inv_injective hr_eq
      have hbc_div : C₁.b / C₁.a = C₂.b / C₂.a ∧ C₁.c / C₁.a = C₂.c / C₂.a := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcen
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcen
        simp only [center_apply_zero, center_apply_one] at h0 h1
        exact ⟨by linarith, by linarith⟩
      rcases abs_eq_abs.mp ha_abs with ha_eq | ha_eq
      · have hb_eq : C₁.b = C₂.b := by
          calc C₁.b = (C₁.b / C₁.a) * C₁.a := (div_mul_cancel₀ _ ha₁).symm
            _ = (C₂.b / C₂.a) * C₂.a := by rw [hbc_div.1, ha_eq]
            _ = C₂.b := div_mul_cancel₀ _ ha₂
        have hc_eq : C₁.c = C₂.c := by
          calc C₁.c = (C₁.c / C₁.a) * C₁.a := (div_mul_cancel₀ _ ha₁).symm
            _ = (C₂.c / C₂.a) * C₂.a := by rw [hbc_div.2, ha_eq]
            _ = C₂.c := div_mul_cancel₀ _ ha₂
        left; apply ext_coeffs ha_eq hb_eq hc_eq
        have hn₁ := C₁.norm_eq; have hn₂ := C₂.norm_eq
        rw [ha_eq, hb_eq, hc_eq] at hn₁
        exact mul_left_cancel₀ ha₂ (by linarith)
      · have hb_eq : C₁.b = -C₂.b := by
          calc C₁.b = (C₁.b / C₁.a) * C₁.a := (div_mul_cancel₀ _ ha₁).symm
            _ = (C₂.b / C₂.a) * (-C₂.a) := by rw [hbc_div.1, ha_eq]
            _ = -C₂.b := by rw [mul_neg, div_mul_cancel₀ _ ha₂]
        have hc_eq : C₁.c = -C₂.c := by
          calc C₁.c = (C₁.c / C₁.a) * C₁.a := (div_mul_cancel₀ _ ha₁).symm
            _ = (C₂.c / C₂.a) * (-C₂.a) := by rw [hbc_div.2, ha_eq]
            _ = -C₂.c := by rw [mul_neg, div_mul_cancel₀ _ ha₂]
        right; apply ext_coeffs (by rw [neg_a, ha_eq]) (by rw [neg_b, hb_eq])
          (by rw [neg_c, hc_eq])
        have hn₁ := C₁.norm_eq; have hn₂ := C₂.norm_eq
        rw [ha_eq, hb_eq, hc_eq] at hn₁
        rw [neg_d]
        exact mul_left_cancel₀ ha₂ (by linarith)
  · rintro (rfl | rfl)
    · rfl
    · ext p; simp

/-- Standard counterclockwise unit circle centered at the origin. -/
def unitCircle : OrientedCircle :=
  mkCoeffs 1 0 0 (-1) (by norm_num)

@[simp] theorem unitCircle_a : unitCircle.a = 1 := mkCoeffs_a ..

@[simp] theorem unitCircle_b : unitCircle.b = 0 := mkCoeffs_b ..

@[simp] theorem unitCircle_c : unitCircle.c = 0 := mkCoeffs_c ..

@[simp] theorem unitCircle_d : unitCircle.d = -1 := mkCoeffs_d ..

/-- Oriented `x`-axis directed toward positive `x`. -/
def xAxis : OrientedCircle :=
  mkCoeffs 0 0 (-1) 0 (by norm_num)

@[simp] theorem xAxis_a : xAxis.a = 0 := mkCoeffs_a ..

@[simp] theorem xAxis_b : xAxis.b = 0 := mkCoeffs_b ..

@[simp] theorem xAxis_c : xAxis.c = -1 := mkCoeffs_c ..

@[simp] theorem xAxis_d : xAxis.d = 0 := mkCoeffs_d ..

end OrientedCircle

end LocusAndSignedDist

end EuclideanGeometry
