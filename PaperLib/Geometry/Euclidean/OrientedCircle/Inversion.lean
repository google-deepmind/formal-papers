module

public import PaperLib.Geometry.Euclidean.OrientedCircle.InversiveInvariant
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Circle Inversion and Line Reflection on Oriented Circles

Lorentzian Householder reflection on `EuclideanGeometry.OrientedCircle` and its geometric
bridges to Mathlib's Euclidean circle inversion and affine line reflection:

* **Circle inversion**: `OrientedCircle.invertIn`, defined via
  `2(1 - 2 Q(C, Cstar)) Cstar - C`.
* **Invariance and involutivity**: `OrientedCircle.invertIn_invertIn`,
  `OrientedCircle.inversiveInvariant_invertIn`, `OrientedCircle.eval_invertIn`, and curvature at
  the center `OrientedCircle.invertIn_a_eq_of_ne_zero` / `invertIn_a_eq_zero_iff`.
* **Euclidean bridges**: `OrientedCircle.mem_invertIn_iff_inversion` (when `Cstar.a ≠ 0`) and
  `OrientedCircle.mem_invertIn_iff_reflection` (when `Cstar.a = 0`), plus a concrete line
  inversion witness `OrientedCircle.witness_inversion_to_line`.

## Main declarations

* `EuclideanGeometry.OrientedCircle.invertIn`,
  `EuclideanGeometry.OrientedCircle.invertIn_a_eq_of_ne_zero`,
  `EuclideanGeometry.OrientedCircle.invertIn_a_eq_zero_iff`,
  `EuclideanGeometry.OrientedCircle.eval_invertIn`,
  `EuclideanGeometry.OrientedCircle.inversiveInvariant_invertIn`,
  `EuclideanGeometry.OrientedCircle.invertIn_invertIn`,
  `EuclideanGeometry.OrientedCircle.eval_invertIn_eq_inversion`,
  `EuclideanGeometry.OrientedCircle.mem_invertIn_iff_inversion`,
  `EuclideanGeometry.OrientedCircle.eval_invertIn_eq_reflection`,
  `EuclideanGeometry.OrientedCircle.mem_invertIn_iff_reflection`,
  `EuclideanGeometry.OrientedCircle.witness_inversion_to_line`.

## References

* Alexey Kurnosenko, *Apollonius problem in terms of oriented circles*, arXiv:2601.05795 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

namespace OrientedCircle

section CircleInversion

private lemma fin2_norm_sq' (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private lemma invertIn_norm (C Cstar : OrientedCircle) :
    let q := 2 * (1 - 2 * inversiveInvariant C Cstar)
    (q * Cstar.b - C.b) ^ 2 + (q * Cstar.c - C.c) ^ 2 -
      (q * Cstar.a - C.a) * (q * Cstar.d - C.d) = 1 := by
  have hn := C.norm_eq
  have hns := Cstar.norm_eq
  dsimp only
  rw [inversiveInvariant_def]
  set s := 2 * (1 - 2 * ((2 + C.a * Cstar.d + Cstar.a * C.d -
    2 * (C.b * Cstar.b + C.c * Cstar.c)) / 4))
  have hs : 2 * (C.b * Cstar.b + C.c * Cstar.c) - C.a * Cstar.d - Cstar.a * C.d = s := by
    dsimp [s]; ring
  linear_combination s ^ 2 * hns + hn - s * hs

/-- Circle inversion (or line reflection with orientation reversal when `Cstar.a = 0`) of `C`
with respect to `Cstar`, given by Lorentzian reflection
`2(1 - 2 Q(C, Cstar)) Cstar - C`. -/
def invertIn (Cstar C : OrientedCircle) : OrientedCircle :=
  let s := 2 * (1 - 2 * inversiveInvariant C Cstar)
  mkCoeffs (s * Cstar.a - C.a) (s * Cstar.b - C.b) (s * Cstar.c - C.c) (s * Cstar.d - C.d)
    (invertIn_norm C Cstar)

@[simp, grind =]
theorem invertIn_a (Cstar C : OrientedCircle) :
    (invertIn Cstar C).a = 2 * (1 - 2 * inversiveInvariant C Cstar) * Cstar.a - C.a :=
  mkCoeffs_a ..

@[simp, grind =]
theorem invertIn_b (Cstar C : OrientedCircle) :
    (invertIn Cstar C).b = 2 * (1 - 2 * inversiveInvariant C Cstar) * Cstar.b - C.b :=
  mkCoeffs_b ..

@[simp, grind =]
theorem invertIn_c (Cstar C : OrientedCircle) :
    (invertIn Cstar C).c = 2 * (1 - 2 * inversiveInvariant C Cstar) * Cstar.c - C.c :=
  mkCoeffs_c ..

@[simp, grind =]
theorem invertIn_d (Cstar C : OrientedCircle) :
    (invertIn Cstar C).d = 2 * (1 - 2 * inversiveInvariant C Cstar) * Cstar.d - C.d :=
  mkCoeffs_d ..

/-- Curvature formula `(invertIn Cstar C).a = -Cstar.a ^ 2 * C.eval Cstar.center` when
`Cstar.a ≠ 0`. -/
theorem invertIn_a_eq_of_ne_zero {Cstar : OrientedCircle} (ha : Cstar.a ≠ 0)
    (C : OrientedCircle) :
    (invertIn Cstar C).a = -Cstar.a ^ 2 * C.eval Cstar.center := by
  have hns := Cstar.norm_eq
  have hceval : Cstar.a ^ 2 * C.eval Cstar.center =
      C.a * (Cstar.b ^ 2 + Cstar.c ^ 2) - 2 * Cstar.a * (C.b * Cstar.b + C.c * Cstar.c) +
        Cstar.a ^ 2 * C.d := by
    rw [eval_def, fin2_norm_sq', center_apply_zero, center_apply_one]
    field_simp [ha]
    ring
  rw [invertIn_a, inversiveInvariant_def,
    show -Cstar.a ^ 2 * C.eval Cstar.center = -(Cstar.a ^ 2 * C.eval Cstar.center) by ring,
    hceval]
  linear_combination C.a * hns

/-- In particular, for `Cstar.a ≠ 0`, `invertIn Cstar C` is a straight line iff
`Cstar.center ∈ C`. -/
theorem invertIn_a_eq_zero_iff {Cstar : OrientedCircle} (ha : Cstar.a ≠ 0) (C : OrientedCircle) :
    (invertIn Cstar C).a = 0 ↔ Cstar.center ∈ C := by
  rw [invertIn_a_eq_of_ne_zero ha, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff two_ne_zero,
    or_iff_right ha, mem_iff_eval_eq_zero]

@[simp]
theorem invertIn_self (Cstar : OrientedCircle) : invertIn Cstar Cstar = Cstar := by
  apply ext_coeffs <;> simp <;> ring

@[simp]
theorem invertIn_neg_self (Cstar : OrientedCircle) : invertIn Cstar (-Cstar) = -Cstar := by
  apply ext_coeffs <;> simp <;> ring

@[simp]
theorem invertIn_neg_circle (Cstar C : OrientedCircle) :
    invertIn Cstar (-C) = -invertIn Cstar C := by
  apply ext_coeffs <;>
    simp only [invertIn_a, invertIn_b, invertIn_c, invertIn_d, neg_a, neg_b, neg_c, neg_d,
      inversiveInvariant_neg_left] <;> ring

@[simp]
theorem neg_invertIn (Cstar C : OrientedCircle) : invertIn (-Cstar) C = invertIn Cstar C := by
  apply ext_coeffs <;>
    simp only [invertIn_a, invertIn_b, invertIn_c, invertIn_d, neg_a, neg_b, neg_c, neg_d,
      inversiveInvariant_neg_right] <;> ring

/-- Polynomial identity under circle inversion:
`N(p; invertIn Cstar C) = 2(1 - 2 Q(C, Cstar)) N(p; Cstar) - N(p; C)`. -/
theorem eval_invertIn (Cstar C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    (invertIn Cstar C).eval p =
      2 * (1 - 2 * inversiveInvariant C Cstar) * Cstar.eval p - C.eval p := by
  rw [eval_def, eval_def, eval_def, invertIn_a, invertIn_b, invertIn_c, invertIn_d]
  ring

/-- Circle inversion preserves the inversive invariant `Q(C₁, C₂)`. -/
@[simp]
theorem inversiveInvariant_invertIn (Cstar C₁ C₂ : OrientedCircle) :
    inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂) = inversiveInvariant C₁ C₂ := by
  have hns := Cstar.norm_eq
  rw [inversiveInvariant_def (invertIn Cstar C₁) (invertIn Cstar C₂),
    invertIn_a, invertIn_b, invertIn_c, invertIn_d,
    invertIn_a, invertIn_b, invertIn_c, invertIn_d, inversiveInvariant_def C₁ C₂]
  have h1 : 2 * (1 - 2 * inversiveInvariant C₁ Cstar) =
      2 * (C₁.b * Cstar.b + C₁.c * Cstar.c) - C₁.a * Cstar.d - Cstar.a * C₁.d := by
    rw [inversiveInvariant_def]; ring
  have h2 : 2 * (1 - 2 * inversiveInvariant C₂ Cstar) =
      2 * (C₂.b * Cstar.b + C₂.c * Cstar.c) - C₂.a * Cstar.d - Cstar.a * C₂.d := by
    rw [inversiveInvariant_def]; ring
  generalize 2 * (1 - 2 * inversiveInvariant C₁ Cstar) = α₁ at h1 ⊢
  generalize 2 * (1 - 2 * inversiveInvariant C₂ Cstar) = α₂ at h2 ⊢
  linear_combination -(α₁ * α₂) * hns / 2 - α₁ * h2 / 4 - α₂ * h1 / 4

/-- Circle inversion in `Cstar` is an involution on `OrientedCircle`. -/
@[simp]
theorem invertIn_invertIn (Cstar C : OrientedCircle) : invertIn Cstar (invertIn Cstar C) = C := by
  have hq : inversiveInvariant (invertIn Cstar C) Cstar = inversiveInvariant C Cstar := by
    calc inversiveInvariant (invertIn Cstar C) Cstar
        = inversiveInvariant (invertIn Cstar C) (invertIn Cstar Cstar) := by rw [invertIn_self]
      _ = inversiveInvariant C Cstar := inversiveInvariant_invertIn Cstar C Cstar
  apply ext_coeffs
  · rw [invertIn_a, invertIn_a, hq]; ring
  · rw [invertIn_b, invertIn_b, hq]; ring
  · rw [invertIn_c, invertIn_c, hq]; ring
  · rw [invertIn_d, invertIn_d, hq]; ring

/-- Scaling identity relating `invertIn Cstar C` at `p` to `C` at
`inversion Cstar.center |Cstar.a|⁻¹ p`. -/
theorem eval_invertIn_eq_inversion {Cstar : OrientedCircle} (ha : Cstar.a ≠ 0)
    (C : OrientedCircle) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ Cstar.center) :
    (invertIn Cstar C).eval p =
      -(Cstar.a ^ 2 * dist p Cstar.center ^ 2) *
        C.eval (inversion Cstar.center |Cstar.a|⁻¹ p) := by
  set O := Cstar.center
  set dx := p 0 - O 0
  set dy := p 1 - O 1
  set rsq := dx ^ 2 + dy ^ 2
  have hdist : dist p O ^ 2 = rsq := by
    dsimp [rsq, dx, dy]; rw [dist_eq_norm, fin2_norm_sq']; simp
  have hrsq : rsq ≠ 0 := hdist ▸ pow_ne_zero 2 (dist_ne_zero.mpr hp)
  have hO0 : O 0 = -(Cstar.b / Cstar.a) := center_apply_zero Cstar
  have hO1 : O 1 = -(Cstar.c / Cstar.a) := center_apply_one Cstar
  have hp0 : p 0 = O 0 + dx := by dsimp [dx]; ring
  have hp1 : p 1 = O 1 + dy := by dsimp [dy]; ring
  set lam := (|Cstar.a|⁻¹ / dist p O) ^ 2
  have hlam : lam = (Cstar.a ^ 2 * rsq)⁻¹ := by
    dsimp [lam]; rw [div_pow, hdist, inv_pow, sq_abs]; field_simp [ha, hrsq]
  have hp'0 : (inversion O |Cstar.a|⁻¹ p) 0 = O 0 + dx / (Cstar.a ^ 2 * rsq) := by
    rw [inversion_def]
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    rw [show (|Cstar.a|⁻¹ / dist p O) ^ 2 = lam from rfl, hlam]
    dsimp only [dx]; ring
  have hp'1 : (inversion O |Cstar.a|⁻¹ p) 1 = O 1 + dy / (Cstar.a ^ 2 * rsq) := by
    rw [inversion_def]
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    rw [show (|Cstar.a|⁻¹ / dist p O) ^ 2 = lam from rfl, hlam]
    dsimp only [dy]; ring
  have hC_eval : C.eval (inversion O |Cstar.a|⁻¹ p) =
      C.eval O + (2 * ((C.a * O 0 + C.b) * dx + (C.a * O 1 + C.c) * dy)) /
        (Cstar.a ^ 2 * rsq) + C.a / (Cstar.a ^ 4 * rsq) := by
    rw [eval_def, eval_def, fin2_norm_sq', fin2_norm_sq', hp'0, hp'1]
    have hrsq_def : dx ^ 2 + dy ^ 2 = rsq := rfl
    field_simp [ha, hrsq]
    linear_combination C.a * hrsq_def
  have h_s : 2 * (1 - 2 * inversiveInvariant C Cstar) = C.a / Cstar.a - Cstar.a * C.eval O := by
    have h1 := invertIn_a Cstar C
    have h2 := invertIn_a_eq_of_ne_zero ha C
    change _ = C.a / Cstar.a - Cstar.a * C.eval Cstar.center
    have h3 : 2 * (1 - 2 * inversiveInvariant C Cstar) * Cstar.a - C.a =
        -Cstar.a ^ 2 * C.eval Cstar.center := h1.symm.trans h2
    field_simp [ha]
    linear_combination h3
  have hCO : C.eval O = -((invertIn Cstar C).a / Cstar.a ^ 2) := by
    rw [show O = Cstar.center from rfl, invertIn_a_eq_of_ne_zero ha]; field_simp [ha]
  have hCb : (invertIn Cstar C).a * O 0 + (invertIn Cstar C).b = -(C.a * O 0 + C.b) := by
    rw [show O = Cstar.center from rfl, invertIn_a_eq_of_ne_zero ha, invertIn_b, h_s,
      show Cstar.center 0 = O 0 from rfl, hO0]
    field_simp [ha]
    ring
  have hCc : (invertIn Cstar C).a * O 1 + (invertIn Cstar C).c = -(C.a * O 1 + C.c) := by
    rw [show O = Cstar.center from rfl, invertIn_a_eq_of_ne_zero ha, invertIn_c, h_s,
      show Cstar.center 1 = O 1 from rfl, hO1]
    field_simp [ha]
    ring
  have hCstar_eval : Cstar.eval O = -Cstar.a⁻¹ := by
    rw [eval_eq_curvature_mul_power ha, Sphere.power, toSphere_def]
    simp only [show O = Cstar.center from rfl, dist_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, inv_pow, sq_abs]
    field_simp [ha]
  have hCd : (invertIn Cstar C).eval O = -(C.a / Cstar.a ^ 2) := by
    rw [eval_invertIn, h_s, hCstar_eval]
    field_simp [ha]
    ring
  have hLHS : (invertIn Cstar C).eval p =
      (invertIn Cstar C).eval O +
        2 * (((invertIn Cstar C).a * O 0 + (invertIn Cstar C).b) * dx +
          ((invertIn Cstar C).a * O 1 + (invertIn Cstar C).c) * dy) +
        (invertIn Cstar C).a * rsq := by
    rw [eval_def, eval_def, fin2_norm_sq', fin2_norm_sq', hp0, hp1]
    dsimp only [rsq]
    ring
  rw [hLHS, hCd, hCb, hCc, hC_eval, hdist, hCO]
  field_simp [ha, hrsq]
  ring

/-- Bridge between algebraic `invertIn Cstar` and Mathlib's `EuclideanGeometry.inversion` off the
inversion center. -/
theorem mem_invertIn_iff_inversion {Cstar : OrientedCircle} (ha : Cstar.a ≠ 0)
    (C : OrientedCircle) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ Cstar.center) :
    p ∈ invertIn Cstar C ↔ inversion Cstar.center |Cstar.a|⁻¹ p ∈ C := by
  have hne : -(Cstar.a ^ 2 * dist p Cstar.center ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (dist_ne_zero.mpr hp)))
  rw [mem_iff_eval_eq_zero, eval_invertIn_eq_inversion ha C hp, mul_eq_zero, or_iff_right hne,
    mem_iff_eval_eq_zero]

/-- Bridge between algebraic `invertIn Cstar` for a line (`Cstar.a = 0`) and Mathlib's
`EuclideanGeometry.reflection` in the affine line `Cstar.toLine`. -/
theorem eval_invertIn_eq_reflection {Cstar : OrientedCircle} (ha : Cstar.a = 0)
    (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    let hne := Cstar.toLine_nonempty_and_finrank_one ha
    have : Nonempty Cstar.toLine := hne.1.to_subtype
    (invertIn Cstar C).eval p = -(C.eval (reflection Cstar.toLine p)) := by
  have hne := Cstar.toLine_nonempty_and_finrank_one ha
  have : Nonempty Cstar.toLine := hne.1.to_subtype
  have hns : Cstar.b ^ 2 + Cstar.c ^ 2 = 1 := by
    have := Cstar.norm_eq; rw [ha, zero_mul, sub_zero] at this; exact this
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Cstar.b, Cstar.c]
  let q : EuclideanSpace ℝ (Fin 2) := p - (Cstar.eval p / 2) • n
  let v₀ : EuclideanSpace ℝ (Fin 2) := (Cstar.eval p / 2) • n
  have hp_eq : v₀ +ᵥ q = p := by
    rw [vadd_eq_add]; dsimp [v₀, q]; abel
  have hq_mem : q ∈ Cstar.toLine := by
    rw [mem_toLine_iff]
    simp only [q, n, eval_def, ha, zero_mul, zero_add, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(2 * (Cstar.b * p 0 + Cstar.c * p 1) + Cstar.d) * hns
  have hv_orth : v₀ ∈ Cstar.toLine.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨p₀, hp₀⟩ := hne.1
    have hp₀' : 2 * (Cstar.b * p₀ 0 + Cstar.c * p₀ 1) + Cstar.d = 0 :=
      mem_toLine_iff.mp hp₀
    have hv' : v +ᵥ p₀ ∈ Cstar.toLine := AffineSubspace.vadd_mem_of_mem_direction hv hp₀
    rw [mem_toLine_iff] at hv'
    simp only [vadd_eq_add, PiLp.add_apply] at hv'
    have hdot : Cstar.b * v 0 + Cstar.c * v 1 = 0 := by linarith
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, v₀, n,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (Cstar.eval p / 2) * hdot
  have hrefl : reflection Cstar.toLine p = p - Cstar.eval p • n := by
    calc reflection Cstar.toLine p
        = reflection Cstar.toLine (v₀ +ᵥ q) := by rw [hp_eq]
      _ = -v₀ +ᵥ q := reflection_orthogonal_vadd hq_mem hv_orth
      _ = p - Cstar.eval p • n := by
        rw [vadd_eq_add]; ext i; fin_cases i <;> simp [v₀, q, n] <;> ring
  dsimp only
  rw [hrefl, eval_invertIn, eval_def, eval_def, eval_def, ha, zero_mul, zero_add,
    inversiveInvariant_def, ha]
  simp only [fin2_norm_sq', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, n,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  set s := 2 * (Cstar.b * p 0 + Cstar.c * p 1) + Cstar.d
  have hs : C.a * ((p 0 - s * Cstar.b) ^ 2 + (p 1 - s * Cstar.c) ^ 2) +
      2 * (C.b * (p 0 - s * Cstar.b) + C.c * (p 1 - s * Cstar.c)) + C.d =
      C.a * (p 0 ^ 2 + p 1 ^ 2) +
        (C.a * s - 2 * (C.a * (Cstar.b * p 0 + Cstar.c * p 1) +
          C.b * Cstar.b + C.c * Cstar.c)) * s +
        2 * (C.b * p 0 + C.c * p 1) + C.d +
        C.a * s ^ 2 * (Cstar.b ^ 2 + Cstar.c ^ 2 - 1) := by ring
  rw [hs, hns, sub_self, mul_zero, add_zero]
  ring

/-- Bridge between algebraic `invertIn Cstar` for a line (`Cstar.a = 0`) and Euclidean reflection
in `Cstar.toLine`. -/
theorem mem_invertIn_iff_reflection {Cstar : OrientedCircle} (ha : Cstar.a = 0)
    (C : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    let hne := Cstar.toLine_nonempty_and_finrank_one ha
    have : Nonempty Cstar.toLine := hne.1.to_subtype
    p ∈ invertIn Cstar C ↔ reflection Cstar.toLine p ∈ C := by
  dsimp only
  rw [mem_iff_eval_eq_zero, eval_invertIn_eq_reflection ha C p, neg_eq_zero,
    mem_iff_eval_eq_zero]

/-- Inverting `unitCircle` in the circle centered at `(1, 0)` of radius `1` yields the vertical line
`x = 1/2`. -/
theorem witness_inversion_to_line :
    let Cstar := ofCenterCurvature (WithLp.toLp 2 ![1, 0]) 1 (by norm_num)
    (invertIn Cstar unitCircle).a = 0 ∧
      WithLp.toLp 2 ![1 / 2, 0] ∈ invertIn Cstar unitCircle := by
  intro Cstar
  refine ⟨?_, ?_⟩
  · rw [invertIn_a_eq_zero_iff (by simp [Cstar])]
    rw [mem_iff_eval_eq_zero, eval_def, fin2_norm_sq']
    simp [Cstar]
  · rw [mem_invertIn_iff_inversion (by simp [Cstar])]
    · have hinv : inversion Cstar.center |Cstar.a|⁻¹ (WithLp.toLp 2 ![1 / 2, 0]) =
          WithLp.toLp 2 ![-1, 0] := by
        have hcen : Cstar.center = WithLp.toLp 2 ![1, 0] := ofCenterCurvature_center _ _
        have ha : |Cstar.a|⁻¹ = 1 := by simp [Cstar]
        rw [hcen, ha, inversion_def]
        dsimp only
        have hdist : dist (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 ![1, 0]) = 1 / 2 := by
          rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_eq_norm, fin2_norm_sq']
          simp; norm_num
        rw [hdist]
        ext i; fin_cases i <;> simp; norm_num
      rw [hinv, mem_iff_eval_eq_zero, eval_def, fin2_norm_sq']
      simp
    · intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [Cstar] at h0

end CircleInversion

end OrientedCircle

end EuclideanGeometry
