module

public import PaperLib.Geometry.Euclidean.OrientedCircle.CurvatureElement
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Inversive Invariant, Causal Separation, and Realizability

The inversive invariant `Q(C₁, C₂)` of two `EuclideanGeometry.OrientedCircle`s, its Minkowski
pairing identity, geometric metric/line/angle characterizations, Coxeter's inversive distance for
disjoint circles, and necessary-and-sufficient realizability conditions:

* **Inversive invariant**: `EuclideanGeometry.inversiveInvariant` (`Q(C₁, C₂)`), symmetry,
  reversal law `Q(-C₁, C₂) = 1 - Q(C₁, C₂)`, and Minkowski inner product identity
  `1 - 2 Q(C₁, C₂) = TauCeti.lorentzForm C₁.toLorentz.1 C₂.toLorentz.1`.
* **Geometric formulas and causal separation**: nonzero-curvature center-distance formula `(a)`,
  line-circle signed-distance formula `(b)`, same-base tangent-angle formula `(c)`, disjointness
  when `Q ∉ [0, 1]` with Coxeter inversive distance `cosh δ = |1 - 2 Q|`, intersection when
  `0 < Q < 1`, and realizability inequality `EuclideanGeometry.radAxisNormSq` (`H₁₂ ≥ 0`).

## Main declarations

* `EuclideanGeometry.inversiveInvariant`, `EuclideanGeometry.one_sub_two_mul_inversiveInvariant`,
  `EuclideanGeometry.inversiveInvariant_comm`, `EuclideanGeometry.inversiveInvariant_self`,
  `EuclideanGeometry.inversiveInvariant_neg_left`,
  `EuclideanGeometry.inversiveInvariant_neg_right`.
* `EuclideanGeometry.inversiveInvariant_of_curvature_ne_zero`,
  `EuclideanGeometry.inversiveInvariant_of_curvature_eq_zero_left`,
  `EuclideanGeometry.inversiveInvariant_toOrientedCircle_of_same_base`,
  `EuclideanGeometry.inversiveInvariant_eq_sin_sq_half_of_same_base`,
  `EuclideanGeometry.sin_sq_angle_sub_eq_of_same_base`.
* `EuclideanGeometry.cosh_arcosh_inversiveInvariant_of_disjoint`,
  `EuclideanGeometry.disjoint_of_inversiveInvariant_notMem_Icc`,
  `EuclideanGeometry.exists_mem_of_inversiveInvariant_mem_Ioo`.
* `EuclideanGeometry.radAxisNormSq`, `EuclideanGeometry.radAxisNormSq_nonneg`,
  `EuclideanGeometry.radAxisNormSq_eq_zero_iff`,
  `EuclideanGeometry.exists_orientedCircle_pair_of_ineq`.
* `EuclideanGeometry.witness_orthogonal_unitCircle_xAxis`,
  `EuclideanGeometry.witness_disjoint_circles`.

## References

* Alexey Kurnosenko, *Apollonius problem in terms of oriented circles*, arXiv:2601.05795 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

section InversiveInvariant

private lemma fin3_inner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

private lemma fin2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Inversive invariant `Q(C₁, C₂) = (2 + a₁ d₂ + a₂ d₁ - 2(b₁ b₂ + c₁ c₂)) / 4` of a pair of
oriented circles. -/
def inversiveInvariant (C₁ C₂ : OrientedCircle) : ℝ :=
  (2 + C₁.a * C₂.d + C₂.a * C₁.d - 2 * (C₁.b * C₂.b + C₁.c * C₂.c)) / 4

theorem inversiveInvariant_def (C₁ C₂ : OrientedCircle) :
    inversiveInvariant C₁ C₂ =
      (2 + C₁.a * C₂.d + C₂.a * C₁.d - 2 * (C₁.b * C₂.b + C₁.c * C₂.c)) / 4 := by rfl

/-- Minkowski pairing identity: `1 - 2 Q(C₁, C₂) = TauCeti.lorentzForm C₁.toLorentz C₂.toLorentz`.
-/
@[simp]
theorem one_sub_two_mul_inversiveInvariant (C₁ C₂ : OrientedCircle) :
    1 - 2 * inversiveInvariant C₁ C₂ =
      TauCeti.lorentzForm C₁.toLorentz.val C₂.toLorentz.val := by
  rw [inversiveInvariant_def, TauCeti.lorentzForm_apply, fin3_inner_eq,
    OrientedCircle.toLorentz_fst, OrientedCircle.toLorentz_fst,
    OrientedCircle.toLorentz_snd_zero, OrientedCircle.toLorentz_snd_zero,
    OrientedCircle.toLorentz_snd_one, OrientedCircle.toLorentz_snd_one,
    OrientedCircle.toLorentz_snd_two, OrientedCircle.toLorentz_snd_two]
  ring

theorem inversiveInvariant_comm (C₁ C₂ : OrientedCircle) :
    inversiveInvariant C₁ C₂ = inversiveInvariant C₂ C₁ := by
  rw [inversiveInvariant_def, inversiveInvariant_def]; ring

@[simp]
theorem inversiveInvariant_self (C : OrientedCircle) : inversiveInvariant C C = 0 := by
  have hn := C.norm_eq
  rw [inversiveInvariant_def]
  linear_combination -hn / 2

@[simp]
theorem inversiveInvariant_neg_left (C₁ C₂ : OrientedCircle) :
    inversiveInvariant (-C₁) C₂ = 1 - inversiveInvariant C₁ C₂ := by
  rw [inversiveInvariant_def, inversiveInvariant_def, OrientedCircle.neg_a, OrientedCircle.neg_b,
    OrientedCircle.neg_c, OrientedCircle.neg_d]
  ring

@[simp]
theorem inversiveInvariant_neg_right (C₁ C₂ : OrientedCircle) :
    inversiveInvariant C₁ (-C₂) = 1 - inversiveInvariant C₁ C₂ := by
  rw [inversiveInvariant_comm, inversiveInvariant_neg_left, inversiveInvariant_comm]

theorem inversiveInvariant_neg_neg (C₁ C₂ : OrientedCircle) :
    inversiveInvariant (-C₁) (-C₂) = inversiveInvariant C₁ C₂ := by simp

theorem inversiveInvariant_self_neg (C : OrientedCircle) : inversiveInvariant C (-C) = 1 := by
  simp

/-- Metric formula `(a)` for `Q(C₁, C₂)` when both curvatures are nonzero. -/
theorem inversiveInvariant_of_curvature_ne_zero {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) :
    inversiveInvariant C₁ C₂ =
      ((C₁.a * C₂.a * dist C₁.center C₂.center) ^ 2 - (C₂.a - C₁.a) ^ 2) /
        (4 * C₁.a * C₂.a) := by
  have hn₁ := C₁.norm_eq
  have hn₂ := C₂.norm_eq
  have hdist : dist C₁.center C₂.center ^ 2 =
      (-(C₁.b / C₁.a) - -(C₂.b / C₂.a)) ^ 2 + (-(C₁.c / C₁.a) - -(C₂.c / C₂.a)) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [inversiveInvariant_def, mul_pow, hdist]
  field_simp [ha₁, ha₂]
  linear_combination -C₂.a ^ 2 * hn₁ - C₁.a ^ 2 * hn₂

/-- Line-circle distance formula `(b)` for `Q(C₁, C₂)` when `C₁.a = 0` and `C₂.a ≠ 0`. -/
theorem inversiveInvariant_of_curvature_eq_zero_left {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a ≠ 0) :
    inversiveInvariant C₁ C₂ = (1 + C₂.a * C₁.signedDist C₂.center) / 2 := by
  rw [inversiveInvariant_def, C₁.signedDist_of_eq_zero ha₁, OrientedCircle.eval_def,
    OrientedCircle.center_apply_zero, OrientedCircle.center_apply_one, ha₁]
  field_simp [ha₂]
  ring

/-- Angle formula `(c)` when two curvature elements share a base point `γ₁.base = γ₂.base`. -/
theorem inversiveInvariant_toOrientedCircle_of_same_base {γ₁ γ₂ : CurvatureElement}
    (hbase : γ₁.base = γ₂.base) :
    1 - 2 * inversiveInvariant γ₁.toOrientedCircle γ₂.toOrientedCircle =
      Real.cos (γ₂.angle - γ₁.angle) := by
  rw [inversiveInvariant_def, CurvatureElement.toOrientedCircle_a,
    CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
    CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
    CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d,
    CurvatureElement.toOrientedCircle_d, hbase, Real.cos_sub]
  ring

/-- Half-angle sine-squared formula `Q = sin²((τ₂ - τ₁) / 2)` at a shared point. -/
theorem inversiveInvariant_eq_sin_sq_half_of_same_base {γ₁ γ₂ : CurvatureElement}
    (hbase : γ₁.base = γ₂.base) :
    inversiveInvariant γ₁.toOrientedCircle γ₂.toOrientedCircle =
      Real.sin ((γ₂.angle - γ₁.angle) / 2) ^ 2 := by
  have hcos := inversiveInvariant_toOrientedCircle_of_same_base hbase
  have hsub := Real.cos_two_mul ((γ₂.angle - γ₁.angle) / 2)
  rw [show 2 * ((γ₂.angle - γ₁.angle) / 2) = γ₂.angle - γ₁.angle by ring] at hsub
  have htrig := Real.sin_sq_add_cos_sq ((γ₂.angle - γ₁.angle) / 2)
  linarith

/-- Angle sine-squared formula `sin²(τ₂ - τ₁) = 4 Q (1 - Q)` at a shared point. -/
theorem sin_sq_angle_sub_eq_of_same_base {γ₁ γ₂ : CurvatureElement} (hbase : γ₁.base = γ₂.base) :
    Real.sin (γ₂.angle - γ₁.angle) ^ 2 =
      4 * inversiveInvariant γ₁.toOrientedCircle γ₂.toOrientedCircle *
        (1 - inversiveInvariant γ₁.toOrientedCircle γ₂.toOrientedCircle) := by
  have hcos := inversiveInvariant_toOrientedCircle_of_same_base hbase
  have hcos_sq : Real.cos (γ₂.angle - γ₁.angle) ^ 2 =
      (1 - 2 * inversiveInvariant γ₁.toOrientedCircle γ₂.toOrientedCircle) ^ 2 := by
    rw [hcos]
  have htrig := Real.sin_sq_add_cos_sq (γ₂.angle - γ₁.angle)
  linarith

/-- For two oriented lines (`a₁ = a₂ = 0`), `2 Q = 1 - (b₁ b₂ + c₁ c₂)`. -/
theorem two_mul_inversiveInvariant_of_lines {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) :
    2 * inversiveInvariant C₁ C₂ = 1 - (C₁.b * C₂.b + C₁.c * C₂.c) := by
  rw [inversiveInvariant_def, ha₁, ha₂]; ring

@[simp]
theorem inversiveInvariant_ofLinePointAngle (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (τ₁ τ₂ : ℝ) :
    inversiveInvariant (OrientedCircle.ofLinePointAngle p₁ τ₁)
      (OrientedCircle.ofLinePointAngle p₂ τ₂) = (1 - Real.cos (τ₂ - τ₁)) / 2 := by
  rw [inversiveInvariant_def]
  simp only [OrientedCircle.ofLinePointAngle_a, OrientedCircle.ofLinePointAngle_b,
    OrientedCircle.ofLinePointAngle_c, OrientedCircle.ofLinePointAngle_d, zero_mul, add_zero]
  rw [Real.cos_sub]
  ring

/-- When `Q(C₁, C₂) < 0` or `1 < Q(C₁, C₂)`, the inversive invariant satisfies
`|1 - 2 Q(C₁, C₂)| > 1` and equals `cosh δ` for Coxeter's inversive distance
`δ = Real.arcosh |1 - 2 Q(C₁, C₂)|`. -/
theorem cosh_arcosh_inversiveInvariant_of_disjoint {C₁ C₂ : OrientedCircle}
    (hQ : inversiveInvariant C₁ C₂ < 0 ∨ 1 < inversiveInvariant C₁ C₂) :
    1 < |1 - 2 * inversiveInvariant C₁ C₂| ∧
      Real.cosh (Real.arcosh |1 - 2 * inversiveInvariant C₁ C₂|) =
        |1 - 2 * inversiveInvariant C₁ C₂| := by
  have hgt : 1 < |1 - 2 * inversiveInvariant C₁ C₂| := by
    rw [lt_abs]
    rcases hQ with h | h
    · left; linarith
    · right; linarith
  exact ⟨hgt, Real.cosh_arcosh hgt.le⟩

/-- When `Q(C₁, C₂) < 0` or `1 < Q(C₁, C₂)`, `C₁` and `C₂` have disjoint point sets. -/
theorem disjoint_of_inversiveInvariant_notMem_Icc {C₁ C₂ : OrientedCircle}
    (hQ : inversiveInvariant C₁ C₂ < 0 ∨ 1 < inversiveInvariant C₁ C₂) :
    Disjoint (C₁ : Set (EuclideanSpace ℝ (Fin 2))) C₂ := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [OrientedCircle.mem_coe_iff, OrientedCircle.mem_iff_eval_eq_zero] at hp₁ hp₂
  have h1 := C₁.one_add_mul_eval_eq p
  have h2 := C₂.one_add_mul_eval_eq p
  rw [hp₁, mul_zero, add_zero] at h1
  rw [hp₂, mul_zero, add_zero] at h2
  set x₁ := C₁.a * p 0 + C₁.b
  set y₁ := C₁.a * p 1 + C₁.c
  set x₂ := C₂.a * p 0 + C₂.b
  set y₂ := C₂.a * p 1 + C₂.c
  have hnorm₁ : x₁ ^ 2 + y₁ ^ 2 = 1 := h1.symm
  have hnorm₂ : x₂ ^ 2 + y₂ ^ 2 = 1 := h2.symm
  have hdot : x₁ * x₂ + y₁ * y₂ = 1 - 2 * inversiveInvariant C₁ C₂ := by
    rw [inversiveInvariant_def]
    have hpnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := fin2_norm_sq p
    rw [OrientedCircle.eval_def, hpnorm] at hp₁ hp₂
    linear_combination (C₂.a * hp₁ + C₁.a * hp₂) / 2
  have hcs : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  rw [hnorm₁, hnorm₂, mul_one, hdot] at hcs
  rcases hQ with h | h <;> nlinarith

private lemma exists_mem_of_inversiveInvariant_mem_Ioo_line_circle {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a ≠ 0) (hlo : 0 < inversiveInvariant C₁ C₂)
    (hhi : inversiveInvariant C₁ C₂ < 1) :
    ∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ := by
  have hQ := inversiveInvariant_of_curvature_eq_zero_left ha₁ ha₂
  have hD : |C₁.signedDist C₂.center| < |C₂.a|⁻¹ := by
    have h1 : 0 < 1 + C₂.a * C₁.signedDist C₂.center := by linarith
    have h2 : C₂.a * C₁.signedDist C₂.center < 1 := by linarith
    have hprod : |C₂.a * C₁.signedDist C₂.center| < 1 := abs_lt.mpr ⟨by linarith, h2⟩
    rw [abs_mul, mul_comm] at hprod
    rw [inv_eq_one_div, lt_div_iff₀ (abs_pos.mpr ha₂)]
    exact hprod
  have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by
    have := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at this; exact this
  let s : ℝ := C₁.signedDist C₂.center
  let t : ℝ := Real.sqrt ((|C₂.a|⁻¹) ^ 2 - s ^ 2)
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![C₁.b, C₁.c]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-C₁.c, C₁.b]
  let p : EuclideanSpace ℝ (Fin 2) := C₂.center - s • n + t • u
  have hs_sq : s ^ 2 ≤ (|C₂.a|⁻¹) ^ 2 := by
    have habs : |s| ≤ |C₂.a|⁻¹ := hD.le
    nlinarith [sq_abs s, habs, abs_nonneg s, inv_nonneg.mpr (abs_nonneg C₂.a)]
  have ht_sq : t ^ 2 = (|C₂.a|⁻¹) ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hs_sq)
  refine ⟨p, ?_, ?_⟩
  · rw [OrientedCircle.mem_iff_eval_eq_zero, OrientedCircle.eval_def, ha₁, zero_mul, zero_add]
    have hs' : 2 * s = C₁.eval C₂.center := by
      dsimp only [s]; rw [C₁.signedDist_of_eq_zero ha₁]; ring
    rw [OrientedCircle.eval_def, ha₁, zero_mul, zero_add] at hs'
    simp only [p, n, u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -2 * s * hn₁ - hs'
  · rw [OrientedCircle.mem_iff_eval_eq_zero, C₂.eval_eq_curvature_mul_power ha₂,
      mul_eq_zero, or_iff_right ha₂, Sphere.power, OrientedCircle.toSphere_def, sub_eq_zero]
    dsimp only
    rw [dist_eq_norm, show p - C₂.center = -(s • n) + t • u by dsimp only [p]; abel,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [n, u, dotProduct, star_trivial, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s ^ 2 + t ^ 2) * hn₁ + ht_sq

/-- Whenever `0 < Q(C₁, C₂) < 1`, the circles `C₁` and `C₂` share at least one point (and two
distinct points whenever at least one of `C₁, C₂` has nonzero curvature). -/
theorem exists_mem_of_inversiveInvariant_mem_Ioo {C₁ C₂ : OrientedCircle}
    (hlo : 0 < inversiveInvariant C₁ C₂) (hhi : inversiveInvariant C₁ C₂ < 1) :
    ∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ := by
  by_cases ha₁ : C₁.a = 0
  · by_cases ha₂ : C₂.a = 0
    · have hdet : C₁.b * C₂.c - C₁.c * C₂.b ≠ 0 := by
        intro h0
        have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by
          have := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at this; exact this
        have hn₂ : C₂.b ^ 2 + C₂.c ^ 2 = 1 := by
          have := C₂.norm_eq; rw [ha₂, zero_mul, sub_zero] at this; exact this
        have hdot := two_mul_inversiveInvariant_of_lines ha₁ ha₂
        have hsq : (C₁.b * C₂.b + C₁.c * C₂.c) ^ 2 = 1 := by
          linear_combination (C₂.b ^ 2 + C₂.c ^ 2) * hn₁ + hn₂ -
            (C₁.b * C₂.c - C₁.c * C₂.b) * h0
        nlinarith [sq_nonneg (C₁.b * C₂.b + C₁.c * C₂.c - 1)]
      let det := C₁.b * C₂.c - C₁.c * C₂.b
      let p : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![(-(C₁.d * C₂.c - C₁.c * C₂.d) / (2 * det)),
          (-(C₁.b * C₂.d - C₁.d * C₂.b) / (2 * det))]
      refine ⟨p, ?_, ?_⟩
      · rw [OrientedCircle.mem_iff_eval_eq_zero, OrientedCircle.eval_def, ha₁, zero_mul, zero_add]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [det, hdet]; ring
      · rw [OrientedCircle.mem_iff_eval_eq_zero, OrientedCircle.eval_def, ha₂, zero_mul, zero_add]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [det, hdet]; ring
    · exact exists_mem_of_inversiveInvariant_mem_Ioo_line_circle ha₁ ha₂ hlo hhi
  · by_cases ha₂ : C₂.a = 0
    · rw [inversiveInvariant_comm] at hlo hhi
      obtain ⟨p, hp₂, hp₁⟩ := exists_mem_of_inversiveInvariant_mem_Ioo_line_circle ha₂ ha₁ hlo hhi
      exact ⟨p, hp₁, hp₂⟩
    · have hQ := inversiveInvariant_of_curvature_ne_zero ha₁ ha₂
      have hdist_hi : dist C₁.center C₂.center < |C₁.a|⁻¹ + |C₂.a|⁻¹ := by
        have h1 : (C₁.a * C₂.a * dist C₁.center C₂.center) ^ 2 < (|C₁.a| + |C₂.a|) ^ 2 := by
          have heq : (C₁.a * C₂.a * dist C₁.center C₂.center) ^ 2 =
              (C₂.a - C₁.a) ^ 2 + 4 * C₁.a * C₂.a * inversiveInvariant C₁ C₂ := by
            rw [hQ]; field_simp [ha₁, ha₂]; ring
          rw [heq]
          rcases le_or_gt 0 (C₁.a * C₂.a) with hnn | hneg
          · have h_abs : |C₁.a| * |C₂.a| = C₁.a * C₂.a := by
              rw [← abs_mul, abs_of_nonneg hnn]
            nlinarith [add_sq |C₁.a| |C₂.a|, sq_abs C₁.a, sq_abs C₂.a, h_abs,
              mul_pos (by positivity : 0 < 4 * (C₁.a * C₂.a)) (sub_pos.mpr hhi)]
          · have h_abs : |C₁.a| * |C₂.a| = -(C₁.a * C₂.a) := by
              rw [← abs_mul, abs_of_neg hneg]
            nlinarith [add_sq |C₁.a| |C₂.a|, sq_abs C₁.a, sq_abs C₂.a, h_abs,
              mul_neg_of_neg_of_pos hneg hlo]
        have h1' : (|C₁.a * C₂.a| * dist C₁.center C₂.center) ^ 2 < (|C₁.a| + |C₂.a|) ^ 2 := by
          rw [mul_pow, sq_abs, ← mul_pow]; exact h1
        have h2 : |C₁.a * C₂.a| * dist C₁.center C₂.center < |C₁.a| + |C₂.a| := by
          nlinarith [abs_nonneg C₁.a, abs_nonneg C₂.a,
            dist_nonneg (x := C₁.center) (y := C₂.center)]
        rw [abs_mul] at h2
        calc dist C₁.center C₂.center
            = (|C₁.a| * |C₂.a|)⁻¹ * (|C₁.a| * |C₂.a| * dist C₁.center C₂.center) := by
              field_simp [abs_ne_zero.mpr ha₁, abs_ne_zero.mpr ha₂]
          _ < (|C₁.a| * |C₂.a|)⁻¹ * (|C₁.a| + |C₂.a|) :=
              mul_lt_mul_of_pos_left h2 (inv_pos.mpr (mul_pos (abs_pos.mpr ha₁) (abs_pos.mpr ha₂)))
          _ = |C₁.a|⁻¹ + |C₂.a|⁻¹ := by
              field_simp [abs_ne_zero.mpr ha₁, abs_ne_zero.mpr ha₂]; ring
      have hdist_lo : abs (|C₁.a|⁻¹ - |C₂.a|⁻¹) < dist C₁.center C₂.center := by
        have h1 : (|C₁.a| - |C₂.a|) ^ 2 < (C₁.a * C₂.a * dist C₁.center C₂.center) ^ 2 := by
          have heq : (C₁.a * C₂.a * dist C₁.center C₂.center) ^ 2 =
              (C₂.a - C₁.a) ^ 2 + 4 * C₁.a * C₂.a * inversiveInvariant C₁ C₂ := by
            rw [hQ]; field_simp [ha₁, ha₂]; ring
          rw [heq]
          rcases le_or_gt 0 (C₁.a * C₂.a) with hnn | hneg
          · have h_abs : |C₁.a| * |C₂.a| = C₁.a * C₂.a := by
              rw [← abs_mul, abs_of_nonneg hnn]
            nlinarith [sub_sq |C₁.a| |C₂.a|, sq_abs C₁.a, sq_abs C₂.a, h_abs,
              mul_pos (by positivity : 0 < 4 * (C₁.a * C₂.a)) hlo]
          · have h_abs : |C₁.a| * |C₂.a| = -(C₁.a * C₂.a) := by
              rw [← abs_mul, abs_of_neg hneg]
            nlinarith [sub_sq |C₁.a| |C₂.a|, sq_abs C₁.a, sq_abs C₂.a, h_abs,
              mul_neg_of_neg_of_pos hneg (sub_pos.mpr hhi)]
        have h1' : abs (|C₁.a| - |C₂.a|) ^ 2 <
            (|C₁.a| * |C₂.a| * dist C₁.center C₂.center) ^ 2 := by
          rw [sq_abs, mul_pow, mul_pow, sq_abs C₁.a, sq_abs C₂.a, ← mul_pow, ← mul_pow]; exact h1
        have h2 : abs (|C₁.a| - |C₂.a|) < |C₁.a| * |C₂.a| * dist C₁.center C₂.center := by
          nlinarith [abs_nonneg (|C₁.a| - |C₂.a|), mul_nonneg (mul_nonneg (abs_nonneg C₁.a)
            (abs_nonneg C₂.a)) (dist_nonneg (x := C₁.center) (y := C₂.center))]
        have hinv : abs (|C₁.a|⁻¹ - |C₂.a|⁻¹) = abs (|C₁.a| - |C₂.a|) / (|C₁.a| * |C₂.a|) := by
          rw [inv_sub_inv (abs_ne_zero.mpr ha₁) (abs_ne_zero.mpr ha₂), abs_div,
            abs_mul, abs_abs, abs_abs, abs_sub_comm]
        rw [hinv, div_lt_iff₀ (mul_pos (abs_pos.mpr ha₁) (abs_pos.mpr ha₂))]
        linarith
      have hr₁ : 0 ≤ C₁.toSphere.radius := by rw [OrientedCircle.toSphere_def]; positivity
      have hr₂ : 0 ≤ C₂.toSphere.radius := by rw [OrientedCircle.toSphere_def]; positivity
      have hdist_lo' : |C₁.toSphere.radius - C₂.toSphere.radius| <
          dist C₁.toSphere.center C₂.toSphere.center := by
        simpa [OrientedCircle.toSphere_def] using hdist_lo
      have hdist_hi' : dist C₁.toSphere.center C₂.toSphere.center <
          C₁.toSphere.radius + C₂.toSphere.radius := by
        simpa [OrientedCircle.toSphere_def] using hdist_hi
      obtain ⟨p, -, -, hp₁, hp₂, -, -⟩ := Sphere.exists_ne_mem_of_dist_center_lt
        (EuclideanSpace ℝ (Fin 2)) (s₁ := C₁.toSphere) (s₂ := C₂.toSphere)
        hr₁ hr₂ hdist_lo' hdist_hi'
      have hp₁' : p ∈ (C₁.toSphere : Set (EuclideanSpace ℝ (Fin 2))) := hp₁
      have hp₂' : p ∈ (C₂.toSphere : Set (EuclideanSpace ℝ (Fin 2))) := hp₂
      rw [← OrientedCircle.coe_eq_toSphere_of_ne_zero ha₁] at hp₁'
      rw [← OrientedCircle.coe_eq_toSphere_of_ne_zero ha₂] at hp₂'
      exact ⟨p, hp₁', hp₂'⟩

/-- Squared Euclidean norm of the unnormalized radical axis `(k₁² + k₂² - 2k₁k₂(1 - 2Q₁₂))`
for two oriented circles. -/
def radAxisNormSq (C₁ C₂ : OrientedCircle) : ℝ :=
  C₁.a ^ 2 + C₂.a ^ 2 - 2 * C₁.a * C₂.a * (1 - 2 * inversiveInvariant C₁ C₂)

theorem radAxisNormSq_def (C₁ C₂ : OrientedCircle) :
    radAxisNormSq C₁ C₂ =
      C₁.a ^ 2 + C₂.a ^ 2 - 2 * C₁.a * C₂.a * (1 - 2 * inversiveInvariant C₁ C₂) := by rfl

/-- Necessary existence inequality `k₁² + k₂² - 2k₁k₂(1 - 2Q₁₂) ≥ 0` for any pair of oriented
circles. -/
theorem radAxisNormSq_nonneg (C₁ C₂ : OrientedCircle) : 0 ≤ radAxisNormSq C₁ C₂ := by
  have hn₁ := C₁.norm_eq; have hn₂ := C₂.norm_eq
  rw [radAxisNormSq_def, inversiveInvariant_def]
  have hid : C₁.a ^ 2 + C₂.a ^ 2 - 2 * C₁.a * C₂.a *
      (1 - 2 * ((2 + C₁.a * C₂.d + C₂.a * C₁.d - 2 * (C₁.b * C₂.b + C₁.c * C₂.c)) / 4)) =
      (C₁.a * C₂.b - C₂.a * C₁.b) ^ 2 + (C₁.a * C₂.c - C₂.a * C₁.c) ^ 2 := by
    linear_combination -C₂.a ^ 2 * hn₁ - C₁.a ^ 2 * hn₂
  rw [hid]
  positivity

/-- Equality `radAxisNormSq C₁ C₂ = 0` holds iff both are lines or both are concentric circles
(the configurations without a radical axis). -/
theorem radAxisNormSq_eq_zero_iff (C₁ C₂ : OrientedCircle) :
    radAxisNormSq C₁ C₂ = 0 ↔
      (C₁.a = 0 ∧ C₂.a = 0) ∨ (C₁.a ≠ 0 ∧ C₂.a ≠ 0 ∧ C₁.center = C₂.center) := by
  have hn₁ := C₁.norm_eq; have hn₂ := C₂.norm_eq
  have hid : radAxisNormSq C₁ C₂ =
      (C₁.a * C₂.b - C₂.a * C₁.b) ^ 2 + (C₁.a * C₂.c - C₂.a * C₁.c) ^ 2 := by
    rw [radAxisNormSq_def, inversiveInvariant_def]
    linear_combination -C₂.a ^ 2 * hn₁ - C₁.a ^ 2 * hn₂
  rw [hid]
  constructor
  · intro h0
    have h1 : C₁.a * C₂.b = C₂.a * C₁.b := by
      nlinarith [sq_nonneg (C₁.a * C₂.b - C₂.a * C₁.b), sq_nonneg (C₁.a * C₂.c - C₂.a * C₁.c)]
    have h2 : C₁.a * C₂.c = C₂.a * C₁.c := by
      nlinarith [sq_nonneg (C₁.a * C₂.b - C₂.a * C₁.b), sq_nonneg (C₁.a * C₂.c - C₂.a * C₁.c)]
    by_cases ha₁ : C₁.a = 0
    · by_cases ha₂ : C₂.a = 0
      · exact Or.inl ⟨ha₁, ha₂⟩
      · rw [ha₁, zero_mul] at h1 h2
        have hb₁ : C₁.b = 0 := (mul_eq_zero.mp h1.symm).resolve_left ha₂
        have hc₁ : C₁.c = 0 := (mul_eq_zero.mp h2.symm).resolve_left ha₂
        rw [ha₁, hb₁, hc₁] at hn₁; norm_num at hn₁
    · by_cases ha₂ : C₂.a = 0
      · rw [ha₂, zero_mul] at h1 h2
        have hb₂ : C₂.b = 0 := (mul_eq_zero.mp h1).resolve_left ha₁
        have hc₂ : C₂.c = 0 := (mul_eq_zero.mp h2).resolve_left ha₁
        rw [ha₂, hb₂, hc₂] at hn₂; norm_num at hn₂
      · refine Or.inr ⟨ha₁, ha₂, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, OrientedCircle.center_apply_zero, neg_inj]
          rw [div_eq_div_iff ha₁ ha₂]; linarith
        · simp only [Fin.mk_one, OrientedCircle.center_apply_one, neg_inj]
          rw [div_eq_div_iff ha₁ ha₂]; linarith
  · rintro (⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂, hcen⟩)
    · simp [ha₁, ha₂]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcen
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcen
      simp only [OrientedCircle.center_apply_zero,
        OrientedCircle.center_apply_one, neg_inj] at h0 h1
      have h0' : C₁.b * C₂.a = C₂.b * C₁.a := (div_eq_div_iff ha₁ ha₂).mp h0
      have h1' : C₁.c * C₂.a = C₂.c * C₁.a := (div_eq_div_iff ha₁ ha₂).mp h1
      rw [show C₁.a * C₂.b - C₂.a * C₁.b = 0 by linarith,
        show C₁.a * C₂.c - C₂.a * C₁.c = 0 by linarith]
      norm_num

/-- Sufficiency of the realizability condition: given `k₁, k₂, q : ℝ` satisfying
`k₁² + k₂² - 2k₁k₂(1 - 2q) ≥ 0` and `(k₁ = 0 ∧ k₂ = 0 → 0 ≤ q ≤ 1)`, there exist oriented
circles `C₁, C₂` with curvatures `k₁, k₂` and `inversiveInvariant C₁ C₂ = q`. -/
theorem exists_orientedCircle_pair_of_ineq {k₁ k₂ q : ℝ}
    (hineq : 0 ≤ k₁ ^ 2 + k₂ ^ 2 - 2 * k₁ * k₂ * (1 - 2 * q))
    (hline : k₁ = 0 ∧ k₂ = 0 → 0 ≤ q ∧ q ≤ 1) :
    ∃ C₁ C₂ : OrientedCircle, C₁.a = k₁ ∧ C₂.a = k₂ ∧ inversiveInvariant C₁ C₂ = q := by
  by_cases hk₁ : k₁ = 0
  · by_cases hk₂ : k₂ = 0
    · obtain ⟨hq0, hq1⟩ := hline ⟨hk₁, hk₂⟩
      let c := 1 - 2 * q
      have hc : c ^ 2 ≤ 1 := by
        have : -1 ≤ c := by linarith
        have : c ≤ 1 := by linarith
        nlinarith
      let s := Real.sqrt (1 - c ^ 2)
      have hs : s ^ 2 + c ^ 2 = 1 := by linarith [Real.sq_sqrt (sub_nonneg.mpr hc)]
      refine ⟨OrientedCircle.mkCoeffs 0 0 (-1) 0 (by norm_num),
        OrientedCircle.mkCoeffs 0 s (-c) 0 (by linarith), ?_, ?_, ?_⟩
      · simp [hk₁]
      · simp [hk₂]
      · rw [inversiveInvariant_def]; simp; linarith
    · let d₁ := (4 * q - 2) / k₂
      have hd₂_norm : (0 : ℝ) ^ 2 + 0 ^ 2 - k₂ * (-1 / k₂) = 1 := by
        field_simp [hk₂]; ring
      refine ⟨OrientedCircle.mkCoeffs 0 0 (-1) d₁ (by norm_num),
        OrientedCircle.mkCoeffs k₂ 0 0 (-1 / k₂) hd₂_norm, ?_, ?_, ?_⟩
      · simp [hk₁]
      · simp
      · rw [inversiveInvariant_def, OrientedCircle.mkCoeffs_a, OrientedCircle.mkCoeffs_b,
          OrientedCircle.mkCoeffs_c, OrientedCircle.mkCoeffs_d, OrientedCircle.mkCoeffs_a,
          OrientedCircle.mkCoeffs_b, OrientedCircle.mkCoeffs_c, OrientedCircle.mkCoeffs_d]
        dsimp [d₁]; field_simp [hk₂]; ring
  · let C₁ : OrientedCircle := OrientedCircle.mkCoeffs k₁ 0 0 (-1 / k₁)
      (by field_simp [hk₁]; ring)
    by_cases hk₂ : k₂ = 0
    · refine ⟨C₁, OrientedCircle.mkCoeffs 0 1 0 ((4 * q - 2) / k₁) (by norm_num),
        by simp [C₁], by simp [hk₂], ?_⟩
      rw [inversiveInvariant_def]; simp [C₁]; field_simp [hk₁]; ring
    · let b₂ := Real.sqrt (k₁ ^ 2 + k₂ ^ 2 - 2 * k₁ * k₂ * (1 - 2 * q)) / k₁
      let d₂ := (b₂ ^ 2 - 1) / k₂
      have hb₂_sq : k₁ ^ 2 * b₂ ^ 2 = k₁ ^ 2 + k₂ ^ 2 - 2 * k₁ * k₂ * (1 - 2 * q) := by
        dsimp [b₂]
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hk₁), Real.sq_sqrt hineq]
      have hd₂_norm : b₂ ^ 2 + 0 ^ 2 - k₂ * d₂ = 1 := by
        dsimp [d₂]; field_simp [hk₂]; ring
      refine ⟨C₁, OrientedCircle.mkCoeffs k₂ b₂ 0 d₂ hd₂_norm,
        by simp [C₁], by simp, ?_⟩
      rw [inversiveInvariant_def, OrientedCircle.mkCoeffs_a, OrientedCircle.mkCoeffs_b,
        OrientedCircle.mkCoeffs_c, OrientedCircle.mkCoeffs_d]
      dsimp only [C₁]
      rw [OrientedCircle.mkCoeffs_a, OrientedCircle.mkCoeffs_b,
        OrientedCircle.mkCoeffs_c, OrientedCircle.mkCoeffs_d]
      dsimp only [d₂]
      have h1 : k₁ * ((b₂ ^ 2 - 1) / k₂) + k₂ * (-1 / k₁) =
          (k₁ ^ 2 * b₂ ^ 2 - k₁ ^ 2 - k₂ ^ 2) / (k₁ * k₂) := by
        field_simp [hk₁, hk₂]; ring
      simp only [mul_zero, zero_mul, add_zero, sub_zero]
      rw [add_assoc, h1, hb₂_sq]
      field_simp [hk₁, hk₂]
      ring

end InversiveInvariant

section Witnesses

/-- Concrete orthogonal intersecting pair (`unitCircle` and `xAxis`, `Q = 1/2`), intersecting at
`(1, 0)` and `(-1, 0)`. -/
theorem witness_orthogonal_unitCircle_xAxis :
    inversiveInvariant OrientedCircle.unitCircle OrientedCircle.xAxis = 1 / 2 ∧
      WithLp.toLp 2 ![1, 0] ∈ OrientedCircle.unitCircle ∧
      WithLp.toLp 2 ![1, 0] ∈ OrientedCircle.xAxis := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inversiveInvariant_def]; simp; norm_num
  · rw [OrientedCircle.mem_iff_eval_eq_zero, OrientedCircle.eval_def, fin2_norm_sq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [OrientedCircle.mem_iff_eval_eq_zero, OrientedCircle.eval_def]
    simp

/-- Concrete disjoint circle pair (`Q = -5/4 < 0`) witnessing Coxeter inversive distance. -/
theorem witness_disjoint_circles :
    let C₂ := OrientedCircle.ofCenterCurvature (WithLp.toLp 2 ![3, 0]) (-1) (by norm_num)
    inversiveInvariant OrientedCircle.unitCircle C₂ = -5 / 4 ∧
      Disjoint (OrientedCircle.unitCircle : Set (EuclideanSpace ℝ (Fin 2))) C₂ := by
  intro C₂
  have hQ : inversiveInvariant OrientedCircle.unitCircle C₂ = -5 / 4 := by
    rw [inversiveInvariant_def]
    simp [C₂]
    norm_num
  exact ⟨hQ, disjoint_of_inversiveInvariant_notMem_Icc (Or.inl (by linarith))⟩

end Witnesses

end EuclideanGeometry
