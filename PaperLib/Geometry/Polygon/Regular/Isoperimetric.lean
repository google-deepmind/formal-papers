module

public import PaperLib.Geometry.Polygon.Regular.Basic

import PaperLib.Geometry.Polygon.Quadrilateral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Archimedes' Exhaustion Limits and Discrete Polygonal Isoperimetric Inequalities

Archimedes' perimeter and area exhaustion limits with strict monotonicity in the number of sides,
finite Fourier analysis and the discrete Wirtinger quadratic inequality, and sharp polygonal
isoperimetric inequalities with regularity equality characterizations for equilateral `n`-gons,
triangles, and quadrilaterals, plus concrete non-vacuity and separation witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Polygon.tendsto_perimeter_regularOfBasis`, `Polygon.tendsto_signedArea_regularOfBasis`,
  `Polygon.strictMonoOn_perimeter_regularOfBasis`, `Polygon.strictMonoOn_signedArea_regularOfBasis`,
  `Polygon.tendsto_perimeter_regular`, `Polygon.tendsto_signedArea_regular`,
  `Polygon.strictMonoOn_perimeter_regular`, `Polygon.strictMonoOn_signedArea_regular`.
* `Polygon.four_mul_tan_mul_signedArea_le_sum_edgeLength_sq`,
  `Polygon.four_mul_tan_mul_abs_signedArea_le_sum_edgeLength_sq`,
  `Polygon.four_mul_tan_mul_signedArea_eq_sum_edgeLength_sq_iff`,
  `Polygon.four_mul_tan_mul_abs_signedArea_eq_sum_edgeLength_sq_iff`,
  `Polygon.four_mul_natCast_mul_tan_mul_abs_signedArea_le_perimeter_sq_of_isEquilateral`,
  `Polygon.four_mul_natCast_mul_tan_mul_abs_signedArea_eq_perimeter_sq_iff_of_isEquilateral`,
  `Polygon.twelve_mul_sqrt_three_mul_abs_signedArea_three_le_perimeter_sq`,
  `Polygon.twelve_mul_sqrt_three_mul_abs_signedArea_three_eq_perimeter_sq_iff`,
  `Polygon.sixteen_mul_abs_signedArea_four_le_perimeter_sq`,
  `Polygon.sixteen_mul_abs_signedArea_four_eq_perimeter_sq_iff`.
* `Polygon.isSimple_and_isPosRegular_regular_four_unit`,
  `Polygon.isRegular_and_not_isPosRegular_reverse_regular_four_unit`,
  `Polygon.not_isRegular_planarRhombus`.
-/

public section

open Filter Module Topology
open scoped Real RealInnerProductSpace ComplexConjugate EuclideanGeometry

namespace Polygon

private lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
    (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma finRotate_val_or_last {n : ℕ} (k : Fin n) :
    ((finRotate n k : ℕ) = (k : ℕ) + 1) ∨
      ((finRotate n k : ℕ) = 0 ∧ (k : ℕ) + 1 = n) := by
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

private noncomputable def basisComplexIso {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) : E ≃ₗᵢ[ℝ] ℂ :=
  b.equiv Complex.orthonormalBasisOneI (Equiv.refl _)

private lemma basisComplexIso_orientation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : OrthonormalBasis (Fin 2) ℝ E}
    {o : Orientation ℝ E (Fin 2)} (hb : b.toBasis.orientation = o) :
    Orientation.map (Fin 2) (basisComplexIso b).toLinearEquiv o = Complex.orientation := by
  rw [← hb, ← Basis.orientation_map, show b.toBasis.map (basisComplexIso b).toLinearEquiv =
    Complex.basisOneI by
      ext i; fin_cases i <;> simp [basisComplexIso, OrthonormalBasis.equiv_apply],
    Complex.orientation]

/-! ### Section 1: Archimedes' Exhaustion Limits and Strict Monotonicity -/

section ArchimedesLimits

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tendsto_nat_mul_sin_div (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.sin (a / n)) atTop (𝓝 a) := by
  have hdiv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      by filter_upwards [eventually_gt_atTop 0] with n hn
         exact Set.mem_compl_singleton_iff.mpr (div_ne_zero ha.ne' (Nat.cast_ne_zero.mpr hn.ne'))⟩
  have hcomp := (Real.tendsto_sin_div_nhdsNE_zero.comp hdiv).const_mul a
  rw [mul_one] at hcomp; refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; dsimp; field_simp [ha.ne', hn0]

private lemma strictAntiOn_sin_div_self :
    StrictAntiOn (fun x : ℝ ↦ Real.sin x / x) (Set.Ioc 0 Real.pi) := fun x hx y hy hxy ↦ by
  simpa using strictConcaveOn_sin_Icc.secant_strict_mono
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hx.1.ne' hy.1.ne' hxy

private lemma strictMonoOn_nat_mul_sin_div {a : ℝ} (ha0 : 0 < a) (ha_le : a ≤ 3 * Real.pi) :
    StrictMonoOn (fun n : ℕ ↦ (n : ℝ) * Real.sin (a / n)) {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn; dsimp at hm hn ⊢
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_gt : (m : ℝ) < n := by exact_mod_cast hmn
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hanti := strictAntiOn_sin_div_self
    ⟨div_pos ha0 hn_pos, (div_le_iff₀ hn_pos).mpr (by nlinarith)⟩
    ⟨div_pos ha0 hm_pos, (div_le_iff₀ hm_pos).mpr (by nlinarith)⟩
    (div_lt_div_of_pos_left ha0 hm_pos hn_gt)
  rw [show (m : ℝ) * Real.sin (a / m) = a * (Real.sin (a / m) / (a / m)) by
      field_simp [ha0.ne', hm_pos.ne'],
    show (n : ℝ) * Real.sin (a / n) = a * (Real.sin (a / n) / (a / n)) by
      field_simp [ha0.ne', hn_pos.ne']]
  exact mul_lt_mul_of_pos_left hanti ha0

/-- Archimedes' perimeter exhaustion: `perimeter` of `regularOfBasis` (`0 ≤ r`) tends to
`2 * π * r`. -/
theorem tendsto_perimeter_regularOfBasis [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regularOfBasis b n c r θ₀).perimeter) atTop
      (𝓝 (2 * Real.pi * r)) := by
  have hlim := (tendsto_nat_mul_sin_div Real.pi Real.pi_pos).const_mul (2 * r)
  rw [show 2 * Real.pi * r = 2 * r * Real.pi by ring]; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [perimeter_regularOfBasis b hn c hr θ₀]; ring

/-- Archimedes' area exhaustion: `signedArea` of `regularOfBasis` tends to `π * r ^ 2`. -/
theorem tendsto_signedArea_regularOfBasis [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) (c : P) (r θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regularOfBasis b n c r θ₀).signedArea o) atTop
      (𝓝 (Real.pi * r ^ 2)) := by
  have hlim := (tendsto_nat_mul_sin_div (2 * Real.pi) (by positivity)).const_mul (2⁻¹ * r ^ 2)
  rw [show Real.pi * r ^ 2 = 2⁻¹ * r ^ 2 * (2 * Real.pi) by ring]
  exact hlim.congr fun n ↦ by rw [signedArea_regularOfBasis hb n c r θ₀]; ring

/-- Strict monotonicity of `perimeter` of `regularOfBasis` on `{n | 3 ≤ n}` (`0 < r`). -/
theorem strictMonoOn_perimeter_regularOfBasis [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    StrictMonoOn (fun n : ℕ ↦ (regularOfBasis b n c r θ₀).perimeter)
      {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn; dsimp at hm hn ⊢
  rw [perimeter_regularOfBasis b (by omega) c hr.le θ₀,
    perimeter_regularOfBasis b (by omega) c hr.le θ₀,
    show 2 * (m : ℝ) * r * Real.sin (Real.pi / m) =
      2 * r * ((m : ℝ) * Real.sin (Real.pi / m)) by ring,
    show 2 * (n : ℝ) * r * Real.sin (Real.pi / n) =
      2 * r * ((n : ℝ) * Real.sin (Real.pi / n)) by ring]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_nat_mul_sin_div Real.pi_pos (by linarith [Real.pi_pos]) hm hn hmn)
    (by positivity)

/-- Strict monotonicity of `signedArea` of `regularOfBasis` on `{n | 3 ≤ n}` (`0 < r`). -/
theorem strictMonoOn_signedArea_regularOfBasis [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {b : OrthonormalBasis (Fin 2) ℝ E} {o : Orientation ℝ E (Fin 2)}
    (hb : b.toBasis.orientation = o) (c : P) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    StrictMonoOn (fun n : ℕ ↦ (regularOfBasis b n c r θ₀).signedArea o)
      {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn; dsimp at hm hn ⊢
  rw [signedArea_regularOfBasis hb m c r θ₀, signedArea_regularOfBasis hb n c r θ₀,
    show 2⁻¹ * (m : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / m) =
      2⁻¹ * r ^ 2 * ((m : ℝ) * Real.sin (2 * Real.pi / m)) by ring,
    show 2⁻¹ * (n : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / n) =
      2⁻¹ * r ^ 2 * ((n : ℝ) * Real.sin (2 * Real.pi / n)) by ring]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_nat_mul_sin_div (by positivity) (by linarith [Real.pi_pos]) hm hn hmn)
    (by positivity)

/-- Archimedes' perimeter limit for `Polygon.regular` (`0 ≤ r`). -/
theorem tendsto_perimeter_regular (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regular n c r θ₀).perimeter) atTop (𝓝 (2 * Real.pi * r)) := by
  simp_rw [regular_def]
  exact tendsto_perimeter_regularOfBasis _ c hr θ₀

/-- Archimedes' area limit for `Polygon.regular`. -/
theorem tendsto_signedArea_regular (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (regular n c r θ₀).signedArea EuclideanGeometry.stdPlaneOrientation)
      atTop (𝓝 (Real.pi * r ^ 2)) := by
  simp_rw [regular_def]
  exact tendsto_signedArea_regularOfBasis EuclideanGeometry.stdPlaneOrientation_def.symm c r θ₀

/-- Strict monotonicity of `(regular n c r θ₀).perimeter` on `{n | 3 ≤ n}` (`0 < r`). -/
theorem strictMonoOn_perimeter_regular (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    StrictMonoOn (fun n : ℕ ↦ (regular n c r θ₀).perimeter) {n : ℕ | 3 ≤ n} := by
  simp_rw [regular_def]
  exact strictMonoOn_perimeter_regularOfBasis _ c hr θ₀

/-- Strict monotonicity of `(regular n c r θ₀).signedArea stdPlaneOrientation` (`0 < r`). -/
theorem strictMonoOn_signedArea_regular (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) : StrictMonoOn
      (fun n : ℕ ↦ (regular n c r θ₀).signedArea EuclideanGeometry.stdPlaneOrientation)
      {n : ℕ | 3 ≤ n} := by
  simp_rw [regular_def]
  exact strictMonoOn_signedArea_regularOfBasis
    EuclideanGeometry.stdPlaneOrientation_def.symm c hr θ₀

end ArchimedesLimits

/-! ### Section 2: Discrete Wirtinger Inequality and Polygonal Isoperimetric Bounds -/

section DiscreteFourierAndIsoperimetric

private noncomputable def dftRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

private lemma dftRoot_ne_zero (n : ℕ) : dftRoot n ≠ 0 := Complex.exp_ne_zero _

private lemma dftRoot_pow_self {n : ℕ} (hn : n ≠ 0) : dftRoot n ^ n = 1 := by
  rw [dftRoot, ← Complex.exp_natCast_mul,
    show (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I by
      field_simp [Nat.cast_ne_zero.mpr hn], Complex.exp_two_pi_mul_I]

private lemma dftRoot_conj_zpow (n : ℕ) (e : ℤ) : conj (dftRoot n ^ e) = dftRoot n ^ (-e) := by
  rw [dftRoot, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_div₀, map_intCast, map_natCast, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Int.cast_neg]; ring

private lemma dftRoot_pow_finRotate {n : ℕ} (hn : n ≠ 0) (m k : Fin n) :
    dftRoot n ^ ((m : ℤ) * ((finRotate n k : Fin n) : ℤ)) =
      dftRoot n ^ (m : ℕ) * dftRoot n ^ ((m : ℤ) * (k : ℤ)) := by
  rcases finRotate_val_or_last k with h | ⟨h0, hkn⟩
  · rw [h, Nat.cast_add, Nat.cast_one,
      show (m : ℤ) * ((k : ℤ) + 1) = (m : ℕ) + (m : ℤ) * (k : ℤ) by ring,
      zpow_add₀ (dftRoot_ne_zero n), zpow_natCast]
  · rw [h0, Nat.cast_zero, mul_zero, zpow_zero, ← zpow_natCast _ (m : ℕ),
      ← zpow_add₀ (dftRoot_ne_zero n),
      show (m : ℕ) + (m : ℤ) * (k : ℤ) = (m : ℤ) * n by
        have hkn' : (n : ℤ) = (k : ℤ) + 1 := by exact_mod_cast hkn.symm
        rw [hkn']; ring,
      mul_comm, zpow_mul, zpow_natCast _ n, dftRoot_pow_self hn, one_zpow]

private noncomputable def dftCoeff {n : ℕ} (z : Fin n → ℂ) (m : Fin n) : ℂ :=
  ∑ k : Fin n, z k * dftRoot n ^ (-(m : ℤ) * (k : ℤ))

private lemma dft_orthog_fin {n : ℕ} (hn : 1 ≤ n) (j k : Fin n) :
    ∑ m : Fin n, dftRoot n ^ (((k : ℤ) - (j : ℤ)) * (m : ℤ)) =
      if j = k then (n : ℂ) else 0 := by
  set d : ℤ := (k : ℤ) - (j : ℤ)
  simp_rw [show ∀ m : Fin n, dftRoot n ^ (d * (m : ℤ)) = (dftRoot n ^ d) ^ (m : ℕ) from
    fun m ↦ by rw [← zpow_natCast, ← zpow_mul]]
  by_cases hjk : j = k; · subst hjk; simp [d]
  simp only [hjk, ↓reduceIte]; have hn0 : n ≠ 0 := by omega
  have hne1 : dftRoot n ^ d ≠ 1 := fun h1 ↦ by
    obtain ⟨m, hm⟩ :=
      Complex.exp_eq_one_iff.mp (by rwa [dftRoot, ← Complex.exp_intCast_mul] at h1)
    have hdm : (d : ℝ) / n = m := by
      simpa [Complex.div_ofReal] using congrArg Complex.re (mul_right_cancel₀
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero) (by linear_combination hm : (d : ℂ) / n * _ = m * _))
    have hdm_int : d = m * n := by exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hn0)).mp hdm
    rcases eq_or_ne m 0 with rfl | hm0; · simp at hdm_int; exact hjk (Fin.ext (by omega))
    have hlt : |d| < n := abs_lt.mpr ⟨by omega, by omega⟩
    rw [hdm_int, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)] at hlt
    nlinarith [Int.one_le_abs hm0]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (dftRoot n ^ d) ^ m) n, geom_sum_eq hne1,
    ← zpow_natCast, ← zpow_mul, mul_comm d, zpow_mul, zpow_natCast _ n, dftRoot_pow_self hn0,
    one_zpow, sub_self, zero_div]

private lemma dft_inner {n : ℕ} (hn : 1 ≤ n) (z w : Fin n → ℂ) :
    ∑ m : Fin n, conj (dftCoeff z m) * dftCoeff w m =
      (n : ℂ) * ∑ k : Fin n, conj (z k) * w k := by
  have hexp : ∀ m : Fin n, conj (dftCoeff z m) * dftCoeff w m = ∑ j : Fin n,
      (∑ k : Fin n,
        conj (z j) * w k * dftRoot n ^ (((j : ℤ) - (k : ℤ)) * (m : ℤ))) := fun m ↦ by
    rw [dftCoeff, dftCoeff, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, dftRoot_conj_zpow, neg_mul, neg_neg, mul_mul_mul_comm,
      ← zpow_add₀ (dftRoot_ne_zero n)]; congr 2; ring
  simp_rw [hexp]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, dft_orthog_fin hn _ j]
  simp [mul_comm (n : ℂ)]

private lemma dft_inverse {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (k : Fin n) :
    (n : ℂ)⁻¹ * ∑ m : Fin n, dftCoeff z m * dftRoot n ^ ((m : ℤ) * (k : ℤ)) = z k := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [dftCoeff, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n, (∑ m : Fin n, z j * dftRoot n ^ (-(m : ℤ) * (j : ℤ)) *
      dftRoot n ^ ((m : ℤ) * (k : ℤ))) = if j = k then z k * (n : ℂ) else 0 := fun j ↦ by
    simp_rw [show ∀ m : Fin n, z j * dftRoot n ^ (-(m : ℤ) * (j : ℤ)) *
        dftRoot n ^ ((m : ℤ) * (k : ℤ)) =
          z j * dftRoot n ^ (((k : ℤ) - (j : ℤ)) * (m : ℤ)) from
      fun m ↦ by rw [mul_assoc, ← zpow_add₀ (dftRoot_ne_zero n)]; congr 2; ring,
      ← Finset.mul_sum, dft_orthog_fin hn j k]
    by_cases hjk : j = k <;> simp [hjk]
  simp_rw [hinner]; simp [hn_ne, mul_comm]

private lemma dftCoeff_rotate {n : ℕ} (hn : n ≠ 0) (z : Fin n → ℂ) (m : Fin n) :
    dftCoeff (z ∘ finRotate n) m = dftRoot n ^ (m : ℕ) * dftCoeff z m := by
  rw [dftCoeff, dftCoeff, Finset.mul_sum, ← Equiv.sum_comp (finRotate n)
    (fun j ↦ dftRoot n ^ (m : ℕ) * (z j * dftRoot n ^ (-(m : ℤ) * (j : ℤ))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := dftRoot_pow_finRotate hn m k
  have hne : dftRoot n ^ (m : ℕ) ≠ 0 := pow_ne_zero _ (dftRoot_ne_zero n)
  dsimp; rw [show -(m : ℤ) * ((finRotate n k : Fin n) : ℤ) =
        -((m : ℤ) * ((finRotate n k : Fin n) : ℤ)) by ring,
    zpow_neg, h1, mul_inv, show -(m : ℤ) * (k : ℤ) = -((m : ℤ) * (k : ℤ)) by ring, zpow_neg]
  calc z (finRotate n k) * (dftRoot n ^ ((m : ℤ) * (k : ℤ)))⁻¹
      = (dftRoot n ^ (m : ℕ) * (dftRoot n ^ (m : ℕ))⁻¹) *
          (z (finRotate n k) * (dftRoot n ^ ((m : ℤ) * (k : ℤ)))⁻¹) := by
            rw [mul_inv_cancel₀ hne, one_mul]
    _ = dftRoot n ^ (m : ℕ) * (z (finRotate n k) * ((dftRoot n ^ (m : ℕ))⁻¹ *
          (dftRoot n ^ ((m : ℤ) * (k : ℤ)))⁻¹)) := by ring

private lemma dftRoot_pow_eq_cos_add_sin (n m : ℕ) : dftRoot n ^ m =
    Real.cos (2 * Real.pi * m / n) + Real.sin (2 * Real.pi * m / n) * Complex.I := by
  rw [dftRoot, ← Complex.exp_natCast_mul, show (m : ℂ) * (2 * Real.pi * Complex.I / n) =
    ((2 * Real.pi * m / n : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma dft_wirtinger_complex {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ) :
    (∑ k : Fin n, ‖z (finRotate n k) - z k‖ ^ 2) -
        4 * Real.tan (Real.pi / n) * (2⁻¹ * ∑ k : Fin n, (conj (z k) * z (finRotate n k)).im) =
      ((n : ℝ) * Real.cos (Real.pi / n))⁻¹ * ∑ m : Fin n,
        4 * Real.sin (Real.pi * m / n) * Real.sin (Real.pi * ((m : ℝ) - 1) / n) *
          ‖dftCoeff z m‖ ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hcos_pos := cos_pi_div_pos hn
  have hdiff_dft : ∀ m : Fin n,
      dftCoeff (fun k ↦ z (finRotate n k) - z k) m = (dftRoot n ^ (m : ℕ) - 1) * dftCoeff z m :=
    fun m ↦ by
      rw [show dftCoeff (fun k ↦ z (finRotate n k) - z k) m =
          dftCoeff (z ∘ finRotate n) m - dftCoeff z m by
        simp only [dftCoeff, Function.comp_apply, sub_mul, Finset.sum_sub_distrib],
        dftCoeff_rotate hn0]; ring
  have hnorm_sum : (n : ℝ) * ∑ k : Fin n, ‖z (finRotate n k) - z k‖ ^ 2 =
      ∑ m : Fin n, 4 * Real.sin (Real.pi * m / n) ^ 2 * ‖dftCoeff z m‖ ^ 2 := by
    have hp := congrArg Complex.re (dft_inner hn1 (fun k ↦ z (finRotate n k) - z k)
      (fun k ↦ z (finRotate n k) - z k))
    have hconj_self : ∀ w : ℂ, (conj w * w).re = ‖w‖ ^ 2 := fun w ↦ by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at hp
    simp_rw [hconj_self] at hp; rw [← hp]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hdiff_dft, norm_mul, mul_pow]; congr 1
    rw [dftRoot_pow_eq_cos_add_sin, show (Real.cos (2 * Real.pi * m / n) +
        Real.sin (2 * Real.pi * m / n) * Complex.I - 1) =
        ((Real.cos (2 * Real.pi * m / n) - 1 : ℝ) : ℂ) +
          Real.sin (2 * Real.pi * m / n) * Complex.I by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I,
      show 2 * Real.pi * (m : ℝ) / n = 2 * (Real.pi * m / n) by ring]
    linarith [Real.sin_sq_add_cos_sq (2 * (Real.pi * m / n)),
      Real.cos_two_mul' (Real.pi * m / n), Real.sin_sq_add_cos_sq (Real.pi * m / n)]
  have harea_sum : (n : ℝ) * (2⁻¹ * ∑ k : Fin n, (conj (z k) * z (finRotate n k)).im) =
      ∑ m : Fin n, Real.sin (Real.pi * m / n) * Real.cos (Real.pi * m / n) *
        ‖dftCoeff z m‖ ^ 2 := by
    have hp := congrArg Complex.im (dft_inner hn1 z (z ∘ finRotate n))
    rw [Complex.im_sum, ← Complex.ofReal_natCast, Complex.im_ofReal_mul, Complex.im_sum] at hp
    rw [show (n : ℝ) * (2⁻¹ * ∑ k : Fin n, (conj (z k) * z (finRotate n k)).im) =
      2⁻¹ * ((n : ℝ) * ∑ k : Fin n, (conj (z k) * (z ∘ finRotate n) k).im) by
        simp only [Function.comp_apply]; ring, ← hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dftCoeff_rotate hn0, show conj (dftCoeff z m) * (dftRoot n ^ (m : ℕ) * dftCoeff z m) =
        ((‖dftCoeff z m‖ ^ 2 : ℝ) : ℂ) * dftRoot n ^ (m : ℕ) by
      calc conj (dftCoeff z m) * (dftRoot n ^ (m : ℕ) * dftCoeff z m)
          = (dftCoeff z m * conj (dftCoeff z m)) * dftRoot n ^ (m : ℕ) := by ring
        _ = ((‖dftCoeff z m‖ ^ 2 : ℝ) : ℂ) * dftRoot n ^ (m : ℕ) := by
              rw [Complex.mul_conj', Complex.ofReal_pow],
      Complex.im_ofReal_mul, dftRoot_pow_eq_cos_add_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_zero, mul_one, add_zero,
      zero_add, show 2 * Real.pi * (m : ℝ) / n = 2 * (Real.pi * m / n) by ring, Real.sin_two_mul]
    ring
  rw [Real.tan_eq_sin_div_cos]
  have hncos_ne : (n : ℝ) * Real.cos (Real.pi / n) ≠ 0 := mul_ne_zero hn_pos.ne' hcos_pos.ne'
  apply mul_left_cancel₀ hncos_ne; rw [← mul_assoc (a := (n : ℝ) * Real.cos (Real.pi / n))
    (b := ((n : ℝ) * Real.cos (Real.pi / n))⁻¹), mul_inv_cancel₀ hncos_ne, one_mul]
  calc (n : ℝ) * Real.cos (Real.pi / n) * ((∑ k : Fin n, ‖z (finRotate n k) - z k‖ ^ 2) -
        4 * (Real.sin (Real.pi / n) / Real.cos (Real.pi / n)) *
          (2⁻¹ * ∑ k : Fin n, (conj (z k) * z (finRotate n k)).im))
      = Real.cos (Real.pi / n) * ((n : ℝ) * ∑ k : Fin n, ‖z (finRotate n k) - z k‖ ^ 2) -
          4 * Real.sin (Real.pi / n) *
            ((n : ℝ) * (2⁻¹ * ∑ k : Fin n, (conj (z k) * z (finRotate n k)).im)) := by
          field_simp [hcos_pos.ne']
    _ = ∑ m : Fin n, 4 * Real.sin (Real.pi * m / n) * Real.sin (Real.pi * ((m : ℝ) - 1) / n) *
          ‖dftCoeff z m‖ ^ 2 := by
          rw [hnorm_sum, harea_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show Real.pi * ((m : ℝ) - 1) / n = Real.pi * m / n - Real.pi / n by ring,
            Real.sin_sub]; ring

section WirtingerAndEquilateral

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

private lemma wirtinger_deficit_dft (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 3 ≤ n)
    (p₀ : P) (poly : Polygon P n) :
    let b := o.finOrthonormalBasis Nat.two_pos Fact.out
    let z : Fin n → ℂ := fun k ↦ basisComplexIso b (poly k -ᵥ p₀)
    (∑ i : Fin n, poly.edgeLength i ^ 2) - 4 * Real.tan (Real.pi / n) * poly.signedArea o =
      ((n : ℝ) * Real.cos (Real.pi / n))⁻¹ * ∑ m : Fin n,
        4 * Real.sin (Real.pi * m / n) * Real.sin (Real.pi * ((m : ℝ) - 1) / n) *
          ‖dftCoeff z m‖ ^ 2 := by
  intro b z
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation Nat.two_pos Fact.out
  have hedge : (∑ i : Fin n, poly.edgeLength i ^ 2) =
      ∑ k : Fin n, ‖z (finRotate n k) - z k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    rw [poly.edgeLength_eq_norm_edgeVec, edgeVec_def,
      show poly (finRotate n k) -ᵥ poly k =
        (poly (finRotate n k) -ᵥ p₀) - (poly k -ᵥ p₀) from
        (vsub_sub_vsub_cancel_right _ _ p₀).symm, ← (basisComplexIso b).norm_map, map_sub]
  have harea : poly.signedArea o = 2⁻¹ * ∑ k : Fin n, (conj (z k) * z (finRotate n k)).im := by
    rw [poly.signedArea_eq_shoelaceAt o p₀, shoelaceAt_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      o.areaForm_map_complex (basisComplexIso b) (basisComplexIso_orientation hb) _ _
  rw [hedge, harea, dft_wirtinger_complex hn z]

private lemma wirtinger_weight_pos_of_two_le {n : ℕ} {m : Fin n} (hm : 2 ≤ (m : ℕ)) :
    0 < 4 * Real.sin (Real.pi * m / n) * Real.sin (Real.pi * ((m : ℝ) - 1) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := m.isLt; omega)
  have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℝ) < n := by exact_mod_cast m.isLt
  have hs1 : 0 < Real.sin (Real.pi * m / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (by nlinarith [Real.pi_pos]) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
  have hs2 : 0 < Real.sin (Real.pi * ((m : ℝ) - 1) / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (by nlinarith [Real.pi_pos]) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
  positivity

private lemma wirtinger_weight_nonneg (m : Fin n) :
    0 ≤ 4 * Real.sin (Real.pi * m / n) * Real.sin (Real.pi * ((m : ℝ) - 1) / n) := by
  by_cases hm0 : (m : ℕ) = 0; · rw [hm0]; simp
  by_cases hm1 : (m : ℕ) = 1; · rw [hm1]; simp
  exact (wirtinger_weight_pos_of_two_le (by omega)).le

/-- Signed discrete Wirtinger quadratic inequality (`3 ≤ n`). -/
theorem four_mul_tan_mul_signedArea_le_sum_edgeLength_sq (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (hn : 3 ≤ n) (poly : Polygon P n) :
    4 * Real.tan (Real.pi / n) * poly.signedArea o ≤ ∑ i : Fin n, poly.edgeLength i ^ 2 := by
  have h := wirtinger_deficit_dft o hn (poly ⟨0, by omega⟩) poly
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hcos_pos := cos_pi_div_pos hn
  have hrhs : 0 ≤ ((n : ℝ) * Real.cos (Real.pi / n))⁻¹ *
      ∑ m : Fin n, 4 * Real.sin (Real.pi * m / n) * Real.sin (Real.pi * ((m : ℝ) - 1) / n) *
        ‖dftCoeff (fun k ↦ basisComplexIso (o.finOrthonormalBasis Nat.two_pos Fact.out)
          (poly k -ᵥ poly ⟨0, by omega⟩)) m‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (wirtinger_weight_nonneg m) (sq_nonneg _))
  linarith

private lemma sum_edgeLength_sq_reverse {n : ℕ} (poly : Polygon P n) :
    (∑ i : Fin n, poly.reverse.edgeLength i ^ 2) = ∑ i : Fin n, poly.edgeLength i ^ 2 := by
  simp_rw [edgeLength_reverse]
  exact Equiv.sum_comp ((finRotate n).trans (.neg _)) (fun i ↦ poly.edgeLength i ^ 2)

/-- Unsigned discrete Wirtinger quadratic inequality (`3 ≤ n`). -/
theorem four_mul_tan_mul_abs_signedArea_le_sum_edgeLength_sq (o : Orientation ℝ E (Fin 2))
    {n : ℕ} (hn : 3 ≤ n) (poly : Polygon P n) :
    4 * Real.tan (Real.pi / n) * |poly.signedArea o| ≤ ∑ i : Fin n, poly.edgeLength i ^ 2 := by
  rcases le_or_gt 0 (poly.signedArea o) with hpos | hneg
  · rw [abs_of_nonneg hpos]; exact four_mul_tan_mul_signedArea_le_sum_edgeLength_sq o hn poly
  · rw [abs_of_neg hneg]
    have hrev := four_mul_tan_mul_signedArea_le_sum_edgeLength_sq o hn poly.reverse
    rw [signedArea_reverse, sum_edgeLength_sq_reverse, mul_neg] at hrev; linarith

/-- Signed equality characterization in the discrete Wirtinger inequality (`3 ≤ n`). -/
theorem four_mul_tan_mul_signedArea_eq_sum_edgeLength_sq_iff (o : Orientation ℝ E (Fin 2))
    {n : ℕ} (hn : 3 ≤ n) (poly : Polygon P n) :
    4 * Real.tan (Real.pi / n) * poly.signedArea o = ∑ i : Fin n, poly.edgeLength i ^ 2 ↔
      poly.IsPosRegular o := by
  let b := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation Nat.two_pos Fact.out
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · let p₀ : P := poly ⟨0, by omega⟩
    let z : Fin n → ℂ := fun k ↦ basisComplexIso b (poly k -ᵥ p₀)
    have hdft := wirtinger_deficit_dft o hn p₀ poly
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hcos_pos := cos_pi_div_pos hn
    have hsum_zero : ∑ m : Fin n, 4 * Real.sin (Real.pi * m / n) *
        Real.sin (Real.pi * ((m : ℝ) - 1) / n) * ‖dftCoeff z m‖ ^ 2 = 0 :=
      (mul_eq_zero.mp
        (by linarith : ((n : ℝ) * Real.cos (Real.pi / n))⁻¹ * _ = 0)).resolve_left
        (inv_ne_zero (mul_ne_zero hn_pos.ne' hcos_pos.ne'))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (wirtinger_weight_nonneg m) (sq_nonneg _)).mp hsum_zero
    have hcoeff_zero : ∀ m : Fin n, 2 ≤ (m : ℕ) → dftCoeff z m = 0 := fun m hm ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hterm_zero m (Finset.mem_univ m))).resolve_left
          (wirtinger_weight_pos_of_two_le hm).ne'))
    let m₀ : Fin n := ⟨0, by omega⟩; let m₁ : Fin n := ⟨1, by omega⟩
    let c₀ : ℂ := (n : ℂ)⁻¹ * dftCoeff z m₀
    let c₁ : ℂ := (n : ℂ)⁻¹ * dftCoeff z m₁
    have hzk : ∀ k : Fin n, z k = c₀ + c₁ * dftRoot n ^ (k : ℕ) := fun k ↦ by
      rw [← dft_inverse (by omega) z k, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ ({m₀, m₁} : Finset (Fin n)))]
      · rw [Finset.sum_pair
          (show m₀ ≠ m₁ from fun h ↦ by simpa [m₀, m₁] using congrArg Fin.val h)]
        simp only [m₀, m₁, c₀, c₁, Nat.cast_zero, zero_mul, zpow_zero, mul_one,
          Nat.cast_one, one_mul, zpow_natCast, mul_assoc]
      · intro m _ hm_not
        have hne : m ≠ m₀ ∧ m ≠ m₁ := by simpa [Finset.mem_insert] using hm_not
        have hv0 : (m : ℕ) ≠ 0 := fun e ↦ hne.1 (Fin.ext e)
        have hv1 : (m : ℕ) ≠ 1 := fun e ↦ hne.2 (Fin.ext e)
        rw [hcoeff_zero m (by omega), zero_mul, mul_zero]
    rw [isPosRegular_iff]
    refine ⟨(basisComplexIso b).symm c₀ +ᵥ p₀, (basisComplexIso b).symm c₁,
      fun k ↦ ?_⟩
    apply vsub_left_cancel (p := p₀); rw [vadd_vsub_assoc, vadd_vsub]
    apply (basisComplexIso b).injective
    rw [map_add, o.rotation_map_complex _ (basisComplexIso b) (basisComplexIso_orientation hb),
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    change z k = _
    rw [hzk k, Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe,
      dftRoot_pow_eq_cos_add_sin]; ring
  · obtain ⟨c, r, θ₀, hr, rfl⟩ := (isPosRegular_iff_exists_regularOfBasis hb).mp hreg
    have hn2 : 2 ≤ n := by omega
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ i : Fin n, (regularOfBasis b n c r θ₀).edgeLength i ^ 2 =
        (n : ℝ)⁻¹ * (regularOfBasis b n c r θ₀).perimeter ^ 2 := by
      simp_rw [edgeLength_regularOfBasis b hn2 c hr θ₀]
      rw [perimeter_regularOfBasis b hn2 c hr θ₀, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      field_simp [hn0]
    rw [hsum, perimeter_regularOfBasis_sq hb hn c hr θ₀]; field_simp [hn0]

/-- Unsigned equality characterization in the discrete Wirtinger inequality (`3 ≤ n`). -/
theorem four_mul_tan_mul_abs_signedArea_eq_sum_edgeLength_sq_iff (o : Orientation ℝ E (Fin 2))
    {n : ℕ} (hn : 3 ≤ n) (poly : Polygon P n) :
    4 * Real.tan (Real.pi / n) * |poly.signedArea o| = ∑ i : Fin n, poly.edgeLength i ^ 2 ↔
      poly.IsRegular o := by
  have hnonneg : ∀ q : Polygon P n, q.IsPosRegular o → 0 ≤ q.signedArea o := fun q hq ↦ by
    let b := o.finOrthonormalBasis Nat.two_pos Fact.out
    have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation Nat.two_pos Fact.out
    obtain ⟨c, r, θ₀, hr, rfl⟩ := (isPosRegular_iff_exists_regularOfBasis hb).mp hq
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [signedArea_regularOfBasis hb]; norm_num
    · exact (signedArea_regularOfBasis_pos hb hn c hr_pos θ₀).le
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · rcases le_or_gt 0 (poly.signedArea o) with hpos | hneg
    · rw [abs_of_nonneg hpos] at heq
      exact ((four_mul_tan_mul_signedArea_eq_sum_edgeLength_sq_iff o hn poly).mp heq).isRegular
    · rw [abs_of_neg hneg] at heq; rw [isRegular_iff]; right
      refine (four_mul_tan_mul_signedArea_eq_sum_edgeLength_sq_iff o hn poly.reverse).mp ?_
      rw [signedArea_reverse, sum_edgeLength_sq_reverse, mul_neg]; linarith
  · rcases isRegular_iff.mp hreg with hpos | hrev
    · rw [abs_of_nonneg (hnonneg poly hpos)]
      exact (four_mul_tan_mul_signedArea_eq_sum_edgeLength_sq_iff o hn poly).mpr hpos
    · have heq := (four_mul_tan_mul_signedArea_eq_sum_edgeLength_sq_iff o hn poly.reverse).mpr hrev
      have harea := hnonneg poly.reverse hrev
      rw [signedArea_reverse] at harea heq
      rw [abs_of_nonpos (by linarith), ← sum_edgeLength_sq_reverse]; linarith

private lemma mul_sum_edgeLength_sq_eq_perimeter_sq_of_isEquilateral {n : ℕ} [NeZero n]
    {poly : Polygon P n} (heq : poly.IsEquilateral) :
    (n : ℝ) * ∑ i : Fin n, poly.edgeLength i ^ 2 = poly.perimeter ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp_rw [heq.edgeLength_eq_perimeter_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- Sharp isoperimetric inequality for equilateral `n`-gons (`3 ≤ n`). -/
theorem four_mul_natCast_mul_tan_mul_abs_signedArea_le_perimeter_sq_of_isEquilateral
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 3 ≤ n) {poly : Polygon P n}
    (heq : poly.IsEquilateral) :
    4 * (n : ℝ) * Real.tan (Real.pi / n) * |poly.signedArea o| ≤ poly.perimeter ^ 2 := by
  have : NeZero n := ⟨by omega⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum_eq := mul_sum_edgeLength_sq_eq_perimeter_sq_of_isEquilateral heq
  linarith [mul_le_mul_of_nonneg_left
    (four_mul_tan_mul_abs_signedArea_le_sum_edgeLength_sq o hn poly) hn_pos.le]

/-- Equality characterization for equilateral `n`-gons (`3 ≤ n`). -/
theorem four_mul_natCast_mul_tan_mul_abs_signedArea_eq_perimeter_sq_iff_of_isEquilateral
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 3 ≤ n) {poly : Polygon P n}
    (heq : poly.IsEquilateral) :
    4 * (n : ℝ) * Real.tan (Real.pi / n) * |poly.signedArea o| = poly.perimeter ^ 2 ↔
      poly.IsRegular o := by
  have : NeZero n := ⟨by omega⟩; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_sum_edgeLength_sq_eq_perimeter_sq_of_isEquilateral heq,
    ← four_mul_tan_mul_abs_signedArea_eq_sum_edgeLength_sq_iff o hn poly]
  exact ⟨fun h ↦ mul_left_cancel₀ hn_ne (by linarith), fun h ↦ by rw [← h]; ring⟩

end WirtingerAndEquilateral

section TrianglesAndQuadrilaterals

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MetricSpace P] [NormedAddTorsor E P]

private lemma prod_le_avg_pow {n : ℕ} [NeZero n] (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i : Fin n, x i) ≤ ((∑ i : Fin n, x i) / n) ^ n ∧
      ((∏ i : Fin n, x i) = ((∑ i : Fin n, x i) / n) ^ n ↔ ∀ i j : Fin n, x i = x j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < w i := fun _ _ ↦ inv_pos.mpr hn_pos
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hmean : ∑ i : Fin n, w i * x i = (∑ i : Fin n, x i) / n := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hgm : (∏ i : Fin n, x i ^ w i) ^ n = ∏ i : Fin n, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), inv_mul_cancel₀ hn_pos.ne',
      Real.rpow_one]
  have hle := Real.geom_mean_le_arith_mean_weighted Finset.univ w x
    (fun i hi ↦ (hw_pos i hi).le) hw_sum (fun i _ ↦ hx i)
  have heq_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w x
    hw_pos hw_sum (fun i _ ↦ hx i)
  have hgm_nn : 0 ≤ ∏ i : Fin n, x i ^ w i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
  have ham_nn : 0 ≤ (∑ i : Fin n, x i) / n :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) hn_pos.le
  rw [hmean] at hle heq_iff
  refine ⟨hgm ▸ pow_le_pow_left₀ hgm_nn hle n, ?_⟩
  rw [← hgm, pow_left_inj₀ hgm_nn ham_nn (NeZero.ne n), heq_iff]
  simp only [Finset.mem_univ, forall_const]

private lemma isEquilateral_of_isRegular {n : ℕ} (o : Orientation ℝ E (Fin 2))
    {poly : Polygon P n} (hreg : poly.IsRegular o) : poly.IsEquilateral := by
  let b := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation Nat.two_pos Fact.out
  rcases (isRegular_iff_exists_regularOfBasis hb).mp hreg with
    ⟨c, r, θ₀, _, rfl⟩ | ⟨c, r, θ₀, _, hrev⟩
  · exact isEquilateral_regularOfBasis b n c r θ₀
  · rw [← isEquilateral_reverse_iff, hrev]; exact isEquilateral_regularOfBasis b n c r θ₀

private lemma four_gon_area_perimeter_bound (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    16 * |poly.signedArea o| ≤ poly.perimeter ^ 2 ∧
      (16 * |poly.signedArea o| = poly.perimeter ^ 2 → poly.IsEquilateral) := by
  set s := poly.semiperimeter
  have hbret := poly.signedArea_four_sq_le_prod_semiperimeter_sub o
  have ham := prod_le_avg_pow (fun i : Fin 4 ↦ s - poly.edgeLength i) poly.sub_edgeLength_nonneg
  have hsum : ∑ i : Fin 4, (s - poly.edgeLength i) = poly.perimeter := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← perimeter_def]
    linarith [poly.two_mul_semiperimeter]
  rw [hsum, Nat.cast_ofNat] at ham
  have havg : (poly.perimeter / 4) ^ 4 = (poly.perimeter ^ 2) ^ 2 / 256 := by ring
  have h256 : (16 * |poly.signedArea o|) ^ 2 = 256 * poly.signedArea o ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  refine ⟨le_of_sq_le_sq (by linarith [ham.1]) (sq_nonneg _), fun heq i j ↦ ?_⟩
  have hsub := ham.2.mp (by linarith [congrArg (· ^ 2) heq, ham.1]) i j
  linarith

/-- Unconditional quadrilateral isoperimetric inequality (`n = 4`). -/
theorem sixteen_mul_abs_signedArea_four_le_perimeter_sq (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) : 16 * |poly.signedArea o| ≤ poly.perimeter ^ 2 :=
  (four_gon_area_perimeter_bound o poly).1

/-- Equality characterization in the quadrilateral isoperimetric inequality (`n = 4`). -/
theorem sixteen_mul_abs_signedArea_four_eq_perimeter_sq_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) : 16 * |poly.signedArea o| = poly.perimeter ^ 2 ↔ poly.IsRegular o := by
  have htan4 : 4 * (4 : ℝ) * Real.tan (Real.pi / 4) = 16 := by rw [Real.tan_pi_div_four]; norm_num
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · rwa [← four_mul_natCast_mul_tan_mul_abs_signedArea_eq_perimeter_sq_iff_of_isEquilateral o
      (by decide : 3 ≤ 4) ((four_gon_area_perimeter_bound o poly).2 heq), Nat.cast_ofNat, htan4]
  · have h := (four_mul_natCast_mul_tan_mul_abs_signedArea_eq_perimeter_sq_iff_of_isEquilateral o
      (by decide : 3 ≤ 4) (isEquilateral_of_isRegular o hreg)).mpr hreg
    rwa [Nat.cast_ofNat, htan4] at h

private lemma three_gon_area_perimeter_bound (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    12 * Real.sqrt 3 * |poly.signedArea o| ≤ poly.perimeter ^ 2 ∧
      (12 * Real.sqrt 3 * |poly.signedArea o| = poly.perimeter ^ 2 → poly.IsEquilateral) := by
  set s := poly.semiperimeter
  have hheron := poly.signedArea_three_sq_eq_heron o
  have ham := prod_le_avg_pow (fun i : Fin 3 ↦ s - poly.edgeLength i) poly.sub_edgeLength_nonneg
  have hsum : ∑ i : Fin 3, (s - poly.edgeLength i) = s := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← perimeter_def]
    linarith [poly.two_mul_semiperimeter]
  rw [hsum, Nat.cast_ofNat] at ham
  have h432 : (12 * Real.sqrt 3 * |poly.signedArea o|) ^ 2 = 432 * poly.signedArea o ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring
  have hrhs : s * (s / 3) ^ 3 = (poly.perimeter ^ 2) ^ 2 / 432 := by
    rw [← poly.two_mul_semiperimeter]; ring
  have hmul : s * (∏ i : Fin 3, (s - poly.edgeLength i)) ≤ (poly.perimeter ^ 2) ^ 2 / 432 :=
    (mul_le_mul_of_nonneg_left ham.1 poly.semiperimeter_nonneg).trans_eq hrhs
  refine ⟨le_of_sq_le_sq (by linarith) (sq_nonneg _), fun heq i j ↦ ?_⟩
  rcases eq_or_lt_of_le poly.semiperimeter_nonneg with hs0 | hsp
  · have hzero : ∀ k : Fin 3, poly.edgeLength k = 0 := fun k ↦
      le_antisymm ((poly.edgeLength_le_semiperimeter k).trans hs0.symm.le)
        (poly.edgeLength_nonneg k)
    exact (hzero i).trans (hzero j).symm
  · have hsub := ham.2.mp
      (mul_left_cancel₀ (show s ≠ 0 from hsp.ne') (by linarith [congrArg (· ^ 2) heq])) i j
    linarith

/-- Unconditional triangular isoperimetric inequality (`n = 3`). -/
theorem twelve_mul_sqrt_three_mul_abs_signedArea_three_le_perimeter_sq
    (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    12 * Real.sqrt 3 * |poly.signedArea o| ≤ poly.perimeter ^ 2 :=
  (three_gon_area_perimeter_bound o poly).1

/-- Equality characterization in the triangular isoperimetric inequality (`n = 3`). -/
theorem twelve_mul_sqrt_three_mul_abs_signedArea_three_eq_perimeter_sq_iff
    (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    12 * Real.sqrt 3 * |poly.signedArea o| = poly.perimeter ^ 2 ↔ poly.IsRegular o := by
  have htan3 : 4 * (3 : ℝ) * Real.tan (Real.pi / 3) = 12 * Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · rwa [← four_mul_natCast_mul_tan_mul_abs_signedArea_eq_perimeter_sq_iff_of_isEquilateral o
      (by decide : 3 ≤ 3) ((three_gon_area_perimeter_bound o poly).2 heq), Nat.cast_ofNat, htan3]
  · have h := (four_mul_natCast_mul_tan_mul_abs_signedArea_eq_perimeter_sq_iff_of_isEquilateral o
      (by decide : 3 ≤ 3) (isEquilateral_of_isRegular o hreg)).mpr hreg
    rwa [Nat.cast_ofNat, htan3] at h

end TrianglesAndQuadrilaterals

/-! ### Section 3: Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open EuclideanGeometry

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `regular 4 0 1 0` is simple and
`IsPosRegular`. -/
theorem isSimple_and_isPosRegular_regular_four_unit :
    (regular 4 0 1 0).IsSimple ℝ ∧ (regular 4 0 1 0).IsPosRegular stdPlaneOrientation ∧
      (regular 4 0 1 0).IsRegular stdPlaneOrientation :=
  ⟨isSimple_regular (by decide) 0 zero_lt_one 0,
    isPosRegular_regular 4 0 zero_le_one 0, isRegular_regular 4 0 zero_le_one 0⟩

/-- Negative witness: `(regular 4 0 1 0).reverse` is `IsRegular` yet NOT `IsPosRegular`. -/
theorem isRegular_and_not_isPosRegular_reverse_regular_four_unit :
    (regular 4 0 1 0).reverse.IsRegular stdPlaneOrientation ∧
      ¬ (regular 4 0 1 0).reverse.IsPosRegular stdPlaneOrientation := by
  refine ⟨(isRegular_reverse_iff _ _).mpr (isRegular_regular 4 0 zero_le_one 0),
    fun hpos ↦ ?_⟩
  have hneg : (regular 4 0 1 0).reverse.signedArea stdPlaneOrientation < 0 := by
    rw [signedArea_reverse, regular_def]
    linarith [signedArea_regularOfBasis_pos stdPlaneOrientation_def.symm (by decide : 3 ≤ 4)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one 0]
  obtain ⟨c, r, θ₀, _, heq⟩ := isPosRegular_iff_exists_regular.mp hpos
  rw [heq, signedArea_regular] at hneg; have hsin_pos : 0 < Real.sin (2 * Real.pi / 4) := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact zero_lt_one
  have harea_nonneg : 0 ≤ 2⁻¹ * (4 : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / 4) := by positivity
  linarith

/-- Negative witness: the equilateral `4`-gon `Polygon.planarRhombus` is NOT regular. -/
theorem not_isRegular_planarRhombus : ¬ planarRhombus.IsRegular stdPlaneOrientation := by
  intro hreg; refine not_isCospherical_planarRhombus ?_
  rcases isRegular_iff_exists_regular.mp hreg with
    ⟨c, r, θ₀, _, heq⟩ | ⟨c, r, θ₀, _, heq⟩
  · rw [heq]; exact isCospherical_regular 4 c r θ₀
  · rw [← isCospherical_reverse_iff, heq]; exact isCospherical_regular 4 c r θ₀

end Witnesses

end DiscreteFourierAndIsoperimetric

end Polygon
