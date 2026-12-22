module

public import PaperLib.Geometry.SubRiemannian.HeisenbergMetric

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric-Coordinate Heisenberg Group, Carnot–Carathéodory Geometry, and Horizontal Calculus

Symmetric-coordinate model of the first Heisenberg group on `ℝ × ℝ × ℝ` with group law
`(x, y, z) · (x', y', z') = (x + x', y + y', z + z' + (x y' - x' y) / 2)`, Lie isomorphism
`Heisenberg.symmToNil` to `TauCeti.Nil`, parabolic dilations, `SO(2)` rotations, exact
Carnot–Carathéodory metric (`Heisenberg.ccEDist`, `Heisenberg.ccDist`, `Heisenberg.WithCCMetric`),
box/Korányi norm equivalences, local Euclidean–CC comparison, ball volume scaling, geodesic signed
Carnot–Carathéodory distance, and horizontal differential calculus (`vecX`, `vecY`, `vecT`,
`derivX`, `derivY`, `horizGrad`, `horizDiv`, `horizLift`, `eucDiv`).

## Main declarations

- `Heisenberg.symmToNil`, `Heisenberg.symmMul`, `Heisenberg.symmInv`, `Heisenberg.symmLeftMul`,
  `Heisenberg.symmRightMul`, `Heisenberg.symmDilation`, `Heisenberg.symmRot`,
  `Heisenberg.rotMatrix`, `Heisenberg.measurePreserving_symmLeftMul`,
  `Heisenberg.measurePreserving_symmRightMul`, `Heisenberg.measurePreserving_symmInv`,
  `Heisenberg.measurePreserving_symmRot`, `Heisenberg.volume_image_symmDilation`,
  `Heisenberg.integral_comp_symmDilation`.
- `Heisenberg.ccEDist`, `Heisenberg.ccDist`, `Heisenberg.ccBall`, `Heisenberg.ccClosedBall`,
  `Heisenberg.WithCCMetric`, `Heisenberg.toCC`, `Heisenberg.ofCC`,
  `Heisenberg.toNilSubRiemannian`, `Heisenberg.WithCCMetric.homeomorphProd`,
  `Heisenberg.ccDist_symmRot`, `Heisenberg.boxNorm`, `Heisenberg.koranyiNormSymm`,
  `Heisenberg.ccDist_symmDilation_self_le`, `Heisenberg.exists_euclidean_ccDist_comparison`,
  `Heisenberg.volume_ccBall`, `Heisenberg.volume_ccClosedBall_eq_volume_ccBall`.
- `Heisenberg.ccInfDist`, `Heisenberg.signedCCDist`,
  `Heisenberg.abs_signedCCDist_eq_ccInfDist_frontier`, `Heisenberg.signedCCDist_lipschitz`,
  `Heisenberg.signedCCDist_symmRot`, `Heisenberg.signedCCDist_anti`,
  `Heisenberg.signedCCDist_lt_of_closure_subset_interior`.
- `Heisenberg.vecX`, `Heisenberg.vecY`, `Heisenberg.vecT`, `Heisenberg.derivX`,
  `Heisenberg.derivY`, `Heisenberg.derivT`, `Heisenberg.horizGrad`, `Heisenberg.horizDiv`,
  `Heisenberg.horizLift`, `Heisenberg.eucDiv`, `Heisenberg.horizDiv_eq_eucDiv_horizLift`,
  `Heisenberg.integral_horizDiv_eq_zero`, `Heisenberg.horizDiv_comp_symmLeftMul`,
  `Heisenberg.horizDiv_comp_symmDilation`, `Heisenberg.horizDiv_rot`, `Heisenberg.horizDiv_smul`,
  `Heisenberg.ccDist_symmMul_x_le`, `Heisenberg.ccDist_symmMul_y_le`,
  `Heisenberg.hasDerivAt_comp_symmMul_x`, `Heisenberg.hasDerivAt_comp_symmMul_y`.
-/
public section
open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
noncomputable section
namespace Heisenberg
/-! ### 1. Symmetric-Coordinate Group Law, Isomorphism to `TauCeti.Nil`, and Measures -/
section SymmetricGroupAndMeasures
/-- Equivalence `(x, y, z) ↦ Nil.mk x y (z + x * y / 2)` from `ℝ³` to `TauCeti.Nil`. -/
@[expose] def symmToNil : ℝ × ℝ × ℝ ≃ TauCeti.Nil where
  toFun p := TauCeti.Nil.mk p.1 p.2.1 (p.2.2 + p.1 * p.2.1 / 2)
  invFun p := (p.x, p.y, p.z - p.x * p.y / 2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
@[simp, grind =] lemma symmToNil_apply (p : ℝ × ℝ × ℝ) :
    symmToNil p = TauCeti.Nil.mk p.1 p.2.1 (p.2.2 + p.1 * p.2.1 / 2) := rfl
@[simp, grind =] lemma symmToNil_symm_apply (p : TauCeti.Nil) :
    symmToNil.symm p = (p.x, p.y, p.z - p.x * p.y / 2) := rfl
/-- Symmetric Heisenberg multiplication `(x, y, z) · (x', y', z')`. -/
@[expose] def symmMul (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2)
lemma symmMul_def (p q : ℝ × ℝ × ℝ) :
    symmMul p q = (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2) :=
  rfl
@[simp, grind =] lemma symmMul_fst (p q : ℝ × ℝ × ℝ) : (symmMul p q).1 = p.1 + q.1 := rfl
@[simp, grind =] lemma symmMul_snd_fst (p q : ℝ × ℝ × ℝ) : (symmMul p q).2.1 = p.2.1 + q.2.1 := rfl
@[simp, grind =] lemma symmMul_snd_snd (p q : ℝ × ℝ × ℝ) :
    (symmMul p q).2.2 = p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2 := rfl
/-- Group inversion `(x, y, z)⁻¹ = (-x, -y, -z)` in symmetric Heisenberg coordinates. -/
@[expose] def symmInv (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-p.1, -p.2.1, -p.2.2)
lemma symmInv_def (p : ℝ × ℝ × ℝ) : symmInv p = (-p.1, -p.2.1, -p.2.2) := rfl
lemma symmInv_eq_neg (p : ℝ × ℝ × ℝ) : symmInv p = -p := rfl
@[simp, grind =] lemma symmInv_fst (p : ℝ × ℝ × ℝ) : (symmInv p).1 = -p.1 := rfl
@[simp, grind =] lemma symmInv_snd_fst (p : ℝ × ℝ × ℝ) : (symmInv p).2.1 = -p.2.1 := rfl
@[simp, grind =] lemma symmInv_snd_snd (p : ℝ × ℝ × ℝ) : (symmInv p).2.2 = -p.2.2 := rfl
/-- Associativity of `symmMul`. -/
theorem symmMul_assoc (p q r : ℝ × ℝ × ℝ) :
    symmMul (symmMul p q) r = symmMul p (symmMul q r) := by ext <;> simp <;> ring
@[simp, grind =] theorem symmMul_zero (p : ℝ × ℝ × ℝ) : symmMul p 0 = p := by ext <;> simp
@[simp, grind =] theorem zero_symmMul (p : ℝ × ℝ × ℝ) : symmMul 0 p = p := by ext <;> simp
@[simp, grind =] theorem symmMul_inv_self (p : ℝ × ℝ × ℝ) : symmMul p (symmInv p) = 0 := by
  ext <;> simp
@[simp, grind =] theorem symmInv_mul_self (p : ℝ × ℝ × ℝ) : symmMul (symmInv p) p = 0 := by
  ext <;> simp
@[simp, grind =] theorem symmInv_zero : symmInv 0 = 0 := by ext <;> simp
@[simp, grind =] theorem symmInv_symmInv (p : ℝ × ℝ × ℝ) : symmInv (symmInv p) = p := by
  ext <;> simp
/-- Anti-homomorphism law `symmInv (symmMul p q) = symmMul (symmInv q) (symmInv p)`. -/
theorem symmInv_symmMul (p q : ℝ × ℝ × ℝ) :
    symmInv (symmMul p q) = symmMul (symmInv q) (symmInv p) := by ext <;> simp; ring
/-- `symmToNil` intertwines `symmMul` with multiplication in `TauCeti.Nil`. -/
@[grind =] theorem symmToNil_symmMul (p q : ℝ × ℝ × ℝ) :
    symmToNil (symmMul p q) = symmToNil p * symmToNil q := by ext <;> simp; ring
/-- `symmToNil` maps `0` to `1 : TauCeti.Nil`. -/
@[grind =] theorem symmToNil_zero : symmToNil 0 = 1 := by ext <;> simp
/-- `symmToNil` intertwines `symmInv` with inversion in `TauCeti.Nil`. -/
@[grind =] theorem symmToNil_symmInv (p : ℝ × ℝ × ℝ) :
    symmToNil (symmInv p) = (symmToNil p)⁻¹ := by ext <;> simp; ring
/-- Left translation by `p` in symmetric Heisenberg coordinates. -/
@[expose] def symmLeftMul (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := symmMul p q
lemma symmLeftMul_def (p q : ℝ × ℝ × ℝ) : symmLeftMul p q = symmMul p q := rfl
/-- Right translation by `p` in symmetric Heisenberg coordinates. -/
@[expose] def symmRightMul (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := symmMul q p
lemma symmRightMul_def (p q : ℝ × ℝ × ℝ) : symmRightMul p q = symmMul q p := rfl
@[simp, grind =] lemma symmLeftMul_inv_cancel (p q : ℝ × ℝ × ℝ) :
    symmLeftMul (symmInv p) (symmLeftMul p q) = q := by
  rw [symmLeftMul_def, symmLeftMul_def, ← symmMul_assoc, symmInv_mul_self, zero_symmMul]
@[simp, grind =] lemma symmLeftMul_cancel_inv (p q : ℝ × ℝ × ℝ) :
    symmLeftMul p (symmLeftMul (symmInv p) q) = q := by
  rw [symmLeftMul_def, symmLeftMul_def, ← symmMul_assoc, symmMul_inv_self, zero_symmMul]
private lemma isAddHaarMeasure_volume_prod3 :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; infer_instance
private def prod3EquivFin3 : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  invFun v := (v 0, v 1, v 2)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
private lemma det_linearMap_prod3 (f : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :
    LinearMap.det f =
      let e0 := f (1, 0, 0); let e1 := f (0, 1, 0); let e2 := f (0, 0, 1)
      e0.1 * e1.2.1 * e2.2.2 - e0.1 * e2.2.1 * e1.2.2 - e1.1 * e0.2.1 * e2.2.2 +
        e1.1 * e2.2.1 * e0.2.2 + e2.1 * e0.2.1 * e1.2.2 - e2.1 * e1.2.1 * e0.2.2 := by
  have hconj := (LinearMap.det_conj f prod3EquivFin3).symm
  rw [hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    prod3EquivFin3, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk, Pi.single_apply]
  norm_num
private lemma measurePreserving_linearMap_of_abs_det_eq_one (f : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (hdet : |LinearMap.det f| = 1) : MeasurePreserving f volume volume := by
  have := isAddHaarMeasure_volume_prod3; refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
  have hne : LinearMap.det f ≠ 0 := by intro h; rw [h, abs_zero] at hdet; norm_num at hdet
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]
private def symmLeftMulLinear (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun q := (q.1, q.2.1, q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2)
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
private lemma symmLeftMul_eq_add_linear (p : ℝ × ℝ × ℝ) :
    symmLeftMul p = (fun r ↦ p + r) ∘ symmLeftMulLinear p := by
  funext q; ext <;> simp [symmLeftMul, symmLeftMulLinear]; ring
private def symmRightMulLinear (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun q := (q.1, q.2.1, q.2.2 + (q.1 * p.2.1 - p.1 * q.2.1) / 2)
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
private lemma symmRightMul_eq_add_linear (p : ℝ × ℝ × ℝ) :
    symmRightMul p = (fun r ↦ p + r) ∘ symmRightMulLinear p := by
  funext q; ext <;> simp [symmRightMul, symmRightMulLinear] <;> ring
/-- Left translation `symmLeftMul p` is `C^n` smooth for every `n : ℕ∞ω`. -/
theorem contDiff_symmLeftMul {n : ℕ∞ω} (p : ℝ × ℝ × ℝ) : ContDiff ℝ n (symmLeftMul p) := by
  rw [symmLeftMul_eq_add_linear]
  exact contDiff_const.add (symmLeftMulLinear p).toContinuousLinearMap.contDiff
/-- Left translation `symmLeftMul p` preserves convexity of subsets of `ℝ × ℝ × ℝ`. -/
theorem symmLeftMul_convex (p : ℝ × ℝ × ℝ) {s : Set (ℝ × ℝ × ℝ)} (hs : Convex ℝ s) :
    Convex ℝ (symmLeftMul p '' s) := by
  rw [symmLeftMul_eq_add_linear, Set.image_comp]
  exact (hs.linear_image (symmLeftMulLinear p)).translate p
/-- Left translation `symmLeftMul p` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_symmLeftMul (p : ℝ × ℝ × ℝ) :
    MeasurePreserving (symmLeftMul p) volume volume := by
  have := isAddHaarMeasure_volume_prod3; rw [symmLeftMul_eq_add_linear]
  exact (measurePreserving_add_left volume p).comp
    (measurePreserving_linearMap_of_abs_det_eq_one _ (by
      rw [det_linearMap_prod3]; simp [symmLeftMulLinear]))
/-- Right translation `symmRightMul p` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_symmRightMul (p : ℝ × ℝ × ℝ) :
    MeasurePreserving (symmRightMul p) volume volume := by
  have := isAddHaarMeasure_volume_prod3; rw [symmRightMul_eq_add_linear]
  exact (measurePreserving_add_left volume p).comp
    (measurePreserving_linearMap_of_abs_det_eq_one _ (by
      rw [det_linearMap_prod3]; simp [symmRightMulLinear]))
/-- Inversion `symmInv` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_symmInv : MeasurePreserving symmInv volume volume := by
  change MeasurePreserving (-LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) volume volume
  exact measurePreserving_linearMap_of_abs_det_eq_one _ (by rw [det_linearMap_prod3]; norm_num)
/-- Parabolic Carnot dilation `δ_r(x, y, z) = (r x, r y, r ^ 2 z)` in symmetric coordinates,
transported from `TauCeti.Nil.dilation` along `symmToNil`. -/
@[expose] def symmDilation (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  symmToNil.symm (TauCeti.Nil.dilation r (symmToNil p))
lemma symmDilation_def (r : ℝ) (p : ℝ × ℝ × ℝ) :
    symmDilation r p = (r * p.1, r * p.2.1, r ^ 2 * p.2.2) := by
  ext <;> simp [symmDilation]; ring
@[simp, grind =] lemma symmDilation_fst (r : ℝ) (p : ℝ × ℝ × ℝ) :
    (symmDilation r p).1 = r * p.1 := by simp [symmDilation]
@[simp, grind =] lemma symmDilation_snd_fst (r : ℝ) (p : ℝ × ℝ × ℝ) :
    (symmDilation r p).2.1 = r * p.2.1 := by simp [symmDilation]
@[simp, grind =] lemma symmDilation_snd_snd (r : ℝ) (p : ℝ × ℝ × ℝ) :
    (symmDilation r p).2.2 = r ^ 2 * p.2.2 := by simp [symmDilation]; ring
@[simp, grind =] theorem symmDilation_zero (p : ℝ × ℝ × ℝ) : symmDilation 0 p = 0 := by
  ext <;> simp
@[simp, grind =] theorem symmDilation_one (p : ℝ × ℝ × ℝ) : symmDilation 1 p = p := by
  ext <;> simp
@[simp, grind =] theorem symmDilation_apply_zero (r : ℝ) : symmDilation r 0 = 0 := by
  ext <;> simp
/-- Multiplicative composition law for parabolic dilations. -/
theorem symmDilation_symmDilation (r s : ℝ) (p : ℝ × ℝ × ℝ) :
    symmDilation r (symmDilation s p) = symmDilation (r * s) p := by ext <;> simp <;> ring
/-- Parabolic dilations are group homomorphisms for `symmMul`. -/
theorem symmDilation_symmMul (r : ℝ) (p q : ℝ × ℝ × ℝ) :
    symmDilation r (symmMul p q) = symmMul (symmDilation r p) (symmDilation r q) := by
  ext <;> simp <;> ring
/-- Parabolic dilations commute with `symmInv`. -/
theorem symmDilation_symmInv (r : ℝ) (p : ℝ × ℝ × ℝ) :
    symmDilation r (symmInv p) = symmInv (symmDilation r p) := by ext <;> simp
/-- `symmToNil` intertwines `symmDilation r` with `TauCeti.Nil.dilation r`. -/
@[grind =] theorem symmToNil_symmDilation (r : ℝ) (p : ℝ × ℝ × ℝ) :
    symmToNil (symmDilation r p) = TauCeti.Nil.dilation r (symmToNil p) :=
  symmToNil.apply_symm_apply _
private def symmDilationLinear (r : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun := symmDilation r
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
private lemma det_symmDilationLinear (r : ℝ) : LinearMap.det (symmDilationLinear r) = r ^ 4 := by
  rw [det_linearMap_prod3]; simp [symmDilationLinear]; ring
/-- Parabolic dilation `symmDilation r` scales Lebesgue measure by `|r| ^ 4`. -/
theorem volume_image_symmDilation (r : ℝ) (E : Set (ℝ × ℝ × ℝ)) :
    volume (symmDilation r '' E) = ENNReal.ofReal (|r| ^ 4) * volume E := by
  have := isAddHaarMeasure_volume_prod3; change volume ((symmDilationLinear r) '' E) = _
  rw [Measure.addHaar_image_linearMap volume (symmDilationLinear r) E,
    det_symmDilationLinear, abs_pow]
/-- Integral change of variables under parabolic dilation `symmDilation r` (`r ≠ 0`). -/
theorem integral_comp_symmDilation {r : ℝ} (hr : r ≠ 0) (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ p, f (symmDilation r p) = |r|⁻¹ ^ 4 * ∫ p, f p := by
  have := isAddHaarMeasure_volume_prod3; have hdet : LinearMap.det (symmDilationLinear r) ≠ 0 := by
    rw [det_symmDilationLinear]; exact pow_ne_zero 4 hr
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    ((symmDilationLinear r).equivOfDetNeZero
      hdet).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal (|r|⁻¹ ^ 4) • volume := by
    change Measure.map (symmDilationLinear r) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, det_symmDilationLinear,
      abs_inv, abs_pow, inv_pow]
  have hint := (integral_map_equiv (μ := volume) e f).symm
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint
  exact hint
/-- Rotation around the vertical `z`-axis by angle `θ` in symmetric Heisenberg coordinates. -/
@[expose] def symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2.1, Real.sin θ * p.1 + Real.cos θ * p.2.1, p.2.2)
lemma symmRot_def (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    symmRot θ p =
      (Real.cos θ * p.1 - Real.sin θ * p.2.1, Real.sin θ * p.1 + Real.cos θ * p.2.1, p.2.2) :=
  rfl
@[simp, grind =] lemma symmRot_fst (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    (symmRot θ p).1 = Real.cos θ * p.1 - Real.sin θ * p.2.1 := rfl
@[simp, grind =] lemma symmRot_snd_fst (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    (symmRot θ p).2.1 = Real.sin θ * p.1 + Real.cos θ * p.2.1 := rfl
@[simp, grind =] lemma symmRot_snd_snd (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    (symmRot θ p).2.2 = p.2.2 := rfl
/-- Rotation composition law `symmRot (θ₁ + θ₂) p = symmRot θ₁ (symmRot θ₂ p)`. -/
theorem symmRot_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    symmRot (θ₁ + θ₂) p = symmRot θ₁ (symmRot θ₂ p) := by
  ext <;> simp [Real.cos_add, Real.sin_add] <;> ring
@[simp, grind =] theorem symmRot_zero (p : ℝ × ℝ × ℝ) : symmRot 0 p = p := by ext <;> simp
@[simp, grind =] theorem symmRot_apply_zero (θ : ℝ) : symmRot θ 0 = 0 := by ext <;> simp
@[simp, grind =] theorem symmRot_neg_symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    symmRot (-θ) (symmRot θ p) = p := by rw [← symmRot_add, neg_add_cancel, symmRot_zero]
@[simp, grind =] theorem symmRot_symmRot_neg (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    symmRot θ (symmRot (-θ) p) = p := by rw [← symmRot_add, add_neg_cancel, symmRot_zero]
/-- `symmRot θ` is a group automorphism for `symmMul`. -/
theorem symmRot_symmMul (θ : ℝ) (p q : ℝ × ℝ × ℝ) :
    symmRot θ (symmMul p q) = symmMul (symmRot θ p) (symmRot θ q) := by
  ext
  · simp; ring
  · simp; ring
  · simp only [symmRot_snd_snd, symmMul_snd_snd, symmRot_fst, symmRot_snd_fst]
    linear_combination (p.1 * q.2.1 - q.1 * p.2.1) / 2 * (Real.cos_sq_add_sin_sq θ).symm
/-- `symmRot θ` commutes with `symmInv`. -/
theorem symmRot_symmInv (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    symmRot θ (symmInv p) = symmInv (symmRot θ p) := by ext <;> simp <;> ring
/-- `symmRot θ` commutes with parabolic dilations `symmDilation r`. -/
theorem symmRot_symmDilation (θ r : ℝ) (p : ℝ × ℝ × ℝ) :
    symmRot θ (symmDilation r p) = symmDilation r (symmRot θ p) := by ext <;> simp <;> ring
private def symmRotLinear (θ : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun := symmRot θ
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
/-- Rotation `symmRot θ` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_symmRot (θ : ℝ) : MeasurePreserving (symmRot θ) volume volume := by
  refine measurePreserving_linearMap_of_abs_det_eq_one (symmRotLinear θ) ?_
  have hdet : LinearMap.det (symmRotLinear θ) = 1 := by
    rw [det_linearMap_prod3]
    simp only [symmRotLinear, LinearMap.coe_mk, AddHom.coe_mk, symmRot_fst, symmRot_snd_fst,
      symmRot_snd_snd]
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [hdet, abs_one]
/-- The `2 × 2` planar rotation matrix by angle `θ` as an element of `O(2)`. -/
@[expose] def rotMatrix (θ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ⟩
@[simp] lemma rotMatrix_00 (θ : ℝ) : (rotMatrix θ).val 0 0 = Real.cos θ := rfl
@[simp] lemma rotMatrix_01 (θ : ℝ) : (rotMatrix θ).val 0 1 = -Real.sin θ := rfl
@[simp] lemma rotMatrix_10 (θ : ℝ) : (rotMatrix θ).val 1 0 = Real.sin θ := rfl
@[simp] lemma rotMatrix_11 (θ : ℝ) : (rotMatrix θ).val 1 1 = Real.cos θ := rfl
@[simp] lemma det_rotMatrix (θ : ℝ) : (rotMatrix θ).val.det = 1 := by
  rw [Matrix.det_fin_two]; simp only [rotMatrix_00, rotMatrix_01, rotMatrix_10, rotMatrix_11]
  linear_combination Real.cos_sq_add_sin_sq θ
/-- `symmToNil` intertwines `symmRot θ` with `TauCeti.Nil.orthogonalMulAut (rotMatrix θ)`. -/
theorem symmToNil_symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    symmToNil (symmRot θ p) = TauCeti.Nil.orthogonalMulAut (rotMatrix θ) (symmToNil p) := by
  ext <;> simp only [symmToNil_apply, symmRot_fst, symmRot_snd_fst, symmRot_snd_snd,
    TauCeti.Nil.x_mk, TauCeti.Nil.y_mk, TauCeti.Nil.z_mk, TauCeti.Nil.x_orthogonalMulAut,
    TauCeti.Nil.y_orthogonalMulAut, TauCeti.Nil.z_orthogonalMulAut, rotMatrix_00, rotMatrix_01,
    rotMatrix_10, rotMatrix_11, det_rotMatrix] <;> ring
end SymmetricGroupAndMeasures
/-! ### 2. Orthogonal Sub-Riemannian Isometries on `TauCeti.Nil` -/
section OrthogonalSubRiemannianIsometry
private lemma mfderiv_orthogonalToIsom_mem_horizontalDistribution
    (g : Matrix.orthogonalGroup (Fin 2) ℝ) (q : TauCeti.Nil)
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q} (hv : v ∈ TauCeti.Nil.horizontalDistribution q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Nil.orthogonalToIsom g) q v ∈
      TauCeti.Nil.horizontalDistribution (TauCeti.Nil.orthogonalToIsom g q) := by
  let xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let a := g.val 0 0; let b := g.val 0 1; let c := g.val 1 0; let d := g.val 1 1
  let f1 : (ℝ × ℝ × ℝ) → ℝ := fun r ↦ a * r.1 + b * r.2.1
  let f2 : (ℝ × ℝ × ℝ) → ℝ := fun r ↦ c * r.1 + d * r.2.1
  let f3 : (ℝ × ℝ × ℝ) → ℝ := fun r ↦
    g.val.det * (r.2.2 - (1 / 2 : ℝ) * (r.1 * r.2.1)) + (1 / 2 : ℝ) * (f1 r * f2 r)
  let r0 := TauCeti.Nil.toProd q
  have hf1 : HasFDerivAt f1 (a • xL + b • yL) r0 :=
    (xL.hasFDerivAt.const_mul a).add (yL.hasFDerivAt.const_mul b)
  have hf2 : HasFDerivAt f2 (c • xL + d • yL) r0 :=
    (xL.hasFDerivAt.const_mul c).add (yL.hasFDerivAt.const_mul d)
  have hf3 : HasFDerivAt f3
      (g.val.det • (zL - (1 / 2 : ℝ) • (r0.1 • yL + r0.2.1 • xL)) +
        (1 / 2 : ℝ) • (f1 r0 • (c • xL + d • yL) + f2 r0 • (a • xL + b • yL))) r0 :=
    ((zL.hasFDerivAt.sub ((xL.hasFDerivAt.mul yL.hasFDerivAt).const_mul (1 / 2 : ℝ))).const_mul
      g.val.det).add ((hf1.mul hf2).const_mul (1 / 2 : ℝ))
  have hfun : (TauCeti.Nil.toProd ∘ TauCeti.Nil.orthogonalToIsom g ∘ TauCeti.Nil.toProd.symm) =
      fun r ↦ (f1 r, f2 r, f3 r) := by
    funext r
    ext <;> simp [f1, f2, f3, a, b, c, d, TauCeti.Nil.orthogonalToIsom_apply,
      TauCeti.Nil.x_orthogonalMulAut, TauCeti.Nil.y_orthogonalMulAut,
      TauCeti.Nil.z_orthogonalMulAut, TauCeti.Nil.fst_toProd, TauCeti.Nil.fst_snd_toProd,
      TauCeti.Nil.snd_snd_toProd]; ring
  have hf := hf1.prodMk (hf2.prodMk hf3)
  rw [← hfun] at hf
  rw [TauCeti.Nil.mem_horizontalDistribution_iff, ← TauCeti.Nil.fderiv_toProd_conj_apply, hf.fderiv]
  simp only [a, b, c, d, f1, f2, r0, xL, yL, zL, TauCeti.Nil.orthogonalToIsom_apply,
    TauCeti.Nil.x_orthogonalMulAut, Matrix.det_fin_two, ContinuousLinearMap.prod_apply,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_comp, Function.comp_apply, TauCeti.Nil.fst_toProd,
    TauCeti.Nil.fst_snd_toProd, smul_eq_mul]
  rw [TauCeti.Nil.mem_horizontalDistribution_iff.mp hv]; ring
private lemma subRiemannianEDist_orthogonalToIsom_le (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    (a b : TauCeti.Nil) :
    TauCeti.Nil.subRiemannianEDist (TauCeti.Nil.orthogonalToIsom g a)
      (TauCeti.Nil.orthogonalToIsom g b) ≤ TauCeti.Nil.subRiemannianEDist a b := by
  let F := TauCeti.Nil.orthogonalToIsom g; refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨η, h0, h1, hη, hηhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hc
  have hFc1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 F := F.contMDiff.of_le (by simp)
  have hηd := hη.mdifferentiable one_ne_zero; have hFd := hFc1.mdifferentiable one_ne_zero
  have hcomp_hor :
      Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.horizontalDistribution (F ∘ η) :=
    Manifold.isHorizontalCurve_iff.mpr fun t ↦ by
      rw [mfderiv_comp t (hFd (η t)) (hηd t), ContinuousLinearMap.comp_apply]
      exact mfderiv_orthogonalToIsom_mem_horizontalDistribution g (η t)
        (Manifold.isHorizontalCurve_iff.mp hηhor t)
  have hpath : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) (F ∘ η) 0 1 =
      Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    refine lintegral_congr fun t ↦ ?_
    rw [mfderiv_comp t (hFd (η t)) (hηd t), ContinuousLinearMap.comp_apply,
      ← ofReal_norm, ← ofReal_norm]
    congr 1; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, F.inner_mfderiv]
  exact ((Manifold.carnotCaratheodoryEDist_le_pathELength (hFc1.comp hη).contMDiffOn
    (hcomp_hor.isHorizontalCurveOn ((hFc1.comp hη).mdifferentiable one_ne_zero) (Icc 0 1))
    (congrArg F h0) (congrArg F h1) zero_le_one).trans_eq hpath).trans_lt hlen
/-- Every orthogonal automorphism `TauCeti.Nil.orthogonalMulAut g` (`g ∈ O(2)`) preserves
`TauCeti.Nil.subRiemannianEDist`. -/
theorem subRiemannianEDist_orthogonalMulAut (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    (a b : TauCeti.Nil) :
    TauCeti.Nil.subRiemannianEDist (TauCeti.Nil.orthogonalMulAut g a)
      (TauCeti.Nil.orthogonalMulAut g b) = TauCeti.Nil.subRiemannianEDist a b := by
  refine le_antisymm (by simpa only [TauCeti.Nil.orthogonalToIsom_apply] using
    subRiemannianEDist_orthogonalToIsom_le g a b) ?_
  have hinv := subRiemannianEDist_orthogonalToIsom_le g⁻¹
    (TauCeti.Nil.orthogonalMulAut g a) (TauCeti.Nil.orthogonalMulAut g b)
  simp only [TauCeti.Nil.orthogonalToIsom_apply, ← MulEquiv.trans_apply, ← MulAut.mul_def,
    ← map_mul, inv_mul_cancel, map_one] at hinv
  exact hinv
end OrthogonalSubRiemannianIsometry
/-! ### 3. Carnot–Carathéodory Metric, Homogeneous Norms, and Volume Scaling -/
section CarnotCaratheodoryMetricAndNorms
/-- Extended Carnot–Carathéodory distance on `ℝ × ℝ × ℝ` pulled back along `symmToNil`. -/
@[expose] def ccEDist (p q : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  TauCeti.Nil.subRiemannianEDist (symmToNil p) (symmToNil q)
lemma ccEDist_def (p q : ℝ × ℝ × ℝ) :
    ccEDist p q = TauCeti.Nil.subRiemannianEDist (symmToNil p) (symmToNil q) := rfl
@[simp, grind =] lemma ccEDist_self (p : ℝ × ℝ × ℝ) : ccEDist p p = 0 :=
  TauCeti.Nil.subRiemannianEDist_self _
lemma ccEDist_comm (p q : ℝ × ℝ × ℝ) : ccEDist p q = ccEDist q p :=
  TauCeti.Nil.subRiemannianEDist_comm _ _
lemma ccEDist_triangle (p q r : ℝ × ℝ × ℝ) : ccEDist p r ≤ ccEDist p q + ccEDist q r :=
  TauCeti.Nil.subRiemannianEDist_triangle _ _ _
@[simp] lemma ccEDist_ne_top (p q : ℝ × ℝ × ℝ) : ccEDist p q ≠ ⊤ :=
  TauCeti.Nil.subRiemannianEDist_ne_top _ _
@[simp] lemma ccEDist_eq_zero_iff {p q : ℝ × ℝ × ℝ} : ccEDist p q = 0 ↔ p = q := by
  rw [ccEDist_def, TauCeti.Nil.subRiemannianEDist_eq_zero_iff, symmToNil.injective.eq_iff]
@[simp] theorem ccEDist_symmMul_left (p q q' : ℝ × ℝ × ℝ) :
    ccEDist (symmMul p q) (symmMul p q') = ccEDist q q' := by
  simp only [ccEDist_def, symmToNil_symmMul, TauCeti.Nil.subRiemannianEDist_mul_left]
/-- Carnot dilation homogeneity for `ccEDist`. -/
theorem ccEDist_symmDilation (r : ℝ) (p q : ℝ × ℝ × ℝ) :
    ccEDist (symmDilation r p) (symmDilation r q) = ENNReal.ofReal |r| * ccEDist p q := by
  simp only [ccEDist_def, symmToNil_symmDilation, TauCeti.Nil.subRiemannianEDist_dilation]
@[simp] theorem ccEDist_symmRot (θ : ℝ) (p q : ℝ × ℝ × ℝ) :
    ccEDist (symmRot θ p) (symmRot θ q) = ccEDist p q := by
  simp only [ccEDist_def, symmToNil_symmRot, subRiemannianEDist_orthogonalMulAut]
/-- Real-valued Carnot–Carathéodory distance on symmetric Heisenberg coordinates `ℝ × ℝ × ℝ`. -/
@[expose] def ccDist (p q : ℝ × ℝ × ℝ) : ℝ := (ccEDist p q).toReal
lemma ccDist_def (p q : ℝ × ℝ × ℝ) : ccDist p q = (ccEDist p q).toReal := rfl
lemma ofReal_ccDist (p q : ℝ × ℝ × ℝ) : ENNReal.ofReal (ccDist p q) = ccEDist p q :=
  ENNReal.ofReal_toReal (ccEDist_ne_top p q)
/-- Nonnegativity of `ccDist`. -/
theorem ccDist_nonneg (p q : ℝ × ℝ × ℝ) : 0 ≤ ccDist p q := ENNReal.toReal_nonneg
@[simp, grind =] theorem ccDist_self (p : ℝ × ℝ × ℝ) : ccDist p p = 0 := by simp [ccDist_def]
/-- Symmetry of `ccDist`. -/
theorem ccDist_comm (p q : ℝ × ℝ × ℝ) : ccDist p q = ccDist q p := by
  rw [ccDist_def, ccDist_def, ccEDist_comm]
/-- Triangle inequality for `ccDist`. -/
theorem ccDist_triangle (p q r : ℝ × ℝ × ℝ) : ccDist p r ≤ ccDist p q + ccDist q r := by
  rw [ccDist_def, ccDist_def, ccDist_def,
    ← ENNReal.toReal_add (ccEDist_ne_top _ _) (ccEDist_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ccEDist_ne_top _ _, ccEDist_ne_top _ _⟩)
    (ccEDist_triangle p q r)
@[simp, grind =] theorem ccDist_eq_zero {p q : ℝ × ℝ × ℝ} : ccDist p q = 0 ↔ p = q := by
  rw [ccDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left (ccEDist_ne_top p q), ccEDist_eq_zero_iff]
@[simp] theorem ccDist_symmMul_left (p q q' : ℝ × ℝ × ℝ) :
    ccDist (symmMul p q) (symmMul p q') = ccDist q q' := by
  rw [ccDist_def, ccDist_def, ccEDist_symmMul_left]
/-- Carnot dilation homogeneity `ccDist (δ_r p) (δ_r q) = |r| * ccDist p q`. -/
theorem ccDist_symmDilation (r : ℝ) (p q : ℝ × ℝ × ℝ) :
    ccDist (symmDilation r p) (symmDilation r q) = |r| * ccDist p q := by
  rw [ccDist_def, ccDist_def, ccEDist_symmDilation, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg r)]
@[simp] theorem ccDist_symmRot (θ : ℝ) (p q : ℝ × ℝ × ℝ) :
    ccDist (symmRot θ p) (symmRot θ q) = ccDist p q := by
  rw [ccDist_def, ccDist_def, ccEDist_symmRot]
/-- Open Carnot–Carathéodory ball of center `p` and radius `r` in `ℝ × ℝ × ℝ`. -/
@[expose] def ccBall (p : ℝ × ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ × ℝ) := {q | ccDist p q < r}
/-- Closed Carnot–Carathéodory ball of center `p` and radius `r` in `ℝ × ℝ × ℝ`. -/
@[expose] def ccClosedBall (p : ℝ × ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ × ℝ) := {q | ccDist p q ≤ r}
lemma ccBall_def (p : ℝ × ℝ × ℝ) (r : ℝ) : ccBall p r = {q | ccDist p q < r} := rfl
lemma ccClosedBall_def (p : ℝ × ℝ × ℝ) (r : ℝ) : ccClosedBall p r = {q | ccDist p q ≤ r} := rfl
@[simp, grind =] lemma mem_ccBall {p q : ℝ × ℝ × ℝ} {r : ℝ} : q ∈ ccBall p r ↔ ccDist p q < r :=
  Iff.rfl
@[simp, grind =] lemma mem_ccClosedBall {p q : ℝ × ℝ × ℝ} {r : ℝ} :
    q ∈ ccClosedBall p r ↔ ccDist p q ≤ r := Iff.rfl
/-- Type synonym for `ℝ × ℝ × ℝ` equipped with the exact Carnot–Carathéodory metric `ccDist`,
transported from `TauCeti.Nil.WithSubRiemannianMetric` along `symmToNil`. -/
@[expose] def WithCCMetric : Type := TauCeti.Nil.WithSubRiemannianMetric
/-- Wraps a point of `ℝ × ℝ × ℝ` into `WithCCMetric`. -/
@[expose] def toCC : ℝ × ℝ × ℝ ≃ WithCCMetric :=
  symmToNil.trans TauCeti.Nil.toSubRiemannian
/-- Extracts the underlying point of `ℝ × ℝ × ℝ` from `WithCCMetric`. -/
@[expose] def ofCC : WithCCMetric ≃ ℝ × ℝ × ℝ :=
  TauCeti.Nil.ofSubRiemannian.trans symmToNil.symm
@[simp] lemma toCC_symm : toCC.symm = ofCC := rfl
@[simp] lemma ofCC_symm : ofCC.symm = toCC := rfl
@[simp, grind =] lemma ofCC_toCC (p : ℝ × ℝ × ℝ) : ofCC (toCC p) = p := by
  change symmToNil.symm
    (TauCeti.Nil.ofSubRiemannian (TauCeti.Nil.toSubRiemannian (symmToNil p))) = p
  rw [TauCeti.Nil.ofSubRiemannian_toSubRiemannian, symmToNil.symm_apply_apply]
@[simp, grind =] lemma toCC_ofCC (p : WithCCMetric) : toCC (ofCC p) = p := by
  let p' : TauCeti.Nil.WithSubRiemannianMetric := p
  change TauCeti.Nil.toSubRiemannian
    (symmToNil (symmToNil.symm (TauCeti.Nil.ofSubRiemannian p'))) = p'
  rw [symmToNil.apply_symm_apply, TauCeti.Nil.toSubRiemannian_ofSubRiemannian]
/-- `WithCCMetric` is nonempty. -/
instance instNonemptyWithCCMetric : Nonempty WithCCMetric := ⟨toCC 0⟩
/-- `WithCCMetric` is nontrivial (`toCC 0 ≠ toCC (1, 0, 0)`). -/
instance instNontrivialWithCCMetric : Nontrivial WithCCMetric :=
  ⟨toCC 0, toCC (1, 0, 0), fun h ↦ by
    have h1 := congrArg Prod.fst (toCC.injective h); norm_num at h1⟩
/-- `MetricSpace` structure on `WithCCMetric` given by `ccDist`. -/
instance instMetricSpaceWithCCMetric : MetricSpace WithCCMetric :=
  inferInstanceAs (MetricSpace TauCeti.Nil.WithSubRiemannianMetric)
lemma dist_withCCMetric_def (x y : WithCCMetric) : dist x y = ccDist (ofCC x) (ofCC y) := by
  let x' : TauCeti.Nil.WithSubRiemannianMetric := x
  let y' : TauCeti.Nil.WithSubRiemannianMetric := y
  have h := TauCeti.Nil.dist_withSubRiemannianMetric_def x' y'
  change dist x' y' = _
  rw [h, ccDist_def, ccEDist_def]
  change (TauCeti.Nil.subRiemannianEDist (TauCeti.Nil.ofSubRiemannian x')
      (TauCeti.Nil.ofSubRiemannian y')).toReal =
    (TauCeti.Nil.subRiemannianEDist (symmToNil (symmToNil.symm (TauCeti.Nil.ofSubRiemannian x')))
      (symmToNil (symmToNil.symm (TauCeti.Nil.ofSubRiemannian y')))).toReal
  rw [symmToNil.apply_symm_apply, symmToNil.apply_symm_apply]
@[simp, grind =] lemma dist_toCC (p q : ℝ × ℝ × ℝ) : dist (toCC p) (toCC q) = ccDist p q := by
  rw [dist_withCCMetric_def, ofCC_toCC, ofCC_toCC]
@[simp, grind =] lemma edist_withCCMetric_eq (x y : WithCCMetric) :
    edist x y = ccEDist (ofCC x) (ofCC y) := by
  rw [edist_dist, dist_withCCMetric_def, ofReal_ccDist]
/-- Isometric equivalence `WithCCMetric ≃ᵢ TauCeti.Nil.WithSubRiemannianMetric`. -/
@[expose] def toNilSubRiemannian : WithCCMetric ≃ᵢ TauCeti.Nil.WithSubRiemannianMetric :=
  IsometryEquiv.refl _
@[simp, grind =] lemma toNilSubRiemannian_apply (x : WithCCMetric) :
    toNilSubRiemannian x = TauCeti.Nil.toSubRiemannian (symmToNil (ofCC x)) := by
  let x' : TauCeti.Nil.WithSubRiemannianMetric := x
  change x' = TauCeti.Nil.toSubRiemannian
    (symmToNil (symmToNil.symm (TauCeti.Nil.ofSubRiemannian x')))
  rw [symmToNil.apply_symm_apply, TauCeti.Nil.toSubRiemannian_ofSubRiemannian]
@[simp, grind =] lemma toNilSubRiemannian_symm_apply (y : TauCeti.Nil.WithSubRiemannianMetric) :
    toNilSubRiemannian.symm y = toCC (symmToNil.symm (TauCeti.Nil.ofSubRiemannian y)) := by
  change y = TauCeti.Nil.toSubRiemannian (symmToNil (symmToNil.symm
    (TauCeti.Nil.ofSubRiemannian y)))
  rw [symmToNil.apply_symm_apply, TauCeti.Nil.toSubRiemannian_ofSubRiemannian]
/-- `WithCCMetric` is a complete metric space. -/
instance instCompleteSpaceWithCCMetric : CompleteSpace WithCCMetric :=
  inferInstanceAs (CompleteSpace TauCeti.Nil.WithSubRiemannianMetric)
/-- `WithCCMetric` is metric doubling. -/
instance instIsDoublingWithCCMetric : Metric.IsDoubling WithCCMetric :=
  inferInstanceAs (Metric.IsDoubling TauCeti.Nil.WithSubRiemannianMetric)
/-- `WithCCMetric` is a proper metric space. -/
instance instProperSpaceWithCCMetric : ProperSpace WithCCMetric :=
  inferInstanceAs (ProperSpace TauCeti.Nil.WithSubRiemannianMetric)
/-- `WithCCMetric` is a geodesic metric space. -/
instance instIsGeodesicSpaceWithCCMetric : TauCeti.IsGeodesicSpace WithCCMetric :=
  inferInstanceAs (TauCeti.IsGeodesicSpace TauCeti.Nil.WithSubRiemannianMetric)
/-- Canonical homeomorphism `WithCCMetric ≃ₜ ℝ × ℝ × ℝ`. -/
@[expose] def WithCCMetric.homeomorphProd : WithCCMetric ≃ₜ ℝ × ℝ × ℝ where
  toEquiv := ofCC
  continuous_toFun := by
    change Continuous ofCC
    have hcomp : (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 - r.1 * r.2.1 / 2)) ∘
        (TauCeti.Nil.WithSubRiemannianMetric.homeomorphProd ∘ toNilSubRiemannian) = ofCC := by
      funext x; ext <;> simp
    rw [← hcomp]
    exact (by fun_prop : Continuous fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 - r.1 * r.2.1 / 2)).comp
      (TauCeti.Nil.WithSubRiemannianMetric.homeomorphProd.continuous.comp
        toNilSubRiemannian.continuous)
  continuous_invFun := by
    change Continuous toCC; have hcomp : toNilSubRiemannian.symm ∘
        (TauCeti.Nil.WithSubRiemannianMetric.homeomorphProd.symm ∘
          fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) = toCC := by
      funext p; apply ofCC.injective; ext <;> simp
    rw [← hcomp]; exact toNilSubRiemannian.symm.continuous.comp
      (TauCeti.Nil.WithSubRiemannianMetric.homeomorphProd.symm.continuous.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)))
@[simp, grind =] lemma WithCCMetric.homeomorphProd_apply (x : WithCCMetric) :
    WithCCMetric.homeomorphProd x = ofCC x := rfl
@[simp, grind =] lemma WithCCMetric.homeomorphProd_symm_apply (p : ℝ × ℝ × ℝ) :
    WithCCMetric.homeomorphProd.symm p = toCC p := rfl
/-- The anisotropic box homogeneous norm `max (√(x ^ 2 + y ^ 2)) (2 * √|z|)` on `ℝ × ℝ × ℝ`. -/
@[expose] def boxNorm (p : ℝ × ℝ × ℝ) : ℝ := max √(p.1 ^ 2 + p.2.1 ^ 2) (2 * √|p.2.2|)
lemma boxNorm_def (p : ℝ × ℝ × ℝ) :
    boxNorm p = max √(p.1 ^ 2 + p.2.1 ^ 2) (2 * √|p.2.2|) := rfl
/-- Nonnegativity of `boxNorm`. -/
theorem boxNorm_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ boxNorm p := le_max_of_le_left (Real.sqrt_nonneg _)
@[simp, grind =] theorem boxNorm_zero : boxNorm 0 = 0 := by simp [boxNorm]
@[simp, grind =] theorem boxNorm_symmInv (p : ℝ × ℝ × ℝ) : boxNorm (symmInv p) = boxNorm p := by
  simp [boxNorm]
/-- Degree-one homogeneity of `boxNorm` under `symmDilation`. -/
theorem boxNorm_symmDilation (r : ℝ) (p : ℝ × ℝ × ℝ) :
    boxNorm (symmDilation r p) = |r| * boxNorm p := by
  have h1 : √((r * p.1) ^ 2 + (r * p.2.1) ^ 2) = |r| * √(p.1 ^ 2 + p.2.1 ^ 2) := by
    rw [show (r * p.1) ^ 2 + (r * p.2.1) ^ 2 = r ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  have h2 : 2 * √|r ^ 2 * p.2.2| = |r| * (2 * √|p.2.2|) := by
    rw [abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg |r|), Real.sqrt_sq (abs_nonneg r)]; ring
  simp only [boxNorm_def, symmDilation_fst, symmDilation_snd_fst, symmDilation_snd_snd, h1, h2]
  exact (mul_max_of_nonneg _ _ (abs_nonneg r)).symm
@[simp] theorem boxNorm_symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) : boxNorm (symmRot θ p) = boxNorm p := by
  simp only [boxNorm_def, symmRot_fst, symmRot_snd_fst, symmRot_snd_snd]
  congr 2; linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * Real.cos_sq_add_sin_sq θ
/-- Korányi–Cygan homogeneous norm `((x ^ 2 + y ^ 2) ^ 2 + 16 * z ^ 2) ^ (1 / 4)` on `ℝ³`,
transported from `TauCeti.HeisenbergGroup.koranyiNorm` along `symmToNil` and `toHeisenberg`. -/
@[expose] def koranyiNormSymm (p : ℝ × ℝ × ℝ) : ℝ :=
  TauCeti.HeisenbergGroup.koranyiNorm (TauCeti.Nil.toHeisenberg (symmToNil p))
lemma koranyiNormSymm_def (p : ℝ × ℝ × ℝ) :
    koranyiNormSymm p = ((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) ^ ((1 : ℝ) / 4) := by
  have hbz :
      TauCeti.HeisenbergGroup.balancedZ (TauCeti.Nil.toHeisenberg (symmToNil p)) = p.2.2 := by
    rw [TauCeti.HeisenbergGroup.balancedZ_def]; simp
  rw [koranyiNormSymm, TauCeti.HeisenbergGroup.koranyiNorm_eq_rpow, hbz]; simp
/-- `koranyiNormSymm` coincides with `TauCeti.HeisenbergGroup.koranyiNorm` via `symmToNil`. -/
theorem koranyiNormSymm_eq_koranyiNorm (p : ℝ × ℝ × ℝ) :
    koranyiNormSymm p =
      TauCeti.HeisenbergGroup.koranyiNorm (TauCeti.Nil.toHeisenberg (symmToNil p)) := rfl
/-- Nonnegativity of `koranyiNormSymm`. -/
theorem koranyiNormSymm_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ koranyiNormSymm p := by
  rw [koranyiNormSymm_eq_koranyiNorm]; exact TauCeti.HeisenbergGroup.koranyiNorm_nonneg _
@[simp, grind =] theorem koranyiNormSymm_zero : koranyiNormSymm 0 = 0 := by
  rw [koranyiNormSymm_eq_koranyiNorm, symmToNil_zero, map_one,
    TauCeti.HeisenbergGroup.koranyiNorm_one]
private lemma ccDist_koranyi_pair (p q : ℝ × ℝ × ℝ) :
    koranyiNormSymm (symmMul (symmInv p) q) / 3 ≤ ccDist p q ∧
      ccDist p q ≤ 6 * koranyiNormSymm (symmMul (symmInv p) q) := by
  have h := TauCeti.Nil.dist_toWithKoranyi_div_three_le_and_le_six_mul
    (TauCeti.Nil.toSubRiemannian (symmToNil p)) (TauCeti.Nil.toSubRiemannian (symmToNil q))
  rwa [TauCeti.Nil.toWithKoranyi_apply, TauCeti.Nil.toWithKoranyi_apply,
    TauCeti.Nil.ofSubRiemannian_toSubRiemannian, TauCeti.Nil.ofSubRiemannian_toSubRiemannian,
    TauCeti.HeisenbergGroup.dist_toKoranyi, ← map_inv, ← map_mul, ← symmToNil_symmInv,
    ← symmToNil_symmMul, ← koranyiNormSymm_eq_koranyiNorm, TauCeti.Nil.dist_toSubRiemannian] at h
/-- Global lower Korányi comparison `koranyiNormSymm (p⁻¹ · q) / 3 ≤ ccDist p q`. -/
theorem koranyiNormSymm_div_three_le_ccDist (p q : ℝ × ℝ × ℝ) :
    koranyiNormSymm (symmMul (symmInv p) q) / 3 ≤ ccDist p q := (ccDist_koranyi_pair p q).1
/-- Global upper Korányi comparison `ccDist p q ≤ 6 * koranyiNormSymm (p⁻¹ · q)`. -/
theorem ccDist_le_six_mul_koranyiNormSymm (p q : ℝ × ℝ × ℝ) :
    ccDist p q ≤ 6 * koranyiNormSymm (symmMul (symmInv p) q) := (ccDist_koranyi_pair p q).2
private lemma two_mul_sqrt_abs_pow_four (z : ℝ) : (2 * √|z|) ^ 4 = 16 * z ^ 2 := by
  rw [mul_pow, show √|z| ^ 4 = (√|z| ^ 2) ^ 2 by ring, Real.sq_sqrt (abs_nonneg _), sq_abs]
  norm_num
private lemma rpow_two_quarter_le_two : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
  have hr := Real.rpow_le_rpow (by norm_num) (show (2 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
/-- Lower comparison `boxNorm p ≤ koranyiNormSymm p`. -/
theorem boxNorm_le_koranyiNormSymm (p : ℝ × ℝ × ℝ) : boxNorm p ≤ koranyiNormSymm p := by
  have h4 : boxNorm p ^ 4 ≤ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 := by
    rw [boxNorm_def]
    rcases max_cases √(p.1 ^ 2 + p.2.1 ^ 2) (2 * √|p.2.2|) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · rw [show √(p.1 ^ 2 + p.2.1 ^ 2) ^ 4 = (√(p.1 ^ 2 + p.2.1 ^ 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]; linarith [sq_nonneg p.2.2]
    · rw [two_mul_sqrt_abs_pow_four]; linarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]
  have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast (boxNorm p) 4, ← Real.rpow_mul (boxNorm_nonneg p)] at hr
  norm_num at hr; rw [koranyiNormSymm_def]; exact hr
/-- Upper comparison `koranyiNormSymm p ≤ 2 ^ (1 / 4) * boxNorm p`. -/
theorem koranyiNormSymm_le_rpow_two_mul_boxNorm (p : ℝ × ℝ × ℝ) :
    koranyiNormSymm p ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * boxNorm p := by
  have h1 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 ≤ boxNorm p ^ 4 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _ : _ ≤ boxNorm p) 4
    rwa [show √(p.1 ^ 2 + p.2.1 ^ 2) ^ 4 = (√(p.1 ^ 2 + p.2.1 ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)] at hpow
  have h2 : 16 * p.2.2 ^ 2 ≤ boxNorm p ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) (le_max_right _ _ : _ ≤ boxNorm p) 4
    rwa [two_mul_sqrt_abs_pow_four] at hpow
  have hr := Real.rpow_le_rpow (by positivity) (by linarith :
    (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 ≤ 2 * boxNorm p ^ 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (boxNorm p) 4,
    ← Real.rpow_mul (boxNorm_nonneg p)] at hr
  norm_num at hr; rw [koranyiNormSymm_def]; exact hr
/-- Dilation displacement bound:
`ccDist p (symmDilation r p) ≤ 12 * boxNorm p * max |r - 1| √|r ^ 2 - 1|`. -/
theorem ccDist_symmDilation_self_le (r : ℝ) (p : ℝ × ℝ × ℝ) :
    ccDist p (symmDilation r p) ≤ 12 * boxNorm p * max |r - 1| √|r ^ 2 - 1| := by
  let u := symmMul (symmInv p) (symmDilation r p)
  have hu : u = ((r - 1) * p.1, (r - 1) * p.2.1, (r ^ 2 - 1) * p.2.2) := by
    ext <;> simp [u] <;> ring
  set M := max |r - 1| √|r ^ 2 - 1|; have hbox_u : boxNorm u ≤ boxNorm p * M := by
    rw [boxNorm_def, hu]; refine max_le ?_ ?_
    · rw [show ((r - 1) * p.1) ^ 2 + ((r - 1) * p.2.1) ^ 2 =
        (r - 1) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) (boxNorm_nonneg p)
    · rw [show 2 * √|(r ^ 2 - 1) * p.2.2| = (2 * √|p.2.2|) * √|r ^ 2 - 1| by
        rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]; ring]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.sqrt_nonneg _) (boxNorm_nonneg p)
  have h12 : 6 * koranyiNormSymm u ≤ 12 * boxNorm u := by
    have hk := koranyiNormSymm_le_rpow_two_mul_boxNorm u
    have h2 := mul_le_mul_of_nonneg_right rpow_two_quarter_le_two (boxNorm_nonneg u); linarith
  have hcc := ccDist_le_six_mul_koranyiNormSymm p (symmDilation r p)
  linarith [mul_le_mul_of_nonneg_left hbox_u (show (0 : ℝ) ≤ 12 by norm_num)]
private lemma abs_coords_le_norm (p : ℝ × ℝ × ℝ) : |p.1| ≤ ‖p‖ ∧ |p.2.1| ≤ ‖p‖ ∧ |p.2.2| ≤ ‖p‖ := by
  have h := norm_prod_le_iff.mp (le_refl ‖p‖); have h2 := norm_prod_le_iff.mp h.2
  exact ⟨by simpa [Real.norm_eq_abs] using h.1, by simpa [Real.norm_eq_abs] using h2.1,
    by simpa [Real.norm_eq_abs] using h2.2⟩
/-- Local Euclidean–Carnot–Carathéodory comparison on any bounded subset `Ω ⊆ ℝ × ℝ × ℝ`. -/
theorem exists_euclidean_ccDist_comparison {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ p ∈ Ω, ∀ q ∈ Ω,
      c₁ * dist p q ≤ ccDist p q ∧ ccDist p q ≤ c₂ * √(dist p q) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let R : ℝ := max R₀ 1; have hR1 : 1 ≤ R := le_max_right R₀ 1; have hRpos : 0 < R := by linarith
  have hnorm_le : ∀ p ∈ Ω, ‖p‖ ≤ R := fun p hp ↦ by
    have h := Metric.mem_closedBall.mp (hR₀ hp); rw [dist_zero_right] at h
    exact h.trans (le_max_left R₀ 1)
  refine ⟨(9 * R)⁻¹, by positivity, 24 * √(1 + R), by positivity, fun p hp q hq ↦ ?_⟩
  set u := symmMul (symmInv p) q; have hu1 : u.1 = q.1 - p.1 := by simp [u]; ring
  have hu2 : u.2.1 = q.2.1 - p.2.1 := by simp [u]; ring
  have hu3 : u.2.2 = (q.2.2 - p.2.2) + (u.1 * p.2.1 - p.1 * u.2.1) / 2 := by simp [u]; ring
  obtain ⟨hp1, hp2, hp3⟩ := abs_coords_le_norm p; obtain ⟨hq1, hq2, hq3⟩ := abs_coords_le_norm q
  have hpR := hnorm_le p hp; have hqR := hnorm_le q hq; have hd_nn : 0 ≤ dist p q := dist_nonneg
  have hdist_norm : ‖q - p‖ = dist p q := by rw [← dist_eq_norm, dist_comm]
  obtain ⟨hdx0, hdy0, hdz0⟩ := abs_coords_le_norm (q - p); rw [hdist_norm] at hdx0 hdy0 hdz0
  have hdx : |u.1| ≤ dist p q := hu1 ▸ hdx0; have hdy : |u.2.1| ≤ dist p q := hu2 ▸ hdy0
  have hdz : |q.2.2 - p.2.2| ≤ dist p q := hdz0; have hd_2R : dist p q ≤ 2 * R := by
    have htri := dist_triangle p 0 q; rw [dist_zero_right, dist_zero_left] at htri; linarith
  have hcross : ∀ {A : ℝ}, 0 ≤ A → |u.1| ≤ A → |u.2.1| ≤ A →
      |(u.1 * p.2.1 - p.1 * u.2.1) / 2| ≤ R * A := fun hA h1 h2 ↦ by
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    have htri := abs_sub (u.1 * p.2.1) (p.1 * u.2.1); rw [abs_mul, abs_mul] at htri
    have hm1 := mul_le_mul h1 (hp2.trans hpR) (abs_nonneg _) hA
    have hm2 := mul_le_mul (hp1.trans hpR) h2 (abs_nonneg _) hRpos.le; linarith
  have hK_nn : 0 ≤ koranyiNormSymm u := koranyiNormSymm_nonneg u
  have hK_box : boxNorm u ≤ koranyiNormSymm u := boxNorm_le_koranyiNormSymm u
  have hu1_K : |u.1| ≤ koranyiNormSymm u :=
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg u.2.1])).trans ((le_max_left _ _).trans hK_box)
  have hu2_K : |u.2.1| ≤ koranyiNormSymm u :=
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg u.1])).trans ((le_max_left _ _).trans hK_box)
  refine ⟨?_, ?_⟩
  · have habs_u1 : |u.1| ≤ 2 * R := by rw [hu1]; linarith [abs_sub q.1 p.1]
    have habs_u2 : |u.2.1| ≤ 2 * R := by rw [hu2]; linarith [abs_sub q.2.1 p.2.1]
    have habs_u3 : |u.2.2| ≤ 4 * R ^ 2 := by
      have htri := abs_add_le (q.2.2 - p.2.2) ((u.1 * p.2.1 - p.1 * u.2.1) / 2); rw [← hu3] at htri
      have h3 : |q.2.2 - p.2.2| ≤ 2 * R := by linarith [abs_sub q.2.2 p.2.2]
      have hRsq : R ≤ R ^ 2 := by nlinarith [hR1]
      linarith [hcross (by positivity) habs_u1 habs_u2]
    have hbox_4R : boxNorm u ≤ 4 * R := max_le (Real.sqrt_le_iff.mpr ⟨by positivity, by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_u1 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) habs_u2 2
      rw [sq_abs] at h1 h2; linarith [show (4 * R) ^ 2 = 16 * R ^ 2 by ring,
        show (2 * R) ^ 2 = 4 * R ^ 2 by ring, sq_nonneg R]⟩) (by
      have hs : √|u.2.2| ≤ 2 * R :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [show (2 * R) ^ 2 = 4 * R ^ 2 by ring]⟩
      linarith)
    have hK_8R : koranyiNormSymm u ≤ 8 * R := by
      have h2 := mul_le_mul_of_nonneg_right rpow_two_quarter_le_two (boxNorm_nonneg u)
      linarith [koranyiNormSymm_le_rpow_two_mul_boxNorm u]
    have hu3_K : |u.2.2| ≤ 2 * R * koranyiNormSymm u := by
      have hpow := pow_le_pow_left₀ (by positivity)
        ((le_max_right _ _).trans hK_box : 2 * √|u.2.2| ≤ koranyiNormSymm u) 2
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
      linarith [mul_le_mul_of_nonneg_right hK_8R hK_nn,
        show koranyiNormSymm u ^ 2 = koranyiNormSymm u * koranyiNormSymm u by ring]
    have hdz_K : |q.2.2 - p.2.2| ≤ 3 * R * koranyiNormSymm u := by
      have htri := abs_sub u.2.2 ((u.1 * p.2.1 - p.1 * u.2.1) / 2)
      rw [show u.2.2 - (u.1 * p.2.1 - p.1 * u.2.1) / 2 = q.2.2 - p.2.2 by linarith] at htri
      linarith [hcross hK_nn hu1_K hu2_K]
    have hdist_K : dist p q ≤ 3 * R * koranyiNormSymm u := by
      rw [← hdist_norm, norm_prod_le_iff, norm_prod_le_iff]
      have h3R : koranyiNormSymm u ≤ 3 * R * koranyiNormSymm u := by nlinarith [hR1, hK_nn]
      exact ⟨by simpa [Prod.fst_sub, Real.norm_eq_abs, ← hu1] using hu1_K.trans h3R,
        by simpa [Prod.snd_sub, Prod.fst_sub, Real.norm_eq_abs, ← hu2] using hu2_K.trans h3R,
        by simpa [Prod.snd_sub, Real.norm_eq_abs] using hdz_K⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have hcc : koranyiNormSymm u / 3 ≤ ccDist p q := koranyiNormSymm_div_three_le_ccDist p q
    have h9 := mul_le_mul_of_nonneg_left (by linarith : koranyiNormSymm u ≤ 3 * ccDist p q)
      (show 0 ≤ 3 * R by positivity)
    linarith
  · have hbox_sqrt : boxNorm u ≤ 2 * √(1 + R) * √(dist p q) := max_le (by
      have hx2 := pow_le_pow_left₀ (abs_nonneg _) hdx 2
      have hy2 := pow_le_pow_left₀ (abs_nonneg _) hdy 2; rw [sq_abs] at hx2 hy2
      have hd_sq : dist p q ^ 2 ≤ 2 * R * dist p q := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hd_2R hd_nn
      have hr := Real.sqrt_le_sqrt (by linarith : u.1 ^ 2 + u.2.1 ^ 2 ≤ 4 * (1 + R) * dist p q)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        at hr
      exact hr) (by
      have htri := abs_add_le (q.2.2 - p.2.2) ((u.1 * p.2.1 - p.1 * u.2.1) / 2); rw [← hu3] at htri
      have hr := Real.sqrt_le_sqrt
        (by linarith [hcross hd_nn hdx hdy] : |u.2.2| ≤ (1 + R) * dist p q)
      rw [Real.sqrt_mul (by positivity)] at hr; linarith)
    have hcc : ccDist p q ≤ 6 * koranyiNormSymm u := ccDist_le_six_mul_koranyiNormSymm p q
    have h12 : 6 * koranyiNormSymm u ≤ 12 * boxNorm u := by
      have h2 := mul_le_mul_of_nonneg_right rpow_two_quarter_le_two (boxNorm_nonneg u)
      linarith [koranyiNormSymm_le_rpow_two_mul_boxNorm u]
    linarith
/-- The open unit Carnot–Carathéodory ball `ccBall 0 1` has strictly positive Lebesgue measure. -/
theorem volume_ccBall_unit_pos : 0 < volume (ccBall 0 1) := by
  have hopen : IsOpen (ccBall 0 1) := by
    have heq : ccBall 0 1 = WithCCMetric.homeomorphProd.symm ⁻¹' Metric.ball (toCC 0) 1 := by
      ext q; simp [Metric.mem_ball, ccDist_comm]
    rw [heq]; exact Metric.isOpen_ball.preimage WithCCMetric.homeomorphProd.symm.continuous
  exact hopen.measure_pos volume ⟨0, by simp⟩
/-- The open unit Carnot–Carathéodory ball `ccBall 0 1` has finite Lebesgue measure. -/
theorem volume_ccBall_unit_ne_top : volume (ccBall 0 1) ≠ ⊤ := by
  have hcompact : IsCompact (ccClosedBall 0 1) := by
    have heq : ccClosedBall 0 1 =
        WithCCMetric.homeomorphProd '' Metric.closedBall (toCC 0) 1 := by
      ext q; simp only [mem_ccClosedBall, mem_image, Metric.mem_closedBall,
        WithCCMetric.homeomorphProd_apply]
      exact ⟨fun h ↦ ⟨toCC q, by simpa [ccDist_comm] using h, ofCC_toCC q⟩,
        by rintro ⟨x, hx, rfl⟩; simpa [dist_withCCMetric_def, ccDist_comm] using hx⟩
    rw [heq]; exact (isCompact_closedBall (toCC 0) 1).image WithCCMetric.homeomorphProd.continuous
  exact ((measure_mono fun _ h ↦ le_of_lt (mem_ccBall.mp h)).trans_lt
    hcompact.measure_lt_top).ne
/-- Homogeneous volume scaling of open Carnot–Carathéodory balls for `0 ≤ r`. -/
theorem volume_ccBall (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ccBall p r) = ENNReal.ofReal (r ^ 4) * volume (ccBall 0 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hemp : ccBall p 0 = ∅ := by
      ext q; simp only [mem_ccBall, mem_empty_iff_false, iff_false, not_lt]; exact ccDist_nonneg p q
    simp [hemp]
  · let eL : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
      { toFun := symmLeftMul p, invFun := symmLeftMul (symmInv p)
        left_inv := symmLeftMul_inv_cancel p, right_inv := symmLeftMul_cancel_inv p
        measurable_toFun := (contDiff_symmLeftMul p (n := 0)).continuous.measurable
        measurable_invFun := (contDiff_symmLeftMul (symmInv p) (n := 0)).continuous.measurable }
    have hsymm : ∀ q, eL.symm q = symmMul (symmInv p) q := fun _ ↦ rfl
    have hEq : ccBall p r = eL.symm ⁻¹' (symmDilation r '' ccBall 0 1) := by
      ext q; simp only [mem_ccBall, mem_preimage, mem_image, hsymm]
      constructor
      · intro hq
        refine ⟨symmDilation r⁻¹ (symmMul (symmInv p) q), ?_, ?_⟩
        · have hd : ccDist 0 (symmDilation r⁻¹ (symmMul (symmInv p) q)) =
              |r⁻¹| * ccDist 0 (symmMul (symmInv p) q) := by
            simpa [symmDilation_apply_zero] using ccDist_symmDilation r⁻¹ 0 (symmMul (symmInv p) q)
          have hshift : ccDist 0 (symmMul (symmInv p) q) = ccDist p q := by
            simpa [symmInv_mul_self] using ccDist_symmMul_left (symmInv p) p q
          rw [hd, hshift, abs_inv, abs_of_pos hr_pos, inv_mul_lt_iff₀ hr_pos, mul_one]; exact hq
        · rw [symmDilation_symmDilation, mul_inv_cancel₀ hr_pos.ne', symmDilation_one]
      · rintro ⟨w, hw, heqw⟩
        have hq : q = symmMul p (symmDilation r w) := by
          have := congrArg (symmLeftMul p) heqw.symm
          simpa [symmLeftMul_def] using (symmLeftMul_cancel_inv p q).symm.trans this
        rw [hq]
        have h1 : ccDist p (symmMul p (symmDilation r w)) = ccDist 0 (symmDilation r w) := by
          simpa [symmMul_zero] using ccDist_symmMul_left p 0 (symmDilation r w)
        have h2 : ccDist 0 (symmDilation r w) = |r| * ccDist 0 w := by
          simpa [symmDilation_apply_zero] using ccDist_symmDilation r 0 w
        rw [h1, h2, abs_of_pos hr_pos]
        exact (mul_lt_mul_of_pos_left hw hr_pos).trans_eq (mul_one r)
    have hmap : Measure.map eL.symm volume = volume :=
      (measurePreserving_symmLeftMul (symmInv p)).map_eq
    rw [hEq, ← eL.symm.map_apply, hmap, volume_image_symmDilation, abs_of_pos hr_pos]
/-- Closed Carnot–Carathéodory balls of positive radius have the same Lebesgue measure as open
balls: `volume (ccClosedBall p r) = volume (ccBall p r)` for `0 < r`. -/
theorem volume_ccClosedBall_eq_volume_ccBall (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (ccClosedBall p r) = volume (ccBall p r) := by
  refine le_antisymm ?_ (measure_mono fun _ h ↦ le_of_lt (mem_ccBall.mp h))
  have htend : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((r + 1 / ((n : ℝ) + 1)) ^ 4) * volume (ccBall 0 1))
      atTop (𝓝 (ENNReal.ofReal (r ^ 4) * volume (ccBall 0 1))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr volume_ccBall_unit_ne_top)
    have h1 : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.pow 4)
  rw [volume_ccBall p hr.le]; refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hsub : ccClosedBall p r ⊆ ccBall p (r + 1 / ((n : ℝ) + 1)) := fun q hq ↦
    mem_ccBall.mpr (lt_of_le_of_lt (mem_ccClosedBall.mp hq) (lt_add_of_pos_right r (by positivity)))
  exact (measure_mono hsub).trans_eq (volume_ccBall p (by positivity))
end CarnotCaratheodoryMetricAndNorms
/-! ### 4. Geodesic Signed Carnot–Carathéodory Distance -/
section SignedCCDistance
/-- Carnot–Carathéodory distance from a point `p` to a set `E` in `ℝ × ℝ × ℝ`. -/
@[expose] def ccInfDist (p : ℝ × ℝ × ℝ) (E : Set (ℝ × ℝ × ℝ)) : ℝ :=
  Metric.infDist (toCC p) (ofCC ⁻¹' E)
lemma ccInfDist_def (p : ℝ × ℝ × ℝ) (E : Set (ℝ × ℝ × ℝ)) :
    ccInfDist p E = Metric.infDist (toCC p) (ofCC ⁻¹' E) := rfl
/-- Nonnegativity of `ccInfDist`. -/
theorem ccInfDist_nonneg (p : ℝ × ℝ × ℝ) (E : Set (ℝ × ℝ × ℝ)) : 0 ≤ ccInfDist p E :=
  Metric.infDist_nonneg
private lemma closure_preimage_ofCC (E : Set (ℝ × ℝ × ℝ)) :
    closure (ofCC ⁻¹' E) = ofCC ⁻¹' closure E :=
  (WithCCMetric.homeomorphProd.preimage_closure E).symm
private lemma interior_preimage_ofCC (E : Set (ℝ × ℝ × ℝ)) :
    interior (ofCC ⁻¹' E) = ofCC ⁻¹' interior E :=
  (WithCCMetric.homeomorphProd.preimage_interior E).symm
private lemma frontier_preimage_ofCC (E : Set (ℝ × ℝ × ℝ)) :
    frontier (ofCC ⁻¹' E) = ofCC ⁻¹' frontier E :=
  (WithCCMetric.homeomorphProd.preimage_frontier E).symm
/-- Signed Carnot–Carathéodory distance to `E`: negative inside `E`, nonnegative outside `E`. -/
@[expose] def signedCCDist (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) : ℝ := by
  classical exact if p ∈ E then -ccInfDist p Eᶜ else ccInfDist p E
lemma signedCCDist_of_mem {E : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (hp : p ∈ E) :
    signedCCDist E p = -ccInfDist p Eᶜ := by classical simp [signedCCDist, hp]
lemma signedCCDist_of_notMem {E : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (hp : p ∉ E) :
    signedCCDist E p = ccInfDist p E := by classical simp [signedCCDist, hp]
/-- `signedCCDist E p ≤ 0` for `p ∈ E`. -/
theorem signedCCDist_nonpos_of_mem {E : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (hp : p ∈ E) :
    signedCCDist E p ≤ 0 := by rw [signedCCDist_of_mem hp]; linarith [ccInfDist_nonneg p Eᶜ]
/-- `0 ≤ signedCCDist E p` for `p ∉ E`. -/
theorem signedCCDist_nonneg_of_notMem {E : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (hp : p ∉ E) :
    0 ≤ signedCCDist E p := by rw [signedCCDist_of_notMem hp]; exact ccInfDist_nonneg p E
/-- Taking complements negates `signedCCDist`. -/
theorem signedCCDist_compl (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    signedCCDist Eᶜ p = -signedCCDist E p := by
  by_cases hp : p ∈ E
  · rw [signedCCDist_of_notMem (by simp [hp]), signedCCDist_of_mem hp, neg_neg]
  · rw [signedCCDist_of_mem (by simp [hp]), signedCCDist_of_notMem hp, compl_compl]
private lemma exists_mem_frontier_of_isGeodesicSegment {γ : ℝ → WithCCMetric} {a b : WithCCMetric}
    {S : Set WithCCMetric} (hγ : TauCeti.IsGeodesicSegment γ a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ frontier S := by
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.lipschitzOnWith.continuousOn
  by_contra hno; push Not at hno; have hdisj : Disjoint (γ '' Icc (0 : ℝ) 1) (frontier S) :=
    Set.disjoint_left.mpr fun _ ⟨t, ht, hx⟩ ↦ hx ▸ hno t ht
  have hcov : γ '' Icc (0 : ℝ) 1 ⊆ interior S ∪ interior Sᶜ := fun x hx ↦ by
    have hnf : x ∉ frontier S := Set.disjoint_left.mp hdisj hx
    by_cases hxS : x ∈ S
    · left; by_contra hni; exact hnf ⟨subset_closure hxS, hni⟩
    · right; by_contra hni; rw [interior_compl] at hni
      exact hnf ⟨not_not.mp hni, fun hi ↦ hxS (interior_subset hi)⟩
  have hmeet1 : ((γ '' Icc (0 : ℝ) 1) ∩ interior S).Nonempty := by
    refine ⟨a, ⟨0, left_mem_Icc.mpr zero_le_one, hγ.source⟩, ?_⟩
    rcases hcov ⟨0, left_mem_Icc.mpr zero_le_one, hγ.source⟩ with h1 | h2
    · exact h1
    · exact absurd (interior_subset h2) (not_not.mpr ha)
  have hmeet2 : ((γ '' Icc (0 : ℝ) 1) ∩ interior Sᶜ).Nonempty := by
    refine ⟨b, ⟨1, right_mem_Icc.mpr zero_le_one, hγ.target⟩, ?_⟩
    rcases hcov ⟨1, right_mem_Icc.mpr zero_le_one, hγ.target⟩ with h1 | h2
    · exact absurd (interior_subset h1) hb
    · exact h2
  obtain ⟨_, _, h1, h2⟩ := hconn (interior S) (interior Sᶜ) isOpen_interior isOpen_interior hcov
    hmeet1 hmeet2
  exact interior_subset h2 (interior_subset h1)
private lemma infDist_frontier_le_of_mem_compl {S : Set WithCCMetric} {x : WithCCMetric}
    (hx : x ∈ S) (hSc : Sᶜ.Nonempty) : Metric.infDist x (frontier S) ≤ Metric.infDist x Sᶜ := by
  refine (Metric.le_infDist hSc).mpr fun y hy ↦ ?_
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨t, ht, hfr⟩ := exists_mem_frontier_of_isGeodesicSegment hγ hx hy
  have hle : dist x (γ t) ≤ dist x y := by
    calc dist x (γ t) = dist (γ 0) (γ t) := by rw [hγ.source]
      _ = |0 - t| * dist x y := hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
      _ = t * dist x y := by rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
      _ = dist x y := one_mul _
  exact (Metric.infDist_le_dist_of_mem hfr).trans hle
/-- `|signedCCDist E p| = ccInfDist p (frontier E)` whenever `E` and `Eᶜ` are both nonempty. -/
theorem abs_signedCCDist_eq_ccInfDist_frontier {E : Set (ℝ × ℝ × ℝ)}
    (hE : E.Nonempty) (hEc : Eᶜ.Nonempty) (p : ℝ × ℝ × ℝ) :
    |signedCCDist E p| = ccInfDist p (frontier E) := by
  let S : Set WithCCMetric := ofCC ⁻¹' E
  have hS_ne : S.Nonempty := by obtain ⟨a, ha⟩ := hE; exact ⟨toCC a, by simpa [S] using ha⟩
  have hSc_ne : Sᶜ.Nonempty := by obtain ⟨b, hb⟩ := hEc; exact ⟨toCC b, by simpa [S] using hb⟩
  have hfr_ne : (frontier S).Nonempty := by
    obtain ⟨a, ha⟩ := hS_ne; obtain ⟨b, hb⟩ := hSc_ne
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
    obtain ⟨t, _, ht⟩ := exists_mem_frontier_of_isGeodesicSegment hγ ha hb; exact ⟨γ t, ht⟩
  rw [ccInfDist_def, ← frontier_preimage_ofCC]
  by_cases hp : p ∈ E
  · rw [signedCCDist_of_mem hp, abs_neg, abs_of_nonneg (ccInfDist_nonneg p Eᶜ), ccInfDist_def]
    refine le_antisymm ?_ (infDist_frontier_le_of_mem_compl (by simpa [S] using hp) hSc_ne)
    rw [← Metric.infDist_closure]
    exact Metric.infDist_le_infDist_of_subset (fun _ h ↦ closure_compl (s := S) ▸ h.2) hfr_ne
  · rw [signedCCDist_of_notMem hp, abs_of_nonneg (ccInfDist_nonneg p E), ccInfDist_def]
    refine le_antisymm ?_ ?_
    · rw [← Metric.infDist_closure]
      exact Metric.infDist_le_infDist_of_subset (fun _ h ↦ h.1) hfr_ne
    · simpa [frontier_compl, compl_compl] using infDist_frontier_le_of_mem_compl (S := Sᶜ)
        (x := toCC p) (by simpa [S] using hp) (by simpa [compl_compl] using hS_ne)
/-- `signedCCDist E` is 1-Lipschitz with respect to `ccDist` whenever `E` and `Eᶜ` are nonempty. -/
theorem signedCCDist_lipschitz {E : Set (ℝ × ℝ × ℝ)} (hE : E.Nonempty) (hEc : Eᶜ.Nonempty)
    (p q : ℝ × ℝ × ℝ) :
    |signedCCDist E p - signedCCDist E q| ≤ ccDist p q := by
  have habs : ∀ {s : Set WithCCMetric}, s.Nonempty →
      |Metric.infDist (toCC p) s - Metric.infDist (toCC q) s| ≤ ccDist p q := by
    intro s hs
    have hle : ∀ x y : WithCCMetric, Metric.infDist x s - dist x y ≤ Metric.infDist y s :=
      fun x y ↦ (Metric.le_infDist hs).mpr fun z hz ↦ by
        linarith [Metric.infDist_le_dist_of_mem (x := x) (s := s) hz, dist_triangle x y z]
    have h1 := hle (toCC p) (toCC q); have h2 := hle (toCC q) (toCC p)
    rw [dist_toCC] at h1; rw [dist_toCC, ccDist_comm] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcross : ∀ {a b : ℝ × ℝ × ℝ}, a ∈ E → b ∉ E →
      ccInfDist b E + ccInfDist a Eᶜ ≤ ccDist a b := by
    intro a b ha hb
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (toCC a) (toCC b)
    obtain ⟨t, ht, hfr⟩ := exists_mem_frontier_of_isGeodesicSegment (S := ofCC ⁻¹' E) hγ
      (by simpa using ha) (by simpa using hb)
    have h1 : ccInfDist a Eᶜ ≤ dist (toCC a) (γ t) := by
      rw [ccInfDist_def, ← Metric.infDist_closure]
      exact Metric.infDist_le_dist_of_mem (closure_compl (s := ofCC ⁻¹' E) ▸ hfr.2)
    have h2 : ccInfDist b E ≤ dist (toCC b) (γ t) := by
      rw [ccInfDist_def, ← Metric.infDist_closure]; exact Metric.infDist_le_dist_of_mem hfr.1
    have hd1 : dist (toCC a) (γ t) = t * ccDist a b := by
      calc dist (toCC a) (γ t) = dist (γ 0) (γ t) := by rw [hγ.source]
        _ = |0 - t| * dist (toCC a) (toCC b) := hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
        _ = t * ccDist a b := by rw [zero_sub, abs_neg, abs_of_nonneg ht.1, dist_toCC]
    have hd2 : dist (toCC b) (γ t) = (1 - t) * ccDist a b := by
      calc dist (toCC b) (γ t) = dist (γ 1) (γ t) := by rw [hγ.target]
        _ = |1 - t| * dist (toCC a) (toCC b) := hγ.dist_eq 1 (right_mem_Icc.mpr zero_le_one) t ht
        _ = (1 - t) * ccDist a b := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2), dist_toCC]
    linarith
  obtain ⟨a₀, ha₀⟩ := hE; obtain ⟨b₀, hb₀⟩ := hEc
  by_cases hp : p ∈ E <;> by_cases hq : q ∈ E
  · rw [signedCCDist_of_mem hp, signedCCDist_of_mem hq,
      show -ccInfDist p Eᶜ - -ccInfDist q Eᶜ = -(ccInfDist p Eᶜ - ccInfDist q Eᶜ) by ring, abs_neg]
    exact habs ⟨toCC b₀, by simpa using hb₀⟩
  · rw [signedCCDist_of_mem hp, signedCCDist_of_notMem hq,
      show -ccInfDist p Eᶜ - ccInfDist q E = -(ccInfDist q E + ccInfDist p Eᶜ) by ring,
      abs_neg, abs_of_nonneg (add_nonneg (ccInfDist_nonneg q E) (ccInfDist_nonneg p Eᶜ))]
    exact hcross hp hq
  · rw [signedCCDist_of_notMem hp, signedCCDist_of_mem hq, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (ccInfDist_nonneg p E) (ccInfDist_nonneg q Eᶜ)), ccDist_comm]
    exact hcross hq hp
  · rw [signedCCDist_of_notMem hp, signedCCDist_of_notMem hq]
    exact habs ⟨toCC a₀, by simpa using ha₀⟩
/-- `ccInfDist` is invariant under rotations `symmRot θ`. -/
theorem ccInfDist_symmRot (θ : ℝ) (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    ccInfDist (symmRot θ p) (symmRot θ '' E) = ccInfDist p E := by
  let R : WithCCMetric ≃ᵢ WithCCMetric :=
    { toFun := fun x ↦ toCC (symmRot θ (ofCC x)), invFun := fun x ↦ toCC (symmRot (-θ) (ofCC x))
      left_inv := fun x ↦ by
        apply ofCC.injective; simp only [ofCC_toCC, symmRot_neg_symmRot]
      right_inv := fun x ↦ by
        apply ofCC.injective; simp only [ofCC_toCC, symmRot_symmRot_neg]
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by simp [dist_withCCMetric_def] }
  have hpre : ofCC ⁻¹' (symmRot θ '' E) = R '' (ofCC ⁻¹' E) := by
    ext x; simp only [mem_preimage, mem_image, R, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨toCC a, by simpa using ha, ofCC.injective (by simpa using h)⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨ofCC y, hy, by simpa using congrArg ofCC h⟩⟩
  have hRp : R (toCC p) = toCC (symmRot θ p) := by
    simp only [R, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, ofCC_toCC]
  rw [ccInfDist_def, ccInfDist_def, hpre, ← hRp, Metric.infDist, Metric.infDist]
  exact congrArg ENNReal.toReal (Metric.infEDist_image R.isometry)
/-- `signedCCDist` is invariant under `SO(2)` rotations `symmRot θ`. -/
theorem signedCCDist_symmRot (θ : ℝ) (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    signedCCDist (symmRot θ '' E) (symmRot θ p) = signedCCDist E p := by
  have hmem : symmRot θ p ∈ symmRot θ '' E ↔ p ∈ E :=
    ⟨fun ⟨q, hq, h⟩ ↦ (by simpa using congrArg (symmRot (-θ)) h : q = p) ▸ hq,
      fun hp ↦ ⟨p, hp, rfl⟩⟩
  have hcompl : (symmRot θ '' E)ᶜ = symmRot θ '' Eᶜ := by
    ext q; simp only [mem_compl_iff, mem_image]
    exact ⟨fun h ↦ ⟨symmRot (-θ) q, fun hm ↦ h ⟨_, hm, symmRot_symmRot_neg θ q⟩,
        symmRot_symmRot_neg θ q⟩,
      fun ⟨a, ha, hq⟩ ⟨b, hb, hab⟩ ↦
        ha ((by simpa using congrArg (symmRot (-θ)) (hab.trans hq.symm) : b = a) ▸ hb)⟩
  by_cases hp : p ∈ E
  · rw [signedCCDist_of_mem (hmem.mpr hp), signedCCDist_of_mem hp, hcompl, ccInfDist_symmRot]
  · rw [signedCCDist_of_notMem (mt hmem.mp hp), signedCCDist_of_notMem hp, ccInfDist_symmRot]
/-- `signedCCDist` is antitone in `E` (when `E` and `E'ᶜ` are nonempty). -/
theorem signedCCDist_anti {E E' : Set (ℝ × ℝ × ℝ)} (hsub : E ⊆ E')
    (hE : E.Nonempty) (hEc' : E'ᶜ.Nonempty) (p : ℝ × ℝ × ℝ) :
    signedCCDist E' p ≤ signedCCDist E p := by
  by_cases hp : p ∈ E
  · rw [signedCCDist_of_mem (hsub hp), signedCCDist_of_mem hp, neg_le_neg_iff,
      ccInfDist_def, ccInfDist_def]
    obtain ⟨b, hb⟩ := hEc'
    exact Metric.infDist_le_infDist_of_subset (preimage_mono (compl_subset_compl.mpr hsub))
      ⟨toCC b, by simpa using hb⟩
  · by_cases hp' : p ∈ E'
    · exact (signedCCDist_nonpos_of_mem hp').trans (signedCCDist_nonneg_of_notMem hp)
    · rw [signedCCDist_of_notMem hp', signedCCDist_of_notMem hp, ccInfDist_def, ccInfDist_def]
      obtain ⟨a, ha⟩ := hE
      exact Metric.infDist_le_infDist_of_subset (preimage_mono hsub) ⟨toCC a, by simpa using ha⟩
private lemma exists_closer_in_open_of_geodesic {x y : WithCCMetric} {U : Set WithCCMetric}
    (hU : IsOpen U) (hyU : y ∈ U) (hxy : 0 < dist x y) : ∃ z ∈ U, dist x z < dist x y := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hcont : ContinuousWithinAt γ (Icc 0 1) 1 :=
    hγ.lipschitzOnWith.continuousOn 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont (hU.mem_nhds (hγ.target.symm ▸ hyU)))
  let t : ℝ := max (1 / 2) (1 - δ / 2)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, max_le (by norm_num) (by linarith)⟩
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  have ht_ball : t ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt1), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  refine ⟨γ t, hball ⟨ht_ball, htI⟩, ?_⟩
  calc dist x (γ t) = dist (γ 0) (γ t) := by rw [hγ.source]
    _ = |0 - t| * dist x y := hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t htI
    _ = t * dist x y := by rw [zero_sub, abs_neg, abs_of_nonneg htI.1]
    _ < 1 * dist x y := mul_lt_mul_of_pos_right ht_lt1 hxy
    _ = dist x y := one_mul _
/-- Strict monotonicity of `signedCCDist` under `closure E ⊆ interior E'`. -/
theorem signedCCDist_lt_of_closure_subset_interior {E E' : Set (ℝ × ℝ × ℝ)}
    (hsub : closure E ⊆ interior E') (hE : E.Nonempty) (hEc' : E'ᶜ.Nonempty) (p : ℝ × ℝ × ℝ) :
    signedCCDist E' p < signedCCDist E p := by
  have hEE' : E ⊆ E' := subset_closure.trans (hsub.trans interior_subset)
  let S : Set WithCCMetric := ofCC ⁻¹' E; let S' : Set WithCCMetric := ofCC ⁻¹' E'
  have hcl_sub : closure S ⊆ interior S' := by
    rw [closure_preimage_ofCC, interior_preimage_ofCC]; exact preimage_mono hsub
  by_cases hp : p ∈ E
  · rw [signedCCDist_of_mem (hEE' hp), signedCCDist_of_mem hp, neg_lt_neg_iff,
      ccInfDist_def, ccInfDist_def]
    obtain ⟨b, hb⟩ := hEc'; obtain ⟨y, hy_cl, hy_eq⟩ := isClosed_closure.exists_infDist_eq_dist
      (s := closure S'ᶜ) ⟨toCC b, subset_closure (by simpa [S'] using hb)⟩ (toCC p)
    rw [Metric.infDist_closure] at hy_eq
    have hy_not_clS : y ∉ closure S := fun hyS ↦ (closure_compl (s := S') ▸ hy_cl) (hcl_sub hyS)
    have hpy_pos : 0 < dist (toCC p) y :=
      dist_pos.mpr fun h ↦ hy_not_clS (h ▸ subset_closure (by simpa [S] using hp))
    obtain ⟨z, hz, hdz⟩ :=
      exists_closer_in_open_of_geodesic isClosed_closure.isOpen_compl hy_not_clS hpy_pos
    exact (Metric.infDist_le_dist_of_mem (fun h ↦ hz (subset_closure h))).trans_lt (hy_eq ▸ hdz)
  · by_cases hp' : p ∈ E'
    · rw [signedCCDist_of_mem hp', signedCCDist_of_notMem hp]
      have h1 := ccInfDist_nonneg p E'ᶜ; have h2 := ccInfDist_nonneg p E
      by_contra hle; push Not at hle; obtain ⟨a, ha⟩ := hE; obtain ⟨b, hb⟩ := hEc'
      have h0E : Metric.infDist (toCC p) S = 0 := by rw [← ccInfDist_def]; linarith
      have h0Ec : Metric.infDist (toCC p) S'ᶜ = 0 := by
        change ccInfDist p E'ᶜ = 0; linarith
      have hp_clS : toCC p ∈ closure S :=
        (Metric.mem_closure_iff_infDist_zero ⟨toCC a, by simpa [S] using ha⟩).mpr h0E
      have hp_clSc : toCC p ∈ closure S'ᶜ :=
        (Metric.mem_closure_iff_infDist_zero ⟨toCC b, by simpa [S'] using hb⟩).mpr h0Ec
      exact (closure_compl (s := S') ▸ hp_clSc) (hcl_sub hp_clS)
    · rw [signedCCDist_of_notMem hp', signedCCDist_of_notMem hp, ccInfDist_def, ccInfDist_def]
      obtain ⟨a, ha⟩ := hE; obtain ⟨x, hx_cl, hx_eq⟩ := isClosed_closure.exists_infDist_eq_dist
        (s := closure S) ⟨toCC a, subset_closure (by simpa [S] using ha)⟩ (toCC p)
      rw [Metric.infDist_closure] at hx_eq; have hx_int : x ∈ interior S' := hcl_sub hx_cl
      have hpx_pos : 0 < dist (toCC p) x :=
        dist_pos.mpr fun h ↦ hp' (by simpa [S'] using (h ▸ interior_subset hx_int : toCC p ∈ S'))
      obtain ⟨z, hz, hdz⟩ := exists_closer_in_open_of_geodesic isOpen_interior hx_int hpx_pos
      exact (Metric.infDist_le_dist_of_mem (interior_subset hz)).trans_lt (hx_eq ▸ hdz)
end SignedCCDistance
/-! ### 5. Horizontal Differential Operators, Divergence, and Symmetries -/
section HorizontalCalculus
/-- Left-invariant horizontal vector field `X = ∂_x - (y / 2) ∂_z` in symmetric coordinates. -/
@[expose] def vecX (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (1, 0, -p.2.1 / 2)
/-- Left-invariant horizontal vector field `Y = ∂_y + (x / 2) ∂_z` in symmetric coordinates. -/
@[expose] def vecY (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 1, p.1 / 2)
/-- Vertical central vector field `T = ∂_z` in symmetric coordinates. -/
@[expose] def vecT (_ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 0, 1)
lemma vecX_def (p : ℝ × ℝ × ℝ) : vecX p = (1, 0, -p.2.1 / 2) := rfl
lemma vecY_def (p : ℝ × ℝ × ℝ) : vecY p = (0, 1, p.1 / 2) := rfl
lemma vecT_def (p : ℝ × ℝ × ℝ) : vecT p = (0, 0, 1) := rfl
/-- Horizontal directional derivative `X f(p) = Df(p)(X(p))`. -/
@[expose] def derivX (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p (vecX p)
/-- Horizontal directional derivative `Y f(p) = Df(p)(Y(p))`. -/
@[expose] def derivY (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p (vecY p)
/-- Vertical directional derivative `T f(p) = Df(p)(T(p))`. -/
@[expose] def derivT (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p (vecT p)
lemma derivX_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : derivX f p = fderiv ℝ f p (vecX p) := rfl
lemma derivY_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : derivY f p = fderiv ℝ f p (vecY p) := rfl
lemma derivT_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : derivT f p = fderiv ℝ f p (vecT p) := rfl
/-- Horizontal gradient `∇_H f(p) = (X f(p), Y f(p))`. -/
@[expose] def horizGrad (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (derivX f p, derivY f p)
lemma horizGrad_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    horizGrad f p = (derivX f p, derivY f p) := rfl
/-- Horizontal divergence `div_H φ(p) = X φ₁(p) + Y φ₂(p)`. -/
@[expose] def horizDiv (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  derivX (fun q ↦ (φ q).1) p + derivY (fun q ↦ (φ q).2) p
lemma horizDiv_def (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    horizDiv φ p = derivX (fun q ↦ (φ q).1) p + derivY (fun q ↦ (φ q).2) p := rfl
/-- Horizontal lift of a planar section `φ : ℝ³ → ℝ²` to `φ₁ X + φ₂ Y`. -/
@[expose] def horizLift (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (φ p).1 • vecX p + (φ p).2 • vecY p
lemma horizLift_def (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    horizLift φ p = (φ p).1 • vecX p + (φ p).2 • vecY p := rfl
@[simp, grind =] lemma horizLift_fst (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    (horizLift φ p).1 = (φ p).1 := by simp [horizLift, vecX, vecY]
@[simp, grind =] lemma horizLift_snd_fst (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    (horizLift φ p).2.1 = (φ p).2 := by simp [horizLift, vecX, vecY]
@[simp, grind =] lemma horizLift_snd_snd (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    (horizLift φ p).2.2 = (φ p).1 * (-p.2.1 / 2) + (φ p).2 * (p.1 / 2) := by
  simp [horizLift, vecX, vecY]
/-- Standard Euclidean divergence `∂_x V₁ + ∂_y V₂ + ∂_z V₃` on `ℝ × ℝ × ℝ`. -/
@[expose] def eucDiv (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ (V q).1) p (1, 0, 0) +
    fderiv ℝ (fun q ↦ (V q).2.1) p (0, 1, 0) +
    fderiv ℝ (fun q ↦ (V q).2.2) p (0, 0, 1)
lemma eucDiv_def (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    eucDiv V p =
      fderiv ℝ (fun q ↦ (V q).1) p (1, 0, 0) +
        fderiv ℝ (fun q ↦ (V q).2.1) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ (V q).2.2) p (0, 0, 1) := rfl
private def coordX : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coordY : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
/-- Equivalence between horizontal divergence and Euclidean divergence of `horizLift`:
`horizDiv φ p = eucDiv (horizLift φ) p`. -/
theorem horizDiv_eq_eucDiv_horizLift {φ : ℝ × ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) : horizDiv φ p = eucDiv (horizLift φ) p := by
  have hφ1 : DifferentiableAt ℝ (fun q ↦ (φ q).1) p := differentiableAt_fst.comp p hφ
  have hφ2 : DifferentiableAt ℝ (fun q ↦ (φ q).2) p := differentiableAt_snd.comp p hφ
  have h3_eval : fderiv ℝ (fun q ↦ (horizLift φ q).2.2) p (0, 0, 1) =
      (-p.2.1 / 2) * fderiv ℝ (fun q ↦ (φ q).1) p (0, 0, 1) +
        (p.1 / 2) * fderiv ℝ (fun q ↦ (φ q).2) p (0, 0, 1) := by
    have hfun : (fun q ↦ (horizLift φ q).2.2) =
        fun q ↦ (φ q).1 * (-(2⁻¹ : ℝ) * coordY q) + (φ q).2 * ((2⁻¹ : ℝ) * coordX q) := by
      funext q; simp [coordX, coordY]; ring
    have hhd := (hφ1.hasFDerivAt.fun_mul (coordY.hasFDerivAt.const_mul (-(2⁻¹ : ℝ)))).fun_add
      (hφ2.hasFDerivAt.fun_mul (coordX.hasFDerivAt.const_mul (2⁻¹ : ℝ)))
    rw [hfun, hhd.fderiv]; simp [coordX, coordY]; ring
  have hvecX : vecX p = (1, 0, 0) + (-p.2.1 / 2) • (0, 0, 1) := by ext <;> simp [vecX]
  have hvecY : vecY p = (0, 1, 0) + (p.1 / 2) • (0, 0, 1) := by ext <;> simp [vecY]
  rw [horizDiv_def, derivX_def, derivY_def, hvecX, hvecY, map_add, map_smul, map_add, map_smul,
    smul_eq_mul, smul_eq_mul, eucDiv_def]
  simp_rw [horizLift_fst, horizLift_snd_fst]; rw [h3_eval]; ring
private lemma integral_deriv_eq_zero_of_hasCompactSupport {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) : ∫ t : ℝ, deriv h t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let A : ℝ := max R 0 + 1; have hA_pos : 0 < A := by dsimp [A]; linarith [le_max_right R 0]
  have hvanish : ∀ t, |t| ≥ A → h t = 0 := fun t ht ↦ by
    by_contra hne; have hmem : |t| ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        hR (subset_tsupport h hne)
    linarith [le_max_left R 0]
  have hderiv_vanish : ∀ t ∉ Ioc (-A) A, deriv h t = 0 := fun t ht ↦ by
    have ht_not : t ∉ tsupport h := fun hmem ↦ by
      have hb : |t| ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hmem
      exact ht ⟨by linarith [(abs_le.mp hb).1, le_max_left R 0],
        by linarith [(abs_le.mp hb).2, le_max_left R 0]⟩
    have hev : h =ᶠ[𝓝 t] 0 :=
      Filter.mem_of_superset ((isClosed_tsupport h).isOpen_compl.mem_nhds ht_not)
        fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
    simpa using hev.deriv_eq
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_vanish).symm,
    ← intervalIntegral.integral_of_le (by linarith : -A ≤ A),
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hh.differentiable one_ne_zero t)
      ((hh.continuous_deriv le_rfl).intervalIntegrable (-A) A),
    hvanish A (by rw [abs_of_pos hA_pos]),
    hvanish (-A) (by rw [abs_neg, abs_of_pos hA_pos]), sub_self]
private lemma integrable_fderiv_apply {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (v : ℝ × ℝ × ℝ) :
    Integrable (fun p ↦ fderiv ℝ g p v) :=
  ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ by
      by_contra hnot; have hev : g =ᶠ[𝓝 p] 0 :=
        Filter.mem_of_superset ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot)
          fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
      exact hp (by simp [show fderiv ℝ g p = 0 by simpa using hev.fderiv_eq])
private lemma integral_fderiv_e1_eq_zero {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∫ p : ℝ × ℝ × ℝ, fderiv ℝ g p (1, 0, 0) = 0 := by
  rw [Measure.volume_eq_prod, integral_prod_symm _ (integrable_fderiv_apply hg hsupp (1, 0, 0))]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun yz ↦ ?_); dsimp only
  have hcomp : IsCompact {x : ℝ | (x, yz) ∈ tsupport g} :=
    (hsupp.image continuous_fst).of_isClosed_subset
      ((isClosed_tsupport g).preimage (continuous_id.prodMk continuous_const))
      fun x hx ↦ ⟨(x, yz), hx, rfl⟩
  have hderiv : ∀ x : ℝ, fderiv ℝ g (x, yz) (1, 0, 0) =
      deriv (fun t : ℝ ↦ g (t, yz)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t, yz)) (1, 0, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x yz)
    exact ((hg.differentiable one_ne_zero (x, yz)).hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  simp_rw [hderiv]
  exact integral_deriv_eq_zero_of_hasCompactSupport (hg.comp (contDiff_id.prodMk contDiff_const))
    (HasCompactSupport.of_support_subset_isCompact hcomp fun _ hx ↦ subset_tsupport g hx)
private lemma integral_fderiv_by_linear_involution (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (hL_inv : ∀ p, L (L p) = p) (hdet : |LinearMap.det L| = 1) {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∫ p : ℝ × ℝ × ℝ, fderiv ℝ g p (L (1, 0, 0)) = 0 := by
  have hmp : MeasurePreserving L volume volume :=
    measurePreserving_linearMap_of_abs_det_eq_one L hdet
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    { toFun := L, invFun := L, left_inv := hL_inv, right_inv := hL_inv
      measurable_toFun := L.continuous_of_finiteDimensional.measurable
      measurable_invFun := L.continuous_of_finiteDimensional.measurable }
  have hchg := integral_map_equiv (μ := volume) e (fun p ↦ fderiv ℝ g p (L (1, 0, 0)))
  rw [show Measure.map e volume = volume from hmp.map_eq] at hchg; rw [hchg]
  have hderiv : ∀ p, fderiv ℝ g (L p) (L (1, 0, 0)) = fderiv ℝ (g ∘ L) p (1, 0, 0) := fun p ↦ by
    rw [((hg.differentiable one_ne_zero (L p)).hasFDerivAt.comp p
      L.toContinuousLinearMap.hasFDerivAt).fderiv]; rfl
  change ∫ p, fderiv ℝ g (L p) (L (1, 0, 0)) = 0; simp_rw [hderiv]
  refine integral_fderiv_e1_eq_zero (hg.comp L.toContinuousLinearMap.contDiff) ?_
  have hcomp : IsCompact (L ⁻¹' tsupport g) := by
    have heq : L ⁻¹' tsupport g = L '' tsupport g := by
      ext p; simp only [mem_preimage, mem_image]
      exact ⟨fun h ↦ ⟨L p, h, hL_inv p⟩, fun ⟨q, hq, hp⟩ ↦ by rw [← hp, hL_inv]; exact hq⟩
    rw [heq]; exact hsupp.image L.continuous_of_finiteDimensional
  exact HasCompactSupport.of_support_subset_isCompact hcomp fun _ hp ↦ subset_tsupport g hp
/-- Divergence theorem on `ℝ × ℝ × ℝ`: the integral of `horizDiv φ` vanishes for any compactly
supported `C^1` horizontal vector field `φ : ℝ × ℝ × ℝ → ℝ × ℝ`. -/
theorem integral_horizDiv_eq_zero {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ × ℝ, horizDiv φ p = 0 := by
  have heq : (fun p ↦ horizDiv φ p) = fun p ↦ eucDiv (horizLift φ) p :=
    funext fun p ↦ horizDiv_eq_eucDiv_horizLift (hφ.differentiable one_ne_zero p)
  rw [heq]; have hV : ContDiff ℝ 1 (horizLift φ) := by
    have hV_eq : horizLift φ = fun p ↦ ((φ p).1, (φ p).2,
        (φ p).1 * (-(2⁻¹ : ℝ) * coordY p) + (φ p).2 * ((2⁻¹ : ℝ) * coordX p)) := by
      funext p; ext <;> simp [coordX, coordY]; ring
    rw [hV_eq]; have h1 : ContDiff ℝ 1 (fun p ↦ (φ p).1) := contDiff_fst.comp hφ
    have h2 : ContDiff ℝ 1 (fun p ↦ (φ p).2) := contDiff_snd.comp hφ
    exact h1.prodMk (h2.prodMk ((h1.mul (contDiff_const.mul coordY.contDiff)).add
      (h2.mul (contDiff_const.mul coordX.contDiff))))
  have hV_supp : HasCompactSupport (horizLift φ) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ by
      by_contra hnot; have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hp (by ext <;> simp [h0])
  have h1c : ContDiff ℝ 1 (fun p ↦ (horizLift φ p).1) := contDiff_fst.comp hV
  have h2c : ContDiff ℝ 1 (fun p ↦ (horizLift φ p).2.1) := contDiff_fst.comp (contDiff_snd.comp hV)
  have h3c : ContDiff ℝ 1 (fun p ↦ (horizLift φ p).2.2) := contDiff_snd.comp (contDiff_snd.comp hV)
  have h1s := hV_supp.comp_left (g := Prod.fst) rfl
  have h2s := hV_supp.comp_left (g := fun v : ℝ × ℝ × ℝ ↦ v.2.1) rfl
  have h3s := hV_supp.comp_left (g := fun v : ℝ × ℝ × ℝ ↦ v.2.2) rfl
  let sw12 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun p ↦ (p.2.1, p.1, p.2.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sw13 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun p ↦ (p.2.2, p.2.1, p.1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hi1 := integrable_fderiv_apply h1c h1s (1, 0, 0)
  have hi2 := integrable_fderiv_apply h2c h2s (0, 1, 0)
  have hi3 := integrable_fderiv_apply h3c h3s (0, 0, 1)
  have hi12 : Integrable (fun p ↦ fderiv ℝ (fun q ↦ (horizLift φ q).1) p (1, 0, 0) +
      fderiv ℝ (fun q ↦ (horizLift φ q).2.1) p (0, 1, 0)) := hi1.add hi2
  have hz2 : ∫ p, fderiv ℝ (fun q ↦ (horizLift φ q).2.1) p (0, 1, 0) = 0 :=
    integral_fderiv_by_linear_involution sw12 (fun _ ↦ rfl)
      (by rw [det_linearMap_prod3]; simp [sw12]) h2c h2s
  have hz3 : ∫ p, fderiv ℝ (fun q ↦ (horizLift φ q).2.2) p (0, 0, 1) = 0 :=
    integral_fderiv_by_linear_involution sw13 (fun _ ↦ rfl)
      (by rw [det_linearMap_prod3]; simp [sw13]) h3c h3s
  simp_rw [eucDiv_def]
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_fderiv_e1_eq_zero h1c h1s, hz2, hz3]
  norm_num
/-- Left-invariance of `derivX` under `symmLeftMul p`. -/
theorem derivX_comp_symmLeftMul (p q : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (symmLeftMul p q)) :
    derivX (f ∘ symmLeftMul p) q = derivX f (symmLeftMul p q) := by
  have hL : HasFDerivAt (symmLeftMul p) (symmLeftMulLinear p).toContinuousLinearMap q := by
    rw [symmLeftMul_eq_add_linear]; simpa [Function.comp_def, add_comm] using
      ((symmLeftMulLinear p).toContinuousLinearMap.hasFDerivAt.add_const p)
  rw [derivX_def, derivX_def, (hf.hasFDerivAt.comp q hL).fderiv, ContinuousLinearMap.comp_apply]
  congr 1; ext <;> simp [symmLeftMulLinear, vecX, symmLeftMul]; ring
/-- Left-invariance of `derivY` under `symmLeftMul p`. -/
theorem derivY_comp_symmLeftMul (p q : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (symmLeftMul p q)) :
    derivY (f ∘ symmLeftMul p) q = derivY f (symmLeftMul p q) := by
  have hL : HasFDerivAt (symmLeftMul p) (symmLeftMulLinear p).toContinuousLinearMap q := by
    rw [symmLeftMul_eq_add_linear]; simpa [Function.comp_def, add_comm] using
      ((symmLeftMulLinear p).toContinuousLinearMap.hasFDerivAt.add_const p)
  rw [derivY_def, derivY_def, (hf.hasFDerivAt.comp q hL).fderiv, ContinuousLinearMap.comp_apply]
  congr 1; ext <;> simp [symmLeftMulLinear, vecY, symmLeftMul]; ring
/-- Left-invariance of `horizDiv` under `symmLeftMul p`. -/
theorem horizDiv_comp_symmLeftMul (p q : ℝ × ℝ × ℝ) {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (symmLeftMul p q)) :
    horizDiv (φ ∘ symmLeftMul p) q = horizDiv φ (symmLeftMul p q) := by
  have h1 : DifferentiableAt ℝ (fun x ↦ (φ x).1) (symmLeftMul p q) := differentiableAt_fst.comp _ hφ
  have h2 : DifferentiableAt ℝ (fun x ↦ (φ x).2) (symmLeftMul p q) := differentiableAt_snd.comp _ hφ
  rw [horizDiv_def, horizDiv_def]
  exact congrArg₂ (· + ·) (derivX_comp_symmLeftMul p q h1) (derivY_comp_symmLeftMul p q h2)
/-- Parabolic dilation scaling `derivX (f ∘ symmDilation r) p = r * derivX f (symmDilation r p)`. -/
theorem derivX_comp_symmDilation (r : ℝ) (p : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (symmDilation r p)) :
    derivX (f ∘ symmDilation r) p = r * derivX f (symmDilation r p) := by
  have hD : HasFDerivAt (symmDilation r) (symmDilationLinear r).toContinuousLinearMap p :=
    (symmDilationLinear r).toContinuousLinearMap.hasFDerivAt
  rw [derivX_def, derivX_def, (hf.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply,
    ← smul_eq_mul, ← map_smul]
  congr 1; ext <;> simp [symmDilationLinear, vecX]; ring
/-- Parabolic dilation scaling `derivY (f ∘ symmDilation r) p = r * derivY f (symmDilation r p)`. -/
theorem derivY_comp_symmDilation (r : ℝ) (p : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (symmDilation r p)) :
    derivY (f ∘ symmDilation r) p = r * derivY f (symmDilation r p) := by
  have hD : HasFDerivAt (symmDilation r) (symmDilationLinear r).toContinuousLinearMap p :=
    (symmDilationLinear r).toContinuousLinearMap.hasFDerivAt
  rw [derivY_def, derivY_def, (hf.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply,
    ← smul_eq_mul, ← map_smul]
  congr 1; ext <;> simp [symmDilationLinear, vecY]; ring
/-- Parabolic dilation scaling of `horizDiv`. -/
theorem horizDiv_comp_symmDilation (r : ℝ) (p : ℝ × ℝ × ℝ) {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (symmDilation r p)) :
    horizDiv (φ ∘ symmDilation r) p = r * horizDiv φ (symmDilation r p) := by
  have h1 : DifferentiableAt ℝ (fun q ↦ (φ q).1) (symmDilation r p) :=
    differentiableAt_fst.comp _ hφ
  have h2 : DifferentiableAt ℝ (fun q ↦ (φ q).2) (symmDilation r p) :=
    differentiableAt_snd.comp _ hφ
  rw [horizDiv_def, horizDiv_def]; change derivX ((fun q ↦ (φ q).1) ∘ symmDilation r) p +
      derivY ((fun q ↦ (φ q).2) ∘ symmDilation r) p = _
  rw [derivX_comp_symmDilation r p h1, derivY_comp_symmDilation r p h2, mul_add]
private lemma derivX_comp_symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (symmRot θ p)) :
    derivX (f ∘ symmRot θ) p =
      Real.cos θ * derivX f (symmRot θ p) + Real.sin θ * derivY f (symmRot θ p) := by
  have hR : HasFDerivAt (symmRot θ) (symmRotLinear θ).toContinuousLinearMap p :=
    (symmRotLinear θ).toContinuousLinearMap.hasFDerivAt
  rw [derivX_def, derivX_def, derivY_def, (hf.hasFDerivAt.comp p hR).fderiv,
    ContinuousLinearMap.comp_apply, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
    ← map_add]
  congr 1; ext
  · simp [symmRotLinear, vecX, vecY]
  · simp [symmRotLinear, vecX, vecY]
  · simp only [symmRotLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, symmRot_snd_snd, vecX, vecY, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      symmRot_fst, symmRot_snd_fst]
    linear_combination (p.2.1 / 2) * Real.cos_sq_add_sin_sq θ
private lemma derivY_comp_symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (symmRot θ p)) :
    derivY (f ∘ symmRot θ) p =
      -Real.sin θ * derivX f (symmRot θ p) + Real.cos θ * derivY f (symmRot θ p) := by
  have hR : HasFDerivAt (symmRot θ) (symmRotLinear θ).toContinuousLinearMap p :=
    (symmRotLinear θ).toContinuousLinearMap.hasFDerivAt
  rw [derivY_def, derivX_def, derivY_def, (hf.hasFDerivAt.comp p hR).fderiv,
    ContinuousLinearMap.comp_apply, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
    ← map_add]
  congr 1; ext
  · simp [symmRotLinear, vecX, vecY]
  · simp [symmRotLinear, vecX, vecY]
  · simp only [symmRotLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, symmRot_snd_snd, vecX, vecY, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      symmRot_fst, symmRot_snd_fst]
    linear_combination (-p.1 / 2) * Real.cos_sq_add_sin_sq θ
/-- `SO(2)` rotational equivariance of the horizontal divergence `horizDiv`. -/
theorem horizDiv_rot (θ : ℝ) (p : ℝ × ℝ × ℝ) {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (symmRot θ p)) :
    horizDiv (fun q ↦ (Real.cos θ * (φ (symmRot θ q)).1 + Real.sin θ * (φ (symmRot θ q)).2,
      -Real.sin θ * (φ (symmRot θ q)).1 + Real.cos θ * (φ (symmRot θ q)).2)) p =
      horizDiv φ (symmRot θ p) := by
  have hR : DifferentiableAt ℝ (symmRot θ) p :=
    (symmRotLinear θ).toContinuousLinearMap.differentiableAt
  have h1 : DifferentiableAt ℝ (fun q ↦ (φ q).1) (symmRot θ p) := differentiableAt_fst.comp _ hφ
  have h2 : DifferentiableAt ℝ (fun q ↦ (φ q).2) (symmRot θ p) := differentiableAt_snd.comp _ hφ
  have hc1 : DifferentiableAt ℝ (fun q ↦ (φ (symmRot θ q)).1) p := h1.comp p hR
  have hc2 : DifferentiableAt ℝ (fun q ↦ (φ (symmRot θ q)).2) p := h2.comp p hR; have hdx : derivX
      (fun q ↦ Real.cos θ * (φ (symmRot θ q)).1 + Real.sin θ * (φ (symmRot θ q)).2) p =
      Real.cos θ * derivX ((fun q ↦ (φ q).1) ∘ symmRot θ) p +
        Real.sin θ * derivX ((fun q ↦ (φ q).2) ∘ symmRot θ) p := by
    have hh := (hc1.hasFDerivAt.const_mul (Real.cos θ)).fun_add
      (hc2.hasFDerivAt.const_mul (Real.sin θ))
    rw [derivX_def, hh.fderiv]; simp [derivX_def, Function.comp_def]
  have hdy : derivY
      (fun q ↦ -Real.sin θ * (φ (symmRot θ q)).1 + Real.cos θ * (φ (symmRot θ q)).2) p =
      -Real.sin θ * derivY ((fun q ↦ (φ q).1) ∘ symmRot θ) p +
        Real.cos θ * derivY ((fun q ↦ (φ q).2) ∘ symmRot θ) p := by
    have hh := (hc1.hasFDerivAt.const_mul (-Real.sin θ)).fun_add
      (hc2.hasFDerivAt.const_mul (Real.cos θ))
    rw [derivY_def, hh.fderiv]; simp [derivY_def, Function.comp_def]
  rw [horizDiv_def, horizDiv_def]; dsimp only
  rw [hdx, hdy, derivX_comp_symmRot θ p h1, derivX_comp_symmRot θ p h2,
    derivY_comp_symmRot θ p h1, derivY_comp_symmRot θ p h2]
  linear_combination (derivX (fun q ↦ (φ q).1) (symmRot θ p) +
    derivY (fun q ↦ (φ q).2) (symmRot θ p)) * Real.cos_sq_add_sin_sq θ
/-- Product rule for horizontal divergence `horizDiv (g • φ)`. -/
theorem horizDiv_smul {g : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (hφ : DifferentiableAt ℝ φ p) :
    horizDiv (fun q ↦ g q • φ q) p =
      derivX g p * (φ p).1 + derivY g p * (φ p).2 + g p * horizDiv φ p := by
  have h1 : DifferentiableAt ℝ (fun q ↦ (φ q).1) p := differentiableAt_fst.comp p hφ
  have h2 : DifferentiableAt ℝ (fun q ↦ (φ q).2) p := differentiableAt_snd.comp p hφ
  have hm1 := (hg.hasFDerivAt.fun_mul h1.hasFDerivAt).fderiv
  have hm2 := (hg.hasFDerivAt.fun_mul h2.hasFDerivAt).fderiv
  rw [horizDiv_def, horizDiv_def, derivX_def, derivY_def, derivX_def, derivY_def]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [hm1, hm2]
  simp only [add_apply, smul_apply, smul_eq_mul, derivX_def, derivY_def]; ring
/-- Horizontal translation step bound in the `X`-direction: `ccDist p (p · (t, 0, 0)) ≤ |t|`. -/
theorem ccDist_symmMul_x_le (p : ℝ × ℝ × ℝ) (t : ℝ) :
    ccDist p (symmMul p (t, 0, 0)) ≤ |t| := by
  have h1 : ccDist p (symmMul p (t, 0, 0)) = ccDist 0 (t, 0, 0) := by
    simpa [symmMul_zero] using ccDist_symmMul_left p 0 (t, 0, 0)
  rw [h1, ccDist_def, ccEDist_def, symmToNil_zero]
  have hed : TauCeti.Nil.subRiemannianEDist 1 (symmToNil (t, 0, 0)) ≤ ENNReal.ofReal |t| := by
    simpa [symmToNil_apply] using TauCeti.Nil.subRiemannianEDist_one_mk_le t 0 0
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (abs_nonneg t))
/-- Horizontal translation step bound in the `Y`-direction: `ccDist p (p · (0, t, 0)) ≤ |t|`. -/
theorem ccDist_symmMul_y_le (p : ℝ × ℝ × ℝ) (t : ℝ) :
    ccDist p (symmMul p (0, t, 0)) ≤ |t| := by
  have h1 : ccDist p (symmMul p (0, t, 0)) = ccDist 0 (0, t, 0) := by
    simpa [symmMul_zero] using ccDist_symmMul_left p 0 (0, t, 0)
  rw [h1, ccDist_def, ccEDist_def, symmToNil_zero]
  have hed : TauCeti.Nil.subRiemannianEDist 1 (symmToNil (0, t, 0)) ≤ ENNReal.ofReal |t| := by
    simpa [symmToNil_apply] using TauCeti.Nil.subRiemannianEDist_one_mk_le 0 t 0
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (abs_nonneg t))
/-- Directional derivative along the `X`-flow `t ↦ symmMul p (t, 0, 0)` at `t = 0`. -/
theorem hasDerivAt_comp_symmMul_x (p : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (symmMul p (t, 0, 0))) (derivX f p) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ symmMul p (t, 0, 0)) (vecX p) 0 := by
    have heq : (fun t : ℝ ↦ symmMul p (t, 0, 0)) =
        fun t ↦ (p.1 + t, p.2.1, p.2.2 + (-p.2.1 / 2) * t) := by
      funext t; ext <;> simp; ring
    rw [heq, vecX_def]; have h1 : HasDerivAt (fun t : ℝ ↦ p.1 + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) p.1).fun_add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
    have h3 : HasDerivAt (fun t : ℝ ↦ p.2.2 + (-p.2.1 / 2) * t) (-p.2.1 / 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) p.2.2).fun_add
        ((hasDerivAt_id 0).const_mul (-p.2.1 / 2))).congr_deriv (by ring)
    exact h1.prodMk ((hasDerivAt_const (0 : ℝ) p.2.1).prodMk h3)
  have h0 : symmMul p (0, 0, 0) = p := symmMul_zero p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (symmMul p (0, 0, 0)) := by rw [h0]; exact hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 hcurve
/-- Directional derivative along the `Y`-flow `t ↦ symmMul p (0, t, 0)` at `t = 0`. -/
theorem hasDerivAt_comp_symmMul_y (p : ℝ × ℝ × ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (symmMul p (0, t, 0))) (derivY f p) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ symmMul p (0, t, 0)) (vecY p) 0 := by
    have heq : (fun t : ℝ ↦ symmMul p (0, t, 0)) =
        fun t ↦ (p.1, p.2.1 + t, p.2.2 + (p.1 / 2) * t) := by
      funext t; ext <;> simp; ring
    rw [heq, vecY_def]; have h2 : HasDerivAt (fun t : ℝ ↦ p.2.1 + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) p.2.1).fun_add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
    have h3 : HasDerivAt (fun t : ℝ ↦ p.2.2 + (p.1 / 2) * t) (p.1 / 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) p.2.2).fun_add
        ((hasDerivAt_id 0).const_mul (p.1 / 2))).congr_deriv (by ring)
    exact (hasDerivAt_const (0 : ℝ) p.1).prodMk (h2.prodMk h3)
  have h0 : symmMul p (0, 0, 0) = p := symmMul_zero p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (symmMul p (0, 0, 0)) := by rw [h0]; exact hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 hcurve
end HorizontalCalculus
end Heisenberg

