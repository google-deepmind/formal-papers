module

public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Tessellation

/-!
# Spin Homomorphism `PSL(2, ℝ) →* O⁺(2, 1)` and Closed Hyperbolic Surface Witness

Constructs the explicit spin homomorphism `psl2RealToLorentz : PSL(2, ℝ) →* O⁺(2, 1)`, the
equivariant isometry `upperHalfPlaneToHypSpace1 : ℍ ≃ᵢ HypSpace 1`, and the concrete closed
orientable hyperbolic surface of genus $2$ (`genusTwoManifold : ClosedHypManifold 1`) witnessing
`Nonempty (ClosedHypManifold 1)` and rank at least $2$.

## Main declarations

* `TauCeti.psl2RealToLorentz`, `TauCeti.psl2RealToLorentz_mk`,
  `TauCeti.psl2RealToLorentz_mem_special`, `TauCeti.psl2RealToLorentz_injective`,
  `TauCeti.translationLength_psl2RealToLorentz`
* `TauCeti.upperHalfPlaneToHypSpace1`, `TauCeti.upperHalfPlaneToHypSpace1_I`,
  `TauCeti.upperHalfPlaneToHypSpace1_smul`
* `TauCeti.genusTwoManifold`, `TauCeti.instNonemptyClosedHypManifoldOne`,
  `TauCeti.two_le_rank_genusTwoManifold`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix MatrixGroups Pointwise UpperHalfPlane

open PaperLib.Geometry.Hyperbolic
namespace TauCeti

section GenusTwoSurfaceWitness

private lemma norm_sq_hypVec1 (w : HypVec 1) : ‖w‖ ^ 2 = (w.fst 0) ^ 2 + w.snd ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.sq_sqrt (sq_nonneg _), sq_abs, sq_abs]

private lemma sl2UpperHorocycle_smul (s : ℝ) (z : ℍ) :
    Dynamics.sl2UpperHorocycle s • z =
      UpperHalfPlane.mk ⟨z.re + s, z.im⟩ z.im_pos := by
  ext
  simp [UpperHalfPlane.coe_specialLinearGroup_apply, Complex.ext_iff]

private lemma sl2LowerHorocycle_denom_pos (s : ℝ) (z : ℍ) :
    0 < (s * z.re + 1) ^ 2 + (s * z.im) ^ 2 := by
  by_contra hle; push Not at hle
  have hs0 : s = 0 := (mul_eq_zero.mp (by nlinarith : s * z.im = 0)).resolve_right z.im_ne_zero
  have h1 : s * z.re + 1 = 0 := by nlinarith
  rw [hs0, zero_mul, zero_add] at h1; exact one_ne_zero h1

private lemma sl2LowerHorocycle_smul (s : ℝ) (z : ℍ) :
    Dynamics.sl2LowerHorocycle s • z =
      UpperHalfPlane.mk
        ⟨(z.re * (s * z.re + 1) + z.im * (s * z.im)) / ((s * z.re + 1) ^ 2 + (s * z.im) ^ 2),
          z.im / ((s * z.re + 1) ^ 2 + (s * z.im) ^ 2)⟩
        (div_pos z.im_pos (sl2LowerHorocycle_denom_pos s z)) := by
  ext
  have hcoe : ((Dynamics.sl2LowerHorocycle s • z : ℍ) : ℂ) = z / ((s : ℂ) * z + 1) := by
    simp [UpperHalfPlane.coe_specialLinearGroup_apply]
  rw [hcoe, UpperHalfPlane.coe_mk]
  refine Complex.ext ?_ ?_
  · rw [Complex.div_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero, ← sq]
    ring
  · rw [Complex.div_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero, ← sq]
    ring

private lemma sl2ToLorentz_neg_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1) :
    sl2ToLorentz he (-1 : SL(2, ℝ)) = 1 := by
  have hw : (-1 : SL(2, ℝ)) =
      (Dynamics.sl2UpperHorocycle 1 * Dynamics.sl2LowerHorocycle (-1) *
        Dynamics.sl2UpperHorocycle 1) ^ 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hlow : lorentzLowerHorocycle ((-1 : ℝ) • e) =
      lorentzUnitInversion * lorentzUpperHorocycle ((-1 : ℝ) • e) * lorentzUnitInversion := rfl
  rw [hw, map_pow, map_mul, map_mul, sl2ToLorentz_upperHorocycle, sl2ToLorentz_lowerHorocycle,
    hlow]
  let g₀ : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    lorentzUpperHorocycle ((1 : ℝ) • e) *
      (lorentzUnitInversion * lorentzUpperHorocycle ((-1 : ℝ) • e) * lorentzUnitInversion) *
      lorentzUpperHorocycle ((1 : ℝ) • e)
  change g₀ ^ 2 = 1
  refine OrthochronousLorentz.ext fun v ↦ ?_
  rw [sq, OrthochronousLorentz.mul_apply, OrthochronousLorentz.one_apply]
  have hstep : ∀ w : ℝ × WithLp 2 (E × ℝ),
      g₀ w = (w.1, WithLp.toLp 2 (w.2.fst - (2 * ⟪w.2.fst, e⟫_ℝ) • e, -w.2.snd)) := by
    intro w
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    simp only [g₀, one_smul, neg_one_smul, OrthochronousLorentz.mul_apply,
      lorentzUnitInversion_apply, lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_apply_eq,
      LinearIsometryEquiv.coe_refl, id_eq, one_mul, inv_one, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_neg, he, one_pow, inner_add_left, inner_smul_left, inner_neg_left, inner_neg_right,
      RCLike.conj_to_real, hee, mul_one]
    refine Prod.ext (by ring) ((WithLp.ext_iff 2).mpr (Prod.ext ?_ (by ring)))
    module
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [hstep v, hstep]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, hee, mul_one, neg_neg]
  refine Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext ?_ rfl))
  have hsub : v.2.fst - (2 * ⟪v.2.fst, e⟫_ℝ) • e -
      (2 * (⟪v.2.fst, e⟫_ℝ - 2 * ⟪v.2.fst, e⟫_ℝ)) • e = v.2.fst := by module
  rw [hsub]; rfl

/-- Explicit spin group homomorphism `PSL(2, ℝ) →* OrthochronousLorentz (HypVec 1)` induced by
the symmetric-square / $2 \times 2$ symmetric-matrix congruence action of `SL(2, ℝ)`. -/
noncomputable def psl2RealToLorentz : PSL(2, ℝ) →* OrthochronousLorentz (HypVec 1) :=
  QuotientGroup.lift (Subgroup.center SL(2, ℝ))
    (sl2ToLorentz (e := (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) (by simp))
    fun c hc ↦ MonoidHom.mem_ker.mpr <| by
      obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
      have hr1 : r = 1 ∨ r = -1 := sq_eq_one_iff.mp (by simpa using hr)
      rcases hr1 with rfl | rfl
      · have hc1 : c = 1 := by
          ext i j; rw [← hrc]; fin_cases i <;> fin_cases j <;> simp
        rw [hc1, map_one]
      · have hcm1 : c = -1 := by
          ext i j; rw [← hrc]; fin_cases i <;> fin_cases j <;> simp
        rw [hcm1]; exact sl2ToLorentz_neg_one (by simp)

/-- Evaluation of `psl2RealToLorentz` on the class of an `SL(2, ℝ)` matrix. -/
@[simp] theorem psl2RealToLorentz_mk (g : SL(2, ℝ)) :
    psl2RealToLorentz (g : PSL(2, ℝ)) =
      sl2ToLorentz (e := (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
        (by simp) g := rfl

/-- Every element in the image of `psl2RealToLorentz` lies in $\mathrm{SO}^+(2, 1)$. -/
theorem psl2RealToLorentz_mem_special (g : PSL(2, ℝ)) :
    psl2RealToLorentz g ∈ specialOrthochronousLorentzSubgroup (HypVec 1) :=
  QuotientGroup.induction_on g fun A ↦
    sl2ToLorentz_mem_SO
      (e := (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) (by simp) A

/-- The hyperboloid image of a point in the upper half-plane lies on `hyperboloid (HypVec 1)`. -/
theorem upperHalfPlaneToHypSpace1_mem (z : ℍ) :
    ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im),
      WithLp.toLp 2 (EuclideanSpace.single 0 (z.re / z.im),
        (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im))) ∈ hyperboloid (HypVec 1) := by
  rw [mem_hyperboloid, minkowskiNormSq_def, norm_sq_hypVec1]
  refine ⟨by positivity [z.im_pos], ?_⟩
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.single_apply, ite_true]
  field_simp [z.im_ne_zero]; ring

/-- For any point on the hyperboloid $\mathbb{H}^2$, the null coordinate $t - x_2$ is strictly
positive. -/
theorem time_sub_snd_pos (p : HypSpace 1) :
    0 < (p.toHyperboloid : ℝ × HypVec 1).1 - (p.toHyperboloid : ℝ × HypVec 1).2.snd := by
  have hsq := p.time_sq; rw [norm_sq_hypVec1] at hsq
  have hgt :
      (p.toHyperboloid : ℝ × HypVec 1).2.snd ^ 2 < (p.toHyperboloid : ℝ × HypVec 1).1 ^ 2 := by
    nlinarith [sq_nonneg ((p.toHyperboloid : ℝ × HypVec 1).2.fst 0)]
  have habs : |(p.toHyperboloid : ℝ × HypVec 1).2.snd| < (p.toHyperboloid : ℝ × HypVec 1).1 := by
    have h := sq_lt_sq.mp hgt; rwa [abs_of_pos p.time_pos] at h
  linarith [(abs_lt.mp habs).2]

/-- Explicit `PSL(2, ℝ)`-equivariant isometry `ℍ ≃ᵢ HypSpace 1` sending `z = x + i y` to
`((x² + y² + 1) / (2y), (x / y, (x² + y² - 1) / (2y)))`. -/
noncomputable def upperHalfPlaneToHypSpace1 : ℍ ≃ᵢ HypSpace 1 where
  toFun z := HyperboloidSpace.ofHyperboloid ⟨_, upperHalfPlaneToHypSpace1_mem z⟩
  invFun p :=
    let t := (p.toHyperboloid : ℝ × HypVec 1).1
    let x₁ := (p.toHyperboloid : ℝ × HypVec 1).2.fst 0
    let x₂ := (p.toHyperboloid : ℝ × HypVec 1).2.snd
    UpperHalfPlane.mk ⟨x₁ / (t - x₂), (t - x₂)⁻¹⟩ (inv_pos.mpr (time_sub_snd_pos p))
  left_inv z := by
    ext
    simp only [HyperboloidSpace.toHyperboloid_ofHyperboloid, WithLp.toLp_fst, WithLp.toLp_snd,
      PiLp.single_apply, ite_true]
    have hdiff : (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) -
        (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) = z.im⁻¹ := by
      field_simp [z.im_ne_zero]; ring
    rw [hdiff, inv_inv, div_inv_eq_mul, div_mul_cancel₀ _ z.im_ne_zero]
    exact Complex.ext (by simp) (by simp)
  right_inv p := by
    set t := (p.toHyperboloid : ℝ × HypVec 1).1
    set x₁ := (p.toHyperboloid : ℝ × HypVec 1).2.fst 0
    set x₂ := (p.toHyperboloid : ℝ × HypVec 1).2.snd
    have hd : 0 < t - x₂ := time_sub_snd_pos p
    have hsq : t ^ 2 = 1 + x₁ ^ 2 + x₂ ^ 2 := by
      have h := p.time_sq; rw [norm_sq_hypVec1] at h; linarith
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    simp only [HyperboloidSpace.toHyperboloid_ofHyperboloid, UpperHalfPlane.mk_re,
      UpperHalfPlane.mk_im]
    refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · change ((x₁ / (t - x₂)) ^ 2 + ((t - x₂)⁻¹) ^ 2 + 1) / (2 * (t - x₂)⁻¹) = t
      field_simp [hd.ne']; nlinarith
    · ext i; obtain rfl := Fin.eq_zero i
      simp only [PiLp.single_apply, ite_true]
      change (x₁ / (t - x₂)) / (t - x₂)⁻¹ = x₁
      field_simp [hd.ne']
    · change ((x₁ / (t - x₂)) ^ 2 + ((t - x₂)⁻¹) ^ 2 - 1) / (2 * (t - x₂)⁻¹) = x₂
      field_simp [hd.ne']; nlinarith
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    refine Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg) ?_
    rw [HyperboloidSpace.cosh_dist, UpperHalfPlane.cosh_dist',
      HyperboloidSpace.toHyperboloid_ofHyperboloid, HyperboloidSpace.toHyperboloid_ofHyperboloid,
      lorentzForm_apply, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [PiLp.single_apply, ite_true, RCLike.inner_apply, conj_trivial]
    field_simp [z.im_ne_zero, w.im_ne_zero]; ring

/-- Coordinates of `(upperHalfPlaneToHypSpace1 z).toHyperboloid` in `ℝ × HypVec 1`. -/
@[simp] theorem upperHalfPlaneToHypSpace1_val (z : ℍ) :
    ((upperHalfPlaneToHypSpace1 z).toHyperboloid : ℝ × HypVec 1) =
      ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im),
        WithLp.toLp 2 (EuclideanSpace.single 0 (z.re / z.im),
          (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im))) := rfl

/-- `upperHalfPlaneToHypSpace1` sends the basepoint `I ∈ ℍ` to `HyperboloidSpace.origin`. -/
@[simp] theorem upperHalfPlaneToHypSpace1_I :
    upperHalfPlaneToHypSpace1 UpperHalfPlane.I = HyperboloidSpace.origin := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [upperHalfPlaneToHypSpace1_val, HyperboloidSpace.val_origin,
    UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  refine Prod.ext (by norm_num) ((WithLp.ext_iff 2).mpr (Prod.ext ?_ (by norm_num)))
  ext i; obtain rfl := Fin.eq_zero i; simp

private lemma upperHalfPlaneToHypSpace1_sl2_smul (g : SL(2, ℝ)) (z : ℍ) :
    upperHalfPlaneToHypSpace1 (g • z) =
      sl2ToLorentz (e := (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
        (by simp) g • upperHalfPlaneToHypSpace1 z := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he1 : ‖e1‖ = 1 := by simp [e1]
  let H : Subgroup SL(2, ℝ) :=
    { carrier := {A : SL(2, ℝ) | ∀ w : ℍ,
        upperHalfPlaneToHypSpace1 (A • w) = sl2ToLorentz he1 A • upperHalfPlaneToHypSpace1 w}
      one_mem' := fun w ↦ by simp
      mul_mem' := fun {A B} hA hB w ↦ by rw [mul_smul, hA, hB, map_mul, mul_smul]
      inv_mem' := fun {A} hA w ↦ by
        apply MulAction.injective (sl2ToLorentz he1 A)
        change sl2ToLorentz he1 A • upperHalfPlaneToHypSpace1 (A⁻¹ • w) =
          sl2ToLorentz he1 A • (sl2ToLorentz he1 A⁻¹ • upperHalfPlaneToHypSpace1 w)
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, ← hA, smul_inv_smul] }
  have hin : ∀ (r s : ℝ),
      ⟪(EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1)), s • e1⟫_ℝ = s * r := fun r s ↦ by
    rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp
  have hle : Subgroup.closure
      (Set.range Dynamics.sl2UpperHorocycle ∪ Set.range Dynamics.sl2LowerHorocycle) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) w
    · apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
        sl2ToLorentz_upperHorocycle, lorentzUpperHorocycle_eq_similarity,
        lorentzSimilarity_apply_eq, sl2UpperHorocycle_smul,
        upperHalfPlaneToHypSpace1_val, upperHalfPlaneToHypSpace1_val]
      have hns : ‖s • e1‖ ^ 2 = s ^ 2 := by rw [norm_smul, he1, mul_one, Real.norm_eq_abs, sq_abs]
      simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, LinearIsometryEquiv.coe_refl, id_eq,
        one_mul, inv_one, WithLp.toLp_fst, WithLp.toLp_snd, hin, hns]
      refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
      · dsimp only; field_simp [w.im_ne_zero]; ring
      · ext i; obtain rfl := Fin.eq_zero i
        simp only [e1, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
          mul_one]
        field_simp [w.im_ne_zero]; ring
      · dsimp only; field_simp [w.im_ne_zero]; ring
    · apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      have hlow : lorentzLowerHorocycle (s • e1) =
          lorentzUnitInversion * lorentzUpperHorocycle (s • e1) * lorentzUnitInversion := rfl
      rw [HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
        sl2ToLorentz_lowerHorocycle, hlow, OrthochronousLorentz.mul_apply,
        OrthochronousLorentz.mul_apply, lorentzUnitInversion_apply,
        lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_apply_eq,
        lorentzUnitInversion_apply, sl2LowerHorocycle_smul,
        upperHalfPlaneToHypSpace1_val, upperHalfPlaneToHypSpace1_val]
      set D : ℝ := (s * w.re + 1) ^ 2 + (s * w.im) ^ 2 with hD_eq
      have hD : 0 < D := sl2LowerHorocycle_denom_pos s w
      have hns : ‖s • e1‖ ^ 2 = s ^ 2 := by rw [norm_smul, he1, mul_one, Real.norm_eq_abs, sq_abs]
      have hnum_sq : (w.re * (s * w.re + 1) + w.im * (s * w.im)) ^ 2 + w.im ^ 2 =
          (w.re ^ 2 + w.im ^ 2) * D := by rw [hD_eq]; ring
      simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ← hD_eq, LinearIsometryEquiv.coe_refl,
        id_eq, one_mul, inv_one, WithLp.toLp_fst, WithLp.toLp_snd, hin, hns]
      refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
      · dsimp only
        rw [div_pow, div_pow, ← add_div, hnum_sq]
        field_simp [w.im_ne_zero, hD.ne']
        rw [hD_eq]; ring
      · ext i; obtain rfl := Fin.eq_zero i
        simp only [e1, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
          mul_one]
        field_simp [w.im_ne_zero, hD.ne']; ring
      · dsimp only
        rw [div_pow, div_pow, ← add_div, hnum_sq]
        field_simp [w.im_ne_zero, hD.ne']
        rw [hD_eq]; ring
  rw [Dynamics.closure_range_sl2Horocycles_eq_top] at hle
  exact hle trivial z

/-- `upperHalfPlaneToHypSpace1` is equivariant with respect to `psl2RealToLorentz`. -/
theorem upperHalfPlaneToHypSpace1_smul (g : PSL(2, ℝ)) (z : ℍ) :
    upperHalfPlaneToHypSpace1 (g • z) = psl2RealToLorentz g • upperHalfPlaneToHypSpace1 z :=
  QuotientGroup.induction_on g fun A ↦ by
    rw [UpperHalfPlane.pslMk_smul, psl2RealToLorentz_mk]
    exact upperHalfPlaneToHypSpace1_sl2_smul A z

/-- The spin homomorphism `psl2RealToLorentz : PSL(2, ℝ) →* O⁺(2, 1)` is injective. -/
theorem psl2RealToLorentz_injective : Function.Injective psl2RealToLorentz := by
  intro g₁ g₂ h
  refine eq_of_smul_eq_smul (α := ℍ) fun z ↦ upperHalfPlaneToHypSpace1.injective ?_
  rw [upperHalfPlaneToHypSpace1_smul, upperHalfPlaneToHypSpace1_smul, h]

/-- Translation length under `psl2RealToLorentz` equals minimal hyperbolic displacement in `ℍ`. -/
theorem translationLength_psl2RealToLorentz (g : PSL(2, ℝ)) :
    translationLength (psl2RealToLorentz g) = ⨅ z : ℍ, dist z (g • z) := by
  apply le_antisymm
  · refine le_ciInf fun z ↦ ?_
    calc translationLength (psl2RealToLorentz g)
        ≤ dist (upperHalfPlaneToHypSpace1 z)
            (psl2RealToLorentz g • upperHalfPlaneToHypSpace1 z) :=
          translationLength_le _ (upperHalfPlaneToHypSpace1 z).toHyperboloid
      _ = dist (upperHalfPlaneToHypSpace1 z) (upperHalfPlaneToHypSpace1 (g • z)) := by
          rw [upperHalfPlaneToHypSpace1_smul]
      _ = dist z (g • z) := upperHalfPlaneToHypSpace1.dist_eq z (g • z)
  · rw [le_translationLength_iff]
    intro q
    let z : ℍ := upperHalfPlaneToHypSpace1.symm (HyperboloidSpace.ofHyperboloid q)
    have hq : HyperboloidSpace.ofHyperboloid q = upperHalfPlaneToHypSpace1 z :=
      (upperHalfPlaneToHypSpace1.apply_symm_apply _).symm
    have hd : Hyperboloid.hyperboloidDist q (psl2RealToLorentz g • q) = dist z (g • z) := by
      calc Hyperboloid.hyperboloidDist q (psl2RealToLorentz g • q)
          = dist (HyperboloidSpace.ofHyperboloid q)
              (psl2RealToLorentz g • HyperboloidSpace.ofHyperboloid q) := rfl
        _ = dist (upperHalfPlaneToHypSpace1 z) (upperHalfPlaneToHypSpace1 (g • z)) := by
            rw [hq, upperHalfPlaneToHypSpace1_smul]
        _ = dist z (g • z) := upperHalfPlaneToHypSpace1.dist_eq z (g • z)
    rw [hd]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩ z

private lemma pos_translationLength_of_mem_hyperbolicSurfaceGroup {γ : PSL(2, ℝ)}
    (hγ : γ ∈ TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl) (hγ1 : γ ≠ 1) :
    0 < translationLength (psl2RealToLorentz γ) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨σ, s, hs, hAeq⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace
    (TopologicalSpace.two_lt_abs_trace_of_mem_hyperbolicSurfaceGroup le_rfl hγ hγ1)
  refine (abs_pos.mpr hs).trans_le ?_
  rw [translationLength_psl2RealToLorentz]
  refine le_ciInf fun z ↦ ?_
  rw [dist_comm, hAeq]
  exact Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul σ s z

/-- Concrete closed orientable hyperbolic $2$-manifold (surface of genus $2$), constructed by
transporting the cocompact Fuchsian commutator $8$-gon lattice
`TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl ≤ PSL(2, ℝ)` into $\mathrm{SO}^+(2, 1)$ along
`psl2RealToLorentz`. -/
noncomputable def genusTwoManifold : ClosedHypManifold 1 where
  subgroup := (TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl).map psl2RealToLorentz
  le_special := by rintro _ ⟨γ, _, rfl⟩; exact psl2RealToLorentz_mem_special γ
  discrete := by
    let Γ₂ := TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl
    let o : HypSpace 1 := HyperboloidSpace.origin
    let K : Set ℍ := Metric.closedBall UpperHalfPlane.I 1
    have hK : IsCompact K := isCompact_closedBall UpperHalfPlane.I 1
    have hIK : UpperHalfPlane.I ∈ K := Metric.mem_closedBall_self zero_le_one
    let S : Set Γ₂ := {γ : Γ₂ | ((γ • ·) '' K ∩ K).Nonempty}
    have hSfin : S.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
    have hno_fix : ∀ γ : Γ₂, γ ≠ 1 → (γ : PSL(2, ℝ)) • UpperHalfPlane.I ≠ UpperHalfPlane.I :=
      fun γ hγ hfix ↦ hγ <| (Subgroup.eq_bot_iff_forall _).mp
        (TopologicalSpace.stabilizer_hyperbolicSurfaceGroup_eq_bot 2 le_rfl UpperHalfPlane.I)
        γ hfix
    classical
    let T : Finset Γ₂ := hSfin.toFinset.filter fun γ ↦ γ ≠ 1
    have hd_eq : ∀ u : PSL(2, ℝ),
        dist o (psl2RealToLorentz u • o) = dist UpperHalfPlane.I (u • UpperHalfPlane.I) :=
      fun u ↦ by
        rw [show o = upperHalfPlaneToHypSpace1 UpperHalfPlane.I from
          upperHalfPlaneToHypSpace1_I.symm, ← upperHalfPlaneToHypSpace1_smul,
          upperHalfPlaneToHypSpace1.dist_eq]
    have hpos_all : ∃ δ : ℝ, 0 < δ ∧ ∀ γ : Γ₂, γ ≠ 1 →
        δ ≤ dist o (psl2RealToLorentz γ.val • o) := by
      by_cases hT : T.Nonempty
      · let δ := min 1 (T.inf' hT fun γ ↦ dist UpperHalfPlane.I (γ.val • UpperHalfPlane.I))
        have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff hT).mpr fun γ hγ ↦
          dist_pos.mpr (hno_fix γ (Finset.mem_filter.mp hγ).2).symm)
        refine ⟨δ, hδ, fun γ hγ ↦ ?_⟩; rw [hd_eq]
        by_cases hle1 : dist UpperHalfPlane.I (γ.val • UpperHalfPlane.I) ≤ 1
        · have hmemS : γ ∈ S := ⟨γ.val • UpperHalfPlane.I, ⟨UpperHalfPlane.I, hIK, rfl⟩,
            by rwa [Metric.mem_closedBall, dist_comm]⟩
          exact (min_le_right _ _).trans
            (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hmemS, hγ⟩))
        · push Not at hle1; exact (min_le_left _ _).trans hle1.le
      · refine ⟨1, zero_lt_one, fun γ hγ ↦ ?_⟩; rw [hd_eq]
        by_contra hlt; push Not at hlt
        have hmemS : γ ∈ S := ⟨γ.val • UpperHalfPlane.I, ⟨UpperHalfPlane.I, hIK, rfl⟩,
          Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hlt.le)⟩
        exact hT ⟨γ, Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hmemS, hγ⟩⟩
    obtain ⟨δ, hδ, hsep⟩ := hpos_all
    let H := Γ₂.map psl2RealToLorentz
    let v₀ : ℝ × HypVec 1 := (1, 0)
    have hcont_t : Continuous fun g : OrthochronousLorentz (HypVec 1) ↦ (g v₀).1 :=
      continuous_fst.comp ((ContinuousLinearMap.apply ℝ (ℝ × HypVec 1) v₀).continuous.comp
        (OrthochronousLorentz.isInducing_toCLM (V := HypVec 1)).continuous)
    have ht_eq : ∀ g : OrthochronousLorentz (HypVec 1),
        (g v₀).1 = Real.cosh (dist o (g • o)) := fun g ↦ by
      rw [HyperboloidSpace.cosh_dist_origin_left, HyperboloidSpace.toHyperboloid_smul,
        OrthochronousLorentz.coe_smul_hyperboloid, HyperboloidSpace.val_origin]
    have h1_open : IsOpen ({(1 : H)} : Set H) := by
      rw [isOpen_induced_iff]
      refine ⟨(fun g : OrthochronousLorentz (HypVec 1) ↦ (g v₀).1) ⁻¹' Set.Iio (Real.cosh δ),
        isOpen_Iio.preimage hcont_t, ?_⟩
      ext ⟨y, γ, hγ, rfl⟩
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]
      rw [ht_eq]
      refine ⟨fun hlt ↦ ?_, fun h1 ↦ ?_⟩
      · by_contra hne
        have hγ_ne : (⟨γ, hγ⟩ : Γ₂) ≠ 1 := fun h0 ↦ hne <| Subtype.ext <| by
          simpa using congrArg (psl2RealToLorentz ∘ Subtype.val) h0
        have hle : Real.cosh δ ≤ Real.cosh (dist o (psl2RealToLorentz γ • o)) :=
          Real.cosh_le_cosh.mpr (by
            rw [abs_of_pos hδ, abs_of_nonneg dist_nonneg]; exact hsep ⟨γ, hγ⟩ hγ_ne)
        linarith
      · have hy1 : psl2RealToLorentz γ = 1 := congrArg Subtype.val h1
        rw [hy1, one_smul, dist_self]
        exact Real.cosh_lt_cosh.mpr (by rw [abs_zero, abs_of_pos hδ]; exact hδ)
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have heq : ({x} : Set H) = (fun y : H ↦ x⁻¹ * y) ⁻¹' {(1 : H)} := by
      ext y; simp [eq_comm]
    rw [heq]; exact h1_open.preimage (continuous_const.mul continuous_id)
  torsionFree := by
    rintro _ ⟨γ, hγ, rfl⟩ hne n hn hpow
    have hγ1 : γ ≠ 1 := fun h1 ↦ hne (by rw [h1, map_one])
    have htr_pow : translationLength (psl2RealToLorentz (γ ^ n)) = 0 := by
      rw [map_pow, hpow, translationLength_one]
    have hγn1 : γ ^ n = 1 := by
      by_contra hγn_ne
      exact (pos_translationLength_of_mem_hyperbolicSurfaceGroup
        (Subgroup.pow_mem _ hγ n) hγn_ne).ne' htr_pow
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨σ, s, hs, hAeq⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace
      (TopologicalSpace.two_lt_abs_trace_of_mem_hyperbolicSurfaceGroup le_rfl hγ hγ1)
    have hd0 : dist (((A : PSL(2, ℝ)) ^ n) • (σ • UpperHalfPlane.I)) (σ • UpperHalfPlane.I) = 0 :=
      by rw [hγn1, one_smul, dist_self]
    have hdil_pow : ∀ k : ℕ,
        ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ^ k =
          ((Matrix.SpecialLinearGroup.dilation ((k : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      intro k
      induction k with
      | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
      | succ k ih =>
        rw [pow_succ, ih, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
        congr 2; push_cast; ring
    have hconj_pow : (A : PSL(2, ℝ)) ^ n =
        σ * ((Matrix.SpecialLinearGroup.dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
      rw [hAeq, conj_pow, hdil_pow]
    rw [hconj_pow, Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I, abs_eq_zero,
      mul_eq_zero] at hd0
    exact hs (hd0.resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  noParabolics := by
    rintro _ ⟨γ, hγ, rfl⟩ hpara
    have hγ1 : γ ≠ 1 := fun h1 ↦ hpara.ne_one (by rw [h1, map_one])
    exact (pos_translationLength_of_mem_hyperbolicSurfaceGroup hγ hγ1).ne' hpara.2
  fg := by
    let _ : NeZero 2 := ⟨by decide⟩
    have _ : Group.FG (TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl) := by
      rw [TopologicalSpace.hyperbolicSurfaceGroup_def]
      infer_instance
    exact Group.fg_of_surjective (psl2RealToLorentz.subgroupMap_surjective _)
  cocompact := by
    let _ : NeZero 2 := ⟨by decide⟩
    let P := TopologicalSpace.hyperbolicCommPolygon 2 le_rfl
    let sp := TopologicalSpace.hyperbolicCommPairing 2 le_rfl
    have hmap : ∀ i, sp.map i ∈ TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl := fun i ↦
      (TopologicalSpace.hyperbolicSurfaceGroup_def 2 le_rfl).symm ▸
        Subgroup.subset_closure (Set.mem_range_self i)
    have hcover := sp.iUnion_smul_carrier_eq_univ hmap
      (TopologicalSpace.hyperbolicSurfaceGroup_locallyFinite 2 le_rfl)
    obtain ⟨R, hR⟩ := P.isCompact_carrier.isBounded.subset_closedBall UpperHalfPlane.I
    refine ⟨max R 0, le_max_right R 0, fun x ↦ ?_⟩
    let z : ℍ := upperHalfPlaneToHypSpace1.symm x
    have hzx : upperHalfPlaneToHypSpace1 z = x := upperHalfPlaneToHypSpace1.apply_symm_apply x
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ z)
    obtain ⟨w, hw, hzw⟩ := Set.mem_smul_set.mp hγ
    rw [TauCeti.UpperHalfPlane.CompactConvexPolygon.carrier_toConvexPolygon] at hw
    have hwR : dist w UpperHalfPlane.I ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR hw)).trans (le_max_left R 0)
    refine ⟨psl2RealToLorentz γ.val, ⟨γ.val, γ.property, rfl⟩, ?_⟩
    rw [← hzx, ← hzw, ← upperHalfPlaneToHypSpace1_I, ← upperHalfPlaneToHypSpace1_smul,
      upperHalfPlaneToHypSpace1.dist_eq]
    simpa only [dist_smul] using hwR

/-- `ClosedHypManifold 1` is inhabited (witnessed by `genusTwoManifold`). -/
instance instNonemptyClosedHypManifoldOne : Nonempty (ClosedHypManifold 1) :=
  ⟨genusTwoManifold⟩

/-- The closed hyperbolic surface `genusTwoManifold` has fundamental-group rank at least `2`. -/
theorem two_le_rank_genusTwoManifold : 2 ≤ genusTwoManifold.rank :=
  genusTwoManifold.two_le_rank_of_one_le le_rfl

end GenusTwoSurfaceWitness

end TauCeti
