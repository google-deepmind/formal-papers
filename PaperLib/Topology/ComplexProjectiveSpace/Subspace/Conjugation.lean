module

public import PaperLib.Topology.ComplexProjectiveSpace.Subspace.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# Complex Conjugation, Real Locus `RPⁿ`, and Unitary Symmetries of `CPⁿ`

The anti-holomorphic complex conjugation involution on `CPⁿ`, the closed topological embedding of
real projective space `RPⁿ` onto its fixed-point locus (`Fix(τ_n) = univ ↔ n = 0`), transitivity
of the continuous special unitary group action `SU(n + 1)` on `CPⁿ`, and the scalar
characterization of the ineffectivity kernel of `U(n + 1)` acting on `CPⁿ`.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.conjHomeomorph`,
  `TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace`,
  `TauCeti.ComplexProjectiveSpace.realProjectiveHomeomorphFixedPoints`,
  `TauCeti.ComplexProjectiveSpace.fixedPoints_conjHomeomorph_eq_univ_iff`: involutive complex
  conjugation homeomorphism on `CPⁿ`, closed embedding of `RPⁿ` onto its fixed-point locus, and
  `Fix(τ_n) = univ ↔ n = 0`.
- `TauCeti.ComplexProjectiveSpace.instMulActionSpecialUnitaryGroup`,
  `TauCeti.ComplexProjectiveSpace.instContinuousSMulSpecialUnitaryGroup`,
  `TauCeti.ComplexProjectiveSpace.instIsPretransitiveSpecialUnitaryGroup`,
  `TauCeti.ComplexProjectiveSpace.forall_smul_eq_self_iff_exists_smul_one`,
  `TauCeti.ComplexProjectiveSpace.mem_ker_toPermHom_unitaryGroup_iff`: continuous transitive
  `SU(n + 1)`-action on `CPⁿ` and scalar characterization of the `U(n + 1)` action kernel.
-/

public section

noncomputable section

open Matrix Metric NormedSpace Set Topology

namespace TauCeti.ComplexProjectiveSpace

/-! ### Complex conjugation and the real locus `RPⁿ` -/

section Conjugation

/-- Coordinatewise complex conjugation preserves the unit sphere `S²ⁿ⁺¹ ⊆ ℂⁿ⁺¹`. -/
theorem norm_conj_toLp_eq_one {n : ℕ} (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ‖(WithLp.toLp 2 (fun j : Fin (n + 1) ↦ starRingEnd ℂ (v.val j)) :
      EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 :=
  ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin (n +
      1) ↦ Complex.conjLIE).norm_map v.val).trans
    (mem_sphere_zero_iff_norm.1 v.property)

private def conjMap (n : ℕ) : ComplexProjectiveSpace n → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift n
    (fun v ↦ mk n ⟨WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v.val j),
      mem_sphere_zero_iff_norm.2 (norm_conj_toLp_eq_one v)⟩)
    fun c v ↦ by
      let cBar : sphere (0 : ℂ) 1 := ⟨starRingEnd ℂ (c : ℂ), by
        rw [mem_sphere_zero_iff_norm, RingHomIsometric.norm_map, mem_sphere_zero_iff_norm.1
            c.property]⟩
      rw [show (⟨WithLp.toLp 2 fun j ↦ starRingEnd ℂ ((c • v).val j),
          mem_sphere_zero_iff_norm.2 (norm_conj_toLp_eq_one (c • v))⟩ :
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) =
        cBar • ⟨WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v.val j),
          mem_sphere_zero_iff_norm.2 (norm_conj_toLp_eq_one v)⟩ from
        Subtype.ext (PiLp.ext fun _ ↦ by simp [cBar, Sphere.coe_sphere_smul]), mk_smul]

private theorem conjMap_mk (n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjMap n (mk n v) =
      mk n ⟨WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v.val j),
        mem_sphere_zero_iff_norm.2 (norm_conj_toLp_eq_one v)⟩ :=
  ComplexProjectiveSpace.lift_mk n _ _ v

private theorem continuous_conjMap (n : ℕ) : Continuous (conjMap n) :=
  (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2 <|
    ((continuous_mk n).comp <| Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
        Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal))
      fun v ↦ mem_sphere_zero_iff_norm.2 (norm_conj_toLp_eq_one v)).congr
    fun v ↦ (conjMap_mk n v).symm

private theorem conjMap_involutive (n : ℕ) : Function.Involutive (conjMap n) := fun p ↦ by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [conjMap_mk, conjMap_mk]
  exact congrArg (mk n) (Subtype.ext <| PiLp.ext fun j ↦ Complex.conj_conj (v.val j))

/-- Involutive complex conjugation homeomorphism `τ_n : CPⁿ ≃ₜ CPⁿ`. -/
def conjHomeomorph (n : ℕ) : ComplexProjectiveSpace n ≃ₜ ComplexProjectiveSpace n where
  toFun := conjMap n
  invFun := conjMap n
  left_inv := conjMap_involutive n
  right_inv := conjMap_involutive n
  continuous_toFun := continuous_conjMap n
  continuous_invFun := continuous_conjMap n

/-- Explicit characterization of `conjHomeomorph` on sphere representatives. -/
@[simp, grind =]
theorem conjHomeomorph_mk (n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjHomeomorph n (mk n v) =
      mk n ⟨WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v.val j),
        mem_sphere_zero_iff_norm.2 (norm_conj_toLp_eq_one v)⟩ :=
  conjMap_mk n v

/-- Complex conjugation on `CPⁿ` is an involution. -/
@[simp, grind =]
theorem conjHomeomorph_apply_conjHomeomorph (n : ℕ) (p : ComplexProjectiveSpace n) :
    conjHomeomorph n (conjHomeomorph n p) = p := conjMap_involutive n p

/-- `conjHomeomorph n` is self-inverse. -/
@[simp]
theorem conjHomeomorph_symm (n : ℕ) : (conjHomeomorph n).symm = conjHomeomorph n :=
  Homeomorph.ext fun _ ↦ rfl

/-- Complex conjugation conjugates all homogeneous coordinate ratios. -/
@[simp, grind =]
theorem ratio_conjHomeomorph {n : ℕ} (k j : Fin (n + 1)) (p : ComplexProjectiveSpace n) :
    ratio k j (conjHomeomorph n p) = starRingEnd ℂ (ratio k j p) := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => simp [map_div₀]

/-- Standard affine opens are invariant under `conjHomeomorph`. -/
@[grind =]
theorem conjHomeomorph_mem_affineOpen_iff {n : ℕ} (k : Fin (n + 1))
    (p : ComplexProjectiveSpace n) :
    conjHomeomorph n p ∈ affineOpen k ↔ p ∈ affineOpen k := by
  rw [mem_affineOpen_iff, mem_affineOpen_iff, ratio_conjHomeomorph, map_ne_zero]

/-- Coordinate hyperplanes are invariant under `conjHomeomorph`. -/
@[grind =]
theorem conjHomeomorph_mem_hyperplane_iff {n : ℕ} (k : Fin (n + 1))
    (p : ComplexProjectiveSpace n) :
    conjHomeomorph n p ∈ hyperplane k ↔ p ∈ hyperplane k := by
  rw [mem_hyperplane_iff, mem_hyperplane_iff, conjHomeomorph_mem_affineOpen_iff]

/-- Embedding a real unit vector of `ℝⁿ⁺¹` coordinatewise into `ℂⁿ⁺¹` preserves unit norm. -/
theorem norm_ofReal_toLp_eq_one {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖(WithLp.toLp 2 (fun j : Fin (n + 1) ↦ (x.val j : ℂ)) : EuclideanSpace ℂ (Fin (n + 1)))‖ =
        1 := by
  have hx : ‖x.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.property, one_pow]
  have hsq : ‖(WithLp.toLp 2 (fun j : Fin (n + 1) ↦ (x.val j : ℂ)) :
      EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq] at hx ⊢; simpa [Complex.norm_real] using hx
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (n + 1) ↦ (x.val j : ℂ)) :
    EuclideanSpace ℂ (Fin (n + 1)))]

/-- Canonical real-locus map `ρ_n : RPⁿ → CPⁿ` induced by coordinatewise inclusion `ℝⁿ⁺¹ → ℂⁿ⁺¹`. -/
def ofRealProjectiveSpace (n : ℕ) : RealProjectiveSpace n → ComplexProjectiveSpace n :=
  RealProjectiveSpace.lift n
    (fun x ↦ mk n ⟨WithLp.toLp 2 fun j ↦ (x.val j : ℂ),
      mem_sphere_zero_iff_norm.2 (norm_ofReal_toLp_eq_one x)⟩)
    fun x ↦ by
      let negOne : sphere (0 : ℂ) 1 := ⟨-1, by simp⟩
      rw [show (⟨WithLp.toLp 2 fun j ↦ ((-x).val j : ℂ),
          mem_sphere_zero_iff_norm.2 (norm_ofReal_toLp_eq_one (-x))⟩ :
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) =
        negOne • ⟨WithLp.toLp 2 fun j ↦ (x.val j : ℂ),
          mem_sphere_zero_iff_norm.2 (norm_ofReal_toLp_eq_one x)⟩ from
        Subtype.ext (PiLp.ext fun _ ↦ by simp [negOne, Sphere.coe_sphere_smul]), mk_smul]

/-- Quotient-lift formula for `ofRealProjectiveSpace`. -/
@[simp, grind =]
theorem ofRealProjectiveSpace_mk (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ofRealProjectiveSpace n (RealProjectiveSpace.mk n x) =
      mk n ⟨WithLp.toLp 2 fun j ↦ (x.val j : ℂ),
        mem_sphere_zero_iff_norm.2 (norm_ofReal_toLp_eq_one x)⟩ :=
  RealProjectiveSpace.lift_mk n _ _ x

/-- The real-locus map `ofRealProjectiveSpace n : RPⁿ → CPⁿ` is continuous. -/
@[fun_prop]
theorem continuous_ofRealProjectiveSpace (n : ℕ) : Continuous (ofRealProjectiveSpace n) :=
  (RealProjectiveSpace.isQuotientMap_mk n).continuous_iff.2 <|
    ((continuous_mk n).comp <| Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
        Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal))
      fun x ↦ mem_sphere_zero_iff_norm.2 (norm_ofReal_toLp_eq_one x)).congr
    fun x ↦ (ofRealProjectiveSpace_mk n x).symm

/-- The real-locus map `ofRealProjectiveSpace n : RPⁿ → CPⁿ` is injective. -/
theorem ofRealProjectiveSpace_injective (n : ℕ) :
    Function.Injective (ofRealProjectiveSpace n) := by
  intro p q hpq
  induction p using RealProjectiveSpace.inductionOn with | h x => ?_
  induction q using RealProjectiveSpace.inductionOn with | h y => ?_
  rw [ofRealProjectiveSpace_mk, ofRealProjectiveSpace_mk, mk_eq_mk_iff] at hpq
  obtain ⟨c, hc⟩ := hpq
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), y.val k ≠ 0 := by
    by_contra! hall; exact ne_zero_of_mem_sphere one_ne_zero y (PiLp.ext hall)
  have hcoord (j : Fin (n + 1)) : (c : ℂ) * (y.val j : ℂ) = (x.val j : ℂ) := by
    simpa [Sphere.coe_sphere_smul] using
      congrArg (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ v.val j) hc
  have hck : (c : ℂ) = ((x.val k / y.val k : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hk)]; exact hcoord k
  have hnorm : |x.val k / y.val k| = 1 := by
    have hc1 : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 c.property
    rwa [hck, Complex.norm_real, Real.norm_eq_abs] at hc1
  rw [RealProjectiveSpace.mk_eq_mk_iff]
  rcases (abs_eq (zero_le_one' ℝ)).1 hnorm with hpos | hneg
  · exact Or.inl <| Subtype.ext <| PiLp.ext fun j ↦
      Complex.ofReal_injective (by simpa [hck, hpos] using (hcoord j).symm)
  · exact Or.inr <| Subtype.ext <| PiLp.ext fun j ↦
      Complex.ofReal_injective (by simpa [hck, hneg] using (hcoord j).symm)

/-- The real-locus map `ofRealProjectiveSpace n : RPⁿ → CPⁿ` is a closed topological embedding. -/
theorem isClosedEmbedding_ofRealProjectiveSpace (n : ℕ) :
    Topology.IsClosedEmbedding (ofRealProjectiveSpace n) :=
  (continuous_ofRealProjectiveSpace n).isClosedEmbedding (ofRealProjectiveSpace_injective n)

/-- Every point in the image of `ofRealProjectiveSpace n` is fixed by `conjHomeomorph n`. -/
@[simp, grind =]
theorem conjHomeomorph_ofRealProjectiveSpace (n : ℕ) (q : RealProjectiveSpace n) :
    conjHomeomorph n (ofRealProjectiveSpace n q) = ofRealProjectiveSpace n q := by
  induction q using RealProjectiveSpace.inductionOn with | h x => ?_
  rw [ofRealProjectiveSpace_mk, conjHomeomorph_mk]
  exact congrArg (mk n) (Subtype.ext <| PiLp.ext fun _ ↦ by simp)

/-- The image of `ofRealProjectiveSpace n` equals `Function.fixedPoints (conjHomeomorph n)`. -/
theorem range_ofRealProjectiveSpace_eq_fixedPoints_conjHomeomorph (n : ℕ) :
    Set.range (ofRealProjectiveSpace n) = Function.fixedPoints (conjHomeomorph n) := by
  ext p; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ conjHomeomorph_ofRealProjectiveSpace n q, fun hp ↦ ?_⟩
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [Function.mem_fixedPoints_iff, conjHomeomorph_mk, mk_eq_mk_iff] at hp
  obtain ⟨c, hc⟩ := hp
  have hconj (j : Fin (n + 1)) : (c : ℂ) * v.val j = starRingEnd ℂ (v.val j) := by
    simpa [Sphere.coe_sphere_smul] using
      congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ u.val j) hc
  obtain ⟨y, hy⟩ := (Circle.homeomorphSphere.symm c).exists_pow_nat_eq two_ne_zero
  let ζ : sphere (0 : ℂ) 1 := Circle.homeomorphSphere y
  have hζsq : (ζ : ℂ) * (ζ : ℂ) = (c : ℂ) := by
    simpa [ζ, sq] using congrArg (Subtype.val : Circle → ℂ) hy
  have hζconj_mul : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
    simp [ζ, ← Circle.coe_inv_eq_conj]
  let w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := ζ • v
  have hw_real (j : Fin (n + 1)) : starRingEnd ℂ (w.val j) = w.val j := by
    simp only [w, Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul, map_mul]
    rw [← hconj j, ← hζsq, ← mul_assoc, ← mul_assoc, hζconj_mul, one_mul]
  let xVec : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun j ↦ (w.val j).re
  have hx_coe (j : Fin (n + 1)) : (xVec j : ℂ) = w.val j := Complex.conj_eq_iff_re.1 (hw_real j)
  have hx_norm : ‖xVec‖ = 1 := by
    have hwnorm : ‖w.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 w.property, one_pow]
    have hsq : ‖xVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq] at hwnorm ⊢
      simpa only [show ∀ j : Fin (n + 1), ‖xVec j‖ ^ 2 = ‖w.val j‖ ^ 2 from fun j ↦ by
        rw [← Complex.norm_real, hx_coe j]] using hwnorm
    nlinarith [norm_nonneg xVec]
  let x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨xVec, mem_sphere_zero_iff_norm.2 hx_norm⟩
  refine ⟨RealProjectiveSpace.mk n x, (ofRealProjectiveSpace_mk n x).trans ?_⟩
  rw [show (⟨WithLp.toLp 2 fun j ↦ (x.val j : ℂ),
      mem_sphere_zero_iff_norm.2 (norm_ofReal_toLp_eq_one x)⟩ :
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) = w from Subtype.ext (PiLp.ext hx_coe)]
  exact mk_smul n ζ v

/-- Canonical homeomorphism `RPⁿ ≃ₜ Function.fixedPoints (conjHomeomorph n)`. -/
def realProjectiveHomeomorphFixedPoints (n : ℕ) :
    RealProjectiveSpace n ≃ₜ Function.fixedPoints (conjHomeomorph n) :=
  (isClosedEmbedding_ofRealProjectiveSpace n).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_ofRealProjectiveSpace_eq_fixedPoints_conjHomeomorph n))

/-- Explicit definition of `realProjectiveHomeomorphFixedPoints`. -/
theorem realProjectiveHomeomorphFixedPoints_def (n : ℕ) :
    realProjectiveHomeomorphFixedPoints n =
      (isClosedEmbedding_ofRealProjectiveSpace n).toIsEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_ofRealProjectiveSpace_eq_fixedPoints_conjHomeomorph n)) := (rfl)

/-- Coercing `realProjectiveHomeomorphFixedPoints n q` to `CPⁿ` recovers
`ofRealProjectiveSpace n q`. -/
@[simp, grind =]
theorem coe_realProjectiveHomeomorphFixedPoints_apply (n : ℕ) (q : RealProjectiveSpace n) :
    (realProjectiveHomeomorphFixedPoints n q : ComplexProjectiveSpace n) =
      ofRealProjectiveSpace n q := (rfl)

/-- The inverse of `realProjectiveHomeomorphFixedPoints n` sends `ofRealProjectiveSpace n q`
back to `q`. -/
@[simp, grind =]
theorem realProjectiveHomeomorphFixedPoints_symm_apply_ofRealProjectiveSpace (n : ℕ)
    (q : RealProjectiveSpace n)
    (hq : ofRealProjectiveSpace n q ∈ Function.fixedPoints (conjHomeomorph n) :=
      conjHomeomorph_ofRealProjectiveSpace n q) :
    (realProjectiveHomeomorphFixedPoints n).symm ⟨ofRealProjectiveSpace n q, hq⟩ = q :=
  (realProjectiveHomeomorphFixedPoints n).symm_apply_apply q

/-- The base point `[e₀]` of `CPⁿ` is fixed by `conjHomeomorph n` for every `n`. -/
theorem basePoint_mem_fixedPoints_conjHomeomorph (n : ℕ) :
    basePoint n ∈ Function.fixedPoints (conjHomeomorph n) := by
  rw [Function.mem_fixedPoints_iff, basePoint_def, conjHomeomorph_mk]
  exact congrArg (mk n) (Subtype.ext <| PiLp.ext fun _ ↦ by
    simp [PiLp.single_apply, apply_ite (starRingEnd ℂ)])

/-- For every `n > 0`, `CPⁿ` contains a point not fixed by `conjHomeomorph n`. -/
theorem exists_conjHomeomorph_ne_self_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ p : ComplexProjectiveSpace n, conjHomeomorph n p ≠ p := by
  refine ⟨affineParam 0 fun _ : Fin n ↦ Complex.I, fun hp ↦ ?_⟩
  have hrat := congrArg (ratio 0 ((0 : Fin (n + 1)).succAbove ⟨0, hn⟩)) hp
  simp only [ratio_conjHomeomorph, ratio_affineParam, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, div_one, Complex.conj_I] at hrat
  have him : (-1 : ℝ) = 1 := by simpa using congrArg Complex.im hrat
  linarith

/-- The fixed-point locus of `conjHomeomorph n` is all of `CPⁿ` if and only if `n = 0`. -/
theorem fixedPoints_conjHomeomorph_eq_univ_iff (n : ℕ) :
    Function.fixedPoints (conjHomeomorph n) = Set.univ ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ hn ▸ Set.ext fun p ↦ ?_⟩
  · by_contra hn
    obtain ⟨p, hp⟩ := exists_conjHomeomorph_ne_self_of_pos (Nat.pos_of_ne_zero hn)
    exact hp (Function.mem_fixedPoints_iff.1 (h ▸ mem_univ p))
  · simp only [mem_univ, iff_true]
    exact Function.mem_fixedPoints_iff.2 (Subsingleton.elim (conjHomeomorph 0 p) p)

end Conjugation

/-! ### Special unitary transitivity and the `U(n + 1)` action kernel -/

section UnitaryAction

/-- Restricted scalar action of the special unitary group `SU(n + 1)` on `CPⁿ`. -/
instance instSMulSpecialUnitaryGroup {n : ℕ} :
    SMul (specialUnitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  smul A p := (⟨A.val, A.property.1⟩ : unitaryGroup (Fin (n + 1)) ℂ) • p

/-- Acting by `A ∈ SU(n + 1)` on `CPⁿ` agrees with acting by `A` viewed in `U(n + 1)`. -/
theorem specialUnitaryGroup_smul_eq {n : ℕ}
    (A : specialUnitaryGroup (Fin (n + 1)) ℂ) (p : ComplexProjectiveSpace n) :
    A • p = (⟨A.val, A.property.1⟩ : unitaryGroup (Fin (n + 1)) ℂ) • p := (rfl)

/-- Explicit formula for the `SU(n + 1)` action on sphere representatives of `CPⁿ`. -/
@[simp, grind =]
theorem specialUnitaryGroup_smul_mk {n : ℕ}
    (A : specialUnitaryGroup (Fin (n + 1)) ℂ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    A • mk n x = mk n (UnitaryGroup.toLinearIsometryEquiv ⟨A.val, A.property.1⟩ • x) :=
  smul_mk ⟨A.val, A.property.1⟩ x

/-- Multiplicative group action of `SU(n + 1)` on `CPⁿ`. -/
instance instMulActionSpecialUnitaryGroup {n : ℕ} :
    MulAction (specialUnitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  one_smul p := one_smul (unitaryGroup (Fin (n + 1)) ℂ) p
  mul_smul A B p :=
      mul_smul (⟨A.val, A.property.1⟩ : unitaryGroup (Fin (n + 1)) ℂ) ⟨B.val, B.property.1⟩ p

/-- The action of `SU(n + 1)` on `CPⁿ` is jointly continuous. -/
instance instContinuousSMulSpecialUnitaryGroup {n : ℕ} :
    ContinuousSMul (specialUnitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  continuous_smul := by
    let incl : specialUnitaryGroup (Fin (n + 1)) ℂ → unitaryGroup (Fin (n + 1)) ℂ :=
      fun A ↦ ⟨A.val, A.property.1⟩
    have hincl : Continuous incl := Continuous.subtype_mk continuous_subtypeVal _
    exact (hincl.comp continuous_fst).smul continuous_snd

/-- The special unitary group `SU(n + 1)` acts transitively on `CPⁿ`. -/
instance instIsPretransitiveSpecialUnitaryGroup {n : ℕ} :
    MulAction.IsPretransitive (specialUnitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) := by
  refine .of_orbit (x₀ := basePoint n) fun p ↦ ?_
  obtain ⟨A, hA⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) p
  let d : unitary ℂ := ⟨A.val.det, Matrix.det_of_mem_unitary A.property⟩
  let D : unitaryGroup (Fin (n + 1)) ℂ := UnitaryGroup.prodBlockSucc ℂ n (d⁻¹, 1)
  have hD_fix : D • basePoint n = basePoint n :=
    MulAction.mem_stabilizer_iff.1 (range_prodBlockSucc_eq_stabilizer ▸ ⟨(d⁻¹, 1), rfl⟩)
  have hD_det : D.val.det = (d⁻¹ : unitary ℂ) := by
    rw [UnitaryGroup.coe_prodBlockSucc, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_diagonal, Fin.prod_univ_one]; simp
  have hAD_det : (A * D).val.det = 1 := by
    change (A.val * D.val).det = 1
    rw [Matrix.det_mul, hD_det]; exact congrArg Subtype.val (mul_inv_cancel d)
  exact ⟨⟨(A * D).val,
      (A * D).property, hAD_det⟩, by rw [specialUnitaryGroup_smul_eq, mul_smul, hD_fix, hA]⟩

/-- A unitary matrix `A ∈ U(n + 1)` fixes every point of `CPⁿ` iff `A = c • 1` for some `c ∈ S¹`. -/
theorem forall_smul_eq_self_iff_exists_smul_one {n : ℕ} {A : unitaryGroup (Fin (n + 1)) ℂ} :
    (∀ p : ComplexProjectiveSpace n, A • p = p) ↔
      ∃ c : sphere (0 : ℂ) 1, (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (c : ℂ) • 1 := by
  refine ⟨fun hfix ↦ ?_, fun ⟨c, hc⟩ p ↦ ?_⟩
  · have hcol (j : Fin (n + 1)) :
        ∃ cj : sphere (0 : ℂ) 1, ∀ i : Fin (n + 1), A.val i j = if i = j then (cj : ℂ) else 0 := by
      let ej : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
        ⟨EuclideanSpace.single j 1, by simp⟩
      obtain ⟨cj, hcj⟩ := (mk_eq_mk_iff n _ _).1 ((smul_mk A ej).symm.trans (hfix (mk n ej)))
      refine ⟨cj, fun i ↦ ?_⟩
      have hi := congrArg (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ v.val i) hcj
      simp only [ej, Sphere.coe_sphere_smul, LinearIsometryEquiv.coe_smul_unitSphere,
        UnitaryGroup.toLinearIsometryEquiv_single, PiLp.smul_apply, PiLp.toLp_apply,
        Matrix.col_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hi
      exact hi.symm
    obtain ⟨c, hc0⟩ := hcol 0
    refine ⟨c, ?_⟩
    have hdiag (j : Fin (n + 1)) : A.val j j = (c : ℂ) := by
      by_cases hj0 : j = 0
      · subst hj0; simpa using hc0 0
      · obtain ⟨cj, hcj⟩ := hcol j
        let uRaw : EuclideanSpace ℂ (Fin (n + 1)) :=
          EuclideanSpace.single 0 1 + EuclideanSpace.single j 1
        have huRaw0 : uRaw 0 = 1 := by simp [uRaw, Ne.symm hj0]
        have huRawj : uRaw j = 1 := by simp [uRaw, hj0]
        have huRaw_ne : uRaw ≠ 0 := fun h0 ↦
          one_ne_zero (huRaw0 ▸ congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v 0) h0)
        let u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
          ⟨NormedSpace.normalize uRaw, mem_sphere_zero_iff_norm.2 (norm_normalize huRaw_ne)⟩
        obtain ⟨lam, hlam⟩ := (mk_eq_mk_iff n _ _).1 ((smul_mk A u).symm.trans (hfix (mk n u)))
        have hr_ne : ((‖uRaw‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 huRaw_ne))
        have hAu : (UnitaryGroup.toLinearIsometryEquiv A u.val :
            EuclideanSpace ℂ (Fin (n + 1))) =
            ((‖uRaw‖⁻¹ : ℝ) : ℂ) • (WithLp.toLp 2 (A.val.col 0) + WithLp.toLp 2 (A.val.col j)) := by
          rw [show u.val = ((‖uRaw‖⁻¹ : ℝ) : ℂ) • uRaw from
            PiLp.ext fun _ ↦ by simp [u, NormedSpace.normalize, Complex.real_smul], map_smul]
          congr 1
          rw [show uRaw = EuclideanSpace.single 0 1 + EuclideanSpace.single j 1 from rfl, map_add,
            UnitaryGroup.toLinearIsometryEquiv_single, UnitaryGroup.toLinearIsometryEquiv_single]
        have heval (k : Fin (n + 1)) (hk : uRaw k = 1) :
            ((‖uRaw‖⁻¹ : ℝ) : ℂ) * (lam : ℂ) = ((‖uRaw‖⁻¹ : ℝ) : ℂ) * (A.val k 0 + A.val k j) := by
          have heq := congrArg (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n +
              1))) 1 ↦ v.val k) hlam
          have hlhs : (lam • u).val k = ((‖uRaw‖⁻¹ : ℝ) : ℂ) * (lam : ℂ) := by
            simp [u, Sphere.coe_sphere_smul, NormedSpace.normalize, hk, Complex.real_smul, mul_comm]
          have hrhs : (UnitaryGroup.toLinearIsometryEquiv A • u).val k =
              ((‖uRaw‖⁻¹ : ℝ) : ℂ) * (A.val k 0 + A.val k j) := by
            rw [LinearIsometryEquiv.coe_smul_unitSphere, hAu]; simp [mul_add]
          exact hlhs.symm.trans (heq.trans hrhs)
        have hlam_c : (lam : ℂ) = (c : ℂ) := mul_left_cancel₀ hr_ne <| by
          simpa [hc0 0, hcj 0, Ne.symm hj0] using heval 0 huRaw0
        have hlam_cj : (lam : ℂ) = (cj : ℂ) := mul_left_cancel₀ hr_ne <| by
          simpa [hc0 j, hcj j, hj0] using heval j huRawj
        simp [hcj j, ← hlam_cj, hlam_c]
    ext i j; obtain ⟨cj, hcj⟩ := hcol j
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hcj i, hij]
  · induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
    rw [smul_mk, show UnitaryGroup.toLinearIsometryEquiv A • v = c • v from
      Subtype.ext (PiLp.ext fun _ ↦ by
        simp [UnitaryGroup.toLinearIsometryEquiv_apply, hc, Matrix.smul_mulVec,
          Sphere.coe_sphere_smul]), mk_smul]

/-- Scalar characterization of the kernel of the `U(n + 1)` permutation action on `CPⁿ`. -/
theorem mem_ker_toPermHom_unitaryGroup_iff {n : ℕ} {A : unitaryGroup (Fin (n + 1)) ℂ} :
    A ∈ (MulAction.toPermHom (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)).ker ↔
      ∃ c : sphere (0 : ℂ) 1, (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (c : ℂ) • 1 := by
  rw [MonoidHom.mem_ker, Equiv.ext_iff]
  simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq] using
    (forall_smul_eq_self_iff_exists_smul_one (n := n) (A := A))

/-- For `n > 0`, `U(n + 1)` acts nontrivially on `CPⁿ`. -/
theorem exists_notMem_ker_toPermHom_unitaryGroup_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ A : unitaryGroup (Fin (n + 1)) ℂ,
      A ∉ (MulAction.toPermHom (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)).ker := by
  obtain ⟨q, hq⟩ := exists_conjHomeomorph_ne_self_of_pos hn
  have hne : q ≠ basePoint n := fun h ↦ hq (h ▸ basePoint_mem_fixedPoints_conjHomeomorph n)
  obtain ⟨A, hA⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) q
  refine ⟨A, fun hker ↦ hne ?_⟩
  have hfix : A • basePoint n = basePoint n := by
    simpa using Equiv.congr_fun (MonoidHom.mem_ker.1 hker) (basePoint n)
  exact hA.symm.trans hfix

end UnitaryAction

end TauCeti.ComplexProjectiveSpace

end
