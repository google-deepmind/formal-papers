module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LowDimTopology.DehnSurgery.Slope

import Mathlib.Tactic.LinearCombination

/-!
# Geometric Slope Intersection Distance and the Projective $\mathrm{GL}_2(\mathbb{Z})$ Action

On the boundary two-torus of a knot or link exterior, unoriented essential simple closed curves up
to isotopy correspond bijectively to slopes — primitive classes in $H_1(T; \mathbb{Z})$ modulo sign
(`TauCeti.Slope`). Two slopes admit transverse curve representatives whose geometric intersection
number equals the absolute value of their algebraic intersection pairing in $H_1(T; \mathbb{Z})$.

This module develops geometric slope intersection distance and the projective action of
$\mathrm{GL}_2(\mathbb{Z})$ on slopes and on $\mathbb{Q} \cup \{\infty\}$ (`OnePoint ℚ`):

1. **Symplectic intersection form on $\mathbb{Z} \times \mathbb{Z}$**: `symplecticProd`,
   `symplecticProdBilin`, primitive collinearity (`symplecticProd_eq_zero_iff_of_isPrimitive`),
   the $\mathrm{GL}_2(\mathbb{Z})$ action `glProdEquiv`, determinant equivariance
   (`symplecticProd_glProdEquiv`), and the integer basis criteria
   (`natAbs_symplecticProd_eq_one_iff_exists_glProdEquiv`,
   `natAbs_symplecticProd_eq_one_iff_bijective`, `natAbs_symplecticProd_eq_one_iff_span_eq_top`).
2. **Geometric intersection distance on standard slopes**: `Slope.canonicalRep` (via the public
   bijection `slopeEquivStd : Slope (ℤ × ℤ) ≃ OnePoint ℚ`), `Slope.distance`, explicit values on
   `slopeOfValue`, and invariance (`Slope.distance_congr`, `Slope.distance_congr_eq`) under
   arbitrary $\mathbb{Z}$-linear automorphisms and changes of coordinates.
3. **Framing-independent slope distance on `FramedBoundaryTorus`**: `intersectionForm`, `distance`,
   explicit reduced-rational values (`distance_slopeEquiv_symm_infty_right`,
   `distance_slopeEquiv_symm_infty_left`, `distance_slopeEquiv_symm_coe`), framing independence
   (`distance_shiftLongitude`, `distance_eq_of_torus_eq`), Farey neighbor basis/span criteria
   (`distance_mk_eq_one_iff_exists_basis`, `distance_mk_eq_one_iff_span_eq_top`,
   `exists_distance_eq_one`), and characterizations of integral (`distance_meridian_eq_one_iff`)
   and $1/n$-surgeries (`distance_longitude_eq_one_iff`).
4. **Projective $\mathrm{GL}_2(\mathbb{Z})$ action and fractional linear transformations**:
   transitive distance-preserving `MulAction (GL (Fin 2) ℤ) (Slope (ℤ × ℤ))`, transitive Möbius
   action `glMobius` on `OnePoint ℚ` (`exists_glMobius_eq`), equivariance `slopeEquivStd_smul`,
   and concrete witnesses.

## Main declarations

* `TauCeti.symplecticProd`, `TauCeti.symplecticProdBilin`,
  `TauCeti.symplecticProd_eq_zero_iff_of_isPrimitive`
* `TauCeti.glProdEquiv`, `TauCeti.symplecticProd_glProdEquiv`,
  `TauCeti.natAbs_symplecticProd_glProdEquiv`,
  `TauCeti.natAbs_symplecticProd_eq_one_iff_exists_glProdEquiv`,
  `TauCeti.natAbs_symplecticProd_eq_one_iff_bijective`,
  `TauCeti.natAbs_symplecticProd_eq_one_iff_span_eq_top`
* `TauCeti.Slope.canonicalRep`, `TauCeti.Slope.distance`, `TauCeti.Slope.distance_congr`,
  `TauCeti.Slope.distance_congr_eq`
* `TauCeti.FramedBoundaryTorus.intersectionForm`, `TauCeti.FramedBoundaryTorus.distance`,
  `TauCeti.FramedBoundaryTorus.congr_coord_slopeEquiv_symm`,
  `TauCeti.FramedBoundaryTorus.congr_coord_eq_slopeOfValue`,
  `TauCeti.FramedBoundaryTorus.distance_slopeEquiv_symm_infty_right`,
  `TauCeti.FramedBoundaryTorus.distance_slopeEquiv_symm_infty_left`,
  `TauCeti.FramedBoundaryTorus.distance_slopeEquiv_symm_coe`,
  `TauCeti.FramedBoundaryTorus.distance_shiftLongitude`,
  `TauCeti.FramedBoundaryTorus.distance_eq_of_torus_eq`,
  `TauCeti.FramedBoundaryTorus.distance_mk_eq_one_iff_exists_basis`,
  `TauCeti.FramedBoundaryTorus.distance_mk_eq_one_iff_span_eq_top`,
  `TauCeti.FramedBoundaryTorus.exists_distance_eq_one`,
  `TauCeti.FramedBoundaryTorus.distance_meridian_eq_one_iff`,
  `TauCeti.FramedBoundaryTorus.distance_longitude_eq_one_iff`
* `TauCeti.Slope.instMulActionGLProd`, `TauCeti.Slope.exists_smul_eq`, `TauCeti.glMobius`,
  `TauCeti.slopeEquivStd_smul`, `TauCeti.exists_glMobius_eq`

## References

* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).
-/

public section

open scoped OnePoint

namespace TauCeti

/-! ### 1. Symplectic intersection form and the $\mathrm{GL}_2(\mathbb{Z})$ action -/

/-- The standard alternating symplectic intersection pairing `v.1 * w.2 - v.2 * w.1` on
`ℤ × ℤ`. -/
def symplecticProd (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- Definitional unfolding of `TauCeti.symplecticProd`. -/
theorem symplecticProd_def (v w : ℤ × ℤ) : symplecticProd v w = v.1 * w.2 - v.2 * w.1 := (rfl)

/-- The symplectic pairing on `ℤ × ℤ` is alternating (`symplecticProd v v = 0`). -/
@[simp, grind =]
theorem symplecticProd_self (v : ℤ × ℤ) : symplecticProd v v = 0 := by
  simp only [symplecticProd_def]; ring

/-- The symplectic pairing on `ℤ × ℤ` is skew-symmetric. -/
theorem symplecticProd_comm (v w : ℤ × ℤ) : symplecticProd v w = -symplecticProd w v := by
  simp only [symplecticProd_def]; ring

/-- Negating the first argument negates `symplecticProd`. -/
@[simp, grind =]
theorem symplecticProd_neg_left (v w : ℤ × ℤ) : symplecticProd (-v) w = -symplecticProd v w := by
  simp only [symplecticProd_def, Prod.fst_neg, Prod.snd_neg]; ring

/-- Negating the second argument negates `symplecticProd`. -/
@[simp, grind =]
theorem symplecticProd_neg_right (v w : ℤ × ℤ) : symplecticProd v (-w) = -symplecticProd v w := by
  simp only [symplecticProd_def, Prod.fst_neg, Prod.snd_neg]; ring

/-- The standard symplectic intersection pairing on `ℤ × ℤ` bundled as a `ℤ`-bilinear form. -/
def symplecticProdBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ symplecticProd
    (fun v₁ v₂ w ↦ by simp only [symplecticProd_def, Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w ↦ by
      simp only [symplecticProd_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [symplecticProd_def, Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w ↦ by
      simp only [symplecticProd_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional unfolding of `TauCeti.symplecticProdBilin`. -/
theorem symplecticProdBilin_def :
    symplecticProdBilin = LinearMap.mk₂ ℤ symplecticProd
      (fun v₁ v₂ w ↦ by simp only [symplecticProd_def, Prod.fst_add, Prod.snd_add]; ring)
      (fun c v w ↦ by
        simp only [symplecticProd_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun v w₁ w₂ ↦ by simp only [symplecticProd_def, Prod.fst_add, Prod.snd_add]; ring)
      (fun c v w ↦ by
        simp only [symplecticProd_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) := (rfl)

/-- Evaluating `symplecticProdBilin` on `v` and `w` gives `symplecticProd v w`. -/
@[simp, grind =]
theorem symplecticProdBilin_apply (v w : ℤ × ℤ) :
    symplecticProdBilin v w = symplecticProd v w := (rfl)

/-- Two primitive vectors in `ℤ × ℤ` have vanishing symplectic pairing if and only if they agree
up to sign. -/
theorem symplecticProd_eq_zero_iff_of_isPrimitive {v w : ℤ × ℤ}
    (hv : IsPrimitive v) (hw : IsPrimitive w) :
    symplecticProd v w = 0 ↔ v = w ∨ v = -w := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  have hmul : v1 * w2 = v2 * w1 := sub_eq_zero.mp h
  have hcopv : IsCoprime v1 v2 := isPrimitive_prod_iff.mp hv
  have hcopw : IsCoprime w1 w2 := isPrimitive_prod_iff.mp hw
  have hdvd1 : v1 ∣ w1 := hcopv.dvd_of_dvd_mul_left ⟨w2, by linear_combination -hmul⟩
  have hdvd2 : w1 ∣ v1 := hcopw.dvd_of_dvd_mul_left ⟨v2, by linear_combination hmul⟩
  by_cases hv1 : v1 = 0
  · subst hv1
    have hw1 : w1 = 0 := zero_dvd_iff.mp hdvd1
    subst hw1
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcopv) with rfl | rfl <;>
      rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcopw) with rfl | rfl <;> simp
  · obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd2 hdvd1
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [Units.val_one, mul_one] at hu
      subst hu
      have hw2 : w2 = v2 := mul_left_cancel₀ hv1 (by linear_combination hmul)
      exact Or.inl (Prod.ext rfl hw2.symm)
    · simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hu
      subst hu
      have hw2 : v2 = -w2 := mul_left_cancel₀ hv1 (by linear_combination hmul)
      exact Or.inr (Prod.ext (by simp) hw2)

/-- The `ℤ`-linear automorphism of `ℤ × ℤ` induced by an invertible matrix `A : GL (Fin 2) ℤ`,
sending `(p, q)` to `(A 0 0 * p + A 0 1 * q, A 1 0 * p + A 1 1 * q)`. -/
def glProdEquiv (A : GL (Fin 2) ℤ) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.finTwoArrow ℤ ℤ).symm.trans
    ((Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℤ ℤ))

/-- Definitional unfolding of `TauCeti.glProdEquiv`. -/
theorem glProdEquiv_def (A : GL (Fin 2) ℤ) :
    glProdEquiv A = (LinearEquiv.finTwoArrow ℤ ℤ).symm.trans
      ((Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℤ ℤ)) :=
  (rfl)

/-- Explicit coordinate formula for `glProdEquiv A` acting on `v : ℤ × ℤ`. -/
@[simp, grind =]
theorem glProdEquiv_apply (A : GL (Fin 2) ℤ) (v : ℤ × ℤ) :
    glProdEquiv A v = (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2) := by
  ext <;> simp [glProdEquiv_def, LinearEquiv.finTwoArrow_apply, LinearEquiv.finTwoArrow_symm_apply]

/-- The identity matrix acts as `LinearEquiv.refl ℤ (ℤ × ℤ)` under `glProdEquiv`. -/
@[simp]
theorem glProdEquiv_one : glProdEquiv (1 : GL (Fin 2) ℤ) = LinearEquiv.refl ℤ (ℤ × ℤ) := by
  ext v <;> simp

/-- The linear action of `GL (Fin 2) ℤ` on `ℤ × ℤ` respects matrix multiplication. -/
theorem glProdEquiv_mul (A B : GL (Fin 2) ℤ) :
    glProdEquiv (A * B) = (glProdEquiv B).trans (glProdEquiv A) := by
  ext v <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The inverse of `glProdEquiv A` is `glProdEquiv A⁻¹`. -/
@[simp]
theorem glProdEquiv_symm (A : GL (Fin 2) ℤ) :
    (glProdEquiv A).symm = glProdEquiv A⁻¹ := by
  refine LinearEquiv.ext fun v ↦ (glProdEquiv A).injective ?_
  have h := LinearEquiv.congr_fun (glProdEquiv_mul A A⁻¹) v
  rw [mul_inv_cancel, glProdEquiv_one] at h
  exact (LinearEquiv.apply_symm_apply _ v).trans h

/-- Every `GL (Fin 2) ℤ` transformation multiplies the symplectic pairing on `ℤ × ℤ` by the
determinant of the matrix. -/
theorem symplecticProd_glProdEquiv (A : GL (Fin 2) ℤ) (v w : ℤ × ℤ) :
    symplecticProd (glProdEquiv A v) (glProdEquiv A w) =
      (A.det : ℤ) * symplecticProd v w := by
  have hdet : (A.det : ℤ) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  rw [symplecticProd_def, symplecticProd_def, glProdEquiv_apply, glProdEquiv_apply, hdet]
  ring

/-- Every `GL (Fin 2) ℤ` transformation preserves the absolute symplectic pairing on `ℤ × ℤ`. -/
theorem natAbs_symplecticProd_glProdEquiv (A : GL (Fin 2) ℤ) (v w : ℤ × ℤ) :
    (symplecticProd (glProdEquiv A v) (glProdEquiv A w)).natAbs =
      (symplecticProd v w).natAbs := by
  rw [symplecticProd_glProdEquiv, Int.natAbs_mul]
  rcases Int.units_eq_one_or A.det with h | h <;> simp [h]

/-- Every `ℤ`-linear automorphism of `ℤ × ℤ` is induced by a matrix in `GL (Fin 2) ℤ`. -/
theorem exists_glProdEquiv_of_linearEquiv (φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) :
    ∃ A : GL (Fin 2) ℤ, glProdEquiv A = φ := by
  let ψ : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    (LinearEquiv.finTwoArrow ℤ ℤ).trans (φ.trans (LinearEquiv.finTwoArrow ℤ ℤ).symm)
  let A : GL (Fin 2) ℤ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv ψ)
  have hA : (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv = ψ := by
    rw [Matrix.GeneralLinearGroup.toLin.apply_symm_apply]; rfl
  exact ⟨A, LinearEquiv.ext fun v ↦ by simp [glProdEquiv_def, hA, ψ]⟩

private def colMat2 (v w : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then v.1 else w.1) else (if j = 0 then v.2 else w.2)

private theorem det_colMat2 (v w : ℤ × ℤ) :
    (colMat2 v w).det = symplecticProd v w := by
  rw [Matrix.det_fin_two]
  change v.1 * w.2 - w.1 * v.2 = symplecticProd v w
  rw [symplecticProd_def]; ring

/-- Two vectors `v, w : ℤ × ℤ` have unit symplectic pairing `(symplecticProd v w).natAbs = 1`
if and only if they are the images of `(1, 0)` and `(0, 1)` under some `A : GL (Fin 2) ℤ`. -/
theorem natAbs_symplecticProd_eq_one_iff_exists_glProdEquiv {v w : ℤ × ℤ} :
    (symplecticProd v w).natAbs = 1 ↔
      ∃ A : GL (Fin 2) ℤ, glProdEquiv A (1, 0) = v ∧ glProdEquiv A (0, 1) = w := by
  constructor
  · intro h
    have hu : IsUnit (colMat2 v w).det := by rw [det_colMat2, Int.isUnit_iff_natAbs_eq]; exact h
    let A : GL (Fin 2) ℤ := Matrix.nonsingInvUnit (colMat2 v w) hu
    have hcoe : (A : Matrix (Fin 2) (Fin 2) ℤ) = colMat2 v w := rfl
    exact ⟨A, by ext <;> simp [hcoe, colMat2], by ext <;> simp [hcoe, colMat2]⟩
  · rintro ⟨A, rfl, rfl⟩
    rw [natAbs_symplecticProd_glProdEquiv]; simp [symplecticProd_def]

private def linCombProd (v w : ℤ × ℤ) : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ where
  toFun c := c.1 • v + c.2 • w
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, mul_smul, smul_add]

/-- **Basis criterion on `ℤ × ℤ`.** Two vectors `v, w : ℤ × ℤ` form an ordered `ℤ`-basis of
`ℤ × ℤ` — i.e. `(c₁, c₂) ↦ c₁ • v + c₂ • w` is bijective — if and only if
`(symplecticProd v w).natAbs = 1`. -/
theorem natAbs_symplecticProd_eq_one_iff_bijective {v w : ℤ × ℤ} :
    (symplecticProd v w).natAbs = 1 ↔
      Function.Bijective (fun c : ℤ × ℤ ↦ c.1 • v + c.2 • w) := by
  rw [natAbs_symplecticProd_eq_one_iff_exists_glProdEquiv]
  constructor
  · rintro ⟨A, rfl, rfl⟩
    have hfun : (fun c : ℤ × ℤ ↦ c.1 • glProdEquiv A (1, 0) + c.2 • glProdEquiv A (0, 1)) =
        glProdEquiv A := by
      funext ⟨p, q⟩
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg (glProdEquiv A) (by ext <;> simp)
    rw [hfun]
    exact (glProdEquiv A).bijective
  · intro hbij
    let φ := LinearEquiv.ofBijective (linCombProd v w) hbij
    obtain ⟨A, hA⟩ := exists_glProdEquiv_of_linearEquiv φ
    refine ⟨A, ?_, ?_⟩ <;> rw [hA]
    · change (1 : ℤ) • v + (0 : ℤ) • w = v; simp
    · change (0 : ℤ) • v + (1 : ℤ) • w = w; simp

/-- Two vectors `v, w : ℤ × ℤ` span `ℤ × ℤ` over `ℤ` if and only if
`(symplecticProd v w).natAbs = 1`. -/
theorem natAbs_symplecticProd_eq_one_iff_span_eq_top {v w : ℤ × ℤ} :
    (symplecticProd v w).natAbs = 1 ↔ Submodule.span ℤ ({v, w} : Set (ℤ × ℤ)) = ⊤ := by
  rw [natAbs_symplecticProd_eq_one_iff_bijective]
  have hspan : Submodule.span ℤ ({v, w} : Set (ℤ × ℤ)) = LinearMap.range (linCombProd v w) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro x (rfl | rfl)
      · exact ⟨(1, 0), by simp [linCombProd]⟩
      · exact ⟨(0, 1), by simp [linCombProd]⟩
    · rintro _ ⟨⟨c₁, c₂⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ c₂ (Submodule.subset_span (by simp)))
  rw [hspan, LinearMap.range_eq_top]
  exact ⟨fun h ↦ h.surjective,
    OrzechProperty.bijective_of_surjective_endomorphism (linCombProd v w)⟩

/-! ### 2. Canonical representatives and geometric intersection distance on `Slope (ℤ × ℤ)` -/

namespace Slope

private def repOfValue : OnePoint ℚ → ℤ × ℤ
  | ∞ => (1, 0)
  | (r : ℚ) => (r.num, (r.den : ℤ))

private theorem isPrimitive_repOfValue : ∀ x : OnePoint ℚ, IsPrimitive (repOfValue x)
  | ∞ => isPrimitive_prod_one_zero
  | (_ : ℚ) => isPrimitive_num_den _

private theorem mk_repOfValue :
    ∀ x : OnePoint ℚ, Slope.mk (repOfValue x) (isPrimitive_repOfValue x) = slopeOfValue x
  | ∞ => by simp [repOfValue]
  | (_ : ℚ) => by simp [repOfValue]

/-- The canonical primitive representative in `ℤ × ℤ` of a standard-lattice slope `s`, normalized
via `slopeEquivStd s` to `(1, 0)` for `∞` and `(r.num, r.den)` for `(r : ℚ)`. -/
def canonicalRep (s : Slope (ℤ × ℤ)) : ℤ × ℤ :=
  repOfValue (slopeEquivStd s)

/-- Definitional unfolding of `TauCeti.Slope.canonicalRep`. -/
theorem canonicalRep_def (s : Slope (ℤ × ℤ)) :
    s.canonicalRep = match slopeEquivStd s with
      | ∞ => (1, 0)
      | (r : ℚ) => (r.num, (r.den : ℤ)) := (rfl)

/-- The canonical representative of any slope in `Slope (ℤ × ℤ)` is primitive. -/
theorem isPrimitive_canonicalRep (s : Slope (ℤ × ℤ)) : IsPrimitive s.canonicalRep :=
  isPrimitive_repOfValue (slopeEquivStd s)

/-- Forming a slope from `s.canonicalRep` recovers `s`. -/
@[simp, grind =]
theorem mk_canonicalRep (s : Slope (ℤ × ℤ)) :
    Slope.mk s.canonicalRep s.isPrimitive_canonicalRep = s :=
  (mk_repOfValue (slopeEquivStd s)).trans (by rw [slopeEquivStd_apply, slopeOfValue_value])

/-- The canonical representative of `Slope.mk v hv` agrees with `v` up to sign. -/
theorem canonicalRep_mk_eq_or_eq_neg {v : ℤ × ℤ} (hv : IsPrimitive v) :
    (Slope.mk v hv).canonicalRep = v ∨ (Slope.mk v hv).canonicalRep = -v :=
  (Slope.mk_eq_mk_iff (Slope.mk v hv).isPrimitive_canonicalRep hv).mp (mk_canonicalRep _)

/-- The **geometric intersection distance** `Δ(s₁, s₂)` between two slopes on the standard lattice
`ℤ × ℤ`, given by the absolute symplectic intersection number of their primitive representatives. -/
def distance (s₁ s₂ : Slope (ℤ × ℤ)) : ℕ :=
  (symplecticProd s₁.canonicalRep s₂.canonicalRep).natAbs

/-- Definitional unfolding of `TauCeti.Slope.distance`. -/
theorem distance_def (s₁ s₂ : Slope (ℤ × ℤ)) :
    distance s₁ s₂ = (symplecticProd s₁.canonicalRep s₂.canonicalRep).natAbs := (rfl)

/-- The slope distance between two primitive vectors in `ℤ × ℤ` is the absolute value of their
symplectic pairing. -/
@[simp, grind =]
theorem distance_mk (v₁ v₂ : ℤ × ℤ) (hv₁ : IsPrimitive v₁) (hv₂ : IsPrimitive v₂) :
    distance (Slope.mk v₁ hv₁) (Slope.mk v₂ hv₂) = (symplecticProd v₁ v₂).natAbs := by
  rw [distance_def]
  rcases canonicalRep_mk_eq_or_eq_neg hv₁ with h₁ | h₁ <;>
    rcases canonicalRep_mk_eq_or_eq_neg hv₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- The geometric intersection distance from a slope to itself is `0`. -/
@[simp, grind =]
theorem distance_self (s : Slope (ℤ × ℤ)) : distance s s = 0 := by
  induction s using Slope.induction_on with | h v hv => simp

/-- Geometric intersection distance on `Slope (ℤ × ℤ)` is symmetric. -/
theorem distance_comm (s₁ s₂ : Slope (ℤ × ℤ)) : distance s₁ s₂ = distance s₂ s₁ := by
  rw [distance_def, distance_def, symplecticProd_comm, Int.natAbs_neg]

/-- Two slopes in `Slope (ℤ × ℤ)` have distance `0` if and only if they are equal. -/
@[simp, grind =]
theorem distance_eq_zero_iff {s₁ s₂ : Slope (ℤ × ℤ)} :
    distance s₁ s₂ = 0 ↔ s₁ = s₂ := by
  induction s₁ using Slope.induction_on with | h v₁ hv₁ =>
  induction s₂ using Slope.induction_on with | h v₂ hv₂ =>
  rw [distance_mk, Int.natAbs_eq_zero, symplecticProd_eq_zero_iff_of_isPrimitive hv₁ hv₂,
    Slope.mk_eq_mk_iff]

/-- The geometric distance from a finite rational slope `r : ℚ` to `∞` is `r.den`. -/
theorem distance_slopeOfValue_infty_right (r : ℚ) :
    distance (slopeOfValue (r : OnePoint ℚ)) (slopeOfValue ∞) = r.den := by
  rw [slopeOfValue_coe, slopeOfValue_infty, distance_mk, symplecticProd_def]; simp

/-- The geometric distance from `∞` to a finite rational slope `r : ℚ` is `r.den`. -/
theorem distance_slopeOfValue_infty_left (r : ℚ) :
    distance (slopeOfValue ∞) (slopeOfValue (r : OnePoint ℚ)) = r.den := by
  rw [distance_comm, distance_slopeOfValue_infty_right]

/-- For two finite rational slopes `r₁, r₂ : ℚ`, their intersection distance is
`|r₁.num * r₂.den - r₁.den * r₂.num|`. -/
theorem distance_slopeOfValue_coe (r₁ r₂ : ℚ) :
    distance (slopeOfValue (r₁ : OnePoint ℚ)) (slopeOfValue (r₂ : OnePoint ℚ)) =
      (r₁.num * (r₂.den : ℤ) - (r₁.den : ℤ) * r₂.num).natAbs := by
  rw [slopeOfValue_coe, slopeOfValue_coe, distance_mk, symplecticProd_def]

/-- Any `ℤ`-linear automorphism of `ℤ × ℤ` preserves geometric slope distance. -/
@[simp, grind =]
theorem distance_congr (φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) (s₁ s₂ : Slope (ℤ × ℤ)) :
    distance (Slope.congr φ s₁) (Slope.congr φ s₂) = distance s₁ s₂ := by
  obtain ⟨A, rfl⟩ := exists_glProdEquiv_of_linearEquiv φ
  induction s₁ using Slope.induction_on with | h v₁ hv₁ =>
  induction s₂ using Slope.induction_on with | h v₂ hv₂ =>
  rw [Slope.congr_mk, Slope.congr_mk, distance_mk, distance_mk, natAbs_symplecticProd_glProdEquiv]

/-- **Basis-free invariance of slope distance.** For any `ℤ`-module `M` and any two coordinate
isomorphisms `φ ψ : M ≃ₗ[ℤ] ℤ × ℤ`, transporting slopes along `φ` or `ψ` gives the exact same
geometric intersection distance. -/
theorem distance_congr_eq {M : Type*} [AddCommGroup M] [Module ℤ M]
    (φ ψ : M ≃ₗ[ℤ] ℤ × ℤ) (s₁ s₂ : Slope M) :
    distance (Slope.congr φ s₁) (Slope.congr φ s₂) =
      distance (Slope.congr ψ s₁) (Slope.congr ψ s₂) := by
  have hcongr (s : Slope M) :
      Slope.congr φ s = Slope.congr (ψ.symm.trans φ) (Slope.congr ψ s) := by
    induction s using Slope.induction_on with | h v hv =>
    rw [Slope.congr_mk, Slope.congr_mk, Slope.congr_mk]
    exact Slope.mk_eq_mk _ _ (Or.inl (by simp))
  rw [hcongr s₁, hcongr s₂, distance_congr]

end Slope

/-! ### 3. Framing-independent slope distance and Farey criteria on `FramedBoundaryTorus` -/

namespace FramedBoundaryTorus

section IntersectionAndDistance

variable (T : FramedBoundaryTorus)

/-- The alternating algebraic intersection form on `T.H = H₁(T; ℤ)` induced by the ordered
meridian-longitude basis `(μ, λ)` of `T`, taking `(μ, λ)` to `+1`. -/
noncomputable def intersectionForm : T.H →ₗ[ℤ] T.H →ₗ[ℤ] ℤ :=
  symplecticProdBilin.compl₁₂ T.coord.toLinearMap T.coord.toLinearMap

/-- Definitional unfolding of `TauCeti.FramedBoundaryTorus.intersectionForm`. -/
theorem intersectionForm_def :
    T.intersectionForm = symplecticProdBilin.compl₁₂ T.coord.toLinearMap T.coord.toLinearMap :=
  (rfl)

/-- Evaluating `T.intersectionForm` on `x` and `y` computes `symplecticProd` on their framing
coordinates. -/
@[simp, grind =]
theorem intersectionForm_apply (x y : T.H) :
    T.intersectionForm x y = symplecticProd (T.coord x) (T.coord y) := (rfl)

/-- The algebraic intersection form evaluates to `1` on the meridian-longitude basis `(μ, λ)`. -/
theorem intersectionForm_basis_zero_one :
    T.intersectionForm (T.basis 0) (T.basis 1) = 1 := by simp [symplecticProd_def]

/-- The algebraic intersection form on `T.H` is alternating (`T.intersectionForm x x = 0`). -/
theorem intersectionForm_self (x : T.H) : T.intersectionForm x x = 0 := by simp

/-- The **geometric intersection distance** `Δ(s₁, s₂)` between two slopes on the boundary torus of
`T`, defined by transporting to `ℤ × ℤ` along `T.coord` (and independent of the framing). -/
noncomputable def distance (s₁ s₂ : Slope T.H) : ℕ :=
  Slope.distance (Slope.congr T.coord s₁) (Slope.congr T.coord s₂)

/-- Definitional unfolding of `TauCeti.FramedBoundaryTorus.distance`. -/
theorem distance_def (s₁ s₂ : Slope T.H) :
    T.distance s₁ s₂ = Slope.distance (Slope.congr T.coord s₁) (Slope.congr T.coord s₂) := (rfl)

/-- The slope distance between two primitive classes in `T.H` is the absolute value of their
algebraic intersection pairing `T.intersectionForm`. -/
@[simp, grind =]
theorem distance_mk (v₁ v₂ : T.H) (hv₁ : IsPrimitive v₁) (hv₂ : IsPrimitive v₂) :
    T.distance (Slope.mk v₁ hv₁) (Slope.mk v₂ hv₂) = (T.intersectionForm v₁ v₂).natAbs := by
  simp [distance_def]

/-- The geometric intersection distance from a slope on `T` to itself is `0`. -/
@[simp, grind =]
theorem distance_self (s : Slope T.H) : T.distance s s = 0 := by simp [distance_def]

/-- Geometric intersection distance on `Slope T.H` is symmetric. -/
theorem distance_comm (s₁ s₂ : Slope T.H) : T.distance s₁ s₂ = T.distance s₂ s₁ :=
  Slope.distance_comm _ _

/-- Two slopes on `T` have distance `0` if and only if they are equal. -/
@[simp, grind =]
theorem distance_eq_zero_iff {s₁ s₂ : Slope T.H} :
    T.distance s₁ s₂ = 0 ↔ s₁ = s₂ := by
  rw [distance_def, Slope.distance_eq_zero_iff, (Slope.congr T.coord).injective.eq_iff]

/-- Transporting `T.slopeEquiv.symm x` to `ℤ × ℤ` along `T.coord` yields `slopeOfValue x`. -/
theorem congr_coord_slopeEquiv_symm (x : OnePoint ℚ) :
    Slope.congr T.coord (T.slopeEquiv.symm x) = slopeOfValue x := by
  rw [T.slopeEquiv_symm_apply, ← Slope.congr_symm T.coord]
  exact (Slope.congr T.coord).apply_symm_apply (slopeOfValue x)

/-- Transporting a slope `s : Slope T.H` to `ℤ × ℤ` along `T.coord` yields `slopeOfValue` of its
framing value `T.value s`. -/
theorem congr_coord_eq_slopeOfValue (s : Slope T.H) :
    Slope.congr T.coord s = slopeOfValue (T.value s) := by
  have h1 : T.slopeEquiv.symm (T.value s) = s := by
    rw [← T.slopeEquiv_apply, Equiv.symm_apply_apply]
  exact (congrArg (Slope.congr T.coord) h1.symm).trans
    (congr_coord_slopeEquiv_symm T (T.value s))

/-- On any framed boundary torus `T`, the intersection distance between a finite rational slope
`T.slopeEquiv.symm (r : OnePoint ℚ)` and `T.slopeEquiv.symm ∞` is the reduced denominator
`r.den`. -/
theorem distance_slopeEquiv_symm_infty_right (r : ℚ) :
    T.distance (T.slopeEquiv.symm (r : OnePoint ℚ)) (T.slopeEquiv.symm ∞) = r.den := by
  rw [distance_def, congr_coord_slopeEquiv_symm, congr_coord_slopeEquiv_symm,
    Slope.distance_slopeOfValue_infty_right]

/-- On any framed boundary torus `T`, the intersection distance between `T.slopeEquiv.symm ∞` and
a finite rational slope `T.slopeEquiv.symm (r : OnePoint ℚ)` is the reduced denominator
`r.den`. -/
theorem distance_slopeEquiv_symm_infty_left (r : ℚ) :
    T.distance (T.slopeEquiv.symm ∞) (T.slopeEquiv.symm (r : OnePoint ℚ)) = r.den := by
  rw [distance_comm, distance_slopeEquiv_symm_infty_right]

/-- On any framed boundary torus `T`, the intersection distance between two finite rational slopes
`T.slopeEquiv.symm (r₁ : OnePoint ℚ)` and `T.slopeEquiv.symm (r₂ : OnePoint ℚ)` is
`|r₁.num * r₂.den - r₁.den * r₂.num|`. -/
theorem distance_slopeEquiv_symm_coe (r₁ r₂ : ℚ) :
    T.distance (T.slopeEquiv.symm (r₁ : OnePoint ℚ)) (T.slopeEquiv.symm (r₂ : OnePoint ℚ)) =
      (r₁.num * (r₂.den : ℤ) - (r₁.den : ℤ) * r₂.num).natAbs := by
  rw [distance_def, congr_coord_slopeEquiv_symm, congr_coord_slopeEquiv_symm,
    Slope.distance_slopeOfValue_coe]

/-- The meridian and longitude slopes of a framed boundary torus have intersection distance `1`. -/
@[simp, grind =]
theorem distance_meridian_longitude : T.distance T.meridian T.longitude = 1 := by
  rw [distance_def, congr_coord_eq_slopeOfValue, congr_coord_eq_slopeOfValue,
    T.value_meridian, T.value_longitude, Slope.distance_slopeOfValue_infty_left]
  rfl

/-- The longitude and meridian slopes of a framed boundary torus have intersection distance `1`. -/
@[simp, grind =]
theorem distance_longitude_meridian : T.distance T.longitude T.meridian = 1 := by
  rw [distance_comm, distance_meridian_longitude]

/-- Shifting the longitude of a framing by `n` meridional twists leaves all geometric slope
distances unchanged. -/
@[simp, grind =]
theorem distance_shiftLongitude (n : ℤ) (s₁ s₂ : Slope T.H) :
    (T.shiftLongitude n).distance s₁ s₂ = T.distance s₁ s₂ :=
  Slope.distance_congr_eq (T.shiftLongitude n).coord T.coord s₁ s₂

/-- Two framings of the same underlying boundary torus induce identical slope distances. -/
theorem distance_eq_of_torus_eq {T₁ T₂ : FramedBoundaryTorus} (h : T₁.torus = T₂.torus)
    (s₁ s₂ : Slope T₁.H) :
    T₁.distance s₁ s₂ =
      T₂.distance (Equiv.cast (congrArg (fun S : BoundaryTorus ↦ Slope S.firstHomology) h) s₁)
        (Equiv.cast (congrArg (fun S : BoundaryTorus ↦ Slope S.firstHomology) h) s₂) := by
  cases T₁ with | mk torus₁ basis₁ =>
  cases T₂ with | mk torus₂ basis₂ =>
  dsimp only at h
  subst h
  exact Slope.distance_congr_eq _ _ s₁ s₂

/-- **Farey neighbor / complementary basis criterion.** Two primitive classes `v₁, v₂ : T.H` have
slope distance `1` if and only if `(v₁, v₂)` is an ordered `ℤ`-basis of `T.H = H₁(T; ℤ)`. -/
theorem distance_mk_eq_one_iff_exists_basis {v₁ v₂ : T.H}
    (hv₁ : IsPrimitive v₁) (hv₂ : IsPrimitive v₂) :
    T.distance (Slope.mk v₁ hv₁) (Slope.mk v₂ hv₂) = 1 ↔
      ∃ b : Module.Basis (Fin 2) ℤ T.H, b 0 = v₁ ∧ b 1 = v₂ := by
  rw [distance_mk, intersectionForm_apply, natAbs_symplecticProd_eq_one_iff_exists_glProdEquiv]
  constructor
  · rintro ⟨A, hA0, hA1⟩
    let e : T.H ≃ₗ[ℤ] Fin 2 → ℤ :=
      T.coord.trans ((glProdEquiv A).symm.trans (LinearEquiv.finTwoArrow ℤ ℤ).symm)
    refine ⟨Module.Basis.ofEquivFun e, ?_, ?_⟩
    · rw [Module.Basis.coe_ofEquivFun]
      apply T.coord.injective
      have hs : (LinearEquiv.finTwoArrow ℤ ℤ) (Pi.single (0 : Fin 2) (1 : ℤ)) = (1, 0) := by
        ext <;> simp [LinearEquiv.finTwoArrow_apply]
      simp [e, -glProdEquiv_symm, hs, hA0]
    · rw [Module.Basis.coe_ofEquivFun]
      apply T.coord.injective
      have hs : (LinearEquiv.finTwoArrow ℤ ℤ) (Pi.single (1 : Fin 2) (1 : ℤ)) = (0, 1) := by
        ext <;> simp [LinearEquiv.finTwoArrow_apply]
      simp [e, -glProdEquiv_symm, hs, hA1]
  · rintro ⟨b, rfl, rfl⟩
    let φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
      (LinearEquiv.finTwoArrow ℤ ℤ).symm.trans (b.equivFun.symm.trans T.coord)
    obtain ⟨A, hA⟩ := exists_glProdEquiv_of_linearEquiv φ
    exact ⟨A, by rw [hA]; simp [φ, LinearEquiv.finTwoArrow_symm_apply],
      by rw [hA]; simp [φ, LinearEquiv.finTwoArrow_symm_apply]⟩

/-- Two primitive classes `v₁, v₂ : T.H` have slope distance `1` if and only if they span
`T.H = H₁(T; ℤ)` over `ℤ`. -/
theorem distance_mk_eq_one_iff_span_eq_top {v₁ v₂ : T.H}
    (hv₁ : IsPrimitive v₁) (hv₂ : IsPrimitive v₂) :
    T.distance (Slope.mk v₁ hv₁) (Slope.mk v₂ hv₂) = 1 ↔
      Submodule.span ℤ ({v₁, v₂} : Set T.H) = ⊤ := by
  rw [distance_mk, intersectionForm_apply, natAbs_symplecticProd_eq_one_iff_span_eq_top,
    ← Submodule.map_eq_top_iff (e := T.coord), Submodule.map_span, Set.image_pair]
  rfl

/-- Every slope on a framed boundary torus admits a complementary slope at geometric intersection
distance `1`. -/
theorem exists_distance_eq_one (s₁ : Slope T.H) : ∃ s₂ : Slope T.H, T.distance s₁ s₂ = 1 := by
  induction s₁ using Slope.induction_on with
  | h v₁ hv₁ =>
    obtain ⟨M, hM₀, hM₁⟩ :=
      (isPrimitive_prod_iff.mp (T.coord.isPrimitive_iff.mpr hv₁)).exists_SL2_col 0
    let A : GL (Fin 2) ℤ := Matrix.SpecialLinearGroup.toGL M
    have hv₁_eq : glProdEquiv A (1, 0) = T.coord v₁ :=
      Prod.ext (by simpa [A] using hM₀) (by simpa [A] using hM₁)
    let w : ℤ × ℤ := glProdEquiv A (0, 1)
    have hw : IsPrimitive (T.coord.symm w) :=
      T.coord.symm.isPrimitive_iff.mpr
        ((glProdEquiv A).isPrimitive_iff.mpr isPrimitive_prod_zero_one)
    refine ⟨Slope.mk (T.coord.symm w) hw, ?_⟩
    rw [distance_mk, intersectionForm_apply, T.coord.apply_symm_apply, ← hv₁_eq,
      natAbs_symplecticProd_glProdEquiv]
    simp [symplecticProd_def]

/-- **Integral surgery characterization.** A slope `s` has intersection distance `1` from the
meridian `T.meridian` if and only if its framing value `T.value s` is an integer `(n : ℚ)`
(corresponding to longitudinal curves `n · μ ± λ`). -/
theorem distance_meridian_eq_one_iff {s : Slope T.H} :
    T.distance s T.meridian = 1 ↔ ∃ n : ℤ, T.value s = (n : ℚ) := by
  rw [distance_def, congr_coord_eq_slopeOfValue, congr_coord_eq_slopeOfValue, T.value_meridian]
  cases hx : T.value s with
  | infty => simp
  | coe r =>
    rw [Slope.distance_slopeOfValue_infty_right]
    refine ⟨fun hden ↦ ⟨r.num, OnePoint.coe_eq_coe.mpr <|
      (Rat.num_div_den r).symm.trans (by rw [hden, Nat.cast_one, div_one])⟩, ?_⟩
    rintro ⟨n, hn⟩
    have hnr : r = (n : ℚ) := OnePoint.coe_eq_coe.mp hn
    subst hnr
    exact Rat.den_intCast n

/-- **`1 / n`-surgery characterization.** A slope `s` has intersection distance `1` from the
longitude `T.longitude` if and only if `s` is either the meridian (`∞`) or has framing value
`(n : ℚ)⁻¹` for a nonzero integer `n : ℤ` (corresponding to curves `±μ + n · λ`). -/
theorem distance_longitude_eq_one_iff {s : Slope T.H} :
    T.distance s T.longitude = 1 ↔
      s = T.meridian ∨ ∃ n : ℤ, n ≠ 0 ∧ T.value s = ((n : ℚ)⁻¹ : ℚ) := by
  rw [distance_def, congr_coord_eq_slopeOfValue, congr_coord_eq_slopeOfValue, T.value_longitude]
  have hmer : s = T.meridian ↔ T.value s = ∞ := by
    rw [← T.slopeEquiv.injective.eq_iff, T.slopeEquiv_apply, T.slopeEquiv_apply, T.value_meridian]
  rw [hmer]
  cases hx : T.value s with
  | infty => rw [Slope.distance_slopeOfValue_infty_left]; simp
  | coe r =>
    simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]
    rw [Slope.distance_slopeOfValue_coe]
    have hd : ((0 : ℚ).den : ℤ) = 1 := by norm_num
    have hn0 : (0 : ℚ).num = 0 := by norm_num
    rw [hd, hn0, mul_one, mul_zero, sub_zero]
    constructor
    · intro hnum
      rcases Int.natAbs_eq_iff.mp hnum with h1 | hm1
      · exact ⟨(r.den : ℤ), Int.natCast_ne_zero.mpr r.den_ne_zero,
          (Rat.num_div_den r).symm.trans (by simp [h1, one_div])⟩
      · refine ⟨-(r.den : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr r.den_ne_zero),
          (Rat.num_div_den r).symm.trans ?_⟩
        rw [hm1]; push_cast; rw [neg_div, one_div, inv_neg]
    · rintro ⟨n, hn, rfl⟩
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have hpos : (0 : ℤ) < -n := by omega
        have hcop : Nat.Coprime (-1 : ℤ).natAbs (-n).natAbs := by simp
        have hval : ((n : ℚ)⁻¹ : ℚ) = ((-1 : ℤ) : ℚ) / ((-n : ℤ) : ℚ) := by
          push_cast; rw [neg_div_neg_eq, one_div]
        rw [hval, Rat.num_div_eq_of_coprime hpos hcop]; rfl
      · have hcop : Nat.Coprime (1 : ℤ).natAbs n.natAbs := by simp
        have hval : ((n : ℚ)⁻¹ : ℚ) = ((1 : ℤ) : ℚ) / (n : ℚ) := by push_cast; rw [one_div]
        rw [hval, Rat.num_div_eq_of_coprime hgt hcop]; rfl

end IntersectionAndDistance

end FramedBoundaryTorus

/-! ### 4. Projective $\mathrm{GL}_2(\mathbb{Z})$ action and Möbius transformations -/

namespace Slope

/-- The projective action of `GL (Fin 2) ℤ` on standard-lattice slopes `Slope (ℤ × ℤ)` via
`Slope.congr (glProdEquiv A)`. -/
instance instMulActionGLProd : MulAction (GL (Fin 2) ℤ) (Slope (ℤ × ℤ)) where
  smul A s := Slope.congr (glProdEquiv A) s
  one_smul s := by
    induction s using Slope.induction_on with | h v hv =>
    change Slope.congr (glProdEquiv 1) (Slope.mk v hv) = Slope.mk v hv; simp
  mul_smul A B s := by
    induction s using Slope.induction_on with | h v hv =>
    change Slope.congr (glProdEquiv (A * B)) (Slope.mk v hv) =
      Slope.congr (glProdEquiv A) (Slope.congr (glProdEquiv B) (Slope.mk v hv))
    rw [Slope.congr_mk, Slope.congr_mk, Slope.congr_mk]
    exact Slope.mk_eq_mk _ _ (Or.inl (LinearEquiv.congr_fun (glProdEquiv_mul A B) v))

/-- Definitional unfolding of the `GL (Fin 2) ℤ` scalar action on `Slope (ℤ × ℤ)`. -/
theorem smul_def (A : GL (Fin 2) ℤ) (s : Slope (ℤ × ℤ)) :
    A • s = Slope.congr (glProdEquiv A) s := (rfl)

/-- Acting by `A : GL (Fin 2) ℤ` on `Slope.mk v hv` applies `glProdEquiv A` to `v`. -/
@[simp, grind =]
theorem smul_mk (A : GL (Fin 2) ℤ) (v : ℤ × ℤ) (hv : IsPrimitive v) :
    A • Slope.mk v hv = Slope.mk (glProdEquiv A v) ((glProdEquiv A).isPrimitive_iff.mpr hv) :=
  Slope.congr_mk (glProdEquiv A) v hv

/-- The `GL (Fin 2) ℤ` action on `Slope (ℤ × ℤ)` preserves geometric slope distance. -/
@[simp, grind =]
theorem distance_smul (A : GL (Fin 2) ℤ) (s₁ s₂ : Slope (ℤ × ℤ)) :
    distance (A • s₁) (A • s₂) = distance s₁ s₂ :=
  distance_congr (glProdEquiv A) s₁ s₂

/-- `GL (Fin 2) ℤ` acts transitively on `Slope (ℤ × ℤ)`. -/
theorem exists_smul_eq (s₁ s₂ : Slope (ℤ × ℤ)) : ∃ A : GL (Fin 2) ℤ, A • s₁ = s₂ := by
  induction s₁ using Slope.induction_on with | h v₁ hv₁ =>
  induction s₂ using Slope.induction_on with | h v₂ hv₂ =>
  obtain ⟨M₁, hM₁0, hM₁1⟩ := (isPrimitive_prod_iff.mp hv₁).exists_SL2_col 0
  obtain ⟨M₂, hM₂0, hM₂1⟩ := (isPrimitive_prod_iff.mp hv₂).exists_SL2_col 0
  let A₁ : GL (Fin 2) ℤ := Matrix.SpecialLinearGroup.toGL M₁
  let A₂ : GL (Fin 2) ℤ := Matrix.SpecialLinearGroup.toGL M₂
  have hv₁_eq : glProdEquiv A₁ (1, 0) = v₁ :=
    Prod.ext (by simpa [A₁] using hM₁0) (by simpa [A₁] using hM₁1)
  have hv₂_eq : glProdEquiv A₂ (1, 0) = v₂ :=
    Prod.ext (by simpa [A₂] using hM₂0) (by simpa [A₂] using hM₂1)
  refine ⟨A₂ * A₁⁻¹, ?_⟩
  rw [smul_mk]
  refine Slope.mk_eq_mk _ _ (Or.inl ?_)
  have hv₁_symm : (glProdEquiv A₁).symm v₁ = (1, 0) :=
    (LinearEquiv.symm_apply_eq (glProdEquiv A₁)).mpr hv₁_eq.symm
  rw [glProdEquiv_mul, LinearEquiv.trans_apply, ← glProdEquiv_symm, hv₁_symm, hv₂_eq]

end Slope

/-- The fractional linear (Möbius) action of `A : GL (Fin 2) ℤ` on `OnePoint ℚ`, sending `∞` to
`slopeValue (A 0 0, A 1 0)` and a rational `r : ℚ` to `(A 0 0 * r + A 0 1) / (A 1 0 * r + A 1 1)`
(or `∞` when `A 1 0 * r + A 1 1 = 0`). -/
def glMobius (A : GL (Fin 2) ℤ) : OnePoint ℚ → OnePoint ℚ
  | ∞ => slopeValue (A 0 0, A 1 0)
  | (r : ℚ) =>
      if (A 1 0 : ℚ) * r + (A 1 1 : ℚ) = 0 then ∞
      else (((A 0 0 : ℚ) * r + (A 0 1 : ℚ)) / ((A 1 0 : ℚ) * r + (A 1 1 : ℚ)) : ℚ)

/-- Definitional unfolding of `TauCeti.glMobius`. -/
theorem glMobius_def (A : GL (Fin 2) ℤ) (x : OnePoint ℚ) :
    glMobius A x = match x with
      | ∞ => slopeValue (A 0 0, A 1 0)
      | (r : ℚ) =>
          if (A 1 0 : ℚ) * r + (A 1 1 : ℚ) = 0 then ∞
          else (((A 0 0 : ℚ) * r + (A 0 1 : ℚ)) / ((A 1 0 : ℚ) * r + (A 1 1 : ℚ)) : ℚ) := (rfl)

/-- Evaluating `glMobius A` at `∞` gives `slopeValue (A 0 0, A 1 0)`. -/
@[simp, grind =]
theorem glMobius_infty (A : GL (Fin 2) ℤ) :
    glMobius A ∞ = slopeValue (A 0 0, A 1 0) := (rfl)

/-- Evaluating `glMobius A` at a finite rational `r : ℚ` gives
`(A 0 0 * r + A 0 1) / (A 1 0 * r + A 1 1)`, or `∞` when the denominator vanishes. -/
@[simp, grind =]
theorem glMobius_coe (A : GL (Fin 2) ℤ) (r : ℚ) :
    glMobius A (r : OnePoint ℚ) =
      if (A 1 0 : ℚ) * r + (A 1 1 : ℚ) = 0 then ∞
      else (((A 0 0 : ℚ) * r + (A 0 1 : ℚ)) / ((A 1 0 : ℚ) * r + (A 1 1 : ℚ)) : ℚ) := (rfl)

/-- **Möbius intertwining theorem.** Under the standard parametrization
`slopeEquivStd : Slope (ℤ × ℤ) ≃ OnePoint ℚ`, the projective linear action of `GL (Fin 2) ℤ` on
slopes corresponds to the fractional linear transformation `glMobius A` on `ℚ ∪ {∞}`. -/
theorem slopeEquivStd_smul (A : GL (Fin 2) ℤ) (s : Slope (ℤ × ℤ)) :
    slopeEquivStd (A • s) = glMobius A (slopeEquivStd s) := by
  have hs : s = slopeOfValue (slopeEquivStd s) := by
    rw [slopeEquivStd_apply, slopeOfValue_value]
  conv_lhs => rw [hs]
  generalize slopeEquivStd s = x
  cases x with
  | infty =>
    rw [slopeOfValue_infty, Slope.smul_mk, slopeEquivStd_apply, Slope.value_mk, glMobius_infty]
    exact congrArg slopeValue (by ext <;> simp)
  | coe r =>
    rw [slopeOfValue_coe, Slope.smul_mk, slopeEquivStd_apply, Slope.value_mk, glMobius_coe,
      glProdEquiv_apply]
    have hd_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
    have hcalc : (A 1 0 : ℚ) * r + (A 1 1 : ℚ) =
        ((A 1 0 * r.num + A 1 1 * (r.den : ℤ) : ℤ) : ℚ) / (r.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r]
      push_cast; field_simp
    have hden_iff : A 1 0 * r.num + A 1 1 * (r.den : ℤ) = 0 ↔
        (A 1 0 : ℚ) * r + (A 1 1 : ℚ) = 0 := by
      rw [hcalc, div_eq_zero_iff, or_iff_left hd_ne, Int.cast_eq_zero]
    by_cases h0 : A 1 0 * r.num + A 1 1 * (r.den : ℤ) = 0
    · rw [slopeValue_of_snd_eq_zero h0, ite_eq_left (hden_iff.mp h0)]
    · rw [slopeValue_of_snd_ne_zero h0, ite_eq_right (mt hden_iff.mpr h0)]
      congr 1
      conv_rhs => rw [← Rat.num_div_den r]
      push_cast; field_simp

/-- The identity matrix acts as the identity map under `glMobius`. -/
@[simp]
theorem glMobius_one (x : OnePoint ℚ) : glMobius 1 x = x := by
  rw [← slopeEquivStd.apply_symm_apply x, ← slopeEquivStd_smul, one_smul]

/-- Fractional linear transformations on `OnePoint ℚ` compose according to matrix multiplication
in `GL (Fin 2) ℤ`. -/
theorem glMobius_mul (A B : GL (Fin 2) ℤ) (x : OnePoint ℚ) :
    glMobius (A * B) x = glMobius A (glMobius B x) := by
  conv_lhs => rw [← slopeEquivStd.apply_symm_apply x]
  rw [← slopeEquivStd_smul, mul_smul, slopeEquivStd_smul, slopeEquivStd_smul,
    slopeEquivStd.apply_symm_apply]

/-- Fractional linear transformations in `GL (Fin 2) ℤ` act transitively on `OnePoint ℚ`. -/
theorem exists_glMobius_eq (x y : OnePoint ℚ) : ∃ A : GL (Fin 2) ℤ, glMobius A x = y := by
  obtain ⟨A, hA⟩ := Slope.exists_smul_eq (slopeEquivStd.symm x) (slopeEquivStd.symm y)
  refine ⟨A, ?_⟩
  rw [← slopeEquivStd.apply_symm_apply x, ← slopeEquivStd_smul, hA,
    slopeEquivStd.apply_symm_apply]

/-! ### 5. Concrete Farey-neighbor and higher-distance non-vacuity witnesses -/

/-- The rational slopes `2 / 3` and `3 / 5` are Farey neighbors (`|2 · 5 - 3 · 3| = 1`). -/
theorem distance_two_thirds_three_fifths :
    Slope.distance (slopeOfValue ((2 / 3 : ℚ) : OnePoint ℚ))
      (slopeOfValue ((3 / 5 : ℚ) : OnePoint ℚ)) = 1 := by
  rw [Slope.distance_slopeOfValue_coe]; norm_num

/-- The rational slopes `3 / 2` and `-1 / 3` intersect `11` times (`|3 · 3 - 2 · (-1)| = 11`). -/
theorem distance_three_halves_neg_one_third :
    Slope.distance (slopeOfValue ((3 / 2 : ℚ) : OnePoint ℚ))
      (slopeOfValue ((-1 / 3 : ℚ) : OnePoint ℚ)) = 11 := by
  rw [Slope.distance_slopeOfValue_coe]; norm_num

end TauCeti
