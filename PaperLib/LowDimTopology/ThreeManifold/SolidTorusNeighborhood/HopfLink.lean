module

public import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.CoreOrientation
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Basic

/-!
# The Standard Hopf Link and Its Solid-Torus Link Neighborhood

This module constructs the standard two-component Hopf link in $S^3 \subseteq \mathbb{R}^4$, the
orientation-preserving coordinate-plane exchange isometry $(z_1, z_2) \mapsto (z_2, z_1)$, the
second-axis solid-torus neighborhood, and the half-radius solid-torus link neighborhood of the Hopf
link together with its closed-tube and open-tube norm descriptions. All results hold under standard
Lean axioms.

## Main definitions

* `PaperLib.LowDimTopology.secondComplexToEuclideanFour`,
  `PaperLib.LowDimTopology.hopfSecondCircle`, `PaperLib.LowDimTopology.hopfLink`: the
  second-coordinate plane inclusion, the second-axis great circle `(0, ζ)`, and the standard
  two-component Hopf link in `S³`.
* `PaperLib.LowDimTopology.hopfSwapLinearIsometry`,
  `PaperLib.LowDimTopology.secondAxisSolidTorus`, `PaperLib.LowDimTopology.hopfSolidTorus`: the
  coordinate-plane exchange `(z₁, z₂) ↦ (z₂, z₁)`, the second-axis solid torus, and the
  half-radius solid-torus link neighborhood of `hopfLink`.

## Main results

* `PaperLib.LowDimTopology.orientation_map_hopfSwapLinearIsometry`,
  `PaperLib.LowDimTopology.isSolidTorusNeighborhood_secondAxisSolidTorus`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_secondAxisSolidTorus`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_hopfSolidTorus`: standard core orientations
  of `secondAxisSolidTorus` and `hopfSolidTorus`.
* `PaperLib.LowDimTopology.range_hopfSolidTorus_zero`,
  `PaperLib.LowDimTopology.range_hopfSolidTorus_one`,
  `PaperLib.LowDimTopology.image_hopfSolidTorus_zero`,
  `PaperLib.LowDimTopology.image_hopfSolidTorus_one`,
  `PaperLib.LowDimTopology.isSolidTorusLinkNeighborhood_hopfSolidTorus`: closed-tube
  (`‖z₂‖² ≤ 1/5` and `‖z₂‖² ≥ 4/5`) and open-tube descriptions, and the solid-torus link
  neighborhood proof.

## References

- Dale Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley,
  CA, 1976, ISBN `0-914098-16-0`.
* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).

## Tags

Hopf link, solid torus neighborhood, spherical tube
-/

public section

noncomputable section

open Metric Module Set Topology TauCeti
open scoped Manifold

namespace PaperLib.LowDimTopology

/-! ### Second-axis great circle, Hopf link, and coordinate-plane exchange -/

section Definitions

local instance instFactFinrankEuclideanSucc (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  finrank_euclideanSpace_fin_succ_fact n

/-- The standard isometric inclusion of the complex plane into `ℝ⁴` as the second coordinate plane,
`w ↦ (0, 0, Re w, Im w)`. -/
def secondComplexToEuclideanFour : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearMap := Complex.reLm.smulRight (EuclideanSpace.single 2 1) +
    Complex.imLm.smulRight (EuclideanSpace.single 3 1)
  norm_map' w := by
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe, Complex.imLm_coe]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    ring

/-- Underlying linear map of `PaperLib.LowDimTopology.secondComplexToEuclideanFour`. -/
theorem secondComplexToEuclideanFour_def :
    secondComplexToEuclideanFour.toLinearMap =
      Complex.reLm.smulRight (EuclideanSpace.single 2 1) +
        Complex.imLm.smulRight (EuclideanSpace.single 3 1) :=
  (rfl)

/-- Explicit coordinate formula for `PaperLib.LowDimTopology.secondComplexToEuclideanFour`. -/
@[simp]
theorem secondComplexToEuclideanFour_apply (w : ℂ) :
    secondComplexToEuclideanFour w =
      w.re • EuclideanSpace.single 2 1 + w.im • EuclideanSpace.single 3 1 :=
  (rfl)

/-- The second coordinate plane of `ℝ⁴` is the image of the second factor of `ℂ²` under
`TauCeti.complexProdToEuclideanFour`. -/
theorem complexProdToEuclideanFour_zero_toLp (w : ℂ) :
    complexProdToEuclideanFour (WithLp.toLp 2 (0, w)) = secondComplexToEuclideanFour w := by
  ext i
  fin_cases i <;> simp

/-- The second-coordinate great circle `ζ ↦ (0, 0, Re ζ, Im ζ)` in `S³ ⊆ ℝ⁴`. -/
def hopfSecondCircle : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  SmoothCircleEmbedding.greatCircle secondComplexToEuclideanFour

/-- Unapplied construction of `PaperLib.LowDimTopology.hopfSecondCircle` as a great circle. -/
theorem hopfSecondCircle_def :
    hopfSecondCircle = SmoothCircleEmbedding.greatCircle secondComplexToEuclideanFour :=
  (rfl)

/-- The second-coordinate great circle sends `ζ` to `(0, 0, Re ζ, Im ζ)`. -/
@[simp]
theorem coe_hopfSecondCircle_apply (z : Circle) :
    (hopfSecondCircle z : EuclideanSpace ℝ (Fin 4)) =
      (z : ℂ).re • EuclideanSpace.single 2 1 + (z : ℂ).im • EuclideanSpace.single 3 1 := by
  rw [hopfSecondCircle_def, SmoothCircleEmbedding.coe_greatCircle_apply (n := 3),
    secondComplexToEuclideanFour_apply]

/-- The first-coordinate and second-coordinate great circles have disjoint images in `S³`. -/
theorem disjoint_range_unknot_hopfSecondCircle :
    Disjoint (range unknot) (range hopfSecondCircle) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ h
  have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 4)) 0) h
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 4)) 1) h
  simp only [coe_unknot_apply, coe_hopfSecondCircle_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, Fin.isValue] at h0 h1
  norm_num at h0 h1
  have hz : (z₁ : ℂ) = 0 := Complex.ext h0 h1
  have hnorm := Circle.norm_coe z₁
  rw [hz, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The standard Hopf link in `S³ ⊆ ℝ⁴`, with component `0` the unknot `(ζ, 0)` and component `1`
the second-coordinate great circle `(0, ζ)`. -/
def hopfLink : SmoothLinkEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 where
  component := ![unknot, hopfSecondCircle]
  pairwiseDisjoint_range i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_range_unknot_hopfSecondCircle
    · exact disjoint_range_unknot_hopfSecondCircle.symm
    · exact absurd rfl hij

/-- Component tuple of `PaperLib.LowDimTopology.hopfLink`. -/
theorem hopfLink_def : hopfLink.component = ![unknot, hopfSecondCircle] :=
  (rfl)

/-- Component `0` of `PaperLib.LowDimTopology.hopfLink` is `TauCeti.unknot`. -/
@[simp]
theorem hopfLink_zero : hopfLink 0 = unknot :=
  (rfl)

/-- Component `1` of `PaperLib.LowDimTopology.hopfLink` is
`PaperLib.LowDimTopology.hopfSecondCircle`. -/
@[simp]
theorem hopfLink_one : hopfLink 1 = hopfSecondCircle :=
  (rfl)

/-- Permutation `(0 2)(1 3)` on `Fin 4` exchanging the first and second complex coordinate
planes. -/
private def hopfSwapEquiv : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)

@[simp]
private theorem hopfSwapEquiv_zero : hopfSwapEquiv 0 = 2 := by decide

@[simp]
private theorem hopfSwapEquiv_one : hopfSwapEquiv 1 = 3 := by decide

@[simp]
private theorem hopfSwapEquiv_two : hopfSwapEquiv 2 = 0 := by decide

@[simp]
private theorem hopfSwapEquiv_three : hopfSwapEquiv 3 = 1 := by decide

@[simp]
private theorem hopfSwapEquiv_symm : hopfSwapEquiv.symm = hopfSwapEquiv := by
  ext i
  fin_cases i <;> decide

/-- The coordinate-plane exchange `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₀, x₁)` on `ℝ⁴` (equivalently
`(z₁, z₂) ↦ (z₂, z₁)` on `ℂ²`), as a linear isometric equivalence. -/
def hopfSwapLinearIsometry : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ hopfSwapEquiv

/-- Evaluating `PaperLib.LowDimTopology.hopfSwapLinearIsometry` exchanges `(x₀, x₁)` and
`(x₂, x₃)`. -/
@[simp]
theorem hopfSwapLinearIsometry_apply (x : EuclideanSpace ℝ (Fin 4)) :
    hopfSwapLinearIsometry x = WithLp.toLp 2 ![x 2, x 3, x 0, x 1] := by
  ext i
  fin_cases i <;>
    simp [hopfSwapLinearIsometry, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]

/-- `PaperLib.LowDimTopology.hopfSwapLinearIsometry` is an involution. -/
@[simp]
theorem hopfSwapLinearIsometry_symm : hopfSwapLinearIsometry.symm = hopfSwapLinearIsometry := by
  rw [LinearIsometryEquiv.ext_iff]
  intro x
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp

/-- Under `TauCeti.complexProdToEuclideanFour`, `PaperLib.LowDimTopology.hopfSwapLinearIsometry`
exchanges the two `ℂ` factors. -/
theorem complexProdToEuclideanFour_symm_hopfSwapLinearIsometry (x : EuclideanSpace ℝ (Fin 4)) :
    complexProdToEuclideanFour.symm (hopfSwapLinearIsometry x) =
      WithLp.toLp 2 ((complexProdToEuclideanFour.symm x).snd,
        (complexProdToEuclideanFour.symm x).fst) := by
  simp

/-- `PaperLib.LowDimTopology.hopfSwapLinearIsometry` on `S³` carries `unknot` to
`hopfSecondCircle`. -/
theorem hopfSwapLinearIsometry_comp_unknot :
    hopfSwapLinearIsometry.unitSphereIsometryEquiv ∘ ⇑unknot = ⇑hopfSecondCircle := by
  funext z
  ext i
  fin_cases i <;> simp

/-- `PaperLib.LowDimTopology.hopfSwapLinearIsometry` on `S³` carries `hopfSecondCircle` to
`unknot`. -/
theorem hopfSwapLinearIsometry_comp_hopfSecondCircle :
    hopfSwapLinearIsometry.unitSphereIsometryEquiv ∘ ⇑hopfSecondCircle = ⇑unknot := by
  funext z
  ext i
  fin_cases i <;> simp

/-- The second-axis solid-torus neighborhood `(w, ζ) ↦ (w, ζ) / √(1 + ‖w‖²)` of
`PaperLib.LowDimTopology.hopfSecondCircle`, obtained by transporting `TauCeti.unknotSolidTorus`
along `PaperLib.LowDimTopology.hopfSwapLinearIsometry`. -/
def secondAxisSolidTorus (p : SolidTorus) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  hopfSwapLinearIsometry.unitSphereIsometryEquiv (unknotSolidTorus p)

/-- Unapplied compositional form of `PaperLib.LowDimTopology.secondAxisSolidTorus`. -/
theorem secondAxisSolidTorus_def :
    secondAxisSolidTorus = hopfSwapLinearIsometry.unitSphereIsometryEquiv ∘ unknotSolidTorus :=
  (rfl)

/-- Explicit `ℂ²` coordinate formula for `PaperLib.LowDimTopology.secondAxisSolidTorus`. -/
@[simp]
theorem coe_secondAxisSolidTorus_apply (p : SolidTorus) :
    (secondAxisSolidTorus p : EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour (WithLp.toLp 2
        ((√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.1 : ℂ), (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.2 : ℂ))) := by
  apply complexProdToEuclideanFour.symm.injective
  rw [secondAxisSolidTorus, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
    complexProdToEuclideanFour_symm_hopfSwapLinearIsometry, coe_unknotSolidTorus_apply]
  simp

/-- The standard half-radius solid-torus link neighborhood `Φ_H` of
`PaperLib.LowDimTopology.hopfLink` in `S³`. -/
def hopfSolidTorus : Fin 2 → SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ![unknotSolidTorus ∘ SolidTorus.scale (1 / 2) (by norm_num) (by norm_num),
    secondAxisSolidTorus ∘ SolidTorus.scale (1 / 2) (by norm_num) (by norm_num)]

/-- Unapplied tuple definition of `PaperLib.LowDimTopology.hopfSolidTorus`. -/
theorem hopfSolidTorus_def :
    hopfSolidTorus =
      ![unknotSolidTorus ∘ SolidTorus.scale (1 / 2) (by norm_num) (by norm_num),
        secondAxisSolidTorus ∘ SolidTorus.scale (1 / 2) (by norm_num) (by norm_num)] :=
  (rfl)

/-- Component `0` of `PaperLib.LowDimTopology.hopfSolidTorus` is `TauCeti.unknotSolidTorus`
shrunk to radius `1 / 2`. -/
@[simp]
theorem hopfSolidTorus_zero :
    hopfSolidTorus 0 = unknotSolidTorus ∘ SolidTorus.scale (1 / 2) (by norm_num) (by norm_num) :=
  (rfl)

/-- Component `1` of `PaperLib.LowDimTopology.hopfSolidTorus` is
`PaperLib.LowDimTopology.secondAxisSolidTorus` shrunk to radius `1 / 2`. -/
@[simp]
theorem hopfSolidTorus_one :
    hopfSolidTorus 1 =
      secondAxisSolidTorus ∘ SolidTorus.scale (1 / 2) (by norm_num) (by norm_num) :=
  (rfl)

/-- Explicit `ℂ²` coordinate formula for `PaperLib.LowDimTopology.hopfSolidTorus 0`. -/
theorem coe_hopfSolidTorus_zero_apply (p : SolidTorus) :
    (hopfSolidTorus 0 p : EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour (WithLp.toLp 2
        ((√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ • (p.2 : ℂ),
          (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ • ((2⁻¹ : ℝ) • (p.1 : ℂ)))) := by
  simp

/-- Explicit `ℂ²` coordinate formula for `PaperLib.LowDimTopology.hopfSolidTorus 1`. -/
theorem coe_hopfSolidTorus_one_apply (p : SolidTorus) :
    (hopfSolidTorus 1 p : EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour (WithLp.toLp 2
        ((√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ • ((2⁻¹ : ℝ) • (p.1 : ℂ)),
          (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ • (p.2 : ℂ))) := by
  simp

/-- `PaperLib.LowDimTopology.hopfSwapLinearIsometry` on `S³` transports `hopfSolidTorus 0` onto
`hopfSolidTorus 1`. -/
theorem hopfSwapLinearIsometry_comp_hopfSolidTorus_zero :
    hopfSwapLinearIsometry.unitSphereIsometryEquiv ∘ hopfSolidTorus 0 = hopfSolidTorus 1 := by
  rw [hopfSolidTorus_zero, hopfSolidTorus_one, secondAxisSolidTorus_def, Function.comp_assoc]

/-- `PaperLib.LowDimTopology.hopfSwapLinearIsometry` on `S³` transports `hopfSolidTorus 1` onto
`hopfSolidTorus 0`. -/
theorem hopfSwapLinearIsometry_comp_hopfSolidTorus_one :
    hopfSwapLinearIsometry.unitSphereIsometryEquiv ∘ hopfSolidTorus 1 = hopfSolidTorus 0 := by
  funext p
  rw [← hopfSwapLinearIsometry_comp_hopfSolidTorus_zero]
  ext i
  fin_cases i <;> simp

end Definitions

/-! ### Disjointness, core orientations, and closed-tube inequalities -/

section DisjointAndOrientation

local instance instFactFinrankEuclideanOrientation (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  finrank_euclideanSpace_fin_succ_fact n

/-- `PaperLib.LowDimTopology.hopfSwapLinearIsometry` preserves the standard orientation of `ℝ⁴`
(`det = +1`). -/
theorem orientation_map_hopfSwapLinearIsometry :
    Orientation.map (Fin 4) hopfSwapLinearIsometry.toLinearEquiv
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb : b.map hopfSwapLinearIsometry.toLinearEquiv = b.reindex hopfSwapEquiv := by
    ext i
    simp [b, hopfSwapLinearIsometry, LinearIsometryEquiv.piLpCongrLeft_single]
  rw [← b.orientation_map hopfSwapLinearIsometry.toLinearEquiv, hb, b.orientation_reindex]
  induction b.orientation using Module.Ray.ind with | h v hv =>
  rw [Orientation.reindex_apply]
  congr 1
  ext x
  rw [AlternatingMap.domDomCongr_apply]
  have hswap : (x ∘ ⇑hopfSwapEquiv) =
      (x ∘ Equiv.swap (0 : Fin 4) 2) ∘ Equiv.swap (1 : Fin 4) 3 := by
    ext i
    fin_cases i <;> rfl
  rw [hswap, v.map_swap (x ∘ Equiv.swap (0 : Fin 4) 2) (by decide : (1 : Fin 4) ≠ 3),
    v.map_swap x (by decide : (0 : Fin 4) ≠ 2), neg_neg]

/-- `PaperLib.LowDimTopology.secondAxisSolidTorus` is a solid-torus neighborhood of
`PaperLib.LowDimTopology.hopfSecondCircle`. -/
theorem isSolidTorusNeighborhood_secondAxisSolidTorus :
    IsSolidTorusNeighborhood hopfSecondCircle secondAxisSolidTorus := by
  have h := IsSolidTorusNeighborhood.unitSphereIsometryEquiv_comp
    isSolidTorusNeighborhood_unknotSolidTorus hopfSwapLinearIsometry
  rwa [hopfSwapLinearIsometry_comp_unknot, ← secondAxisSolidTorus_def] at h

/-- `PaperLib.LowDimTopology.secondAxisSolidTorus` preserves the standard orientation of `ℝ⁴` at
its core point. -/
theorem isOrientationPreservingAtCore_secondAxisSolidTorus :
    IsOrientationPreservingAtCore secondAxisSolidTorus
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  rw [secondAxisSolidTorus_def]
  exact (isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq
    orientation_map_hopfSwapLinearIsometry).mpr isOrientationPreservingAtCore_unknotSolidTorus

/-- `PaperLib.LowDimTopology.hopfSolidTorus i` preserves the standard orientation of `ℝ⁴` at its
core point for both `i = 0, 1`. -/
theorem isOrientationPreservingAtCore_hopfSolidTorus (i : Fin 2) :
    IsOrientationPreservingAtCore (hopfSolidTorus i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  fin_cases i
  · exact (isOrientationPreservingAtCore_comp_scale_iff (by norm_num) (by norm_num)).mpr
      isOrientationPreservingAtCore_unknotSolidTorus
  · exact (isOrientationPreservingAtCore_comp_scale_iff (by norm_num) (by norm_num)).mpr
      isOrientationPreservingAtCore_secondAxisSolidTorus

private abbrev hopfToComplexProd (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    WithLp 2 (ℂ × ℂ) :=
  complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))

private theorem hopfToComplexProd_norm_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(hopfToComplexProd x).fst‖ ^ 2 + ‖(hopfToComplexProd x).snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2,
    (complexProdToEuclideanFour.symm).norm_map, mem_sphere_zero_iff_norm.mp x.property, one_pow]

private theorem norm_fst_hopfSolidTorus_zero (p : SolidTorus) :
    ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ =
      (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ ∧
    ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ =
      (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ * ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [hopfToComplexProd, coe_hopfSolidTorus_zero_apply,
      LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]

private theorem norm_hopfSolidTorus_one (p : SolidTorus) :
    ‖(hopfToComplexProd (hopfSolidTorus 1 p)).fst‖ =
      (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ * ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ∧
    ‖(hopfToComplexProd (hopfSolidTorus 1 p)).snd‖ =
      (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ := by
  refine ⟨?_, ?_⟩ <;>
    simp only [hopfToComplexProd, coe_hopfSolidTorus_one_apply,
      LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]

/-- Closed-tube description of `range (hopfSolidTorus 0)`: the region `‖z₂‖² ≤ 1 / 5`
(equivalently `2 ‖z₂‖ ≤ ‖z₁‖`). -/
theorem range_hopfSolidTorus_zero :
    range (hopfSolidTorus 0) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 ≤ 1 / 5} := by
  ext x
  have hxsq := hopfToComplexProd_norm_sq x
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨h1, h2⟩ := norm_fst_hopfSolidTorus_zero p
    have hnorm : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.property
    have hle : 2 * ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ ≤
        ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ := by
      rw [h1, h2]
      have hc : 0 ≤ (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      nlinarith
    have hsq : 4 * ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ ^ 2 ≤
        ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ ^ 2 := by
      nlinarith [norm_nonneg (hopfToComplexProd (hopfSolidTorus 0 p)).snd]
    rw [mem_ofPred_eq]
    linarith [hopfToComplexProd_norm_sq (hopfSolidTorus 0 p)]
  · intro hx
    rw [mem_ofPred_eq] at hx
    have hfst_sq : 4 / 5 ≤ ‖(hopfToComplexProd x).fst‖ ^ 2 := by linarith
    have hfst_pos : 0 < ‖(hopfToComplexProd x).fst‖ := by
      nlinarith [norm_nonneg (hopfToComplexProd x).fst, hfst_sq]
    have hle2 : 2 * ‖(hopfToComplexProd x).snd‖ ≤ ‖(hopfToComplexProd x).fst‖ := by
      have hsq : (2 * ‖(hopfToComplexProd x).snd‖) ^ 2 ≤ ‖(hopfToComplexProd x).fst‖ ^ 2 := by
        linarith
      nlinarith [norm_nonneg (hopfToComplexProd x).snd, hfst_pos, hsq]
    let w : ℂ := (2 : ℝ) • ‖(hopfToComplexProd x).fst‖⁻¹ • (hopfToComplexProd x).snd
    let ζ : ℂ := ‖(hopfToComplexProd x).fst‖⁻¹ • (hopfToComplexProd x).fst
    have hw_norm : ‖w‖ ≤ 1 := by
      simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), norm_inv,
        norm_norm]
      rw [mul_left_comm, inv_mul_le_one₀ hfst_pos]
      exact hle2
    have hζ_norm : ‖ζ‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hfst_pos)
    let p : SolidTorus :=
      (⟨w, mem_closedBall_zero_iff.mpr hw_norm⟩, ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ_norm⟩)
    refine ⟨p, Subtype.ext (complexProdToEuclideanFour.symm.injective ?_)⟩
    change hopfToComplexProd (hopfSolidTorus 0 p) = hopfToComplexProd x
    have hc_eq : √(1 + ((2⁻¹ : ℝ) * ‖w‖) ^ 2) = ‖(hopfToComplexProd x).fst‖⁻¹ := by
      have hw_norm_eq : (2⁻¹ : ℝ) * ‖w‖ =
          ‖(hopfToComplexProd x).snd‖ / ‖(hopfToComplexProd x).fst‖ := by
        simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), norm_inv,
          norm_norm]
        field_simp [hfst_pos.ne']
      rw [hw_norm_eq, div_pow, one_add_div (pow_ne_zero 2 hfst_pos.ne'), hxsq,
        Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_sq hfst_pos.le, one_div]
    rw [hopfToComplexProd, coe_hopfSolidTorus_zero_apply, LinearIsometryEquiv.symm_apply_apply]
    simp only [p, hc_eq, inv_inv, w, ζ]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change ‖(hopfToComplexProd x).fst‖ •
          (‖(hopfToComplexProd x).fst‖⁻¹ • (hopfToComplexProd x).fst) =
        (hopfToComplexProd x).fst
      rw [smul_smul, mul_inv_cancel₀ hfst_pos.ne', one_smul]
    · change ‖(hopfToComplexProd x).fst‖ •
          ((2⁻¹ : ℝ) • ((2 : ℝ) • (‖(hopfToComplexProd x).fst‖⁻¹ •
            (hopfToComplexProd x).snd))) =
        (hopfToComplexProd x).snd
      rw [smul_smul, smul_smul, smul_smul]
      have hcoef : ‖(hopfToComplexProd x).fst‖ * (2⁻¹ : ℝ) * (2 : ℝ) *
          ‖(hopfToComplexProd x).fst‖⁻¹ = 1 := by
        field_simp [hfst_pos.ne']
      rw [hcoef, one_smul]

/-- Closed-tube description of `range (hopfSolidTorus 1)`: the region `4 / 5 ≤ ‖z₂‖²`. -/
theorem range_hopfSolidTorus_one :
    range (hopfSolidTorus 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        4 / 5 ≤ ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2} := by
  rw [← hopfSwapLinearIsometry_comp_hopfSolidTorus_zero, Set.range_comp, range_hopfSolidTorus_zero]
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hysq := hopfToComplexProd_norm_sq y
    have hswap : (complexProdToEuclideanFour.symm
        (hopfSwapLinearIsometry.unitSphereIsometryEquiv y : EuclideanSpace ℝ (Fin 4))).snd =
        (hopfToComplexProd y).fst := by
      simp [hopfToComplexProd]
    rw [hswap]
    linarith
  · intro hx
    refine ⟨hopfSwapLinearIsometry.unitSphereIsometryEquiv x, ?_,
      by ext1; ext i; fin_cases i <;> simp⟩
    have hxsq := hopfToComplexProd_norm_sq x
    have hswap : (complexProdToEuclideanFour.symm
        (hopfSwapLinearIsometry.unitSphereIsometryEquiv x : EuclideanSpace ℝ (Fin 4))).snd =
        (hopfToComplexProd x).fst := by
      simp [hopfToComplexProd]
    rw [hswap]
    linarith

/-- Open-tube description of `PaperLib.LowDimTopology.hopfSolidTorus 0`: the region
`‖z₂‖² < 1 / 5`. -/
theorem image_hopfSolidTorus_zero :
    hopfSolidTorus 0 '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 < 1 / 5} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2⟩ := norm_fst_hopfSolidTorus_zero p
    have hle : 2 * ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ <
        ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ := by
      rw [h1, h2]
      have hc : 0 < (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      nlinarith
    have hsq : 4 * ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ ^ 2 <
        ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ ^ 2 := by
      nlinarith [norm_nonneg (hopfToComplexProd (hopfSolidTorus 0 p)).snd]
    linarith [hopfToComplexProd_norm_sq (hopfSolidTorus 0 p)]
  · intro hx
    rw [mem_ofPred_eq] at hx
    have hmem : x ∈ range (hopfSolidTorus 0) := by
      rw [range_hopfSolidTorus_zero, mem_ofPred_eq]
      exact hx.le
    obtain ⟨p, rfl⟩ := hmem
    refine ⟨p, ?_, rfl⟩
    rw [mem_ofPred_eq]
    by_contra! hp
    obtain ⟨h1, h2⟩ := norm_fst_hopfSolidTorus_zero p
    have hge : ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ ≤
        2 * ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ := by
      rw [h1, h2]
      have hc : 0 ≤ (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      nlinarith
    have hsq : ‖(hopfToComplexProd (hopfSolidTorus 0 p)).fst‖ ^ 2 ≤
        4 * ‖(hopfToComplexProd (hopfSolidTorus 0 p)).snd‖ ^ 2 := by
      nlinarith [norm_nonneg (hopfToComplexProd (hopfSolidTorus 0 p)).fst]
    linarith [hopfToComplexProd_norm_sq (hopfSolidTorus 0 p)]

/-- Open-tube description of `PaperLib.LowDimTopology.hopfSolidTorus 1`: the region
`4 / 5 < ‖z₂‖²`. -/
theorem image_hopfSolidTorus_one :
    hopfSolidTorus 1 '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        4 / 5 < ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2⟩ := norm_hopfSolidTorus_one p
    have hlt : 2 * ‖(hopfToComplexProd (hopfSolidTorus 1 p)).fst‖ <
        ‖(hopfToComplexProd (hopfSolidTorus 1 p)).snd‖ := by
      rw [h1, h2]
      have hc : 0 < (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      nlinarith
    have hsq : 4 * ‖(hopfToComplexProd (hopfSolidTorus 1 p)).fst‖ ^ 2 <
        ‖(hopfToComplexProd (hopfSolidTorus 1 p)).snd‖ ^ 2 := by
      nlinarith [norm_nonneg (hopfToComplexProd (hopfSolidTorus 1 p)).fst]
    linarith [hopfToComplexProd_norm_sq (hopfSolidTorus 1 p)]
  · intro hx
    rw [mem_ofPred_eq] at hx
    have hmem : x ∈ range (hopfSolidTorus 1) := by
      rw [range_hopfSolidTorus_one, mem_ofPred_eq]
      exact hx.le
    obtain ⟨p, rfl⟩ := hmem
    refine ⟨p, ?_, rfl⟩
    rw [mem_ofPred_eq]
    by_contra! hp
    obtain ⟨h1, h2⟩ := norm_hopfSolidTorus_one p
    have hge : ‖(hopfToComplexProd (hopfSolidTorus 1 p)).snd‖ ≤
        2 * ‖(hopfToComplexProd (hopfSolidTorus 1 p)).fst‖ := by
      rw [h1, h2]
      have hc : 0 ≤ (√(1 + ((2⁻¹ : ℝ) * ‖(p.1 : ℂ)‖) ^ 2))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      nlinarith
    have hsq : ‖(hopfToComplexProd (hopfSolidTorus 1 p)).snd‖ ^ 2 ≤
        4 * ‖(hopfToComplexProd (hopfSolidTorus 1 p)).fst‖ ^ 2 := by
      nlinarith [norm_nonneg (hopfToComplexProd (hopfSolidTorus 1 p)).snd]
    linarith [hopfToComplexProd_norm_sq (hopfSolidTorus 1 p)]

/-- `PaperLib.LowDimTopology.hopfSolidTorus` is a solid-torus link neighborhood of
`PaperLib.LowDimTopology.hopfLink` in `S³`. -/
theorem isSolidTorusLinkNeighborhood_hopfSolidTorus :
    IsSolidTorusLinkNeighborhood (fun i ↦ hopfLink i) hopfSolidTorus where
  neighborhood i := by
    fin_cases i
    · exact IsSolidTorusNeighborhood.comp_scale
        isSolidTorusNeighborhood_unknotSolidTorus (by norm_num) (by norm_num)
    · exact IsSolidTorusNeighborhood.comp_scale
        isSolidTorusNeighborhood_secondAxisSolidTorus (by norm_num) (by norm_num)
  pairwiseDisjoint_range := by
    have hdisj : Disjoint (range (hopfSolidTorus 0)) (range (hopfSolidTorus 1)) := by
      rw [range_hopfSolidTorus_zero, range_hopfSolidTorus_one, Set.disjoint_iff_forall_ne]
      intro x hx y hy heq
      rw [mem_ofPred_eq] at hx hy
      rw [heq] at hx
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij

end DisjointAndOrientation

end PaperLib.LowDimTopology
