module

public import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.HopfLink
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Exterior
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv.PathComponent

/-!
# Concentric Torus Shell, Homotopy Type, and Preferred Framing of the Hopf Link

This module establishes the global geometry and algebraic-topological invariants of the standard
Hopf link neighborhood `PaperLib.LowDimTopology.hopfSolidTorus` in $S^3 \subseteq \mathbb{R}^4$:

1. **Concentric spherical shell and boundary exchange**: `linkExterior hopfSolidTorus` is the shell
   $1/5 \le \lvert z_2 \rvert^2 \le 4/5$, homeomorphic to $(S^1 \times S^1) \times [1/5, 4/5]$ via
   $((u_1, u_2), s) \mapsto (\sqrt{1 - s}\, u_1, \sqrt{s}\, u_2)$, exchanging meridian and longitude
   on component `0` and preserving factors on component `1`.
2. **Complement deformation retraction and link group**: `hopfLink.rangeᶜ` is homeomorphic to
   $(S^1 \times S^1) \times (0, 1)$, strong deformation retracts onto `linkExterior hopfSolidTorus`,
   and both spaces have homotopy type $S^1 \times S^1$ and fundamental group $\mathbb{Z} \times
   \mathbb{Z}$ at every basepoint.
3. **Shrunken unknot exterior and preferred framing**: `knotExterior (Φ := hopfSolidTorus 0)` is
   homeomorphic to `SolidTorus` and boundary-preservingly homeomorphic to
   `knotExterior (Φ := unknotSolidTorus)`, and both components `i = 0, 1` of `hopfSolidTorus` have
   Seifert framing number `0`.

All results hold under standard Lean axioms.

## Main definitions

* `PaperLib.LowDimTopology.hopfShellHomeomorph`: homeomorphism identifying
  `(Circle × Circle) × [1 / 5, 4 / 5]` with `linkExterior hopfSolidTorus`.
* `PaperLib.LowDimTopology.hopfComplementHomeomorph`,
  `PaperLib.LowDimTopology.hopfComplementRetract`,
  `PaperLib.LowDimTopology.hopfComplementRetractHomotopy`,
  `PaperLib.LowDimTopology.hopfExteriorHomotopyEquivComplement`,
  `PaperLib.LowDimTopology.hopfExteriorHomotopyEquivTorus`,
  `PaperLib.LowDimTopology.hopfComplementHomotopyEquivTorus`,
  `PaperLib.LowDimTopology.hopfExteriorFundamentalGroupMulEquiv`,
  `PaperLib.LowDimTopology.hopfComplementFundamentalGroupMulEquiv`: complement homeomorphism,
  strong deformation retraction, torus homotopy equivalences, and fundamental group isomorphisms.
* `PaperLib.LowDimTopology.hopfZeroExteriorSolidTorusHomeomorph`,
  `PaperLib.LowDimTopology.hopfZeroKnotExteriorHomeomorph`: homeomorphisms identifying
  `knotExterior (Φ := hopfSolidTorus 0)` with `SolidTorus` and
  `knotExterior (Φ := unknotSolidTorus)`.

## Main results

* `PaperLib.LowDimTopology.linkExterior_hopfSolidTorus`,
  `PaperLib.LowDimTopology.hopfShellHomeomorph_boundary_zero`,
  `PaperLib.LowDimTopology.hopfShellHomeomorph_boundary_one`: spherical shell description of
  `linkExterior hopfSolidTorus` and boundary meridian-longitude exchange.
* `PaperLib.LowDimTopology.linkExterior_hopfSolidTorus_subset_compl_range`,
  `PaperLib.LowDimTopology.hopfComplementRetract_inclusion`,
  `PaperLib.LowDimTopology.instPathConnectedSpaceLinkExteriorHopfSolidTorus`,
  `PaperLib.LowDimTopology.instPathConnectedSpaceComplRangeHopfLink`: link exterior inclusion,
  pointwise retraction identity, and path-connectedness.
* `PaperLib.LowDimTopology.knotExterior_hopfSolidTorus_zero`,
  `PaperLib.LowDimTopology.hopfZeroKnotExteriorHomeomorph_exteriorBoundaryInclusion`: shell
  description of `knotExterior (Φ := hopfSolidTorus 0)` and boundary-preserving unknot exterior
  identification.
* `PaperLib.LowDimTopology.framingNumber_hopfSolidTorus`,
  `PaperLib.LowDimTopology.preferredFramedBoundaryTorus_hopfSolidTorus`,
  `PaperLib.LowDimTopology.preferredFramedBoundaryTorus_hopfSolidTorus_longitude`,
  `PaperLib.LowDimTopology.preferredFramedBoundaryTorus_hopfSolidTorus_value`: zero Seifert framing
  and preferred framing identities for both components.

## References

- Dale Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley,
  CA, 1976, ISBN `0-914098-16-0`.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).

## Tags

Hopf link, link exterior, deformation retraction, Seifert framing
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology TauCeti TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap singularHomologyMap_comp singularHomologyMap_torusClass)
open scoped Manifold ContinuousMap

namespace PaperLib.LowDimTopology

/-! ### Concentric torus shell and boundary meridian-longitude exchange -/

section ShellHomeomorph

private abbrev hopfToComplexProd (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    WithLp 2 (ℂ × ℂ) :=
  complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))

private theorem hopfToComplexProd_norm_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(hopfToComplexProd x).fst‖ ^ 2 + ‖(hopfToComplexProd x).snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, (complexProdToEuclideanFour.symm).norm_map,
    mem_sphere_zero_iff_norm.mp x.property, one_pow]

private theorem mem_linkExterior_hopfSolidTorus_iff
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ linkExterior hopfSolidTorus ↔
      1 / 5 ≤ ‖(hopfToComplexProd x).snd‖ ^ 2 ∧ ‖(hopfToComplexProd x).snd‖ ^ 2 ≤ 4 / 5 := by
  rw [mem_linkExterior, Fin.forall_fin_two, image_hopfSolidTorus_zero, image_hopfSolidTorus_one,
    mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt]

/-- The exterior of `PaperLib.LowDimTopology.hopfSolidTorus` in `S³ ≅ S(ℂ²)` is the concentric
spherical shell `1 / 5 ≤ ‖z₂‖² ≤ 4 / 5`. -/
theorem linkExterior_hopfSolidTorus :
    linkExterior hopfSolidTorus =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        1 / 5 ≤ ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 ∧
          ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 ≤ 4 / 5} := by
  ext x; exact mem_linkExterior_hopfSolidTorus_iff

private def shellSphereMap (u : Circle × Circle) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  complexProdToEuclideanFour (WithLp.toLp 2 (√(1 - s) • (u.1 : ℂ), √s • (u.2 : ℂ)))

private theorem continuous_shellSphereMap :
    Continuous fun p : (Circle × Circle) × ℝ ↦ shellSphereMap p.1 p.2 := by
  unfold shellSphereMap; fun_prop

private theorem shellSphereMap_mem_sphere {u : Circle × Circle} {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    shellSphereMap u s ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, shellSphereMap, complexProdToEuclideanFour.norm_map,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, Circle.norm_coe,
    mul_one, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hs₁), Real.sq_sqrt hs₀]
  ring

private theorem snd_norm_sq_shellSphereMap {u : Circle × Circle} {s : ℝ} (hs₀ : 0 ≤ s) :
    ‖(complexProdToEuclideanFour.symm (shellSphereMap u s)).snd‖ ^ 2 = s := by
  simp only [shellSphereMap, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd, norm_smul,
    Real.norm_eq_abs, Circle.norm_coe, mul_one, sq_abs, Real.sq_sqrt hs₀]

private theorem norm_fst_pos_of_norm_snd_sq_lt_one {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ‖(hopfToComplexProd x).snd‖ ^ 2 < 1) : 0 < ‖(hopfToComplexProd x).fst‖ := by
  have hxsq := hopfToComplexProd_norm_sq x
  have hfst : 0 < ‖(hopfToComplexProd x).fst‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (hopfToComplexProd x).fst, hfst]

private theorem norm_snd_pos_of_pos_norm_snd_sq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : 0 < ‖(hopfToComplexProd x).snd‖ ^ 2) : 0 < ‖(hopfToComplexProd x).snd‖ := by
  nlinarith [norm_nonneg (hopfToComplexProd x).snd]

private def shellToTorusInv (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx₀ : 0 < ‖(hopfToComplexProd x).snd‖ ^ 2) (hx₁ : ‖(hopfToComplexProd x).snd‖ ^ 2 < 1) :
    Circle × Circle :=
  (⟨‖(hopfToComplexProd x).fst‖⁻¹ • (hopfToComplexProd x).fst,
    mem_sphere_zero_iff_norm.mpr
      (norm_smul_inv_norm (norm_pos_iff.mp (norm_fst_pos_of_norm_snd_sq_lt_one hx₁)))⟩,
    ⟨‖(hopfToComplexProd x).snd‖⁻¹ • (hopfToComplexProd x).snd,
    mem_sphere_zero_iff_norm.mpr
      (norm_smul_inv_norm (norm_pos_iff.mp (norm_snd_pos_of_pos_norm_snd_sq hx₀)))⟩)

private theorem shellSphereMap_shellToTorusInv {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx₀ : 0 < ‖(hopfToComplexProd x).snd‖ ^ 2) (hx₁ : ‖(hopfToComplexProd x).snd‖ ^ 2 < 1) :
    shellSphereMap (shellToTorusInv x hx₀ hx₁) (‖(hopfToComplexProd x).snd‖ ^ 2) = x := by
  have hxsq := hopfToComplexProd_norm_sq x
  have h1s : 1 - ‖(hopfToComplexProd x).snd‖ ^ 2 = ‖(hopfToComplexProd x).fst‖ ^ 2 := by linarith
  have hfst_pos := norm_fst_pos_of_norm_snd_sq_lt_one hx₁
  have hsnd_pos := norm_snd_pos_of_pos_norm_snd_sq hx₀
  apply complexProdToEuclideanFour.symm.injective
  rw [shellSphereMap, LinearIsometryEquiv.symm_apply_apply]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp only [shellToTorusInv]
  · change √(1 - ‖(hopfToComplexProd x).snd‖ ^ 2) •
        (‖(hopfToComplexProd x).fst‖⁻¹ • (hopfToComplexProd x).fst) = (hopfToComplexProd x).fst
    rw [h1s, Real.sqrt_sq hfst_pos.le, smul_smul, mul_inv_cancel₀ hfst_pos.ne', one_smul]
  · change √(‖(hopfToComplexProd x).snd‖ ^ 2) •
        (‖(hopfToComplexProd x).snd‖⁻¹ • (hopfToComplexProd x).snd) = (hopfToComplexProd x).snd
    rw [Real.sqrt_sq hsnd_pos.le, smul_smul, mul_inv_cancel₀ hsnd_pos.ne', one_smul]

private theorem shellToTorusInv_shellSphereMap (u : Circle × Circle) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    shellToTorusInv ⟨shellSphereMap u s, shellSphereMap_mem_sphere hs₀.le hs₁.le⟩
      (by rw [snd_norm_sq_shellSphereMap hs₀.le]; exact hs₀)
      (by rw [snd_norm_sq_shellSphereMap hs₀.le]; exact hs₁) = u := by
  have hsq1 : ‖(complexProdToEuclideanFour.symm (shellSphereMap u s)).fst‖ = √(1 - s) := by
    simp only [shellSphereMap, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, norm_smul,
      Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq2 : ‖(complexProdToEuclideanFour.symm (shellSphereMap u s)).snd‖ = √s := by
    simp only [shellSphereMap, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd, norm_smul,
      Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hr1 : (√(1 - s))⁻¹ * √(1 - s) = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr2 : (√s)⁻¹ * √s = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hs₀).ne'
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ‖(complexProdToEuclideanFour.symm (shellSphereMap u s)).fst‖⁻¹ •
        (complexProdToEuclideanFour.symm (shellSphereMap u s)).fst = (u.1 : ℂ)
    rw [hsq1]; simp only [shellSphereMap, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst,
      smul_smul, hr1, one_smul]
  · change ‖(complexProdToEuclideanFour.symm (shellSphereMap u s)).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (shellSphereMap u s)).snd = (u.2 : ℂ)
    rw [hsq2]; simp only [shellSphereMap, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd,
      smul_smul, hr2, one_smul]

private theorem continuous_shellInvOn {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {J : Set ℝ} (h₀ : ∀ x : S, 0 < ‖(hopfToComplexProd x.val).snd‖ ^ 2)
    (h₁ : ∀ x : S, ‖(hopfToComplexProd x.val).snd‖ ^ 2 < 1)
    (hJ : ∀ x : S, ‖(hopfToComplexProd x.val).snd‖ ^ 2 ∈ J) :
    Continuous (fun x : S ↦ (shellToTorusInv x.val (h₀ x) (h₁ x),
      (⟨‖(hopfToComplexProd x.val).snd‖ ^ 2, hJ x⟩ : J))) := by
  have hcx : Continuous fun x : S ↦ WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
      (hopfToComplexProd x.val) := by fun_prop
  have hf1 : Continuous fun x : S ↦ (hopfToComplexProd x.val).fst := continuous_fst.comp hcx
  have hf2 : Continuous fun x : S ↦ (hopfToComplexProd x.val).snd := continuous_snd.comp hcx
  have hne1 : ∀ x : S, ‖(hopfToComplexProd x.val).fst‖ ≠ 0 :=
    fun x ↦ (norm_fst_pos_of_norm_snd_sq_lt_one (h₁ x)).ne'
  have hne2 : ∀ x : S, ‖(hopfToComplexProd x.val).snd‖ ≠ 0 :=
    fun x ↦ (norm_snd_pos_of_pos_norm_snd_sq (h₀ x)).ne'
  exact (((hf1.norm.inv₀ hne1).smul hf1).subtype_mk _ |>.prodMk
    (((hf2.norm.inv₀ hne2).smul hf2).subtype_mk _)).prodMk ((hf2.norm.pow 2).subtype_mk _)

/-- Concentric torus-interval homeomorphism for the Hopf link exterior:
`((u₁, u₂), s) ↦ (√(1 - s) u₁, √s u₂)` identifies `(S¹ × S¹) × [1 / 5, 4 / 5]` with
`linkExterior hopfSolidTorus`. -/
def hopfShellHomeomorph :
    (Circle × Circle) × Icc (1 / 5 : ℝ) (4 / 5) ≃ₜ linkExterior hopfSolidTorus where
  toFun p :=
    ⟨⟨shellSphereMap p.1 p.2,
        shellSphereMap_mem_sphere (by linarith [p.2.property.1]) (by linarith [p.2.property.2])⟩,
      mem_linkExterior_hopfSolidTorus_iff.mpr <| by
        rw [snd_norm_sq_shellSphereMap (by linarith [p.2.property.1])]; exact p.2.property⟩
  invFun x :=
    have hx := mem_linkExterior_hopfSolidTorus_iff.mp x.property
    (shellToTorusInv x.val (by linarith [hx.1]) (by linarith [hx.2]),
      ⟨‖(hopfToComplexProd x.val).snd‖ ^ 2, hx⟩)
  left_inv p := Prod.ext (shellToTorusInv_shellSphereMap p.1
      (by linarith [p.2.property.1]) (by linarith [p.2.property.2]))
    (Subtype.ext (snd_norm_sq_shellSphereMap (by linarith [p.2.property.1])))
  right_inv x := by
    have hx := mem_linkExterior_hopfSolidTorus_iff.mp x.property
    exact Subtype.ext (Subtype.ext (shellSphereMap_shellToTorusInv (by linarith [hx.1])
      (by linarith [hx.2])))
  continuous_toFun :=
    ((continuous_shellSphereMap.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _).subtype_mk
      _
  continuous_invFun := continuous_shellInvOn
    (fun x ↦ by linarith [(mem_linkExterior_hopfSolidTorus_iff.mp x.property).1])
    (fun x ↦ by linarith [(mem_linkExterior_hopfSolidTorus_iff.mp x.property).2])
    (fun x ↦ mem_linkExterior_hopfSolidTorus_iff.mp x.property)

/-- Evaluating `PaperLib.LowDimTopology.hopfShellHomeomorph` in `ℂ²` coordinates. -/
@[simp]
theorem coe_hopfShellHomeomorph_apply (u : Circle × Circle) (s : Icc (1 / 5 : ℝ) (4 / 5)) :
    ((hopfShellHomeomorph (u, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour
        (WithLp.toLp 2 (√(1 - (s : ℝ)) • (u.1 : ℂ), √(s : ℝ) • (u.2 : ℂ))) :=
  (rfl)

/-- First circle coordinate of `hopfShellHomeomorph.symm x`. -/
@[simp]
theorem coe_hopfShellHomeomorph_symm_fst_fst (x : linkExterior hopfSolidTorus) :
    (((hopfShellHomeomorph.symm x).1.1 : Circle) : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst :=
  (rfl)

/-- Second circle coordinate of `hopfShellHomeomorph.symm x`. -/
@[simp]
theorem coe_hopfShellHomeomorph_symm_fst_snd (x : linkExterior hopfSolidTorus) :
    (((hopfShellHomeomorph.symm x).1.2 : Circle) : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd :=
  (rfl)

/-- Interval coordinate of `hopfShellHomeomorph.symm x`. -/
@[simp]
theorem coe_hopfShellHomeomorph_symm_snd (x : linkExterior hopfSolidTorus) :
    ((hopfShellHomeomorph.symm x).2 : ℝ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 :=
  (rfl)

private theorem sqrt_one_add_quarter_sq : √(1 + ((2⁻¹ : ℝ) * 1) ^ 2) = √5 / 2 := by
  rw [mul_one, show (1 : ℝ) + (2⁻¹ : ℝ) ^ 2 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_one_fifth_eq : √(1 / 5 : ℝ) = (√5 / 2)⁻¹ * (2⁻¹ : ℝ) := by
  rw [one_div, Real.sqrt_inv, inv_div]; ring

private theorem sqrt_four_fifths_eq : √(4 / 5 : ℝ) = (√5 / 2)⁻¹ := by
  rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    inv_div]

/-- Boundary meridian-longitude exchange at component `0`: `hopfShellHomeomorph` maps
`((b, a), 1 / 5)` to the `0`-th exterior boundary point at `(a, b)`. -/
theorem hopfShellHomeomorph_boundary_zero (a b : Circle) :
    hopfShellHomeomorph ((b, a), ⟨1 / 5, by norm_num, by norm_num⟩) =
      isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0 (a, b) := by
  ext1; ext1; apply complexProdToEuclideanFour.symm.injective
  have h45 : √(1 - 1 / 5 : ℝ) = (√5 / 2)⁻¹ := by
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, sqrt_four_fifths_eq]
  change hopfToComplexProd (hopfShellHomeomorph ((b, a), ⟨1 / 5, by norm_num, by norm_num⟩)).val =
    hopfToComplexProd
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0 (a, b)).val
  rw [hopfToComplexProd, coe_hopfShellHomeomorph_apply, LinearIsometryEquiv.symm_apply_apply,
    hopfToComplexProd,
    isSolidTorusLinkNeighborhood_hopfSolidTorus.coe_exteriorBoundaryInclusion_apply,
    coe_hopfSolidTorus_zero_apply, LinearIsometryEquiv.symm_apply_apply]
  simp only [SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd,
    Circle.norm_coe, sqrt_one_add_quarter_sq, sqrt_one_fifth_eq, h45, smul_smul]

/-- Boundary meridian-longitude exchange at component `1`: `hopfShellHomeomorph` maps
`((a, b), 4 / 5)` to the `1`-st exterior boundary point at `(a, b)`. -/
theorem hopfShellHomeomorph_boundary_one (a b : Circle) :
    hopfShellHomeomorph ((a, b), ⟨4 / 5, by norm_num, by norm_num⟩) =
      isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1 (a, b) := by
  ext1; ext1; apply complexProdToEuclideanFour.symm.injective
  have h15 : √(1 - 4 / 5 : ℝ) = (√5 / 2)⁻¹ * (2⁻¹ : ℝ) := by
    rw [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num, sqrt_one_fifth_eq]
  change hopfToComplexProd (hopfShellHomeomorph ((a, b), ⟨4 / 5, by norm_num, by norm_num⟩)).val =
    hopfToComplexProd
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1 (a, b)).val
  rw [hopfToComplexProd, coe_hopfShellHomeomorph_apply, LinearIsometryEquiv.symm_apply_apply,
    hopfToComplexProd,
    isSolidTorusLinkNeighborhood_hopfSolidTorus.coe_exteriorBoundaryInclusion_apply,
    coe_hopfSolidTorus_one_apply, LinearIsometryEquiv.symm_apply_apply]
  simp only [SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd,
    Circle.norm_coe, sqrt_one_add_quarter_sq, h15, sqrt_four_fifths_eq, smul_smul]

end ShellHomeomorph

/-! ### Link complement, strong deformation retraction, and fundamental group -/

section ComplementAndHomotopy

private theorem mem_compl_range_hopfLink_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ hopfLink.rangeᶜ ↔
      0 < ‖(hopfToComplexProd x).snd‖ ^ 2 ∧ ‖(hopfToComplexProd x).snd‖ ^ 2 < 1 := by
  have hxsq := hopfToComplexProd_norm_sq x
  rw [mem_compl_iff, SmoothLinkEmbedding.mem_range_iff]
  constructor
  · intro hx
    have h1 : (hopfToComplexProd x).fst ≠ 0 := fun h0 ↦ hx <| by
      have hsq : ‖(hopfToComplexProd x).snd‖ ^ 2 = 1 := by
        have := hxsq; rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at this; exact this
      have hsnd : ‖(hopfToComplexProd x).snd‖ = 1 := by
        nlinarith [norm_nonneg (hopfToComplexProd x).snd]
      let z₂ : Circle := ⟨(hopfToComplexProd x).snd, mem_sphere_zero_iff_norm.mpr hsnd⟩
      refine ⟨1, z₂, ?_⟩
      rw [hopfLink_one]; apply Subtype.ext; apply complexProdToEuclideanFour.symm.injective
      change hopfToComplexProd (hopfSecondCircle z₂) = hopfToComplexProd x
      rw [hopfToComplexProd, coe_hopfSecondCircle_apply, ← secondComplexToEuclideanFour_apply,
        ← complexProdToEuclideanFour_zero_toLp, LinearIsometryEquiv.symm_apply_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext h0.symm rfl)
    have h2 : (hopfToComplexProd x).snd ≠ 0 := fun h0 ↦ hx <| by
      have hsq : ‖(hopfToComplexProd x).fst‖ ^ 2 = 1 := by
        have := hxsq; rw [h0, norm_zero, zero_pow two_ne_zero, add_zero] at this; exact this
      have hfst : ‖(hopfToComplexProd x).fst‖ = 1 := by
        nlinarith [norm_nonneg (hopfToComplexProd x).fst]
      let z₁ : Circle := ⟨(hopfToComplexProd x).fst, mem_sphere_zero_iff_norm.mpr hfst⟩
      refine ⟨0, z₁, ?_⟩
      rw [hopfLink_zero]; apply Subtype.ext; apply complexProdToEuclideanFour.symm.injective
      change hopfToComplexProd (unknot z₁) = hopfToComplexProd x
      rw [hopfToComplexProd, coe_unknot_apply, ← complexToEuclideanFour_apply,
        ← complexProdToEuclideanFour_toLp_zero, LinearIsometryEquiv.symm_apply_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl h0.symm)
    have hp1 : 0 < ‖(hopfToComplexProd x).fst‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr h2), by linarith⟩
  · rintro ⟨h0, h1⟩ ⟨i, z, hiz⟩
    fin_cases i
    · have hsnd : (hopfToComplexProd x).snd = 0 := by
        rw [← congrArg hopfToComplexProd hiz]
        simp [hopfToComplexProd, hopfLink_zero, Complex.ext_iff]
      have hpos := h0; rw [hsnd, norm_zero, zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
    · have hfst : (hopfToComplexProd x).fst = 0 := by
        rw [← congrArg hopfToComplexProd hiz]
        simp [hopfToComplexProd, hopfLink_one, Complex.ext_iff]
      have hsq : ‖(hopfToComplexProd x).snd‖ ^ 2 = 1 := by
        simpa only [hfst, norm_zero, zero_pow two_ne_zero, zero_add] using hxsq
      linarith

/-- The open Hopf link complement `S³ \ (K₀(S¹) ∪ K₁(S¹))` is homeomorphic to
`(S¹ × S¹) × (0, 1)`. -/
def hopfComplementHomeomorph :
    (Circle × Circle) × Ioo (0 : ℝ) 1 ≃ₜ ↥(hopfLink.rangeᶜ) where
  toFun p :=
    ⟨⟨shellSphereMap p.1 p.2, shellSphereMap_mem_sphere p.2.property.1.le p.2.property.2.le⟩,
      mem_compl_range_hopfLink_iff.mpr <| by
        rw [snd_norm_sq_shellSphereMap p.2.property.1.le]; exact p.2.property⟩
  invFun x :=
    have hx := mem_compl_range_hopfLink_iff.mp x.property
    (shellToTorusInv x.val hx.1 hx.2, ⟨‖(hopfToComplexProd x.val).snd‖ ^ 2, hx⟩)
  left_inv p := Prod.ext (shellToTorusInv_shellSphereMap p.1 p.2.property.1 p.2.property.2)
    (Subtype.ext (snd_norm_sq_shellSphereMap p.2.property.1.le))
  right_inv x := by
    have hx := mem_compl_range_hopfLink_iff.mp x.property
    exact Subtype.ext (Subtype.ext (shellSphereMap_shellToTorusInv hx.1 hx.2))
  continuous_toFun :=
    ((continuous_shellSphereMap.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _).subtype_mk
      _
  continuous_invFun := continuous_shellInvOn
    (fun x ↦ (mem_compl_range_hopfLink_iff.mp x.property).1)
    (fun x ↦ (mem_compl_range_hopfLink_iff.mp x.property).2)
    (fun x ↦ mem_compl_range_hopfLink_iff.mp x.property)

/-- Evaluating `PaperLib.LowDimTopology.hopfComplementHomeomorph` in `ℂ²` coordinates. -/
@[simp]
theorem coe_hopfComplementHomeomorph_apply (u : Circle × Circle) (s : Ioo (0 : ℝ) 1) :
    ((hopfComplementHomeomorph (u, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour
        (WithLp.toLp 2 (√(1 - (s : ℝ)) • (u.1 : ℂ), √(s : ℝ) • (u.2 : ℂ))) :=
  (rfl)

/-- First circle coordinate of `hopfComplementHomeomorph.symm x`. -/
@[simp]
theorem coe_hopfComplementHomeomorph_symm_fst_fst (x : ↥(hopfLink.rangeᶜ)) :
    (((hopfComplementHomeomorph.symm x).1.1 : Circle) : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst :=
  (rfl)

/-- Second circle coordinate of `hopfComplementHomeomorph.symm x`. -/
@[simp]
theorem coe_hopfComplementHomeomorph_symm_fst_snd (x : ↥(hopfLink.rangeᶜ)) :
    (((hopfComplementHomeomorph.symm x).1.2 : Circle) : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd :=
  (rfl)

/-- Interval coordinate of `hopfComplementHomeomorph.symm x`. -/
@[simp]
theorem coe_hopfComplementHomeomorph_symm_snd (x : ↥(hopfLink.rangeᶜ)) :
    ((hopfComplementHomeomorph.symm x).2 : ℝ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 :=
  (rfl)

/-- The Hopf link exterior `linkExterior hopfSolidTorus` is contained in `hopfLink.rangeᶜ`. -/
theorem linkExterior_hopfSolidTorus_subset_compl_range :
    linkExterior hopfSolidTorus ⊆ hopfLink.rangeᶜ := by
  intro x hx
  rw [linkExterior_hopfSolidTorus, mem_ofPred_eq] at hx
  exact mem_compl_range_hopfLink_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private def clampIccToIoo (s : Ioo (0 : ℝ) 1) : Icc (1 / 5 : ℝ) (4 / 5) :=
  ⟨min (4 / 5) (max (1 / 5) (s : ℝ)),
    le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem clampIccToIoo_of_mem {s : Ioo (0 : ℝ) 1}
    (hs : (s : ℝ) ∈ Icc (1 / 5 : ℝ) (4 / 5)) : (clampIccToIoo s : ℝ) = s := by
  dsimp [clampIccToIoo]; rw [max_eq_right hs.1, min_eq_right hs.2]

private def hopfIntervalRetract :
    C((Circle × Circle) × Ioo (0 : ℝ) 1, (Circle × Circle) × Icc (1 / 5 : ℝ) (4 / 5)) where
  toFun p := (p.1, clampIccToIoo p.2)
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.min
      (continuous_const.max (continuous_subtypeVal.comp continuous_snd))).subtype_mk _)

/-- Radial retraction from the Hopf link complement onto `linkExterior hopfSolidTorus`. -/
def hopfComplementRetract : C(↥(hopfLink.rangeᶜ), linkExterior hopfSolidTorus) :=
  (⟨hopfShellHomeomorph, hopfShellHomeomorph.continuous⟩ :
      C((Circle × Circle) × Icc (1 / 5 : ℝ) (4 / 5), linkExterior hopfSolidTorus)).comp
    (hopfIntervalRetract.comp
      ⟨hopfComplementHomeomorph.symm, hopfComplementHomeomorph.symm.continuous⟩)

/-- Pointwise evaluation formula for `PaperLib.LowDimTopology.hopfComplementRetract`. -/
theorem hopfComplementRetract_apply (x : ↥(hopfLink.rangeᶜ)) :
    hopfComplementRetract x =
      hopfShellHomeomorph ((hopfComplementHomeomorph.symm x).1,
        ⟨min (4 / 5) (max (1 / 5) ((hopfComplementHomeomorph.symm x).2 : ℝ)),
          le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩) :=
  (rfl)

private theorem hopfComplementHomeomorph_symm_inclusion (x : linkExterior hopfSolidTorus) :
    hopfComplementHomeomorph.symm
        (ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range x) =
      ((hopfShellHomeomorph.symm x).1, ⟨((hopfShellHomeomorph.symm x).2 : ℝ),
        by linarith [(hopfShellHomeomorph.symm x).2.property.1],
        by linarith [(hopfShellHomeomorph.symm x).2.property.2]⟩) := by
  rw [Homeomorph.symm_apply_eq]; ext1; ext1
  have hx := congrArg (fun y : linkExterior hopfSolidTorus ↦ (y.val : EuclideanSpace ℝ (Fin 4)))
    (hopfShellHomeomorph.apply_symm_apply x)
  change (x.val : EuclideanSpace ℝ (Fin 4)) = _
  rw [← hx, coe_hopfShellHomeomorph_apply, coe_hopfComplementHomeomorph_apply]

/-- `PaperLib.LowDimTopology.hopfComplementRetract` fixes `linkExterior hopfSolidTorus`
pointwise. -/
@[simp]
theorem hopfComplementRetract_inclusion (x : linkExterior hopfSolidTorus) :
    hopfComplementRetract
        (ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range x) = x := by
  change hopfShellHomeomorph (hopfIntervalRetract (hopfComplementHomeomorph.symm
    (ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range x))) = x
  rw [hopfComplementHomeomorph_symm_inclusion]
  have hcl : clampIccToIoo ⟨((hopfShellHomeomorph.symm x).2 : ℝ),
      by linarith [(hopfShellHomeomorph.symm x).2.property.1],
      by linarith [(hopfShellHomeomorph.symm x).2.property.2]⟩ = (hopfShellHomeomorph.symm x).2 :=
    Subtype.ext (clampIccToIoo_of_mem (hopfShellHomeomorph.symm x).2.property)
  change hopfShellHomeomorph ((hopfShellHomeomorph.symm x).1, clampIccToIoo _) = x
  rw [hcl, Prod.mk.eta, Homeomorph.apply_symm_apply]

private def interpIccToIoo (t : unitInterval) (s : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  let s₀ : ℝ := clampIccToIoo s
  let s₁ : ℝ := s
  have ht₀ : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have ht₁ : (t : ℝ) ≤ 1 := unitInterval.le_one t
  have hm_lo : 0 < min s₀ s₁ := lt_min (by linarith [(clampIccToIoo s).property.1]) s.property.1
  have hM_hi : max s₀ s₁ < 1 := max_lt (by linarith [(clampIccToIoo s).property.2]) s.property.2
  ⟨(1 - (t : ℝ)) * s₀ + (t : ℝ) * s₁,
    by nlinarith [min_le_left s₀ s₁, min_le_right s₀ s₁, sub_nonneg.mpr ht₁],
    by nlinarith [le_max_left s₀ s₁, le_max_right s₀ s₁, sub_nonneg.mpr ht₁]⟩

private theorem interpIccToIoo_zero (s : Ioo (0 : ℝ) 1) :
    (interpIccToIoo 0 s : ℝ) = clampIccToIoo s := by
  change (1 - (0 : ℝ)) * (clampIccToIoo s : ℝ) + (0 : ℝ) * (s : ℝ) = _; ring

private theorem interpIccToIoo_one (s : Ioo (0 : ℝ) 1) : interpIccToIoo 1 s = s := by
  ext1; change (1 - (1 : ℝ)) * (clampIccToIoo s : ℝ) + (1 : ℝ) * (s : ℝ) = _; ring

private theorem interpIccToIoo_of_mem (t : unitInterval) {s : Ioo (0 : ℝ) 1}
    (hs : (s : ℝ) ∈ Icc (1 / 5 : ℝ) (4 / 5)) : interpIccToIoo t s = s := by
  ext1; change (1 - (t : ℝ)) * (clampIccToIoo s : ℝ) + (t : ℝ) * (s : ℝ) = _
  rw [clampIccToIoo_of_mem hs]; ring

/-- Strong deformation retraction homotopy from `inclusion ∘ hopfComplementRetract` to `id` on
`hopfLink.rangeᶜ`, fixing `linkExterior hopfSolidTorus` pointwise. -/
def hopfComplementRetractHomotopy :
    ((ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range).comp
      hopfComplementRetract).HomotopyRel (ContinuousMap.id ↥(hopfLink.rangeᶜ))
      {x : ↥(hopfLink.rangeᶜ) | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        linkExterior hopfSolidTorus} where
  toFun q :=
    let p := hopfComplementHomeomorph.symm q.2
    hopfComplementHomeomorph (p.1, interpIccToIoo q.1 p.2)
  continuous_toFun := by
    have hcont_p := hopfComplementHomeomorph.symm.continuous.comp
      (continuous_snd (X := unitInterval) (Y := ↥(hopfLink.rangeᶜ)))
    have hcont_s1 := continuous_subtypeVal.comp (continuous_snd.comp hcont_p)
    have hcont_s0 : Continuous fun q : unitInterval × ↥(hopfLink.rangeᶜ) ↦
        (clampIccToIoo (hopfComplementHomeomorph.symm q.2).2 : ℝ) :=
      continuous_const.min (continuous_const.max hcont_s1)
    have hcont_t : Continuous fun q : unitInterval × ↥(hopfLink.rangeᶜ) ↦ (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact hopfComplementHomeomorph.continuous.comp ((continuous_fst.comp hcont_p).prodMk
      ((((continuous_const.sub hcont_t).mul hcont_s0).add (hcont_t.mul hcont_s1)).subtype_mk _))
  map_zero_left x := by
    ext1; ext1
    change ((hopfComplementHomeomorph ((hopfComplementHomeomorph.symm x).1,
        interpIccToIoo 0 (hopfComplementHomeomorph.symm x).2)).val : EuclideanSpace ℝ (Fin 4)) =
      ((hopfShellHomeomorph ((hopfComplementHomeomorph.symm x).1,
        clampIccToIoo (hopfComplementHomeomorph.symm x).2)).val : EuclideanSpace ℝ (Fin 4))
    rw [coe_hopfComplementHomeomorph_apply, coe_hopfShellHomeomorph_apply, interpIccToIoo_zero]
  map_one_left x := by
    change hopfComplementHomeomorph ((hopfComplementHomeomorph.symm x).1,
      interpIccToIoo 1 (hopfComplementHomeomorph.symm x).2) = x
    rw [interpIccToIoo_one, Prod.mk.eta, Homeomorph.apply_symm_apply]
  prop' t x hx := by
    let y : linkExterior hopfSolidTorus := ⟨x.val, hx⟩
    have hx_eq : x = ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range y := rfl
    rw [hx_eq, ContinuousMap.comp_apply, hopfComplementRetract_inclusion]
    have hy_mem : ((hopfComplementHomeomorph.symm x).2 : ℝ) ∈ Icc (1 / 5 : ℝ) (4 / 5) :=
      mem_linkExterior_hopfSolidTorus_iff.mp hx
    change hopfComplementHomeomorph ((hopfComplementHomeomorph.symm x).1,
      interpIccToIoo t (hopfComplementHomeomorph.symm x).2) = _
    rw [interpIccToIoo_of_mem t hy_mem, Prod.mk.eta, Homeomorph.apply_symm_apply]; rfl

/-- Homotopy equivalence `linkExterior hopfSolidTorus ≃ₕ hopfLink.rangeᶜ` via inclusion and
`PaperLib.LowDimTopology.hopfComplementRetract`. -/
def hopfExteriorHomotopyEquivComplement :
    linkExterior hopfSolidTorus ≃ₕ ↥(hopfLink.rangeᶜ) where
  toFun := ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range
  invFun := hopfComplementRetract
  left_inv := by
    rw [show hopfComplementRetract.comp
        (ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range) =
        ContinuousMap.id (linkExterior hopfSolidTorus) from
      ContinuousMap.ext hopfComplementRetract_inclusion]
  right_inv := ⟨ContinuousMap.HomotopyWith.toHomotopy hopfComplementRetractHomotopy⟩

/-- Forward map of `PaperLib.LowDimTopology.hopfExteriorHomotopyEquivComplement`. -/
@[simp]
theorem hopfExteriorHomotopyEquivComplement_apply (x : linkExterior hopfSolidTorus) :
    hopfExteriorHomotopyEquivComplement x =
      ContinuousMap.inclusion linkExterior_hopfSolidTorus_subset_compl_range x :=
  (rfl)

/-- Inverse map of `PaperLib.LowDimTopology.hopfExteriorHomotopyEquivComplement`. -/
@[simp]
theorem hopfExteriorHomotopyEquivComplement_symm_apply (x : ↥(hopfLink.rangeᶜ)) :
    hopfExteriorHomotopyEquivComplement.symm x = hopfComplementRetract x :=
  (rfl)

/-- Homotopy equivalence `linkExterior hopfSolidTorus ≃ₕ Circle × Circle`. -/
def hopfExteriorHomotopyEquivTorus :
    linkExterior hopfSolidTorus ≃ₕ Circle × Circle :=
  hopfShellHomeomorph.symm.toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodIcc ⟨1 / 2, by norm_num, by norm_num⟩).symm

/-- Unapplied compositional form of `PaperLib.LowDimTopology.hopfExteriorHomotopyEquivTorus`. -/
theorem hopfExteriorHomotopyEquivTorus_def :
    hopfExteriorHomotopyEquivTorus =
      hopfShellHomeomorph.symm.toHomotopyEquiv.trans
        (ContinuousMap.HomotopyEquiv.prodIcc ⟨1 / 2, by norm_num, by norm_num⟩).symm :=
  (rfl)

/-- Homotopy equivalence `hopfLink.rangeᶜ ≃ₕ Circle × Circle`. -/
def hopfComplementHomotopyEquivTorus :
    ↥(hopfLink.rangeᶜ) ≃ₕ Circle × Circle :=
  hopfExteriorHomotopyEquivComplement.symm.trans hopfExteriorHomotopyEquivTorus

/-- Unapplied compositional form of
`PaperLib.LowDimTopology.hopfComplementHomotopyEquivTorus`. -/
theorem hopfComplementHomotopyEquivTorus_def :
    hopfComplementHomotopyEquivTorus =
      hopfExteriorHomotopyEquivComplement.symm.trans hopfExteriorHomotopyEquivTorus :=
  (rfl)

/-- The Hopf link exterior `linkExterior hopfSolidTorus` is path-connected. -/
instance instPathConnectedSpaceLinkExteriorHopfSolidTorus :
    PathConnectedSpace (linkExterior hopfSolidTorus) :=
  hopfExteriorHomotopyEquivTorus.symm.pathConnectedSpace

/-- The Hopf link complement `hopfLink.rangeᶜ` is path-connected. -/
instance instPathConnectedSpaceComplRangeHopfLink :
    PathConnectedSpace ↥(hopfLink.rangeᶜ) :=
  hopfComplementHomotopyEquivTorus.symm.pathConnectedSpace

private def torusFundamentalGroupMulEquiv (q : Circle × Circle) :
    FundamentalGroup (Circle × Circle) q ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (FundamentalGroup.prodMulEquiv q.1 q.2).trans
    (MulEquiv.prodCongr (Circle.fundamentalGroupMulEquiv q.1) (Circle.fundamentalGroupMulEquiv q.2))

/-- For every basepoint `y₀ ∈ linkExterior hopfSolidTorus`, the fundamental group
`π₁(linkExterior hopfSolidTorus, y₀)` is isomorphic to `Multiplicative ℤ × Multiplicative ℤ`. -/
def hopfExteriorFundamentalGroupMulEquiv (y₀ : linkExterior hopfSolidTorus) :
    FundamentalGroup (linkExterior hopfSolidTorus) y₀ ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (hopfExteriorHomotopyEquivTorus.fundamentalGroupMulEquiv y₀).trans
    (torusFundamentalGroupMulEquiv (hopfExteriorHomotopyEquivTorus y₀))

/-- Unapplied compositional form of
`PaperLib.LowDimTopology.hopfExteriorFundamentalGroupMulEquiv`. -/
theorem hopfExteriorFundamentalGroupMulEquiv_def (y₀ : linkExterior hopfSolidTorus) :
    hopfExteriorFundamentalGroupMulEquiv y₀ =
      (hopfExteriorHomotopyEquivTorus.fundamentalGroupMulEquiv y₀).trans
        ((FundamentalGroup.prodMulEquiv
            (hopfExteriorHomotopyEquivTorus y₀).1 (hopfExteriorHomotopyEquivTorus y₀).2).trans
          (MulEquiv.prodCongr
            (Circle.fundamentalGroupMulEquiv (hopfExteriorHomotopyEquivTorus y₀).1)
            (Circle.fundamentalGroupMulEquiv (hopfExteriorHomotopyEquivTorus y₀).2))) :=
  (rfl)

/-- For every basepoint `x₀ ∈ hopfLink.rangeᶜ`, the fundamental group
`π₁(hopfLink.rangeᶜ, x₀)` is isomorphic to `Multiplicative ℤ × Multiplicative ℤ`. -/
def hopfComplementFundamentalGroupMulEquiv (x₀ : ↥(hopfLink.rangeᶜ)) :
    FundamentalGroup ↥(hopfLink.rangeᶜ) x₀ ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (hopfComplementHomotopyEquivTorus.fundamentalGroupMulEquiv x₀).trans
    (torusFundamentalGroupMulEquiv (hopfComplementHomotopyEquivTorus x₀))

/-- Unapplied compositional form of
`PaperLib.LowDimTopology.hopfComplementFundamentalGroupMulEquiv`. -/
theorem hopfComplementFundamentalGroupMulEquiv_def (x₀ : ↥(hopfLink.rangeᶜ)) :
    hopfComplementFundamentalGroupMulEquiv x₀ =
      (hopfComplementHomotopyEquivTorus.fundamentalGroupMulEquiv x₀).trans
        ((FundamentalGroup.prodMulEquiv
            (hopfComplementHomotopyEquivTorus x₀).1 (hopfComplementHomotopyEquivTorus x₀).2).trans
          (MulEquiv.prodCongr
            (Circle.fundamentalGroupMulEquiv (hopfComplementHomotopyEquivTorus x₀).1)
            (Circle.fundamentalGroupMulEquiv (hopfComplementHomotopyEquivTorus x₀).2))) :=
  (rfl)

end ComplementAndHomotopy

/-! ### Shrunken unknot exterior homeomorphism -/

section ZeroKnotExterior

/-- The knot exterior of `hopfSolidTorus 0` in `S³ ≅ S(ℂ²)` is the solid torus `1 / 5 ≤ ‖z₂‖²`. -/
theorem knotExterior_hopfSolidTorus_zero :
    knotExterior (Φ := hopfSolidTorus 0) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        1 / 5 ≤ ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2} := by
  ext x; rw [mem_knotExterior, image_hopfSolidTorus_zero, mem_ofPred_eq, mem_ofPred_eq, not_lt]

private def hopfZeroExtInvMap (p : SolidTorus) : EuclideanSpace ℝ (Fin 4) :=
  complexProdToEuclideanFour (WithLp.toLp 2
    ((√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • ((2 : ℝ) • (p.1 : ℂ)),
      (√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.2 : ℂ)))

private theorem continuous_hopfZeroExtInvMap : Continuous hopfZeroExtInvMap := by
  have hc : Continuous fun p : SolidTorus ↦ (√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ :=
    (((continuous_const (y := (1 : ℝ))).add ((continuous_const (y := (4 : ℝ))).mul
      (((continuous_subtypeVal.comp continuous_fst).norm).pow 2))).sqrt).inv₀
      fun p ↦ (Real.sqrt_pos.mpr (by dsimp; positivity)).ne'
  have hp1 : Continuous fun p : SolidTorus ↦ (2 : ℝ) • (p.1 : ℂ) :=
    (continuous_const (y := (2 : ℝ))).smul (continuous_subtypeVal.comp continuous_fst)
  have hp2 : Continuous fun p : SolidTorus ↦ (p.2 : ℂ) :=
    continuous_subtypeVal.comp continuous_snd
  exact complexProdToEuclideanFour.continuous.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp
      ((hc.smul hp1).prodMk (hc.smul hp2)))

private theorem hopfZeroExtInvMap_mem_sphere (p : SolidTorus) :
    hopfZeroExtInvMap p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, hopfZeroExtInvMap, complexProdToEuclideanFour.norm_map,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
  have hpos : 0 < 1 + 4 * ‖(p.1 : ℂ)‖ ^ 2 := by positivity
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, Circle.norm_coe,
    mul_one, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']; ring

private theorem hopfZeroExtInvMap_mem_knotExterior (p : SolidTorus) :
    (⟨hopfZeroExtInvMap p, hopfZeroExtInvMap_mem_sphere p⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ knotExterior (Φ := hopfSolidTorus 0) := by
  rw [knotExterior_hopfSolidTorus_zero, mem_ofPred_eq]
  have hp : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.property
  have hsq : ‖(p.1 : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.1 : ℂ)]
  have hpos : 0 < 1 + 4 * ‖(p.1 : ℂ)‖ ^ 2 := by positivity
  simp only [hopfZeroExtInvMap, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd,
    norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
  rw [one_div, inv_le_inv₀ (by norm_num) hpos]; linarith

private theorem snd_norm_sq_ge_of_mem_knotExterior_zero
    (x : knotExterior (Φ := hopfSolidTorus 0)) : 1 / 5 ≤ ‖(hopfToComplexProd x.val).snd‖ ^ 2 := by
  have hx' := mem_knotExterior.mp x.property
  rwa [image_hopfSolidTorus_zero, mem_ofPred_eq, not_lt] at hx'

private theorem norm_fst_le_two_norm_snd_of_mem_knotExterior_zero
    (x : knotExterior (Φ := hopfSolidTorus 0)) :
    ‖(hopfToComplexProd x.val).fst‖ ≤ 2 * ‖(hopfToComplexProd x.val).snd‖ := by
  have hx := snd_norm_sq_ge_of_mem_knotExterior_zero x
  have hxsq := hopfToComplexProd_norm_sq x.val
  have hsq : ‖(hopfToComplexProd x.val).fst‖ ^ 2 ≤ (2 * ‖(hopfToComplexProd x.val).snd‖) ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (hopfToComplexProd x.val).fst, norm_nonneg (hopfToComplexProd x.val).snd,
    hsq]

private theorem norm_snd_pos_of_mem_knotExterior_zero
    (x : knotExterior (Φ := hopfSolidTorus 0)) : 0 < ‖(hopfToComplexProd x.val).snd‖ :=
  norm_snd_pos_of_pos_norm_snd_sq (by linarith [snd_norm_sq_ge_of_mem_knotExterior_zero x])

/-- Homeomorphism identifying `knotExterior (Φ := hopfSolidTorus 0)` with `SolidTorus` via
`(z₁, z₂) ↦ (z₁ / (2 ‖z₂‖), z₂ / ‖z₂‖)`. -/
def hopfZeroExteriorSolidTorusHomeomorph :
    knotExterior (Φ := hopfSolidTorus 0) ≃ₜ SolidTorus where
  toFun x :=
    let hsnd := norm_snd_pos_of_mem_knotExterior_zero x
    let hle := norm_fst_le_two_norm_snd_of_mem_knotExterior_zero x
    (⟨(2⁻¹ : ℝ) • (‖(hopfToComplexProd x.val).snd‖⁻¹ • (hopfToComplexProd x.val).fst),
      mem_closedBall_zero_iff.mpr <| by
        simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), norm_inv,
          norm_norm]
        have hpos2 : 0 < 2 * ‖(hopfToComplexProd x.val).snd‖ := by positivity
        rw [← mul_assoc, ← mul_inv, inv_mul_le_one₀ hpos2]
        exact hle⟩,
      ⟨‖(hopfToComplexProd x.val).snd‖⁻¹ • (hopfToComplexProd x.val).snd,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp hsnd))⟩)
  invFun p := ⟨⟨hopfZeroExtInvMap p, hopfZeroExtInvMap_mem_sphere p⟩,
    hopfZeroExtInvMap_mem_knotExterior p⟩
  left_inv x := by
    have hsnd := norm_snd_pos_of_mem_knotExterior_zero x
    have hxsq := hopfToComplexProd_norm_sq x.val
    ext1; ext1; apply complexProdToEuclideanFour.symm.injective
    change complexProdToEuclideanFour.symm (hopfZeroExtInvMap _) = hopfToComplexProd x.val
    rw [hopfZeroExtInvMap, LinearIsometryEquiv.symm_apply_apply]
    have h2w : (2 : ℝ) • ((2⁻¹ : ℝ) • (‖(hopfToComplexProd x.val).snd‖⁻¹ •
        (hopfToComplexProd x.val).fst)) =
        ‖(hopfToComplexProd x.val).snd‖⁻¹ • (hopfToComplexProd x.val).fst := by
      rw [smul_smul]; norm_num
    have hrt : (√(1 + 4 * ‖(2⁻¹ : ℝ) • (‖(hopfToComplexProd x.val).snd‖⁻¹ •
        (hopfToComplexProd x.val).fst)‖ ^ 2))⁻¹ = ‖(hopfToComplexProd x.val).snd‖ := by
      have h4 : 4 * ‖(2⁻¹ : ℝ) • (‖(hopfToComplexProd x.val).snd‖⁻¹ •
          (hopfToComplexProd x.val).fst)‖ ^ 2 =
          ‖(hopfToComplexProd x.val).fst‖ ^ 2 / ‖(hopfToComplexProd x.val).snd‖ ^ 2 := by
        simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), norm_inv,
          norm_norm]; field_simp [hsnd.ne']; ring
      rw [h4, one_add_div (pow_ne_zero 2 hsnd.ne'), add_comm _
          (‖(hopfToComplexProd x.val).fst‖ ^ 2),
        hxsq, Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_sq hsnd.le, one_div, inv_inv]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> dsimp only [WithLp.ofLp_toLp]
    · rw [hrt, h2w, smul_smul, mul_inv_cancel₀ hsnd.ne', one_smul]; rfl
    · rw [hrt, smul_smul, mul_inv_cancel₀ hsnd.ne', one_smul]; rfl
  right_inv p := by
    have hpos : 0 < √(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    let y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨hopfZeroExtInvMap p, hopfZeroExtInvMap_mem_sphere p⟩
    have hsnd_eq : ‖(hopfToComplexProd y).snd‖ = (√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ := by
      simp only [y, hopfToComplexProd, hopfZeroExtInvMap, LinearIsometryEquiv.symm_apply_apply,
        WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_inv,
        abs_of_nonneg hpos.le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (2⁻¹ : ℝ) • (‖(hopfToComplexProd y).snd‖⁻¹ • (hopfToComplexProd y).fst) = (p.1 : ℂ)
      rw [hsnd_eq, inv_inv]
      simp only [y, hopfToComplexProd, hopfZeroExtInvMap, LinearIsometryEquiv.symm_apply_apply,
        WithLp.toLp_fst, smul_smul]
      have hcoef : (2⁻¹ : ℝ) * (√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2) *
          ((√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ * 2)) = 1 := by field_simp [hpos.ne']
      rw [hcoef, one_smul]
    · change ‖(hopfToComplexProd y).snd‖⁻¹ • (hopfToComplexProd y).snd = (p.2 : ℂ)
      rw [hsnd_eq, inv_inv]
      simp only [y, hopfToComplexProd, hopfZeroExtInvMap, LinearIsometryEquiv.symm_apply_apply,
        WithLp.toLp_snd, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    have hcx : Continuous fun x : knotExterior (Φ := hopfSolidTorus 0) ↦
        WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ (hopfToComplexProd x.val) := by fun_prop
    have hf1 := continuous_fst.comp hcx
    have hf2 := continuous_snd.comp hcx
    have hne2 : ∀ x : knotExterior (Φ := hopfSolidTorus 0), ‖(hopfToComplexProd x.val).snd‖ ≠ 0 :=
      fun x ↦ (norm_snd_pos_of_mem_knotExterior_zero x).ne'
    exact (((continuous_const (y := (2⁻¹ : ℝ))).smul
      ((hf2.norm.inv₀ hne2).smul hf1)).subtype_mk _).prodMk
      (((hf2.norm.inv₀ hne2).smul hf2).subtype_mk _)
  continuous_invFun := (continuous_hopfZeroExtInvMap.subtype_mk _).subtype_mk _

/-- First coordinate of `PaperLib.LowDimTopology.hopfZeroExteriorSolidTorusHomeomorph`. -/
@[simp]
theorem coe_hopfZeroExteriorSolidTorusHomeomorph_apply_fst
    (x : knotExterior (Φ := hopfSolidTorus 0)) :
    ((hopfZeroExteriorSolidTorusHomeomorph x).1 : ℂ) =
      (2⁻¹ : ℝ) • (‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst) :=
  (rfl)

/-- Second coordinate of `PaperLib.LowDimTopology.hopfZeroExteriorSolidTorusHomeomorph`. -/
@[simp]
theorem coe_hopfZeroExteriorSolidTorusHomeomorph_apply_snd
    (x : knotExterior (Φ := hopfSolidTorus 0)) :
    ((hopfZeroExteriorSolidTorusHomeomorph x).2 : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd :=
  (rfl)

/-- Explicit `ℂ²` coordinate formula for `hopfZeroExteriorSolidTorusHomeomorph.symm`. -/
@[simp]
theorem coe_hopfZeroExteriorSolidTorusHomeomorph_symm_apply (p : SolidTorus) :
    ((hopfZeroExteriorSolidTorusHomeomorph.symm p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour (WithLp.toLp 2
        ((√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • ((2 : ℝ) • (p.1 : ℂ)),
          (√(1 + 4 * ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.2 : ℂ))) :=
  (rfl)

/-- On `∂(SolidTorus)`, `hopfZeroExteriorSolidTorusHomeomorph.symm` exchanges the two circle
factors against `hopfSolidTorus 0`. -/
theorem hopfZeroExteriorSolidTorusHomeomorph_symm_boundaryInclusion (q : Circle × Circle) :
    (hopfZeroExteriorSolidTorusHomeomorph.symm (SolidTorus.boundaryInclusion q) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      hopfSolidTorus 0 (SolidTorus.boundaryInclusion q.swap) := by
  ext1; apply complexProdToEuclideanFour.symm.injective
  have hrt1 : √(1 + 4 * (1 : ℝ) ^ 2) = √5 := by norm_num
  rw [coe_hopfZeroExteriorSolidTorusHomeomorph_symm_apply, coe_hopfSolidTorus_zero_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  simp only [Prod.fst_swap, Prod.snd_swap, SolidTorus.coe_boundaryInclusion_fst,
    SolidTorus.boundaryInclusion_snd, Circle.norm_coe, hrt1, sqrt_one_add_quarter_sq, smul_smul]
  have hc1 : (√5)⁻¹ * 2 = (√5 / 2)⁻¹ := by rw [inv_div]; ring
  have hc2 : (√5)⁻¹ = (√5 / 2)⁻¹ * 2⁻¹ := by rw [inv_div]; ring
  rw [hc1, ← hc2]

/-- On the boundary torus, `hopfZeroExteriorSolidTorusHomeomorph` sends the `0`-th exterior
boundary point `q` to `SolidTorus.boundaryInclusion q.swap`. -/
@[simp]
theorem hopfZeroExteriorSolidTorusHomeomorph_exteriorBoundaryInclusion (q : Circle × Circle) :
    hopfZeroExteriorSolidTorusHomeomorph
        ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).exteriorBoundaryInclusion q) =
      SolidTorus.boundaryInclusion q.swap := by
  rw [← hopfZeroExteriorSolidTorusHomeomorph.apply_symm_apply (SolidTorus.boundaryInclusion q.swap)]
  refine congrArg _ (Subtype.ext ?_)
  rw [hopfZeroExteriorSolidTorusHomeomorph_symm_boundaryInclusion, Prod.swap_swap,
    IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply]

/-- Boundary-preserving homeomorphism from `knotExterior (Φ := hopfSolidTorus 0)` onto
`knotExterior (Φ := unknotSolidTorus)`. -/
def hopfZeroKnotExteriorHomeomorph :
    knotExterior (Φ := hopfSolidTorus 0) ≃ₜ knotExterior (Φ := unknotSolidTorus) :=
  hopfZeroExteriorSolidTorusHomeomorph.trans unknotExteriorHomeomorph.symm

/-- Unapplied compositional form of `PaperLib.LowDimTopology.hopfZeroKnotExteriorHomeomorph`. -/
theorem hopfZeroKnotExteriorHomeomorph_def :
    hopfZeroKnotExteriorHomeomorph =
      hopfZeroExteriorSolidTorusHomeomorph.trans unknotExteriorHomeomorph.symm :=
  (rfl)

/-- `PaperLib.LowDimTopology.hopfZeroKnotExteriorHomeomorph` intertwines the component-`0`
exterior boundary inclusion of `hopfSolidTorus` with that of `unknotSolidTorus`. -/
@[simp]
theorem hopfZeroKnotExteriorHomeomorph_exteriorBoundaryInclusion (q : Circle × Circle) :
    hopfZeroKnotExteriorHomeomorph
        ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).exteriorBoundaryInclusion q) =
      isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion q := by
  change unknotExteriorHomeomorph.symm (hopfZeroExteriorSolidTorusHomeomorph
    ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).exteriorBoundaryInclusion q)) = _
  rw [hopfZeroExteriorSolidTorusHomeomorph_exteriorBoundaryInclusion]
  apply Subtype.ext
  rw [unknotExteriorHomeomorph_symm_boundaryInclusion, Prod.swap_swap,
    IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply]

/-- Inverse boundary compatibility of
`PaperLib.LowDimTopology.hopfZeroKnotExteriorHomeomorph`. -/
@[simp]
theorem hopfZeroKnotExteriorHomeomorph_symm_exteriorBoundaryInclusion (q : Circle × Circle) :
    hopfZeroKnotExteriorHomeomorph.symm
        (isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion q) =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).exteriorBoundaryInclusion q := by
  rw [Homeomorph.symm_apply_eq, hopfZeroKnotExteriorHomeomorph_exteriorBoundaryInclusion]

end ZeroKnotExterior

/-! ### Preferred Seifert framing of both Hopf link components -/

section PreferredFraming

variable
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))

private theorem hopfZeroExteriorSolidTorusHomeomorph_symm_notMem_range (p : SolidTorus) :
    (hopfZeroExteriorSolidTorusHomeomorph.symm p :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ range ⇑(hopfLink 0) :=
  fun hp ↦ (mem_knotExterior.mp (hopfZeroExteriorSolidTorusHomeomorph.symm p).property)
    ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).range_subset_image hp)

private def hopfZeroExteriorMeridianDisc :
    C(closedBall (0 : ℂ) 1, ↥(range ⇑(hopfLink 0))ᶜ) where
  toFun w := ⟨hopfZeroExteriorSolidTorusHomeomorph.symm (w, 1),
    hopfZeroExteriorSolidTorusHomeomorph_symm_notMem_range _⟩
  continuous_toFun := by fun_prop

private def hopfDiskBoundaryLoop :
    Path (SolidTorus.boundaryInclusion (1, 1)).1 (SolidTorus.boundaryInclusion (1, 1)).1 :=
  (torusCurve 1 0).map (continuous_fst.comp SolidTorus.isEmbedding_boundaryInclusion.continuous)

private theorem boundaryHomologyMap_hopfSolidTorus_zero_basis_one :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).boundaryHomologyMap
        ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0).framedBoundaryTorus.basis 1) =
      0 := by
  let hU := isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0
  have hmap (x) : hU.boundaryHomologyMap x =
      singularHomologyMap ℤ 1 (ContinuousMap.inclusion hU.frontier_subset_compl_range) x := by
    rw [IsSolidTorusNeighborhood.boundaryHomologyMap_def]; rfl
  rw [hmap, FramedBoundaryTorus.ofHomeomorph_basis_one,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap, ← singularHomologyMap_comp,
    singularHomologyMap_torusClass]
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have hdisc := (SimplyConnectedSpace.paths_homotopic hopfDiskBoundaryLoop (Path.refl _)).map
    hopfZeroExteriorMeridianDisc
  rw [loopClass_eq_of_apply_eq _ (hopfDiskBoundaryLoop.map hopfZeroExteriorMeridianDisc.continuous)
      fun t ↦ ?_,
    (loopClass_eq_iff _ _).2 (pathChain_sub_mem_boundaries₁_of_homotopy ℤ hdisc.some),
    loopClass_eq_of_apply_eq ((Path.refl _).map hopfZeroExteriorMeridianDisc.continuous)
      (Path.refl _) fun _ ↦ rfl,
    loopClass_refl, AddEquiv.map_zero]
  have hp : ((SolidTorus.boundaryInclusion (torusCurve 1 0 t)).1, (1 : Circle)) =
      SolidTorus.boundaryInclusion (torusCurve 0 1 t).swap := by ext <;> simp
  apply Subtype.ext
  calc _ = hopfSolidTorus 0 (SolidTorus.boundaryInclusion (torusCurve 0 1 t)) :=
        IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply _ _
    _ = hopfZeroExteriorSolidTorusHomeomorph.symm
          ((SolidTorus.boundaryInclusion (torusCurve 1 0 t)).1, 1) := by
        rw [hp, hopfZeroExteriorSolidTorusHomeomorph_symm_boundaryInclusion, Prod.swap_swap]
    _ = _ := rfl

private def hopfSwapComplementMap :
    C(↥(range ⇑(hopfLink 0))ᶜ, ↥(range ⇑(hopfLink 1))ᶜ) where
  toFun x := ⟨hopfSwapLinearIsometry.unitSphereIsometryEquiv x.val, fun ⟨z, hz⟩ ↦ x.property ⟨z, by
    have hswap := congrArg hopfSwapLinearIsometry.unitSphereIsometryEquiv hz
    rw [hopfLink_one] at hswap
    have h1 : hopfSwapLinearIsometry.unitSphereIsometryEquiv (hopfSecondCircle z) = unknot z :=
      congrFun hopfSwapLinearIsometry_comp_hopfSecondCircle z
    have h2 : hopfSwapLinearIsometry.unitSphereIsometryEquiv
        (hopfSwapLinearIsometry.unitSphereIsometryEquiv x.val) = x.val := by
      ext1; ext i; fin_cases i <;> simp
    rw [h1, h2, ← hopfLink_zero] at hswap; exact hswap⟩⟩
  continuous_toFun :=
    (hopfSwapLinearIsometry.unitSphereIsometryEquiv.continuous.comp
      continuous_subtypeVal).subtype_mk _

private theorem boundaryHomologyMap_hopfSolidTorus_one_basis_one :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 1).boundaryHomologyMap
        ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 1).framedBoundaryTorus.basis 1) =
      0 := by
  refine (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0
    ).boundaryHomologyMap_basis_one_eq_zero_of_map
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 1)
    (ContinuousMap.id Circle) hopfSwapComplementMap (fun x q hx ↦ ?_)
    boundaryHomologyMap_hopfSolidTorus_zero_basis_one
  change (hopfSwapLinearIsometry.unitSphereIsometryEquiv x.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = hopfSolidTorus 1 (SolidTorus.boundaryInclusion q)
  rw [hx]
  exact congrFun hopfSwapLinearIsometry_comp_hopfSolidTorus_zero (SolidTorus.boundaryInclusion q)

/-- Both components `i = 0, 1` of `PaperLib.LowDimTopology.hopfSolidTorus` have Seifert
framing number `0`. -/
theorem framingNumber_hopfSolidTorus (i : Fin 2) :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framingNumber h₁ h₂ = 0 := by
  rw [IsSolidTorusNeighborhood.framingNumber_eq_zero_iff]
  fin_cases i
  · exact boundaryHomologyMap_hopfSolidTorus_zero_basis_one
  · exact boundaryHomologyMap_hopfSolidTorus_one_basis_one

/-- For both components `i = 0, 1`, the preferred framed boundary torus of `hopfSolidTorus i`
coincides with its standard framed boundary torus. -/
theorem preferredFramedBoundaryTorus_hopfSolidTorus (i : Fin 2) :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).preferredFramedBoundaryTorus
        h₁ h₂ =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus := by
  change (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
    ).framedBoundaryTorus.shiftLongitude
      (-(isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framingNumber h₁ h₂) = _
  rw [framingNumber_hopfSolidTorus, neg_zero, FramedBoundaryTorus.shiftLongitude_zero]

/-- For both components `i = 0, 1`, the preferred longitude of `hopfSolidTorus i` is its standard
longitude. -/
theorem preferredFramedBoundaryTorus_hopfSolidTorus_longitude (i : Fin 2) :
    ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).preferredFramedBoundaryTorus
        h₁ h₂).longitude =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.longitude :=
  eq_of_heq <| congr_arg_heq FramedBoundaryTorus.longitude <|
    preferredFramedBoundaryTorus_hopfSolidTorus h₁ h₂ i

/-- For both components `i = 0, 1`, slope values read in the preferred framing of
`hopfSolidTorus i` coincide with slope values read in its standard framing. -/
theorem preferredFramedBoundaryTorus_hopfSolidTorus_value (i : Fin 2)
    (s : Slope (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.H) :
    ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).preferredFramedBoundaryTorus
        h₁ h₂).value s =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.value s := by
  change ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
    ).framedBoundaryTorus.shiftLongitude
      (-(isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framingNumber h₁ h₂)).value s =
    _
  rw [framingNumber_hopfSolidTorus, neg_zero, FramedBoundaryTorus.value_shiftLongitude]
  cases (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.value s <;>
    simp

end PreferredFraming

end PaperLib.LowDimTopology
