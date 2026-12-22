module

public import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.RadialCollar
public import TauCeti.KnotTheory.Mirror
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Orientation

/-!
# Core-Derivative Orientation Calculus in the Three-Sphere

For a four-dimensional real inner product space `(E, o)` and its unit three-sphere
`S(E) = Metric.sphere (0 : E) 1`, this module develops the Fréchet-derivative calculus of
`TauCeti.SolidTorus.coreReading` at the origin and establishes the invariance and sign-reversal
laws of `TauCeti.IsOrientationPreservingAtCore`:

1. **Core-reading Fréchet derivatives**: meridian-disc twists `TauCeti.SolidTorus.twist n` leave
   the Fréchet derivative at `0` unchanged, while radial scalings
   `PaperLib.LowDimTopology.SolidTorus.scale r` (`0 < r ≤ 1`), meridian-disc rotations,
   longitudinal inversion, and ambient linear isometries act by the corresponding linear coordinate
   changes.
2. **Framing symmetries and radial scalings**: core orientation is invariant under twists, radial
   scalings `r ∈ (0, 1]` (`TauCeti.SolidTorus.halve`), meridian-disc rotations `α ∈ S¹`, and
   simultaneous disc-and-circle reversal, and flips `o` to `-o` under longitudinal inversion.
3. **Ambient isometries and mirror reflection**: linear isometric equivalences `U : E ≃ₗᵢ[ℝ] E'`
   transport core orientation to `Orientation.map (Fin 4) U.toLinearEquiv o`, and reflecting
   `S³ ⊆ EuclideanSpace ℝ (Fin 4)` across `x₃ = 0` while conjugating the meridian disc preserves
   orientation-preserving solid torus neighbourhoods from `K` to `K.mirror`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.LowDimTopology.SolidTorus.hasFDerivAt_coreReading_comp_twist`,
  `PaperLib.LowDimTopology.SolidTorus.hasFDerivAt_coreReading_comp_twist_iff`,
  `PaperLib.LowDimTopology.SolidTorus.hasFDerivAt_coreReading_comp_scale`,
  `PaperLib.LowDimTopology.SolidTorus.hasFDerivAt_coreReading_comp_scale_iff`,
  `PaperLib.LowDimTopology.SolidTorus.hasFDerivAt_coreReading_rotate_fst_iff`,
  `PaperLib.LowDimTopology.SolidTorus.hasFDerivAt_coreReading_comp_prodMap_inv_iff`: exact
  core-reading Fréchet derivative laws under framing symmetries and radial scaling.
* `PaperLib.LowDimTopology.volumeForm_plane_rotation`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_twist_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_scale_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_halve_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_rotate_fst_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_prodMap_inv_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_prodMap_inv_comp_conjDisc_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_conjDisc_comp_prodMap_inv_iff`:
  invariance and sign-reversal laws for `TauCeti.IsOrientationPreservingAtCore`.
* `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.unitSphereIsometryEquiv_comp`,
  `PaperLib.LowDimTopology.hasFDerivAt_coreReading_unitSphereIsometryEquiv_comp_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_map_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_comp_conjDisc_iff_of_map_eq_neg`,
  `PaperLib.LowDimTopology.orientation_map_reflection_orthogonal_singleton`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_reflection_comp_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_reflection_comp_conjDisc_iff`,
  `PaperLib.LowDimTopology.reflection_orthogonal_singleton_single_apply`,
  `PaperLib.LowDimTopology.orientation_map_reflection_single_last`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_mirror_comp_iff`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_mirror_comp_conjDisc_iff`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.mirror`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.mirror_comp_conjDisc`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.mirror_conjDisc_isOrientationPreservingAtCore`,
  and the positive/negative `map_eq[_neg]` and `TauCeti.unknotSolidTorus` theorems
  (`isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq`,
  `isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq_neg`,
  `PaperLib.LowDimTopology.isOrientationPreservingAtCore_unknotSolidTorus_comp_twist`,
  `PaperLib.LowDimTopology.not_isOrientationPreservingAtCore_unknotSolidTorus_comp_prodMap_inv`,
  `PaperLib.LowDimTopology.not_isOrientationPreservingAtCore_mirror_comp_unknotSolidTorus`):
  ambient isometry, hyperplane reflection, and mirror-knot core-orientation laws with explicit
  positive and negative witnesses.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley,
  CA, 1976, ISBN `0-914098-16-0`.
* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).

## Tags

solid torus, core orientation, volume form, Frechet derivative, mirror reflection, three-sphere
-/

public section
noncomputable section
open Metric Complex Module Function Topology Set TauCeti
open scoped ComplexConjugate Manifold

namespace PaperLib.LowDimTopology

/-! ### Fréchet derivatives of `TauCeti.SolidTorus.coreReading` -/

namespace SolidTorus

open TauCeti.SolidTorus (coreReading coreReading_of_norm_le coreReading_of_not_norm_le twist
  twist_symm)

private def twistCoord (n : ℤ) (v : ℂ × ℝ) : ℂ × ℝ :=
  (v.1 * ((Circle.exp v.2 ^ n : Circle) : ℂ), v.2)

private theorem norm_twistCoord_fst (n : ℤ) (v : ℂ × ℝ) : ‖(twistCoord n v).1‖ = ‖v.1‖ := by
  simp [twistCoord]

private theorem coreReading_comp_twist {F : Type*} [Zero F] (Ψ : SolidTorus → F) (n : ℤ) :
    coreReading (Ψ ∘ twist n) = coreReading Ψ ∘ twistCoord n := by
  funext v
  by_cases hv : ‖v.1‖ ≤ 1
  · have hv' : ‖(twistCoord n v).1‖ ≤ 1 := by rwa [norm_twistCoord_fst]
    rw [coreReading_of_norm_le _ hv, Function.comp_apply, Function.comp_apply,
      coreReading_of_norm_le _ hv']
    exact congrArg Ψ (Prod.ext (Subtype.ext (by simp [twistCoord])) (by simp [twistCoord]))
  · have hv' : ¬‖(twistCoord n v).1‖ ≤ 1 := by rwa [norm_twistCoord_fst]
    rw [coreReading_of_not_norm_le _ hv, Function.comp_apply, coreReading_of_not_norm_le _ hv']

private theorem hasFDerivAt_twistCoord_zero (n : ℤ) :
    HasFDerivAt (twistCoord n) (ContinuousLinearMap.id ℝ (ℂ × ℝ)) 0 := by
  have hlin : HasFDerivAt (fun v : ℂ × ℝ ↦ (n : ℝ) * v.2)
      ((n : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ) 0 := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).const_mul (n : ℝ)
  have hexp : HasFDerivAt (fun v : ℂ × ℝ ↦ Complex.exp ((((n : ℝ) * v.2 : ℝ) : ℂ) * I)) _ 0 :=
    ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ × ℝ) hlin).mul_const I).cexp
  have hmul := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ)).mul hexp).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ))
  have hmul' := hmul.congr_of_eventuallyEq (.of_forall fun v : ℂ × ℝ ↦ by
    change twistCoord n v = (v.1 * Complex.exp ((((n : ℝ) * v.2 : ℝ) : ℂ) * I), v.2)
    exact Prod.ext (by rw [twistCoord, ← Circle.exp_intCast_mul, Circle.coe_exp]) rfl)
  convert hmul' using 1
  exact ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ by simp

private def scaleCoord (c : ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (c • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)

@[simp]
private theorem scaleCoord_apply (c : ℝ) (v : ℂ × ℝ) : scaleCoord c v = (c • v.1, v.2) := (rfl)

private theorem scaleCoord_comp_scaleCoord (c d : ℝ) :
    (scaleCoord c).comp (scaleCoord d) = scaleCoord (c * d) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [scaleCoord, mul_smul]

@[simp]
private theorem scaleCoord_one : scaleCoord 1 = ContinuousLinearMap.id ℝ (ℂ × ℝ) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [scaleCoord]

private def rotateCoord (α : Circle) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (ContinuousLinearMap.mul ℝ ℂ (α : ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ)

@[simp]
private theorem rotateCoord_apply (α : Circle) (v : ℂ × ℝ) :
    rotateCoord α v = ((α : ℂ) * v.1, v.2) := (rfl)

private theorem coreReading_rotate_fst {F : Type*} [Zero F] (Ψ : SolidTorus → F) (α : Circle) :
    coreReading (fun p : SolidTorus ↦ Ψ
        (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * p.1, p.2)) =
      coreReading Ψ ∘ rotateCoord α := by
  funext v
  by_cases hv : ‖v.1‖ ≤ 1
  · have hv' : ‖(rotateCoord α v).1‖ ≤ 1 := by simpa [rotateCoord] using hv
    rw [coreReading_of_norm_le _ hv, Function.comp_apply, coreReading_of_norm_le _ hv']
    rfl
  · have hv' : ¬‖(rotateCoord α v).1‖ ≤ 1 := by simpa [rotateCoord] using hv
    rw [coreReading_of_not_norm_le _ hv, Function.comp_apply, coreReading_of_not_norm_le _ hv']

private def invCoord : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap (-ContinuousLinearMap.id ℝ ℝ)

@[simp]
private theorem invCoord_apply (v : ℂ × ℝ) : invCoord v = (v.1, -v.2) := (rfl)

private theorem coreReading_comp_prodMap_inv {F : Type*} [Zero F] (Ψ : SolidTorus → F) :
    coreReading (Ψ ∘ Prod.map id Inv.inv) = coreReading Ψ ∘ invCoord := by
  funext v
  by_cases hv : ‖v.1‖ ≤ 1
  · have hv' : ‖(invCoord v).1‖ ≤ 1 := hv
    rw [coreReading_of_norm_le _ hv, Function.comp_apply, Function.comp_apply,
      coreReading_of_norm_le _ hv']
    exact congrArg Ψ (Prod.ext rfl (Circle.exp_neg v.2).symm)
  · have hv' : ¬‖(invCoord v).1‖ ≤ 1 := hv
    rw [coreReading_of_not_norm_le _ hv, Function.comp_apply, coreReading_of_not_norm_le _ hv']

section CoreReadingFDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposing a map `Ψ : D² × S¹ → F` with a meridian-disc twist `SolidTorus.twist n` leaves the
Fréchet derivative of `SolidTorus.coreReading` at the origin unchanged. -/
theorem hasFDerivAt_coreReading_comp_twist {Ψ : SolidTorus → F} {L : ℂ × ℝ →L[ℝ] F}
    (hL : HasFDerivAt (coreReading Ψ) L 0) (n : ℤ) :
    HasFDerivAt (coreReading (Ψ ∘ twist n)) L 0 := by
  rw [coreReading_comp_twist]
  have h0 : twistCoord n 0 = 0 := by simp [twistCoord]
  have hL' : HasFDerivAt (coreReading Ψ) L (twistCoord n 0) := by rwa [h0]
  simpa using hL'.comp (0 : ℂ × ℝ) (hasFDerivAt_twistCoord_zero n)

/-- The core reading of `Ψ ∘ SolidTorus.twist n` has Fréchet derivative `L` at `0` if and only if
the core reading of `Ψ` has Fréchet derivative `L` at `0`. -/
@[simp]
theorem hasFDerivAt_coreReading_comp_twist_iff (Ψ : SolidTorus → F) (L : ℂ × ℝ →L[ℝ] F) (n : ℤ) :
    HasFDerivAt (coreReading (Ψ ∘ twist n)) L 0 ↔ HasFDerivAt (coreReading Ψ) L 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasFDerivAt_coreReading_comp_twist h n⟩
  have h' := hasFDerivAt_coreReading_comp_twist h (-n)
  have hcomp : (Ψ ∘ twist n) ∘ twist (-n) = Ψ := funext fun p ↦ by simp [← twist_symm]
  rwa [hcomp] at h'

/-- Precomposing `Ψ : D² × S¹ → F` with `SolidTorus.scale r` (`0 ≤ r ≤ 1`) precomposes the Fréchet
derivative of `SolidTorus.coreReading` at `0` with `(u, t) ↦ (r • u, t)`. -/
theorem hasFDerivAt_coreReading_comp_scale {Ψ : SolidTorus → F} {L : ℂ × ℝ →L[ℝ] F}
    (hL : HasFDerivAt (coreReading Ψ) L 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    HasFDerivAt (coreReading (Ψ ∘ scale r hr₀ hr₁))
      (L.comp ((r • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ))) 0 := by
  change HasFDerivAt (coreReading (Ψ ∘ scale r hr₀ hr₁)) (L.comp (scaleCoord r)) 0
  have hball : {v : ℂ × ℝ | ‖v.1‖ < 1} ∈ 𝓝 (0 : ℂ × ℝ) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds (by simp)
  have hev : coreReading (Ψ ∘ scale r hr₀ hr₁) =ᶠ[𝓝 0] coreReading Ψ ∘ scaleCoord r := by
    filter_upwards [hball] with v hv
    have hvlt : ‖v.1‖ < 1 := hv
    have hvr : ‖r • v.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr₀]
      exact (mul_le_of_le_one_right hr₀ hvlt.le).trans hr₁
    rw [coreReading_of_norm_le _ hvlt.le, Function.comp_apply, Function.comp_apply,
      scaleCoord_apply, coreReading_of_norm_le _ hvr]
    exact congrArg Ψ (Prod.ext (Subtype.ext (by simp)) (by simp))
  have hL' : HasFDerivAt (coreReading Ψ) L (scaleCoord r 0) := by rwa [map_zero]
  exact (hL'.comp 0 (scaleCoord r).hasFDerivAt).congr_of_eventuallyEq hev

private theorem hasFDerivAt_coreReading_of_comp_scale {Ψ : SolidTorus → F} {L' : ℂ × ℝ →L[ℝ] F}
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hL' : HasFDerivAt (coreReading (Ψ ∘ scale r hr₀.le hr₁)) L' 0) :
    HasFDerivAt (coreReading Ψ) (L'.comp (scaleCoord r⁻¹)) 0 := by
  have hball : {v : ℂ × ℝ | ‖v.1‖ < r} ∈ 𝓝 (0 : ℂ × ℝ) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds (by simpa using hr₀)
  have hev : coreReading Ψ =ᶠ[𝓝 0] coreReading (Ψ ∘ scale r hr₀.le hr₁) ∘ scaleCoord r⁻¹ := by
    filter_upwards [hball] with v hv
    have hvlt : ‖v.1‖ < r := hv
    have hvr : ‖r⁻¹ • v.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact (inv_mul_le_one₀ hr₀).mpr hvlt.le
    rw [coreReading_of_norm_le _ (hvlt.le.trans hr₁), Function.comp_apply, scaleCoord_apply,
      coreReading_of_norm_le _ hvr, Function.comp_apply]
    refine congrArg Ψ (Prod.ext (Subtype.ext ?_) (by simp))
    change v.1 = ((scale r hr₀.le hr₁ (⟨r⁻¹ • v.1, mem_closedBall_zero_iff.mpr hvr⟩,
      Circle.exp v.2)).1 : ℂ)
    rw [coe_scale_fst, smul_inv_smul₀ hr₀.ne']
  have hL'' : HasFDerivAt (coreReading (Ψ ∘ scale r hr₀.le hr₁)) L' (scaleCoord r⁻¹ 0) := by
    rwa [map_zero]
  exact (hL''.comp 0 (scaleCoord r⁻¹).hasFDerivAt).congr_of_eventuallyEq hev

/-- For `0 < r ≤ 1`, the core reading of `Ψ ∘ SolidTorus.scale r` has Fréchet derivative
`L ∘ ((u, t) ↦ (r • u, t))` at `0` if and only if the core reading of `Ψ` has Fréchet derivative
`L` at `0`. -/
theorem hasFDerivAt_coreReading_comp_scale_iff (Ψ : SolidTorus → F) (L : ℂ × ℝ →L[ℝ] F)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    HasFDerivAt (coreReading (Ψ ∘ scale r hr₀.le hr₁))
        (L.comp ((r • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ))) 0 ↔
      HasFDerivAt (coreReading Ψ) L 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasFDerivAt_coreReading_comp_scale h hr₀.le hr₁⟩
  change HasFDerivAt (coreReading (Ψ ∘ scale r hr₀.le hr₁)) (L.comp (scaleCoord r)) 0 at h
  have h' := hasFDerivAt_coreReading_of_comp_scale hr₀ hr₁ h
  rwa [ContinuousLinearMap.comp_assoc, scaleCoord_comp_scaleCoord, mul_inv_cancel₀ hr₀.ne',
    scaleCoord_one, ContinuousLinearMap.comp_id] at h'

private theorem hasFDerivAt_coreReading_rotate_fst {Ψ : SolidTorus → F} {L : ℂ × ℝ →L[ℝ] F}
    (hL : HasFDerivAt (coreReading Ψ) L 0) (α : Circle) :
    HasFDerivAt
      (coreReading fun p : SolidTorus ↦ Ψ
          (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * p.1, p.2))
      (L.comp (rotateCoord α)) 0 := by
  rw [coreReading_rotate_fst]
  have hL' : HasFDerivAt (coreReading Ψ) L (rotateCoord α 0) := by rwa [map_zero]
  exact hL'.comp 0 (rotateCoord α).hasFDerivAt

/-- For `α ∈ S¹`, the core reading of `(w, z) ↦ Ψ (α * w, z)` has Fréchet derivative
`L ∘ ((u, t) ↦ (α * u, t))` at `0` if and only if the core reading of `Ψ` has Fréchet derivative
`L` at `0`. -/
theorem hasFDerivAt_coreReading_rotate_fst_iff (Ψ : SolidTorus → F) (L : ℂ × ℝ →L[ℝ] F)
    (α : Circle) :
    HasFDerivAt
        (coreReading fun p : SolidTorus ↦ Ψ
            (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * p.1, p.2))
        (L.comp ((ContinuousLinearMap.mul ℝ ℂ (α : ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ))) 0 ↔
      HasFDerivAt (coreReading Ψ) L 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasFDerivAt_coreReading_rotate_fst h α⟩
  change HasFDerivAt _ (L.comp (rotateCoord α)) 0 at h
  have h' := hasFDerivAt_coreReading_rotate_fst h α⁻¹
  have hclm : (L.comp (rotateCoord α)).comp (rotateCoord α⁻¹) = L :=
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [rotateCoord]
  rw [hclm] at h'
  refine h'.congr_of_eventuallyEq (.of_forall fun v ↦ ?_)
  congr 1
  funext p
  exact congrArg Ψ (Prod.ext (Subtype.ext (by simp [← mul_assoc])) rfl)

private theorem hasFDerivAt_coreReading_comp_prodMap_inv {Ψ : SolidTorus → F} {L : ℂ × ℝ →L[ℝ] F}
    (hL : HasFDerivAt (coreReading Ψ) L 0) :
    HasFDerivAt (coreReading (Ψ ∘ Prod.map id Inv.inv)) (L.comp invCoord) 0 := by
  rw [coreReading_comp_prodMap_inv]
  have hL' : HasFDerivAt (coreReading Ψ) L (invCoord 0) := by rwa [map_zero]
  exact hL'.comp 0 invCoord.hasFDerivAt

/-- Precomposing `Ψ : D² × S¹ → F` with longitudinal inversion `(w, z) ↦ (w, z⁻¹)` precomposes the
Fréchet derivative of `SolidTorus.coreReading` at `0` with `(u, t) ↦ (u, -t)`. -/
theorem hasFDerivAt_coreReading_comp_prodMap_inv_iff (Ψ : SolidTorus → F) (L : ℂ × ℝ →L[ℝ] F) :
    HasFDerivAt (coreReading (Ψ ∘ Prod.map id Inv.inv))
        (L.comp ((ContinuousLinearMap.id ℝ ℂ).prodMap (-ContinuousLinearMap.id ℝ ℝ))) 0 ↔
      HasFDerivAt (coreReading Ψ) L 0 := by
  refine ⟨fun h ↦ ?_, hasFDerivAt_coreReading_comp_prodMap_inv⟩
  change HasFDerivAt _ (L.comp invCoord) 0 at h
  have h' := hasFDerivAt_coreReading_comp_prodMap_inv h
  have hfun : (Ψ ∘ Prod.map id Inv.inv) ∘ Prod.map id Inv.inv = Ψ := funext fun ⟨_, _⟩ ↦ by simp
  have hclm : (L.comp invCoord).comp invCoord = L :=
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [invCoord]
  rwa [hfun, hclm] at h'

end CoreReadingFDeriv
end SolidTorus

/-! ### Plane rotations of the volume form and framing laws on `IsOrientationPreservingAtCore` -/

section FramingSymmetries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 4)]

/-- Rotating the middle two vectors `(v₁, v₂)` of a four-vector tuple by `[[a, -b], [b, a]]`
multiplies the four-dimensional oriented volume form by `a ^ 2 + b ^ 2`. -/
theorem volumeForm_plane_rotation (o : Orientation ℝ E (Fin 4)) (v₀ v₁ v₂ v₃ : E) (a b : ℝ) :
    o.volumeForm ![v₀, a • v₁ + b • v₂, (-b) • v₁ + a • v₂, v₃] =
      (a ^ 2 + b ^ 2) * o.volumeForm ![v₀, v₁, v₂, v₃] := by
  let u : E := (-b) • v₁ + a • v₂
  have h1 (x : E) : Function.update ![v₀, 0, u, v₃] 1 x = ![v₀, x, u, v₃] := by
    ext i; fin_cases i <;> rfl
  have h2 (y x : E) : Function.update ![v₀, y, 0, v₃] 2 x = ![v₀, y, x, v₃] := by
    ext i; fin_cases i <;> rfl
  rw [show ![v₀, a • v₁ + b • v₂, (-b) • v₁ + a • v₂, v₃] = ![v₀, a • v₁ + b • v₂, u, v₃] from rfl,
    ← h1 (a • v₁ + b • v₂), o.volumeForm.map_update_add, o.volumeForm.map_update_smul,
    o.volumeForm.map_update_smul, h1 v₁, h1 v₂, ← h2 v₁ ((-b) • v₁ + a • v₂),
    ← h2 v₂ ((-b) • v₁ + a • v₂), o.volumeForm.map_update_add, o.volumeForm.map_update_add,
    o.volumeForm.map_update_smul, o.volumeForm.map_update_smul, o.volumeForm.map_update_smul,
    o.volumeForm.map_update_smul, h2 v₁ v₁, h2 v₁ v₂, h2 v₂ v₁, h2 v₂ v₂]
  have hdup1 : o.volumeForm ![v₀, v₁, v₁, v₃] = 0 :=
    o.volumeForm.map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 4) ≠ 2)
  have hdup2 : o.volumeForm ![v₀, v₂, v₂, v₃] = 0 :=
    o.volumeForm.map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 4) ≠ 2)
  have hswap : ![v₀, v₂, v₁, v₃] = ![v₀, v₁, v₂, v₃] ∘ Equiv.swap (1 : Fin 4) 2 := by
    ext i; fin_cases i <;> rfl
  rw [hdup1, hdup2, hswap, o.volumeForm.map_swap ![v₀, v₁, v₂, v₃] (by decide : (1 : Fin 4) ≠ 2)]
  simp only [smul_eq_mul]
  ring

variable {Φ : SolidTorus → sphere (0 : E) 1} {o : Orientation ℝ E (Fin 4)}

/-- Precomposing a solid torus `Φ : D² × S¹ → S(E)` with a meridian-disc twist
`TauCeti.SolidTorus.twist n` preserves its core orientation condition. -/
@[simp]
theorem isOrientationPreservingAtCore_comp_twist_iff (n : ℤ) :
    IsOrientationPreservingAtCore (Φ ∘ TauCeti.SolidTorus.twist n) o ↔
      IsOrientationPreservingAtCore Φ o := by
  have h0 : (Φ ∘ TauCeti.SolidTorus.twist n) (0, 1) = Φ (0, 1) :=
    congrArg Φ (Prod.ext (Subtype.ext (by simp)) (by simp))
  have hcomp : (fun q ↦ ((Φ ∘ TauCeti.SolidTorus.twist n) q : E)) =
      (fun q ↦ (Φ q : E)) ∘ TauCeti.SolidTorus.twist n := rfl
  rw [isOrientationPreservingAtCore_iff, isOrientationPreservingAtCore_iff, h0]
  simp only [hcomp, SolidTorus.hasFDerivAt_coreReading_comp_twist_iff]

/-- Radial scaling by `r ∈ (0, 1]` preserves core orientation: `Φ ∘ SolidTorus.scale r` preserves
orientation `o` at its core point if and only if `Φ` does. -/
theorem isOrientationPreservingAtCore_comp_scale_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    IsOrientationPreservingAtCore (Φ ∘ SolidTorus.scale r hr₀.le hr₁) o ↔
      IsOrientationPreservingAtCore Φ o := by
  have hvol : ∀ L : ℂ × ℝ →L[ℝ] E,
      o.volumeForm ![((Φ ∘ SolidTorus.scale r hr₀.le hr₁) (0, 1) : E),
        (L.comp (SolidTorus.scaleCoord r)) (1, 0),
        (L.comp (SolidTorus.scaleCoord r)) (I, 0),
        (L.comp (SolidTorus.scaleCoord r)) (0, 1)] =
        r ^ 2 * o.volumeForm ![(Φ (0, 1) : E), L (1, 0), L (I, 0), L (0, 1)] := by
    intro L
    have htuple : ![((Φ ∘ SolidTorus.scale r hr₀.le hr₁) (0, 1) : E),
        (L.comp (SolidTorus.scaleCoord r)) (1, 0),
        (L.comp (SolidTorus.scaleCoord r)) (I, 0),
        (L.comp (SolidTorus.scaleCoord r)) (0, 1)] =
        ![(Φ (0, 1) : E), r • L (1, 0) + (0 : ℝ) • L (I, 0),
          (-(0 : ℝ)) • L (1, 0) + r • L (I, 0), L (0, 1)] := by
      ext i : 1
      fin_cases i
      · simp [SolidTorus.scale_zero_pt]
      · simp [← L.map_smul]
      · simp [← L.map_smul]
      · simp
    rw [htuple, volumeForm_plane_rotation]
    ring
  rw [isOrientationPreservingAtCore_iff, isOrientationPreservingAtCore_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨L', hL', hpos⟩
    have hLS : (L'.comp (SolidTorus.scaleCoord r⁻¹)).comp (SolidTorus.scaleCoord r) = L' := by
      rw [ContinuousLinearMap.comp_assoc, SolidTorus.scaleCoord_comp_scaleCoord,
        inv_mul_cancel₀ hr₀.ne', SolidTorus.scaleCoord_one, ContinuousLinearMap.comp_id]
    rw [← hLS] at hL' hpos
    have hL : HasFDerivAt (TauCeti.SolidTorus.coreReading fun q ↦ (Φ q : E))
        (L'.comp (SolidTorus.scaleCoord r⁻¹)) 0 :=
      (SolidTorus.hasFDerivAt_coreReading_comp_scale_iff _ _ hr₀ hr₁).mp hL'
    rw [hvol, mul_pos_iff_of_pos_left (sq_pos_of_pos hr₀)] at hpos
    exact ⟨L'.comp (SolidTorus.scaleCoord r⁻¹), hL, hpos⟩
  · rintro ⟨L, hL, hpos⟩
    refine ⟨L.comp (SolidTorus.scaleCoord r),
      SolidTorus.hasFDerivAt_coreReading_comp_scale hL hr₀.le hr₁, ?_⟩
    rw [hvol]
    exact mul_pos (sq_pos_of_pos hr₀) hpos

/-- Shrinking a solid torus to half its radius (`TauCeti.SolidTorus.halve`) preserves core
orientation. -/
@[simp]
theorem isOrientationPreservingAtCore_comp_halve_iff :
    IsOrientationPreservingAtCore (Φ ∘ TauCeti.SolidTorus.halve) o ↔
      IsOrientationPreservingAtCore Φ o := by
  rw [← SolidTorus.coe_scale_half]
  exact isOrientationPreservingAtCore_comp_scale_iff (by norm_num) (by norm_num)

private theorem isOrientationPreservingAtCore_rotate_fst (hΦ : IsOrientationPreservingAtCore Φ o)
    (α : Circle) :
    IsOrientationPreservingAtCore
      (fun p : SolidTorus ↦ Φ (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * p.1, p.2)) o := by
  obtain ⟨L, hL, hpos⟩ := isOrientationPreservingAtCore_iff.mp hΦ
  refine isOrientationPreservingAtCore_iff.mpr ⟨L.comp (SolidTorus.rotateCoord α),
    SolidTorus.hasFDerivAt_coreReading_rotate_fst hL α, ?_⟩
  have h0 : (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * (0 : closedBall (0 : ℂ) 1),
      (1 : Circle)) =
      ((0 : closedBall (0 : ℂ) 1), (1 : Circle)) := Prod.ext (Subtype.ext (by simp)) rfl
  have htuple : ![(Φ (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * 0, 1) : E),
      (L.comp (SolidTorus.rotateCoord α)) (1, 0),
      (L.comp (SolidTorus.rotateCoord α)) (I, 0),
      (L.comp (SolidTorus.rotateCoord α)) (0, 1)] =
      ![(Φ (0, 1) : E), (α : ℂ).re • L (1, 0) + (α : ℂ).im • L (I, 0),
        (-(α : ℂ).im) • L (1, 0) + (α : ℂ).re • L (I, 0), L (0, 1)] := by
    ext i : 1
    fin_cases i
    · exact congrArg (fun p ↦ (Φ p : E)) h0
    · dsimp; rw [← L.map_smul, ← L.map_smul, ← L.map_add]
      exact congrArg L (Prod.ext (Complex.ext (by simp) (by simp)) (by simp))
    · dsimp; rw [← L.map_smul, ← L.map_smul, ← L.map_add]
      exact congrArg L (Prod.ext (Complex.ext (by simp) (by simp)) (by simp))
    · simp
  rwa [htuple, volumeForm_plane_rotation, Circle.re_sq_add_im_sq α, one_mul]

/-- Rotating the meridian disc by `α ∈ S¹` preserves core orientation: `(w, z) ↦ Φ (α * w, z)`
preserves orientation `o` at its core point if and only if `Φ` does. -/
@[simp]
theorem isOrientationPreservingAtCore_rotate_fst_iff (α : Circle) :
    IsOrientationPreservingAtCore
        (fun p : SolidTorus ↦ Φ (⟨(α : ℂ), sphere_subset_closedBall α.property⟩ * p.1, p.2)) o ↔
      IsOrientationPreservingAtCore Φ o := by
  refine ⟨fun h ↦ ?_, fun h ↦ isOrientationPreservingAtCore_rotate_fst h α⟩
  convert isOrientationPreservingAtCore_rotate_fst h α⁻¹ using 1
  funext p
  refine congrArg Φ (Prod.ext (Subtype.ext ?_) rfl)
  simp [← mul_assoc]

private theorem isOrientationPreservingAtCore_comp_prodMap_inv_of_neg
    (hΦ : IsOrientationPreservingAtCore Φ (-o)) :
    IsOrientationPreservingAtCore (Φ ∘ Prod.map id Inv.inv) o := by
  obtain ⟨L, hL, hneg⟩ := isOrientationPreservingAtCore_neg_iff.mp hΦ
  refine isOrientationPreservingAtCore_iff.mpr
    ⟨L.comp SolidTorus.invCoord, SolidTorus.hasFDerivAt_coreReading_comp_prodMap_inv hL, ?_⟩
  set w := ![(Φ (0, 1) : E), L (1, 0), L (I, 0), L (0, 1)]
  have hw : ![((Φ ∘ Prod.map id Inv.inv) (0, 1) : E),
      (L.comp SolidTorus.invCoord) (1, 0), (L.comp SolidTorus.invCoord) (I, 0),
      (L.comp SolidTorus.invCoord) (0, 1)] =
      Function.update w 3 (-w 3) := by
    ext i : 1
    fin_cases i <;> simp [w, ← L.map_neg, Prod.neg_mk]
  rw [hw, o.volumeForm.map_update_neg, Function.update_eq_self]
  exact neg_pos.mpr hneg

/-- Longitudinal inversion `(w, z) ↦ (w, z⁻¹)` reverses core orientation:
`Φ ∘ Prod.map id Inv.inv` preserves `o` at its core point if and only if `Φ` preserves `-o`. -/
@[simp]
theorem isOrientationPreservingAtCore_comp_prodMap_inv_iff :
    IsOrientationPreservingAtCore (Φ ∘ Prod.map id Inv.inv) o ↔
      IsOrientationPreservingAtCore Φ (-o) := by
  refine ⟨fun h ↦ ?_, isOrientationPreservingAtCore_comp_prodMap_inv_of_neg⟩
  have h' := isOrientationPreservingAtCore_comp_prodMap_inv_of_neg
    (Φ := Φ ∘ Prod.map id Inv.inv) (o := -o) (by rwa [_root_.neg_neg o])
  have hfun : (Φ ∘ Prod.map id Inv.inv) ∘ Prod.map id Inv.inv = Φ := funext fun ⟨_, _⟩ ↦ by simp
  rwa [hfun] at h'

/-- Simultaneous longitudinal inversion and meridian-disc conjugation
`Φ ∘ Prod.map id Inv.inv ∘ TauCeti.SolidTorus.conjDisc` preserves core orientation. -/
theorem isOrientationPreservingAtCore_comp_prodMap_inv_comp_conjDisc_iff :
    IsOrientationPreservingAtCore (Φ ∘ Prod.map id Inv.inv ∘ TauCeti.SolidTorus.conjDisc) o ↔
      IsOrientationPreservingAtCore Φ o := by
  rw [← Function.comp_assoc, isOrientationPreservingAtCore_comp_conjDisc_iff,
    isOrientationPreservingAtCore_comp_prodMap_inv_iff, _root_.neg_neg o]

/-- Simultaneous meridian-disc conjugation and longitudinal inversion
`Φ ∘ TauCeti.SolidTorus.conjDisc ∘ Prod.map id Inv.inv` preserves core orientation. -/
theorem isOrientationPreservingAtCore_comp_conjDisc_comp_prodMap_inv_iff :
    IsOrientationPreservingAtCore (Φ ∘ TauCeti.SolidTorus.conjDisc ∘ Prod.map id Inv.inv) o ↔
      IsOrientationPreservingAtCore Φ o := by
  rw [← Function.comp_assoc, isOrientationPreservingAtCore_comp_prodMap_inv_iff,
    isOrientationPreservingAtCore_comp_conjDisc_iff, _root_.neg_neg o]

end FramingSymmetries

/-! ### Ambient orthogonal isometries and hyperplane reflections -/

section SphereTransport

variable {R V W : Type*} [Semiring R] [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
  [Module R V] [Module R W]

/-- Transporting a solid torus neighbourhood in a unit sphere along a linear isometric equivalence
`U` yields a solid torus neighbourhood of the transported core circle. -/
theorem IsSolidTorusNeighborhood.unitSphereIsometryEquiv_comp
    {f : Circle → sphere (0 : V) 1} {Φ : SolidTorus → sphere (0 : V) 1}
    (h : IsSolidTorusNeighborhood f Φ) (U : V ≃ₗᵢ[R] W) :
    IsSolidTorusNeighborhood (U.unitSphereIsometryEquiv ∘ f) (U.unitSphereIsometryEquiv ∘ Φ) :=
  h.comp U.unitSphereIsometryEquiv.toHomeomorph.isOpenEmbedding

end SphereTransport

section LinearIsometryFDeriv

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

private theorem coreReading_unitSphereIsometryEquiv_comp (U : E ≃ₗᵢ[ℝ] E')
    (Φ : SolidTorus → sphere (0 : E) 1) :
    TauCeti.SolidTorus.coreReading (fun q ↦ (U.unitSphereIsometryEquiv (Φ q) : E')) =
      (U.toContinuousLinearEquiv : E →L[ℝ] E') ∘
        TauCeti.SolidTorus.coreReading (fun q ↦ (Φ q : E)) := by
  funext v
  by_cases hv : ‖v.1‖ ≤ 1
  · rw [TauCeti.SolidTorus.coreReading_of_norm_le _ hv, Function.comp_apply,
      TauCeti.SolidTorus.coreReading_of_norm_le _ hv,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
    rfl
  · rw [TauCeti.SolidTorus.coreReading_of_not_norm_le _ hv, Function.comp_apply,
      TauCeti.SolidTorus.coreReading_of_not_norm_le _ hv, map_zero]

/-- Postcomposing `Φ : D² × S¹ → S(E)` with `U.unitSphereIsometryEquiv` postcomposes the Fréchet
derivative of `TauCeti.SolidTorus.coreReading` at `0` with `U`. -/
theorem hasFDerivAt_coreReading_unitSphereIsometryEquiv_comp_iff
    (U : E ≃ₗᵢ[ℝ] E') (Φ : SolidTorus → sphere (0 : E) 1) (L : ℂ × ℝ →L[ℝ] E) :
    HasFDerivAt (TauCeti.SolidTorus.coreReading fun q ↦ (U.unitSphereIsometryEquiv (Φ q) : E'))
        ((U.toContinuousLinearEquiv : E →L[ℝ] E').comp L) 0 ↔
      HasFDerivAt (TauCeti.SolidTorus.coreReading fun q ↦ (Φ q : E)) L 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsymm : TauCeti.SolidTorus.coreReading (fun q ↦ (Φ q : E)) =
        (U.symm.toContinuousLinearEquiv : E' →L[ℝ] E) ∘
          TauCeti.SolidTorus.coreReading (fun q ↦ (U.unitSphereIsometryEquiv (Φ q) : E')) := by
      rw [coreReading_unitSphereIsometryEquiv_comp]
      exact funext fun _ ↦ (U.symm_apply_apply _).symm
    rw [hsymm]
    have h' := ((U.symm.toContinuousLinearEquiv : E' →L[ℝ] E).hasFDerivAt (x :=
      TauCeti.SolidTorus.coreReading (fun q ↦ (U.unitSphereIsometryEquiv (Φ q) : E')) 0)).comp 0 h
    convert h' using 1
    exact ContinuousLinearMap.ext fun v ↦ (U.symm_apply_apply (L v)).symm
  · rw [coreReading_unitSphereIsometryEquiv_comp]
    exact (U.toContinuousLinearEquiv : E →L[ℝ] E').hasFDerivAt.comp 0 h

end LinearIsometryFDeriv

section LinearIsometryOrientation

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 4)] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [Fact (Module.finrank ℝ E' = 4)]

private theorem isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_map
    (U : E ≃ₗᵢ[ℝ] E') {Φ : SolidTorus → sphere (0 : E) 1} {o : Orientation ℝ E (Fin 4)}
    (hΦ : IsOrientationPreservingAtCore Φ o) :
    IsOrientationPreservingAtCore (U.unitSphereIsometryEquiv ∘ Φ)
      (Orientation.map (Fin 4) U.toLinearEquiv o) := by
  obtain ⟨L, hL, hpos⟩ := isOrientationPreservingAtCore_iff.mp hΦ
  let L' : ℂ × ℝ →L[ℝ] E' := (U.toContinuousLinearEquiv : E →L[ℝ] E').comp L
  refine isOrientationPreservingAtCore_iff.mpr ⟨L',
    (hasFDerivAt_coreReading_unitSphereIsometryEquiv_comp_iff U Φ L).mpr hL, ?_⟩
  rw [o.volumeForm_map U]
  have hvec : U.symm ∘ ![((U.unitSphereIsometryEquiv ∘ Φ) (0, 1) : E'),
      L' (1, 0), L' (I, 0), L' (0, 1)] =
      ![(Φ (0, 1) : E), L (1, 0), L (I, 0), L (0, 1)] := by
    ext i : 1; fin_cases i <;> simp [L']
  rwa [hvec]

/-- Transporting `Φ : D² × S¹ → S(E)` by a linear isometric equivalence `U : E ≃ₗᵢ[ℝ] E'` preserves
core orientation with respect to `Orientation.map (Fin 4) U.toLinearEquiv o`. -/
@[simp]
theorem isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_map_iff
    (U : E ≃ₗᵢ[ℝ] E') {Φ : SolidTorus → sphere (0 : E) 1} {o : Orientation ℝ E (Fin 4)} :
    IsOrientationPreservingAtCore (U.unitSphereIsometryEquiv ∘ Φ)
        (Orientation.map (Fin 4) U.toLinearEquiv o) ↔
      IsOrientationPreservingAtCore Φ o := by
  refine ⟨fun h ↦ ?_, isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_map U⟩
  have h' := isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_map U.symm h
  have hfun : U.symm.unitSphereIsometryEquiv ∘ (U.unitSphereIsometryEquiv ∘ Φ) = Φ := by
    funext p; ext1; simp
  have horient : Orientation.map (Fin 4) U.symm.toLinearEquiv
      (Orientation.map (Fin 4) U.toLinearEquiv o) = o := by
    rw [LinearIsometryEquiv.toLinearEquiv_symm, ← Orientation.map_symm, Equiv.symm_apply_apply]
  rwa [hfun, horient] at h'

/-- An orientation-preserving linear isometric equivalence (`U_* o = o'`) preserves the core
orientation condition of solid tori in the unit three-sphere. -/
theorem isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq
    {U : E ≃ₗᵢ[ℝ] E'} {o : Orientation ℝ E (Fin 4)} {o' : Orientation ℝ E' (Fin 4)}
    (ho : Orientation.map (Fin 4) U.toLinearEquiv o = o')
    {Φ : SolidTorus → sphere (0 : E) 1} :
    IsOrientationPreservingAtCore (U.unitSphereIsometryEquiv ∘ Φ) o' ↔
      IsOrientationPreservingAtCore Φ o := by
  rw [← ho, isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_map_iff]

/-- An orientation-reversing linear isometric equivalence (`U_* o = -o'`) reverses the core
orientation condition of solid tori in the unit three-sphere. -/
theorem isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq_neg
    {U : E ≃ₗᵢ[ℝ] E'} {o : Orientation ℝ E (Fin 4)} {o' : Orientation ℝ E' (Fin 4)}
    (ho : Orientation.map (Fin 4) U.toLinearEquiv o = -o')
    {Φ : SolidTorus → sphere (0 : E) 1} :
    IsOrientationPreservingAtCore (U.unitSphereIsometryEquiv ∘ Φ) o' ↔
      IsOrientationPreservingAtCore Φ (-o) := by
  have ho' : Orientation.map (Fin 4) U.toLinearEquiv (-o) = o' := by
    rw [Orientation.map_neg, ho, _root_.neg_neg o']
  exact isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq ho'

/-- Composing an orientation-reversing ambient linear isometry (`U_* o = -o'`) with meridian-disc
conjugation `TauCeti.SolidTorus.conjDisc` preserves core orientation. -/
theorem isOrientationPreservingAtCore_comp_conjDisc_iff_of_map_eq_neg
    {U : E ≃ₗᵢ[ℝ] E'} {o : Orientation ℝ E (Fin 4)} {o' : Orientation ℝ E' (Fin 4)}
    (ho : Orientation.map (Fin 4) U.toLinearEquiv o = -o')
    {Φ : SolidTorus → sphere (0 : E) 1} :
    IsOrientationPreservingAtCore (U.unitSphereIsometryEquiv ∘ Φ ∘ TauCeti.SolidTorus.conjDisc) o' ↔
      IsOrientationPreservingAtCore Φ o := by
  rw [isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq_neg ho,
    isOrientationPreservingAtCore_comp_conjDisc_iff, _root_.neg_neg o]

end LinearIsometryOrientation
section HyperplaneReflection

/-- In a finite-dimensional real inner product space of positive dimension `n + 1`, reflection
across the hyperplane orthogonal to any nonzero vector reverses every orientation. -/
theorem orientation_map_reflection_orthogonal_singleton
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    [Fact (Module.finrank ℝ V = n + 1)] {v : V} (hv : v ≠ 0)
    (o : Orientation ℝ V (Fin (n + 1))) :
    Orientation.map (Fin (n + 1)) (ℝ ∙ v)ᗮ.reflection.toLinearEquiv o = -o := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  rw [o.map_eq_neg_iff_det_neg _ (by simp [Fact.out (p := Module.finrank ℝ V = n + 1)]),
    ← LinearEquiv.coe_det, linearEquiv_det_reflection_orthogonal_singleton hv]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 4)]

/-- Reflecting `S(E)` across the hyperplane orthogonal to a nonzero vector `v ∈ E` reverses core
orientation. -/
theorem isOrientationPreservingAtCore_reflection_comp_iff {v : E} (hv : v ≠ 0)
    {Φ : SolidTorus → sphere (0 : E) 1} {o : Orientation ℝ E (Fin 4)} :
    IsOrientationPreservingAtCore ((ℝ ∙ v)ᗮ.reflection.unitSphereIsometryEquiv ∘ Φ) o ↔
      IsOrientationPreservingAtCore Φ (-o) :=
  isOrientationPreservingAtCore_unitSphereIsometryEquiv_comp_iff_of_map_eq_neg
    (orientation_map_reflection_orthogonal_singleton hv o)

/-- Reflecting `S(E)` across `(ℝ ∙ v)ᗮ` (`v ≠ 0`) while conjugating the meridian disc preserves core
orientation. -/
theorem isOrientationPreservingAtCore_reflection_comp_conjDisc_iff {v : E} (hv : v ≠ 0)
    {Φ : SolidTorus → sphere (0 : E) 1} {o : Orientation ℝ E (Fin 4)} :
    IsOrientationPreservingAtCore
        ((ℝ ∙ v)ᗮ.reflection.unitSphereIsometryEquiv ∘ Φ ∘ TauCeti.SolidTorus.conjDisc) o ↔
      IsOrientationPreservingAtCore Φ o :=
  isOrientationPreservingAtCore_comp_conjDisc_iff_of_map_eq_neg
    (orientation_map_reflection_orthogonal_singleton hv o)

end HyperplaneReflection

/-! ### Mirror reflection in `S³ ⊆ EuclideanSpace ℝ (Fin 4)` and explicit witnesses -/

section Mirror

-- Scoped locally to `section Mirror` to supply the `Fact (finrank = n + 1)` instance for
-- `EuclideanSpace ℝ (Fin (n + 1))` without polluting global typeclass search.
attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Reflecting `EuclideanSpace ℝ ι` across the hyperplane `(ℝ ∙ eᵢ)ᗮ` negates the `i`-th coordinate
and preserves all other coordinates. -/
@[simp]
theorem reflection_orthogonal_singleton_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (w : EuclideanSpace ℝ ι) (j : ι) :
    (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection w j = if j = i then -w j else w j := by
  rw [Submodule.reflection_orthogonal_apply, PiLp.neg_apply,
    EuclideanSpace.reflection_singleton_single_apply]
  split_ifs <;> simp

/-- The mirror reflection across `xₙ = 0` on `EuclideanSpace ℝ (Fin (n + 1))` reverses every
orientation, and in particular maps `(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation` to its
negation. -/
@[simp]
theorem orientation_map_reflection_single_last (n : ℕ)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    Orientation.map (Fin (n + 1))
        (ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.toLinearEquiv o = -o :=
  orientation_map_reflection_orthogonal_singleton (by simp) o

/-- Reflecting `S³ ⊆ ℝ⁴` across the last-coordinate hyperplane `x₃ = 0` reverses core orientation:
`M_S ∘ Φ` preserves `o` at its core point if and only if `Φ` preserves `-o`. -/
@[simp]
theorem isOrientationPreservingAtCore_mirror_comp_iff
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4)} :
    IsOrientationPreservingAtCore
        ((ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
          Φ) o ↔
      IsOrientationPreservingAtCore Φ (-o) :=
  isOrientationPreservingAtCore_reflection_comp_iff (by simp)

/-- Reflecting `S³ ⊆ ℝ⁴` across the last-coordinate hyperplane `x₃ = 0` while conjugating the
meridian disc (`M_S ∘ Φ ∘ TauCeti.SolidTorus.conjDisc`) preserves core orientation. -/
theorem isOrientationPreservingAtCore_mirror_comp_conjDisc_iff
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4)} :
    IsOrientationPreservingAtCore
        ((ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
          Φ ∘ TauCeti.SolidTorus.conjDisc) o ↔
      IsOrientationPreservingAtCore Φ o :=
  isOrientationPreservingAtCore_reflection_comp_conjDisc_iff (by simp)

/-- Reflecting a solid torus neighbourhood of a smooth knot `K` in `Sⁿ ⊆ ℝⁿ⁺¹` across `xₙ = 0`
yields a solid torus neighbourhood of `K.mirror`. -/
theorem IsSolidTorusNeighborhood.mirror {n : ℕ}
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hΦ : IsSolidTorusNeighborhood K Φ) :
    IsSolidTorusNeighborhood K.mirror
    ((ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘ Φ) := by
  have hK : ⇑K.mirror =
      (ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘ K :=
    funext fun z ↦ Subtype.ext (by simp)
  rw [hK]
  exact IsSolidTorusNeighborhood.unitSphereIsometryEquiv_comp hΦ _

/-- Reflecting a solid torus neighbourhood of `K` across `xₙ = 0` while conjugating the meridian
disc yields a solid torus neighbourhood of `K.mirror`. -/
theorem IsSolidTorusNeighborhood.mirror_comp_conjDisc {n : ℕ}
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hΦ : IsSolidTorusNeighborhood K Φ) :
    IsSolidTorusNeighborhood K.mirror
      ((ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
        Φ ∘ TauCeti.SolidTorus.conjDisc) := by
  rw [← Function.comp_assoc]
  exact (IsSolidTorusNeighborhood.mirror hΦ).comp_conjDisc

/-- If `Φ` is a solid torus neighbourhood of a smooth knot `K` in `S³ ⊆ ℝ⁴` preserving orientation
`o` (in particular `(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation`) at its core point,
then reflecting `S³` across `x₃ = 0` while conjugating the meridian disc yields a solid torus
neighbourhood of `K.mirror` preserving `o` at its core point. -/
theorem IsSolidTorusNeighborhood.mirror_conjDisc_isOrientationPreservingAtCore
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4)}
    (hΦ : IsSolidTorusNeighborhood K Φ) (ho : IsOrientationPreservingAtCore Φ o) :
    IsSolidTorusNeighborhood K.mirror
        ((ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
          Φ ∘ TauCeti.SolidTorus.conjDisc) ∧
      IsOrientationPreservingAtCore
        ((ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
          Φ ∘ TauCeti.SolidTorus.conjDisc) o :=
  ⟨IsSolidTorusNeighborhood.mirror_comp_conjDisc hΦ,
    isOrientationPreservingAtCore_mirror_comp_conjDisc_iff.mpr ho⟩

/-- On the standard solid torus neighbourhood `unknotSolidTorus` of the unknot, reflecting `S³ ⊆ ℝ⁴`
across `x₃ = 0` agrees with precomposing by `TauCeti.SolidTorus.conjDisc`. -/
theorem mirror_comp_unknotSolidTorus :
    (ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
      unknotSolidTorus = unknotSolidTorus ∘ TauCeti.SolidTorus.conjDisc := by
  funext p
  ext1
  rw [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
    coe_unknotSolidTorus_apply, mirror_reflection_complexProdToEuclideanFour,
    Function.comp_apply, coe_unknotSolidTorus_apply, TauCeti.SolidTorus.coe_conjDisc_fst,
    TauCeti.SolidTorus.conjDisc_snd, norm_conj, ← Complex.conjCLE_apply, map_smul,
    Complex.conjCLE_apply]

/-- Reflecting `unknotSolidTorus` across `x₃ = 0` while conjugating the meridian disc recovers
`unknotSolidTorus` itself. -/
theorem mirror_comp_unknotSolidTorus_comp_conjDisc :
    (ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
      unknotSolidTorus ∘ TauCeti.SolidTorus.conjDisc = unknotSolidTorus := by
  rw [← Function.comp_assoc, mirror_comp_unknotSolidTorus, Function.comp_assoc]
  funext p
  simp

/-- Positive non-vacuity witness: for every `n ∈ ℤ`, twisting the standard unknot solid torus by
`TauCeti.SolidTorus.twist n` preserves the standard orientation of `ℝ⁴` at its core point. -/
theorem isOrientationPreservingAtCore_unknotSolidTorus_comp_twist (n : ℤ) :
    IsOrientationPreservingAtCore (unknotSolidTorus ∘ TauCeti.SolidTorus.twist n)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation :=
  (isOrientationPreservingAtCore_comp_twist_iff n).mpr
    isOrientationPreservingAtCore_unknotSolidTorus

/-- Negative non-vacuity witness: precomposing `unknotSolidTorus` with longitudinal inversion
`Prod.map id Inv.inv` does not preserve the standard orientation of `ℝ⁴` at its core point. -/
theorem not_isOrientationPreservingAtCore_unknotSolidTorus_comp_prodMap_inv :
    ¬IsOrientationPreservingAtCore (unknotSolidTorus ∘ Prod.map id Inv.inv)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation :=
  isOrientationPreservingAtCore_unknotSolidTorus.not_neg ∘
    isOrientationPreservingAtCore_comp_prodMap_inv_iff.mp

/-- Negative non-vacuity witness: reflecting `unknotSolidTorus` across `x₃ = 0` without conjugating
the meridian disc does not preserve the standard orientation of `ℝ⁴` at its core point. -/
theorem not_isOrientationPreservingAtCore_mirror_comp_unknotSolidTorus :
    ¬IsOrientationPreservingAtCore
      ((ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereIsometryEquiv ∘
        unknotSolidTorus)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation :=
  isOrientationPreservingAtCore_unknotSolidTorus.not_neg ∘
    isOrientationPreservingAtCore_mirror_comp_iff.mp

end Mirror
end PaperLib.LowDimTopology
