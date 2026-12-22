module

public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Exterior

import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import all TauCeti.LowDimTopology.SolidTorusNeighborhood.Exterior

/-!
# Radial Scaling, Collar Decompositions, and Shrunken Knot Exteriors

This module develops the radial collar geometry of solid torus neighbourhoods `Φ : D² × S¹ → X` of
framed knots `f : S¹ → X` in Hausdorff spaces:

1. **Radial scaling semigroup (`PaperLib.LowDimTopology.SolidTorus.scale`)**: for `0 ≤ r ≤ 1`, the
   map `(w, z) ↦ (r • w, z)` forms a multiplicative submonoid of `C(SolidTorus, SolidTorus)` with
   identity `scale 1`, absorbing core projection `scale 0`, half-radius specialization
   `TauCeti.SolidTorus.halve`, commutation with meridian-disc twists `TauCeti.SolidTorus.twist`
   and reflection `TauCeti.SolidTorus.conjDisc`, closed embeddings for `0 < r ≤ 1`, preservation of
   `IsSolidTorusNeighborhood`, and antitone inclusions of `knotExterior` (strict for
   `0 < r₁ < r₂ ≤ 1`).
2. **Piecewise-affine radial rescaling
   (`PaperLib.LowDimTopology.SolidTorus.radialRescaleHomeomorph`)**: for radii `r₁, r₂ ∈ (0, 1)`,
   rescaling the radial coordinate piecewise affinely on `[0, r₁]` and `[r₁, 1]` yields a
   self-homeomorphism of `SolidTorus` fixing the core `{0} × S¹` and the boundary torus `∂D² × S¹`
   pointwise while intertwining `scale r₁` with `scale r₂`.
3. **Ambient radial equivalence and shrunken exteriors (`ambientRadialHomeomorph`,
   `shrunkenExteriorHomeomorph`)**: in a Hausdorff ambient space `X`, gluing the identity on
   `knotExterior (Φ := Φ)` with `Φ ∘ radialRescaleHomeomorph` along `∂D² × S¹` yields an ambient
   homeomorphism `X ≃ₜ X` fixing `knotExterior (Φ := Φ)` and `f` pointwise and restricting to a
   boundary-preserving homeomorphism between the shrunken exteriors for `r₁` and `r₂` (in
   particular identifying every `r ∈ (0, 1)` shrunken exterior with the half-radius exterior of
   `TauCeti.SolidTorus.halve`).
4. **Annular collar decomposition and strong deformation retraction
   (`PaperLib.LowDimTopology.SolidTorus.annulusHomeomorph`, `collarHomeomorph`, `collarRetract`,
   `collarRetractHomotopy`, `collarHomotopyEquiv`)**: for `0 < r`, polar coordinates identify
   `(S¹ × S¹) × [r, 1]` with `{p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}`, decomposing for `0 < r ≤ 1` the
   shrunken knot exterior as `knotExterior (Φ := Φ) ∪ Φ '' {p | r ≤ ‖(p.1 : ℂ)‖}` along
   `frontier (knotExterior (Φ := Φ))` and yielding a radial strong deformation retraction and
   homotopy equivalence onto `knotExterior (Φ := Φ)`.
5. **Half-radius logistic bicollar (`range_halveBicollar_eq`,
   `IsSolidTorusNeighborhood.range_halveBicollar_eq_image_sdiff_range`)**: explicit evaluation and
   exact punctured-open-tube range characterization of `TauCeti.halveBicollar Φ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LowDimTopology.SolidTorus.scale`,
  `PaperLib.LowDimTopology.SolidTorus.radialPiecewise`,
  `PaperLib.LowDimTopology.SolidTorus.radialRescaleHomeomorph`: radial scaling family,
  piecewise-affine `[0, 1]` rescaling function, and radial rescaling homeomorphism of `SolidTorus`.
* `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.ambientRadialHomeomorph`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.shrunkenExteriorHomeomorph`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.shrunkenExteriorHomeomorphHalve`: ambient
  radial homeomorphism and boundary-preserving homeomorphisms between shrunken knot exteriors.
* `PaperLib.LowDimTopology.SolidTorus.annulusHomeomorph`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.collarHomeomorph`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.collarRetract`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.collarRetractHomotopy`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.collarHomotopyEquiv`: polar annular collar
  homeomorphism, embedded collar homeomorphism, and radial strong deformation retraction.

## Main results

* `PaperLib.LowDimTopology.SolidTorus.scale_comp_scale`, `prodMap_id_scale`,
  `isClosedEmbedding_scale`, `IsSolidTorusNeighborhood.comp_scale`,
  `knotExterior_comp_scale_antitone`, `knotExterior_comp_scale_ssubset_id`: radial scaling
  semigroup laws, commutation symmetries, shrunken neighbourhoods, and strict monotonicity.
* `PaperLib.LowDimTopology.SolidTorus.radialPiecewise_comp`, `radialRescaleHomeomorph_trans`,
  `radialRescaleHomeomorph_boundaryInclusion`, `radialRescaleHomeomorph_scale`: groupoid
  composition, boundary-fixing, and scale-intertwining laws of piecewise-affine radial rescaling.
* `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.eq_ambientRadialHomeomorph`,
  `shrunkenExteriorHomeomorph_symm`, `shrunkenExteriorHomeomorphHalve`: uniqueness and boundary
  preservation across shrunken exteriors.
* `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.knotExterior_comp_scale_eq_union`,
  `knotExterior_inter_image_norm_ge`, `disjoint_frontier_comp_scale`, `collarRetractHomotopy`,
  `collarHomotopyEquiv`: collar decomposition, frontier intersection, and deformation retraction.
* `PaperLib.LowDimTopology.range_halveBicollar_eq`,
  `IsSolidTorusNeighborhood.range_halveBicollar_eq_image_sdiff_range`: exact punctured-open-tube
  range of `TauCeti.halveBicollar Φ`.

## References

- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley,
  CA, 1976, ISBN `0-914098-16-0`.
- M. B. Brown, *Locally Flat Imbeddings of Topological Manifolds*, Ann. of Math. **75** (1962),
  no. 2, 331–341, `doi:10.2307/1970177`.
* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).

## Tags

solid torus, radial scaling, collar neighborhood, knot exterior, homeomorphism
-/

public section

noncomputable section

open Metric Set Function Topology TauCeti
open scoped ComplexConjugate ContinuousMap unitInterval

namespace PaperLib.LowDimTopology

/-! ### Radial scaling semigroup and shrunken solid torus neighbourhoods -/

namespace SolidTorus

/-- Radial scaling `(w, z) ↦ (r • w, z)` of the closed solid torus `D² × S¹` by `r ∈ [0, 1]`. -/
def scale (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : C(SolidTorus, SolidTorus) where
  toFun p :=
    (⟨r • (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg hr₀]
      exact (mul_le_of_le_one_right hr₀ (mem_closedBall_zero_iff.mp p.1.property)).trans hr₁⟩, p.2)
  continuous_toFun :=
    (((continuous_subtypeVal.comp continuous_fst).const_smul r).subtype_mk _).prodMk continuous_snd

/-- Explicit point-level formula for `PaperLib.LowDimTopology.SolidTorus.scale`. -/
theorem scale_def (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    scale r hr₀ hr₁ p =
      (⟨r • (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg hr₀]
        exact (mul_le_of_le_one_right hr₀ (mem_closedBall_zero_iff.mp p.1.property)).trans hr₁⟩,
          p.2) :=
  (rfl)

/-- The complex meridian coordinate of `scale r hr₀ hr₁ p` is `r • (p.1 : ℂ)`. -/
@[simp, grind =]
theorem coe_scale_fst (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    ((scale r hr₀ hr₁ p).1 : ℂ) = r • (p.1 : ℂ) :=
  (rfl)

/-- Radial scaling leaves the longitudinal `Circle` coordinate unchanged. -/
@[simp, grind =]
theorem scale_snd (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    (scale r hr₀ hr₁ p).2 = p.2 :=
  (rfl)

/-- Radial scaling multiplies the meridian-disc norm by `r`. -/
theorem norm_coe_scale_fst (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    ‖((scale r hr₀ hr₁ p).1 : ℂ)‖ = r * ‖(p.1 : ℂ)‖ := by
  rw [coe_scale_fst, norm_smul, Real.norm_of_nonneg hr₀]

/-- Radial scaling by `0` collapses every point `(w, z)` onto the core point `(0, z)`. -/
@[simp]
theorem scale_zero_apply {hr₀ : (0 : ℝ) ≤ 0} {hr₁ : (0 : ℝ) ≤ 1} (p : SolidTorus) :
    scale 0 hr₀ hr₁ p = (0, p.2) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Radial scaling by `1` is the identity continuous map on `SolidTorus`. -/
@[simp]
theorem scale_one : scale 1 zero_le_one le_rfl = ContinuousMap.id SolidTorus := by
  ext p : 1
  exact Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Scaling by `1 / 2` has underlying function `TauCeti.SolidTorus.halve`. -/
theorem coe_scale_half :
    ⇑(scale 2⁻¹ (by norm_num) (by norm_num)) = TauCeti.SolidTorus.halve := by
  ext p : 1
  exact Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Radial scalings compose by multiplying their radii. -/
theorem scale_comp_scale {r s : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (scale r hr₀ hr₁).comp (scale s hs₀ hs₁) =
      scale (r * s) (mul_nonneg hr₀ hs₀) ((mul_le_of_le_one_right hr₀ hs₁).trans hr₁) := by
  ext p : 1
  exact Prod.ext (Subtype.ext (by simp [mul_smul])) (by simp)

/-- Pointwise form of the radial scaling semigroup law. -/
theorem scale_scale_apply {r s : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (p : SolidTorus) :
    scale r hr₀ hr₁ (scale s hs₀ hs₁ p) =
      scale (r * s) (mul_nonneg hr₀ hs₀) ((mul_le_of_le_one_right hr₀ hs₁).trans hr₁) p :=
  DFunLike.congr_fun (scale_comp_scale hr₀ hr₁ hs₀ hs₁) p

/-- Every radial scaling fixes the core circle `{0} × S¹` pointwise. -/
@[simp]
theorem scale_zero_pt (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (z : Circle) :
    scale r hr₀ hr₁ (0, z) = (0, z) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Radial scaling commutes with every meridian-disc twist `TauCeti.SolidTorus.twist`. -/
theorem twist_scale (n : ℤ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    TauCeti.SolidTorus.twist n (scale r hr₀ hr₁ p) =
      scale r hr₀ hr₁ (TauCeti.SolidTorus.twist n p) :=
  Prod.ext (Subtype.ext (by simp [mul_assoc])) (by simp)

/-- Radial scaling commutes with the meridian-disc reflection `TauCeti.SolidTorus.conjDisc`. -/
theorem conjDisc_scale (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    TauCeti.SolidTorus.conjDisc (scale r hr₀ hr₁ p) =
      scale r hr₀ hr₁ (TauCeti.SolidTorus.conjDisc p) :=
  Prod.ext (Subtype.ext (by simp [Complex.real_smul])) (by simp)

/-- Radial scaling commutes with every longitudinal reparametrization `Prod.map id g`. -/
theorem prodMap_id_scale (g : Circle → Circle) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (p : SolidTorus) :
    Prod.map id g (scale r hr₀ hr₁ p) = scale r hr₀ hr₁ (Prod.map id g p) :=
  (rfl)

/-- For `0 < r ≤ 1`, radial scaling by `r` is injective. -/
theorem scale_injective {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    Injective (scale r hr₀.le hr₁) := by
  intro p q hpq
  have h1 : r • (p.1 : ℂ) = r • (q.1 : ℂ) := by
    simpa only [coe_scale_fst] using congrArg (fun x : SolidTorus ↦ (x.1 : ℂ)) hpq
  have h2 : p.2 = q.2 := by
    simpa only [scale_snd] using congrArg Prod.snd hpq
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ hr₀.ne' h1)) h2

/-- For `0 < r ≤ 1`, radial scaling by `r` is a closed embedding of `SolidTorus` into itself. -/
theorem isClosedEmbedding_scale {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    IsClosedEmbedding (scale r hr₀.le hr₁) :=
  (scale r hr₀.le hr₁).continuous.isClosedEmbedding (scale_injective hr₀ hr₁)

/-- For `0 < r ≤ 1`, radial scaling by `r` is a topological embedding of `SolidTorus`. -/
theorem isEmbedding_scale {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    IsEmbedding (scale r hr₀.le hr₁) :=
  (isClosedEmbedding_scale hr₀ hr₁).isEmbedding

/-- For `0 < r ≤ 1`, the range of `scale r` is the closed solid torus of meridian radius `r`. -/
theorem range_scale {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    range (scale r hr₀.le hr₁) = {p : SolidTorus | ‖(p.1 : ℂ)‖ ≤ r} := by
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    rw [mem_ofPred_eq, norm_coe_scale_fst]
    exact mul_le_of_le_one_right hr₀.le (mem_closedBall_zero_iff.mp q.1.property)
  · rw [mem_ofPred_eq] at hp
    have hw : ‖r⁻¹ • (p.1 : ℂ)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact (inv_mul_le_one₀ hr₀).mpr hp
    refine ⟨(⟨r⁻¹ • (p.1 : ℂ), mem_closedBall_zero_iff.mpr hw⟩, p.2), Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [coe_scale_fst]
      exact smul_inv_smul₀ hr₀.ne' (p.1 : ℂ)
    · simp

/-- For `0 < r ≤ 1`, radial scaling maps the open unit solid torus onto `{p | ‖p.1‖ < r}`. -/
theorem image_scale_setOf_norm_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    scale r hr₀.le hr₁ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      {p : SolidTorus | ‖(p.1 : ℂ)‖ < r} := by
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    rw [mem_ofPred_eq, norm_coe_scale_fst]
    exact mul_lt_of_lt_one_right hr₀ (mem_ofPred_eq.mp hq)
  · rw [mem_ofPred_eq] at hp
    have hw : ‖r⁻¹ • (p.1 : ℂ)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact (inv_mul_lt_one₀ hr₀).mpr hp
    refine ⟨(⟨r⁻¹ • (p.1 : ℂ), mem_closedBall_zero_iff.mpr hw.le⟩, p.2), hw,
      Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [coe_scale_fst]
      exact smul_inv_smul₀ hr₀.ne' (p.1 : ℂ)
    · simp

/-- For every `0 ≤ r ≤ 1`, radial scaling maps the open unit solid torus into itself. -/
theorem mapsTo_scale_setOf_norm_lt_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    MapsTo (scale r hr₀ hr₁) {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}
      {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  intro p hp
  rw [mem_ofPred_eq, norm_coe_scale_fst]
  rcases hr₀.eq_or_lt with rfl | hr_pos
  · simp
  · exact (mul_lt_of_lt_one_right hr_pos (mem_ofPred_eq.mp hp)).trans_le hr₁

/-- The identity map on `SolidTorus` is a solid torus neighbourhood of its core circle. -/
theorem isSolidTorusNeighborhood_id :
    IsSolidTorusNeighborhood (fun z : Circle ↦ ((0, z) : SolidTorus)) id where
  isEmbedding := IsEmbedding.id
  apply_zero _ := rfl
  isOpen_image := by
    rw [image_id]
    exact isOpen_lt (continuous_subtypeVal.comp continuous_fst).norm continuous_const

end SolidTorus

/-- Shrinking a solid torus neighbourhood by `r ∈ (0, 1]` yields another solid torus neighbourhood
of the same loop. -/
theorem IsSolidTorusNeighborhood.comp_scale {X : Type*} [TopologicalSpace X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    TauCeti.IsSolidTorusNeighborhood f (Φ ∘ SolidTorus.scale r hr₀.le hr₁) where
  isEmbedding := h.isEmbedding.comp (SolidTorus.isEmbedding_scale hr₀ hr₁)
  apply_zero z := by rw [Function.comp_apply, SolidTorus.scale_zero_pt, h.apply_zero]
  isOpen_image := by
    rw [image_comp, SolidTorus.image_scale_setOf_norm_lt_one hr₀ hr₁]
    have hO : IsOpen {p : SolidTorus | ‖(p.1 : ℂ)‖ < r} :=
      isOpen_lt (continuous_subtypeVal.comp continuous_fst).norm continuous_const
    have hemb := h.isOpenEmbedding_comp hO.isOpenEmbedding_subtypeVal (by
      rintro _ ⟨p, rfl⟩
      exact (mem_ofPred_eq.mp p.property).trans_le hr₁)
    have hopen := hemb.isOpen_range
    rwa [range_comp, Subtype.range_coe] at hopen

/-- Shrinking the radius enlarges the knot exterior: for `0 ≤ r₁ ≤ r₂ ≤ 1`, the exterior of
`Φ ∘ scale r₂` is contained in the exterior of `Φ ∘ scale r₁`. -/
theorem knotExterior_comp_scale_antitone {X : Type*} (Φ : SolidTorus → X)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₁ : r₂ ≤ 1) :
    knotExterior (Φ := Φ ∘ SolidTorus.scale r₂ (hr₁₀.trans hr₁₂) hr₂₁) ⊆
      knotExterior (Φ := Φ ∘ SolidTorus.scale r₁ hr₁₀ (hr₁₂.trans hr₂₁)) := by
  intro x hx
  rw [mem_knotExterior] at hx ⊢
  rintro ⟨p, hp, rfl⟩
  apply hx
  rcases (hr₁₀.trans hr₁₂).eq_or_lt with hr₂_zero | hr₂_pos
  · have hr₁_zero : r₁ = 0 := le_antisymm (hr₁₂.trans_eq hr₂_zero.symm) hr₁₀
    subst hr₁_zero hr₂_zero
    exact ⟨p, hp, rfl⟩
  · have hs₀ : 0 ≤ r₁ / r₂ := div_nonneg hr₁₀ hr₂_pos.le
    have hs₁ : r₁ / r₂ ≤ 1 := (div_le_one hr₂_pos).mpr hr₁₂
    refine ⟨SolidTorus.scale (r₁ / r₂) hs₀ hs₁ p,
      SolidTorus.mapsTo_scale_setOf_norm_lt_one hs₀ hs₁ hp, ?_⟩
    simp only [Function.comp_apply, SolidTorus.scale_scale_apply]
    congr 1
    exact Prod.ext (Subtype.ext (by simp [mul_div_cancel₀ r₁ hr₂_pos.ne'])) (by simp)

/-- Every radially shrunken knot exterior contains the unshrunken knot exterior. -/
theorem knotExterior_subset_comp_scale {X : Type*} (Φ : SolidTorus → X)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    knotExterior (Φ := Φ) ⊆ knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀ hr₁) := by
  have hsub := knotExterior_comp_scale_antitone Φ hr₀ hr₁ le_rfl
  have hid : Φ ∘ SolidTorus.scale 1 (hr₀.trans hr₁) le_rfl = Φ := by
    ext p
    simp [SolidTorus.scale_one]
  rwa [hid] at hsub

/-- On `id : SolidTorus → SolidTorus`, shrinking from `r₂` to `0 < r₁ < r₂ ≤ 1` strictly enlarges
the knot exterior. -/
theorem knotExterior_comp_scale_ssubset_id {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₁ : r₂ ≤ 1) :
    knotExterior (Φ := id ∘ SolidTorus.scale r₂ (hr₁₀.trans hr₁₂).le hr₂₁) ⊂
      knotExterior (Φ := id ∘ SolidTorus.scale r₁ hr₁₀.le (hr₁₂.le.trans hr₂₁)) := by
  refine ssubset_iff_subset_not_subset.mpr
    ⟨knotExterior_comp_scale_antitone id hr₁₀.le hr₁₂.le hr₂₁, fun hsub ↦ ?_⟩
  have hr₁_norm : ‖(r₁ : ℂ)‖ = r₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₁₀.le]
  let p : SolidTorus :=
    (⟨(r₁ : ℂ), mem_closedBall_zero_iff.mpr (hr₁_norm.trans_le (hr₁₂.le.trans hr₂₁))⟩, 1)
  have hp_mem : p ∈ knotExterior (Φ := id ∘ SolidTorus.scale r₁ hr₁₀.le (hr₁₂.le.trans hr₂₁)) := by
    rw [mem_knotExterior, image_comp, image_id,
      SolidTorus.image_scale_setOf_norm_lt_one hr₁₀ (hr₁₂.le.trans hr₂₁), mem_ofPred_eq, not_lt]
    exact hr₁_norm.ge
  have hp_notMem :
      p ∉ knotExterior (Φ := id ∘ SolidTorus.scale r₂ (hr₁₀.trans hr₁₂).le hr₂₁) := by
    rw [mem_knotExterior, image_comp, image_id,
      SolidTorus.image_scale_setOf_norm_lt_one (hr₁₀.trans hr₁₂) hr₂₁, mem_ofPred_eq, not_not]
    exact hr₁_norm.trans_lt hr₁₂
  exact hp_notMem (hsub hp_mem)

/-! ### Piecewise-affine radial homeomorphism of the solid torus -/

section RadialPiecewise

namespace SolidTorus

/-- Piecewise-affine radial reparametrization function `[0, 1] → [0, 1]` mapping `[0, r₁]` affinely
onto `[0, r₂]` and `[r₁, 1]` affinely onto `[r₂, 1]`. -/
def radialPiecewise (r₁ r₂ s : ℝ) : ℝ :=
  if s ≤ r₁ then (r₂ / r₁) * s else r₂ + (1 - r₂) / (1 - r₁) * (s - r₁)

/-- On `s ≤ r₁`, `radialPiecewise r₁ r₂ s` evaluates to `(r₂ / r₁) * s`. -/
theorem radialPiecewise_of_le {r₁ r₂ s : ℝ} (hs : s ≤ r₁) :
    radialPiecewise r₁ r₂ s = (r₂ / r₁) * s := by simp [radialPiecewise, hs]

/-- On `r₁ < s`, `radialPiecewise r₁ r₂ s` evaluates to `r₂ + (1 - r₂) / (1 - r₁) * (s - r₁)`. -/
theorem radialPiecewise_of_gt {r₁ r₂ s : ℝ} (hs : r₁ < s) :
    radialPiecewise r₁ r₂ s = r₂ + (1 - r₂) / (1 - r₁) * (s - r₁) := by
  simp [radialPiecewise, hs.not_ge]

/-- For `0 < r₁`, `radialPiecewise r₁ r₂ 0 = 0`. -/
@[simp]
theorem radialPiecewise_zero {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) :
    radialPiecewise r₁ r₂ 0 = 0 := by rw [radialPiecewise_of_le hr₁₀.le, mul_zero]

/-- For `0 < r₁`, `radialPiecewise r₁ r₂ r₁ = r₂`. -/
@[simp]
theorem radialPiecewise_at_left {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) :
    radialPiecewise r₁ r₂ r₁ = r₂ := by
  rw [radialPiecewise_of_le le_rfl, div_mul_cancel₀ r₂ hr₁₀.ne']

/-- For `r₁ < 1`, `radialPiecewise r₁ r₂ 1 = 1`. -/
@[simp]
theorem radialPiecewise_one {r₁ r₂ : ℝ} (hr₁₁ : r₁ < 1) :
    radialPiecewise r₁ r₂ 1 = 1 := by
  rw [radialPiecewise_of_gt hr₁₁, div_mul_cancel₀ _ (sub_ne_zero.mpr hr₁₁.ne')]; ring

/-- For `r ∈ (0, 1)`, `radialPiecewise r r` is the identity on `ℝ`. -/
@[simp]
theorem radialPiecewise_self {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (s : ℝ) :
    radialPiecewise r r s = s := by
  by_cases hs : s ≤ r
  · rw [radialPiecewise_of_le hs, div_self hr₀.ne', one_mul]
  · rw [radialPiecewise_of_gt (lt_of_not_ge hs), div_self (sub_ne_zero.mpr hr₁.ne')]; ring

/-- For `0 < r₁`, `radialPiecewise r₁ r₂` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_radialPiecewise {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) :
    Continuous (radialPiecewise r₁ r₂) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs ↦ ?_
  rw [hs, div_mul_cancel₀ r₂ hr₁₀.ne']; ring

/-- For `r₁, r₂ ∈ (0, 1)`, `radialPiecewise r₁ r₂` is strictly increasing on `ℝ`. -/
theorem strictMono_radialPiecewise {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    StrictMono (radialPiecewise r₁ r₂) := by
  have ha : 0 < r₂ / r₁ := div_pos hr₂₀ hr₁₀
  have hb : 0 < (1 - r₂) / (1 - r₁) := div_pos (sub_pos.mpr hr₂₁) (sub_pos.mpr hr₁₁)
  intro s t hst
  by_cases ht : t ≤ r₁
  · rw [radialPiecewise_of_le (hst.le.trans ht), radialPiecewise_of_le ht]
    exact mul_lt_mul_of_pos_left hst ha
  · replace ht : r₁ < t := lt_of_not_ge ht
    rw [radialPiecewise_of_gt ht]
    by_cases hs : s ≤ r₁
    · rw [radialPiecewise_of_le hs]
      have hsr : (r₂ / r₁) * s ≤ r₂ :=
        (mul_le_mul_of_nonneg_left hs ha.le).trans_eq (div_mul_cancel₀ r₂ hr₁₀.ne')
      exact hsr.trans_lt (lt_add_of_pos_right r₂ (mul_pos hb (sub_pos.mpr ht)))
    · rw [radialPiecewise_of_gt (lt_of_not_ge hs)]
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hst r₁) hb]

/-- For `r₁, r₂ ∈ (0, 1)`, `radialPiecewise r₁ r₂` preserves nonnegativity. -/
theorem radialPiecewise_nonneg {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ radialPiecewise r₁ r₂ s :=
  (radialPiecewise_zero hr₁₀).symm.trans_le
    ((strictMono_radialPiecewise hr₁₀ hr₁₁ hr₂₀ hr₂₁).monotone hs)

/-- For `r₁, r₂ ∈ (0, 1)`, `radialPiecewise r₁ r₂` preserves the upper bound `≤ 1`. -/
theorem radialPiecewise_le_one {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) {s : ℝ} (hs : s ≤ 1) :
    radialPiecewise r₁ r₂ s ≤ 1 :=
  ((strictMono_radialPiecewise hr₁₀ hr₁₁ hr₂₀ hr₂₁).monotone hs).trans_eq (radialPiecewise_one hr₁₁)

/-- For `r₁, r₂ ∈ (0, 1)`, `radialPiecewise r₁ r₂` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_radialPiecewise_Icc {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    MapsTo (radialPiecewise r₁ r₂) (Icc 0 1) (Icc 0 1) :=
  fun _ hs ↦ ⟨radialPiecewise_nonneg hr₁₀ hr₁₁ hr₂₀ hr₂₁ hs.1,
    radialPiecewise_le_one hr₁₀ hr₁₁ hr₂₀ hr₂₁ hs.2⟩

/-- Transitive composition identity for `radialPiecewise` across three radii (`r₁, r₂ ∈ (0, 1)`):
`radialPiecewise r₂ r₃ ∘ radialPiecewise r₁ r₂ = radialPiecewise r₁ r₃`. -/
theorem radialPiecewise_comp {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (r₃ s : ℝ) :
    radialPiecewise r₂ r₃ (radialPiecewise r₁ r₂ s) = radialPiecewise r₁ r₃ s := by
  by_cases hs : s ≤ r₁
  · have hy : radialPiecewise r₁ r₂ s ≤ r₂ :=
      ((strictMono_radialPiecewise hr₁₀ hr₁₁ hr₂₀ hr₂₁).monotone hs).trans_eq
        (radialPiecewise_at_left hr₁₀)
    rw [radialPiecewise_of_le hy, radialPiecewise_of_le hs, radialPiecewise_of_le hs]
    have h₁ := hr₁₀.ne'; have h₂ := hr₂₀.ne'; field_simp
  · replace hs : r₁ < s := lt_of_not_ge hs
    have hy : r₂ < radialPiecewise r₁ r₂ s :=
      (radialPiecewise_at_left hr₁₀).symm.trans_lt
        (strictMono_radialPiecewise hr₁₀ hr₁₁ hr₂₀ hr₂₁ hs)
    rw [radialPiecewise_of_gt hy, radialPiecewise_of_gt hs, radialPiecewise_of_gt hs]
    have h₁ : 1 - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₁.ne'
    have h₂ : 1 - r₂ ≠ 0 := sub_ne_zero.mpr hr₂₁.ne'
    field_simp; ring

/-- For `r₁, r₂ ∈ (0, 1)`, `radialPiecewise r₂ r₁` is two-sided inverse to `radialPiecewise r₁ r₂`.
-/
@[simp]
theorem radialPiecewise_left_inv {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (s : ℝ) :
    radialPiecewise r₂ r₁ (radialPiecewise r₁ r₂ s) = s := by
  rw [radialPiecewise_comp hr₁₀ hr₁₁ hr₂₀ hr₂₁ r₁ s, radialPiecewise_self hr₁₀ hr₁₁]

/-- For `r₁, r₂ ∈ (0, 1)`, `radialPiecewise r₁ r₂` restricts to a bijection `[0, 1] → [0, 1]`. -/
theorem bijOn_radialPiecewise_Icc {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    BijOn (radialPiecewise r₁ r₂) (Icc 0 1) (Icc 0 1) :=
  ⟨mapsTo_radialPiecewise_Icc hr₁₀ hr₁₁ hr₂₀ hr₂₁,
    (strictMono_radialPiecewise hr₁₀ hr₁₁ hr₂₀ hr₂₁).injective.injOn,
    fun y hy ↦ ⟨radialPiecewise r₂ r₁ y, mapsTo_radialPiecewise_Icc hr₂₀ hr₂₁ hr₁₀ hr₁₁ hy,
      radialPiecewise_left_inv hr₂₀ hr₂₁ hr₁₀ hr₁₁ y⟩⟩

private def radialComplex (r₁ r₂ : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else (radialPiecewise r₁ r₂ ‖w‖ / ‖w‖) • w

private theorem radialComplex_of_norm_le {r₁ r₂ : ℝ} {w : ℂ} (hw : ‖w‖ ≤ r₁) :
    radialComplex r₁ r₂ w = (r₂ / r₁) • w := by
  by_cases hw0 : w = 0
  · simp [radialComplex, hw0]
  · simp only [radialComplex, hw0, ↓reduceIte]
    rw [radialPiecewise_of_le hw, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw0)]

private theorem continuous_radialComplex {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) :
    Continuous (radialComplex r₁ r₂) := by
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  by_cases hw0 : w = 0
  · subst hw0
    have hnhds : {z : ℂ | ‖z‖ < r₁} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hr₁₀)
    have hlin : ContinuousAt (fun z : ℂ ↦ (r₂ / r₁) • z) 0 :=
      (continuous_id.const_smul (r₂ / r₁)).continuousAt
    exact hlin.congr (Filter.eventually_of_mem hnhds fun z hz ↦
      (radialComplex_of_norm_le (mem_ofPred_eq.mp hz).le).symm)
  · have hnhds : {z : ℂ | z ≠ 0} ∈ 𝓝 w := isOpen_ne.mem_nhds hw0
    have hcont : ContinuousAt (fun z : ℂ ↦ (radialPiecewise r₁ r₂ ‖z‖ / ‖z‖) • z) w :=
      ((((continuous_radialPiecewise hr₁₀).comp continuous_norm).continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw0)).smul continuousAt_id)
    refine hcont.congr (Filter.eventually_of_mem hnhds fun z hz ↦ ?_)
    have hz' : z ≠ 0 := mem_ofPred_eq.mp hz
    simp [radialComplex, hz']

private theorem norm_radialComplex {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (w : ℂ) :
    ‖radialComplex r₁ r₂ w‖ = radialPiecewise r₁ r₂ ‖w‖ := by
  by_cases hw0 : w = 0
  · simp [radialComplex, hw0, radialPiecewise_zero hr₁₀]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hφ : 0 ≤ radialPiecewise r₁ r₂ ‖w‖ :=
      radialPiecewise_nonneg hr₁₀ hr₁₁ hr₂₀ hr₂₁ hpos.le
    simp only [radialComplex, hw0, ↓reduceIte]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hφ hpos.le), div_mul_cancel₀ _ hpos.ne']

private theorem radialComplex_comp {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (r₃ : ℝ) (w : ℂ) :
    radialComplex r₂ r₃ (radialComplex r₁ r₂ w) = radialComplex r₁ r₃ w := by
  by_cases hw0 : w = 0
  · simp [radialComplex, hw0]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hφ_pos : 0 < radialPiecewise r₁ r₂ ‖w‖ := by
      calc 0 = radialPiecewise r₁ r₂ 0 := (radialPiecewise_zero hr₁₀).symm
        _ < radialPiecewise r₁ r₂ ‖w‖ := strictMono_radialPiecewise hr₁₀ hr₁₁ hr₂₀ hr₂₁ hpos
    have hnorm : ‖radialComplex r₁ r₂ w‖ = radialPiecewise r₁ r₂ ‖w‖ :=
      norm_radialComplex hr₁₀ hr₁₁ hr₂₀ hr₂₁ w
    have hne : radialComplex r₁ r₂ w ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]
      exact hφ_pos.ne'
    conv_lhs => rw [radialComplex]
    simp only [hne, ↓reduceIte, hnorm, radialPiecewise_comp hr₁₀ hr₁₁ hr₂₀ hr₂₁ r₃]
    simp only [radialComplex, hw0, ↓reduceIte, smul_smul]
    rw [div_mul_div_cancel₀ hφ_pos.ne']

private theorem radialComplex_left_inv {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (w : ℂ) :
    radialComplex r₂ r₁ (radialComplex r₁ r₂ w) = w := by
  rw [radialComplex_comp hr₁₀ hr₁₁ hr₂₀ hr₂₁ r₁ w]
  by_cases hw0 : w = 0
  · simp [radialComplex, hw0]
  · simp [radialComplex, hw0, radialPiecewise_self hr₁₀ hr₁₁, norm_ne_zero_iff.mpr hw0]

/-- Piecewise-affine radial homeomorphism of `SolidTorus = D² × S¹` for radii `r₁, r₂ ∈ (0, 1)`.
It rescales the meridian norm piecewise affinely from `[0, r₁]` to `[0, r₂]` and from `[r₁, 1]` to
`[r₂, 1]`, fixing the core `{0} × S¹` and the boundary torus `∂D² × S¹` pointwise while
intertwining `scale r₁` with `scale r₂`. -/
def radialRescaleHomeomorph {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    SolidTorus ≃ₜ SolidTorus where
  toFun p :=
    (⟨radialComplex r₁ r₂ (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
      rw [norm_radialComplex hr₁₀ hr₁₁ hr₂₀ hr₂₁]
      exact radialPiecewise_le_one hr₁₀ hr₁₁ hr₂₀ hr₂₁ (mem_closedBall_zero_iff.mp p.1.property)⟩,
        p.2)
  invFun p :=
    (⟨radialComplex r₂ r₁ (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
      rw [norm_radialComplex hr₂₀ hr₂₁ hr₁₀ hr₁₁]
      exact radialPiecewise_le_one hr₂₀ hr₂₁ hr₁₀ hr₁₁ (mem_closedBall_zero_iff.mp p.1.property)⟩,
        p.2)
  left_inv p := Prod.ext (Subtype.ext (radialComplex_left_inv hr₁₀ hr₁₁ hr₂₀ hr₂₁ _)) rfl
  right_inv p := Prod.ext (Subtype.ext (radialComplex_left_inv hr₂₀ hr₂₁ hr₁₀ hr₁₁ _)) rfl
  continuous_toFun :=
    (((continuous_radialComplex hr₁₀).comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk
      _).prodMk continuous_snd
  continuous_invFun :=
    (((continuous_radialComplex hr₂₀).comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk
      _).prodMk continuous_snd

/-- Explicit point-level formula for the meridian coordinate of
`PaperLib.LowDimTopology.SolidTorus.radialRescaleHomeomorph`. -/
theorem radialRescaleHomeomorph_def {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (p : SolidTorus) :
    ((radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p).1 : ℂ) =
      if (p.1 : ℂ) = 0 then 0
      else ((if ‖(p.1 : ℂ)‖ ≤ r₁ then (r₂ / r₁) * ‖(p.1 : ℂ)‖
        else r₂ + (1 - r₂) / (1 - r₁) * (‖(p.1 : ℂ)‖ - r₁)) / ‖(p.1 : ℂ)‖) • (p.1 : ℂ) :=
  (rfl)

/-- `radialRescaleHomeomorph` leaves the longitudinal `Circle` coordinate unchanged. -/
@[simp, grind =]
theorem radialRescaleHomeomorph_snd {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (p : SolidTorus) :
    (radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p).2 = p.2 :=
  (rfl)

/-- Piecewise-affine formula for the meridian norm under `radialRescaleHomeomorph`. -/
theorem norm_coe_radialRescaleHomeomorph_fst {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (p : SolidTorus) :
    ‖((radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p).1 : ℂ)‖ =
      if ‖(p.1 : ℂ)‖ ≤ r₁ then (r₂ / r₁) * ‖(p.1 : ℂ)‖
      else r₂ + (1 - r₂) / (1 - r₁) * (‖(p.1 : ℂ)‖ - r₁) :=
  norm_radialComplex hr₁₀ hr₁₁ hr₂₀ hr₂₁ (p.1 : ℂ)

/-- Inside radius `r₁`, `radialRescaleHomeomorph` scales the meridian coordinate by `r₂ / r₁`. -/
theorem coe_radialRescaleHomeomorph_fst_of_norm_le {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    {p : SolidTorus} (hp : ‖(p.1 : ℂ)‖ ≤ r₁) :
    ((radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p).1 : ℂ) = (r₂ / r₁) • (p.1 : ℂ) :=
  radialComplex_of_norm_le hp

/-- The inverse of `radialRescaleHomeomorph` from `r₁` to `r₂` is `radialRescaleHomeomorph` from
`r₂` to `r₁`. -/
@[simp]
theorem radialRescaleHomeomorph_symm {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    (radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁).symm =
      radialRescaleHomeomorph hr₂₀ hr₂₁ hr₁₀ hr₁₁ :=
  (rfl)

/-- Rescaling from a radius `r ∈ (0, 1)` to itself is the identity homeomorphism on `SolidTorus`. -/
@[simp]
theorem radialRescaleHomeomorph_self {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    radialRescaleHomeomorph hr₀ hr₁ hr₀ hr₁ = Homeomorph.refl SolidTorus := by
  ext1 p
  refine Prod.ext (Subtype.ext ?_) rfl
  change radialComplex r r (p.1 : ℂ) = (p.1 : ℂ)
  by_cases hp : (p.1 : ℂ) = 0
  · simp [radialComplex, hp]
  · simp only [radialComplex, hp, ↓reduceIte]
    rw [radialPiecewise_self hr₀ hr₁, div_self (norm_ne_zero_iff.mpr hp), one_smul]

/-- Transitive composition law for `radialRescaleHomeomorph`: rescaling from `r₁` to `r₂` followed
by `r₂` to `r₃` equals rescaling from `r₁` to `r₃`. -/
@[simp]
theorem radialRescaleHomeomorph_trans {r₁ r₂ r₃ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (hr₃₀ : 0 < r₃) (hr₃₁ : r₃ < 1) :
    (radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁).trans
      (radialRescaleHomeomorph hr₂₀ hr₂₁ hr₃₀ hr₃₁) =
      radialRescaleHomeomorph hr₁₀ hr₁₁ hr₃₀ hr₃₁ := by
  ext1 p
  exact Prod.ext (Subtype.ext (radialComplex_comp hr₁₀ hr₁₁ hr₂₀ hr₂₁ r₃ (p.1 : ℂ))) rfl

/-- Pointwise composition law for `radialRescaleHomeomorph`. -/
@[simp]
theorem radialRescaleHomeomorph_radialRescaleHomeomorph {r₁ r₂ r₃ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (hr₃₀ : 0 < r₃) (hr₃₁ : r₃ < 1) (p : SolidTorus) :
    radialRescaleHomeomorph hr₂₀ hr₂₁ hr₃₀ hr₃₁
      (radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p) =
      radialRescaleHomeomorph hr₁₀ hr₁₁ hr₃₀ hr₃₁ p :=
  DFunLike.congr_fun (radialRescaleHomeomorph_trans hr₁₀ hr₁₁ hr₂₀ hr₂₁ hr₃₀ hr₃₁) p

/-- `radialRescaleHomeomorph` fixes the core circle `{0} × S¹` pointwise. -/
@[simp]
theorem radialRescaleHomeomorph_zero {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (z : Circle) :
    radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ (0, z) = (0, z) :=
  Prod.ext (Subtype.ext (by simp [radialRescaleHomeomorph, radialComplex])) rfl

/-- `radialRescaleHomeomorph` fixes the boundary torus `∂D² × S¹` pointwise. -/
@[simp]
theorem radialRescaleHomeomorph_boundaryInclusion {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (q : Circle × Circle) :
    radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ (TauCeti.SolidTorus.boundaryInclusion q) =
      TauCeti.SolidTorus.boundaryInclusion q := by
  refine Prod.ext (Subtype.ext ?_) (by simp)
  change radialComplex r₁ r₂ ((TauCeti.SolidTorus.boundaryInclusion q).1 : ℂ) =
    ((TauCeti.SolidTorus.boundaryInclusion q).1 : ℂ)
  have hnorm : ‖((TauCeti.SolidTorus.boundaryInclusion q).1 : ℂ)‖ = 1 := by simp
  have hne : ((TauCeti.SolidTorus.boundaryInclusion q).1 : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact one_ne_zero
  simp only [radialComplex, hne, ↓reduceIte, hnorm, radialPiecewise_one hr₁₁, div_one, one_smul]

/-- `radialRescaleHomeomorph` intertwines radial scaling by `r₁` with radial scaling by `r₂`. -/
@[simp]
theorem radialRescaleHomeomorph_scale {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (p : SolidTorus) :
    radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ (scale r₁ hr₁₀.le hr₁₁.le p) =
      scale r₂ hr₂₀.le hr₂₁.le p := by
  have hle : ‖((scale r₁ hr₁₀.le hr₁₁.le p).1 : ℂ)‖ ≤ r₁ := by
    rw [norm_coe_scale_fst]
    exact mul_le_of_le_one_right hr₁₀.le (mem_closedBall_zero_iff.mp p.1.property)
  refine Prod.ext (Subtype.ext ?_) (by simp)
  rw [coe_radialRescaleHomeomorph_fst_of_norm_le hr₁₀ hr₁₁ hr₂₀ hr₂₁ hle, coe_scale_fst,
    coe_scale_fst, smul_smul, div_mul_cancel₀ r₂ hr₁₀.ne']

/-- `radialRescaleHomeomorph` maps the open solid torus of radius `r₁` onto that of radius `r₂`. -/
theorem image_radialRescaleHomeomorph_norm_lt {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < r₁} =
      {p : SolidTorus | ‖(p.1 : ℂ)‖ < r₂} := by
  rw [← image_scale_setOf_norm_lt_one hr₁₀ hr₁₁.le, ← image_scale_setOf_norm_lt_one hr₂₀ hr₂₁.le,
    ← image_comp]
  congr 1
  ext p : 1
  exact radialRescaleHomeomorph_scale hr₁₀ hr₁₁ hr₂₀ hr₂₁ p

end SolidTorus

end RadialPiecewise

/-! ### Ambient radial homeomorphism and shrunken knot exteriors -/

section AmbientRadial

namespace IsSolidTorusNeighborhood

private theorem range_exterior_union_range_eq_univ {X : Type*} (Φ : SolidTorus → X) :
    range (Subtype.val : knotExterior (Φ := Φ) → X) ∪ range Φ = univ := by
  rw [Subtype.range_coe, eq_univ_iff_forall]; intro x
  by_cases hx : x ∈ knotExterior (Φ := Φ)
  · exact Or.inl hx
  · rw [mem_knotExterior, not_not] at hx; exact Or.inr (image_subset_range _ _ hx)

private theorem exterior_overlap_radialRescale {X : Type*} (Φ : SolidTorus → X)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (x : knotExterior (Φ := Φ)) (p : SolidTorus) (hxp : (x : X) = Φ p) :
    (x : X) = Φ (SolidTorus.radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p) := by
  have hp_ext : Φ p ∈ knotExterior (Φ := Φ) := hxp ▸ x.property
  rw [mem_knotExterior] at hp_ext
  have hp_eq_one : ‖(p.1 : ℂ)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp p.1.property) (le_of_not_gt fun hlt ↦ hp_ext ⟨p, hlt,
      rfl⟩)
  obtain ⟨q, rfl⟩ : p ∈ range TauCeti.SolidTorus.boundaryInclusion := by
    rw [TauCeti.SolidTorus.range_boundaryInclusion]; exact hp_eq_one
  rw [SolidTorus.radialRescaleHomeomorph_boundaryInclusion, hxp]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}

private def ambientRadialMap (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) : C(X, X) :=
  ContinuousMap.glueClosedEmbeddings ⟨Subtype.val, continuous_subtypeVal⟩
    ⟨Φ ∘ SolidTorus.radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁,
      h.isEmbedding.continuous.comp
        (SolidTorus.radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁).continuous⟩
    h.isClosed_exterior.isClosedEmbedding_subtypeVal h.isClosedEmbedding
    (range_exterior_union_range_eq_univ Φ) (exterior_overlap_radialRescale Φ hr₁₀ hr₁₁ hr₂₀ hr₂₁)

private theorem ambientRadialMap_apply_exterior (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (x : knotExterior (Φ := Φ)) :
    ambientRadialMap h hr₁₀ hr₁₁ hr₂₀ hr₂₁ x = x :=
  ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ x

private theorem ambientRadialMap_apply_Φ (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (p : SolidTorus) :
    ambientRadialMap h hr₁₀ hr₁₁ hr₂₀ hr₂₁ (Φ p) =
      Φ (SolidTorus.radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p) :=
  ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ p

private theorem ambientRadialMap_comp_symm (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    (ambientRadialMap h hr₂₀ hr₂₁ hr₁₀ hr₁₁).comp (ambientRadialMap h hr₁₀ hr₁₁ hr₂₀ hr₂₁) =
      ContinuousMap.id X := by
  refine ContinuousMap.ext_of_range_union_range (range_exterior_union_range_eq_univ Φ)
    (fun x ↦ ?_) (fun p ↦ ?_)
  · simp [ambientRadialMap_apply_exterior]
  · simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ambientRadialMap_apply_Φ]
    rw [← SolidTorus.radialRescaleHomeomorph_symm hr₁₀ hr₁₁ hr₂₀ hr₂₁, Homeomorph.symm_apply_apply]

/-- Ambient radial rescaling homeomorphism `X ≃ₜ X` associated to a solid torus neighbourhood `Φ`
in a Hausdorff space `X` and radii `r₁, r₂ ∈ (0, 1)`. It fixes `knotExterior (Φ := Φ)` and `f`
pointwise and conjugates `SolidTorus.radialRescaleHomeomorph` along `Φ`. -/
def ambientRadialHomeomorph (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) : X ≃ₜ X where
  toFun := ambientRadialMap h hr₁₀ hr₁₁ hr₂₀ hr₂₁
  invFun := ambientRadialMap h hr₂₀ hr₂₁ hr₁₀ hr₁₁
  left_inv x := DFunLike.congr_fun (ambientRadialMap_comp_symm h hr₁₀ hr₁₁ hr₂₀ hr₂₁) x
  right_inv x := DFunLike.congr_fun (ambientRadialMap_comp_symm h hr₂₀ hr₂₁ hr₁₀ hr₁₁) x
  continuous_toFun := (ambientRadialMap h hr₁₀ hr₁₁ hr₂₀ hr₂₁).continuous
  continuous_invFun := (ambientRadialMap h hr₂₀ hr₂₁ hr₁₀ hr₁₁).continuous

/-- The inverse of `ambientRadialHomeomorph` from `r₁` to `r₂` is `ambientRadialHomeomorph` from
`r₂` to `r₁`. -/
@[simp]
theorem ambientRadialHomeomorph_symm (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    (ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁).symm =
      ambientRadialHomeomorph h hr₂₀ hr₂₁ hr₁₀ hr₁₁ := (rfl)

/-- Ambient radial rescaling from a radius `r ∈ (0, 1)` to itself is the identity homeomorphism on
`X`. -/
@[simp]
theorem ambientRadialHomeomorph_self (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ambientRadialHomeomorph h hr₀ hr₁ hr₀ hr₁ = Homeomorph.refl X := by
  ext x
  obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := (range_exterior_union_range_eq_univ Φ).symm ▸ mem_univ x
  · exact ambientRadialMap_apply_exterior h hr₀ hr₁ hr₀ hr₁ y
  · change ambientRadialMap h hr₀ hr₁ hr₀ hr₁ (Φ p) = Φ p
    rw [ambientRadialMap_apply_Φ, SolidTorus.radialRescaleHomeomorph_self, Homeomorph.refl_apply]
    rfl

/-- `ambientRadialHomeomorph` fixes every point of `knotExterior (Φ := Φ)`. -/
theorem ambientRadialHomeomorph_of_mem_knotExterior (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    {x : X} (hx : x ∈ knotExterior (Φ := Φ)) :
    ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ x = x :=
  ambientRadialMap_apply_exterior h hr₁₀ hr₁₁ hr₂₀ hr₂₁ ⟨x, hx⟩

/-- On the solid-torus image `Φ p`, `ambientRadialHomeomorph` acts by conjugating
`SolidTorus.radialRescaleHomeomorph` along `Φ`. -/
@[simp]
theorem ambientRadialHomeomorph_apply_Φ (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (p : SolidTorus) :
    ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ (Φ p) =
      Φ (SolidTorus.radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p) :=
  ambientRadialMap_apply_Φ h hr₁₀ hr₁₁ hr₂₀ hr₂₁ p

/-- Uniqueness of `ambientRadialHomeomorph`: any homeomorphism of `X` fixing `knotExterior (Φ := Φ)`
pointwise and conjugating `radialRescaleHomeomorph` along `Φ` equals `ambientRadialHomeomorph`. -/
theorem eq_ambientRadialHomeomorph (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    {g : X ≃ₜ X} (hext : ∀ x ∈ knotExterior (Φ := Φ), g x = x)
    (hΦ : ∀ p, g (Φ p) = Φ (SolidTorus.radialRescaleHomeomorph hr₁₀ hr₁₁ hr₂₀ hr₂₁ p)) :
    g = ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ := by
  ext x
  obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := (range_exterior_union_range_eq_univ Φ).symm ▸ mem_univ x
  · rw [hext y y.property,
    ambientRadialHomeomorph_of_mem_knotExterior h hr₁₀ hr₁₁ hr₂₀ hr₂₁ y.property]
  · rw [hΦ p, ambientRadialHomeomorph_apply_Φ]

/-- `ambientRadialHomeomorph` fixes every point `f z` along the core circle. -/
@[simp]
theorem ambientRadialHomeomorph_apply_f (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (z : Circle) :
    ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ (f z) = f z := by
  rw [← h.apply_zero z, ambientRadialHomeomorph_apply_Φ, SolidTorus.radialRescaleHomeomorph_zero]

/-- `ambientRadialHomeomorph` carries `Φ ∘ scale r₁` pointwise onto `Φ ∘ scale r₂`. -/
theorem ambientRadialHomeomorph_apply_scale (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (p : SolidTorus) :
    ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ (Φ (SolidTorus.scale r₁ hr₁₀.le hr₁₁.le p)) =
      Φ (SolidTorus.scale r₂ hr₂₀.le hr₂₁.le p) := by
  rw [ambientRadialHomeomorph_apply_Φ, SolidTorus.radialRescaleHomeomorph_scale]

/-- `ambientRadialHomeomorph` maps the open `r₁`-shrunken solid torus image onto the open
`r₂`-shrunken solid torus image. -/
theorem image_ambientRadialHomeomorph_shrunkenOpen (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ ''
        ((Φ ∘ SolidTorus.scale r₁ hr₁₀.le hr₁₁.le) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}) =
      (Φ ∘ SolidTorus.scale r₂ hr₂₀.le hr₂₁.le) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [← image_comp]; congr 1; ext p : 1
  exact ambientRadialHomeomorph_apply_scale h hr₁₀ hr₁₁ hr₂₀ hr₂₁ p

/-- Membership in the shrunken knot exterior is preserved across `ambientRadialHomeomorph`. -/
theorem ambientRadialHomeomorph_mem_knotExterior_iff (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) (x : X) :
    ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ x ∈
        knotExterior (Φ := Φ ∘ SolidTorus.scale r₂ hr₂₀.le hr₂₁.le) ↔
      x ∈ knotExterior (Φ := Φ ∘ SolidTorus.scale r₁ hr₁₀.le hr₁₁.le) := by
  rw [mem_knotExterior, mem_knotExterior,
    ← image_ambientRadialHomeomorph_shrunkenOpen h hr₁₀ hr₁₁ hr₂₀ hr₂₁]
  exact not_congr (ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁).injective.mem_set_image

/-- Homeomorphism between the `r₁`-shrunken and `r₂`-shrunken knot exteriors (`r₁, r₂ ∈ (0, 1)`),
obtained by restricting `ambientRadialHomeomorph`. -/
def shrunkenExteriorHomeomorph (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    knotExterior (Φ := Φ ∘ SolidTorus.scale r₁ hr₁₀.le hr₁₁.le) ≃ₜ
      knotExterior (Φ := Φ ∘ SolidTorus.scale r₂ hr₂₀.le hr₂₁.le) :=
  (ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁).subtype
    (fun x ↦ (ambientRadialHomeomorph_mem_knotExterior_iff h hr₁₀ hr₁₁ hr₂₀ hr₂₁ x).symm)

/-- The ambient value of `shrunkenExteriorHomeomorph` agrees with `ambientRadialHomeomorph`. -/
@[simp, grind =]
theorem coe_shrunkenExteriorHomeomorph_apply (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (x : knotExterior (Φ := Φ ∘ SolidTorus.scale r₁ hr₁₀.le hr₁₁.le)) :
    (shrunkenExteriorHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ x : X) =
      ambientRadialHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁ x := (rfl)

/-- The inverse of `shrunkenExteriorHomeomorph` from `r₁` to `r₂` is `shrunkenExteriorHomeomorph`
from `r₂` to `r₁`. -/
@[simp]
theorem shrunkenExteriorHomeomorph_symm (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1) :
    (shrunkenExteriorHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁).symm =
      shrunkenExteriorHomeomorph h hr₂₀ hr₂₁ hr₁₀ hr₁₁ := by ext1 x; rfl

/-- `shrunkenExteriorHomeomorph` from a radius `r ∈ (0, 1)` to itself is the identity
homeomorphism. -/
@[simp]
theorem shrunkenExteriorHomeomorph_self (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    shrunkenExteriorHomeomorph h hr₀ hr₁ hr₀ hr₁ = Homeomorph.refl _ := by
  ext1 x; apply Subtype.ext; simp

/-- `shrunkenExteriorHomeomorph` intertwines the shrunken `exteriorBoundaryInclusion`s. -/
@[simp]
theorem shrunkenExteriorHomeomorph_exteriorBoundaryInclusion
    (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₁₁ : r₁ < 1) (hr₂₀ : 0 < r₂) (hr₂₁ : r₂ < 1)
    (q : Circle × Circle) :
    shrunkenExteriorHomeomorph h hr₁₀ hr₁₁ hr₂₀ hr₂₁
        ((comp_scale h hr₁₀ hr₁₁.le).exteriorBoundaryInclusion q) =
      (comp_scale h hr₂₀ hr₂₁.le).exteriorBoundaryInclusion q := by apply Subtype.ext; simp

/-- Canonical homeomorphism identifying the `r`-shrunken knot exterior (`r ∈ (0, 1)`) with the
half-radius knot exterior `knotExterior (Φ := Φ ∘ TauCeti.SolidTorus.halve)`. -/
def shrunkenExteriorHomeomorphHalve (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁.le) ≃ₜ
      knotExterior (Φ := Φ ∘ TauCeti.SolidTorus.halve) :=
  (shrunkenExteriorHomeomorph h hr₀ hr₁ (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).trans (Homeomorph.setCongr (by rw [SolidTorus.coe_scale_half]))

/-- The ambient value of `shrunkenExteriorHomeomorphHalve` agrees with `ambientRadialHomeomorph`
toward radius `2⁻¹`. -/
@[simp, grind =]
theorem coe_shrunkenExteriorHomeomorphHalve_apply (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁.le)) :
    (shrunkenExteriorHomeomorphHalve h hr₀ hr₁ x : X) =
      ambientRadialHomeomorph h (r₂ := 2⁻¹) hr₀ hr₁ (by norm_num) (by norm_num) x := (rfl)

/-- `shrunkenExteriorHomeomorphHalve` intertwines the `r`-shrunken boundary inclusion with
`h.comp_halve.exteriorBoundaryInclusion`. -/
@[simp]
theorem shrunkenExteriorHomeomorphHalve_exteriorBoundaryInclusion
    (h : TauCeti.IsSolidTorusNeighborhood f Φ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (q : Circle × Circle) :
    shrunkenExteriorHomeomorphHalve h hr₀ hr₁
        ((comp_scale h hr₀ hr₁.le).exteriorBoundaryInclusion q) =
      h.comp_halve.exteriorBoundaryInclusion q := by
  apply Subtype.ext
  rw [coe_shrunkenExteriorHomeomorphHalve_apply,
    TauCeti.IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply,
    TauCeti.IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply,
    Function.comp_apply, Function.comp_apply,
    ambientRadialHomeomorph_apply_scale, ← SolidTorus.coe_scale_half]

end IsSolidTorusNeighborhood

end AmbientRadial

/-! ### Annular collar decomposition of shrunken knot exteriors -/

section AnnularCollar

namespace SolidTorus

/-- Polar collar homeomorphism identifying `(S¹ × S¹) × [r, 1]` with the annular shell
`{p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}` inside `SolidTorus` for `0 < r`. -/
def annulusHomeomorph {r : ℝ} (hr₀ : 0 < r) :
    (Circle × Circle) × Set.Icc r 1 ≃ₜ {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} where
  toFun q :=
    ⟨(⟨(q.2 : ℝ) • (q.1.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (hr₀.le.trans (mem_Icc.mp q.2.property).1)]
        exact (mem_Icc.mp q.2.property).2⟩, q.1.2), by
      rw [mem_ofPred_eq, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hr₀.le.trans (mem_Icc.mp q.2.property).1)]
      exact (mem_Icc.mp q.2.property).1⟩
  invFun p :=
    have hpos : 0 < ‖((p : SolidTorus).1 : ℂ)‖ := hr₀.trans_le (mem_ofPred_eq.mp p.property)
    ((⟨‖((p : SolidTorus).1 : ℂ)‖⁻¹ • ((p : SolidTorus).1 : ℂ),
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp hpos))⟩,
      (p : SolidTorus).2),
      ⟨‖((p : SolidTorus).1 : ℂ)‖,
        mem_Icc.mpr ⟨mem_ofPred_eq.mp p.property,
          mem_closedBall_zero_iff.mp (p : SolidTorus).1.property⟩⟩)
  left_inv q := by
    have hs_pos : 0 < (q.2 : ℝ) := hr₀.trans_le (mem_Icc.mp q.2.property).1
    have hnorm : ‖(q.2 : ℝ) • (q.1.1 : ℂ)‖ = (q.2 : ℝ) := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs_pos.le]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (Subtype.ext hnorm)
    dsimp only; rw [hnorm, inv_smul_smul₀ hs_pos.ne']
  right_inv p := by
    have hpos : 0 < ‖((p : SolidTorus).1 : ℂ)‖ := hr₀.trans_le (mem_ofPred_eq.mp p.property)
    refine Subtype.ext (Prod.ext (Subtype.ext (smul_inv_smul₀ hpos.ne' _)) rfl)
  continuous_toFun := by
    have hc₁ : Continuous fun q : (Circle × Circle) × Set.Icc r 1 ↦ (q.2 : ℝ) • (q.1.1 : ℂ) :=
      (continuous_subtypeVal.comp continuous_snd).smul
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
    exact ((hc₁.subtype_mk _).prodMk (continuous_snd.comp continuous_fst)).subtype_mk _
  continuous_invFun := by
    have hw : Continuous fun p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} ↦ ((p : SolidTorus).1 : ℂ) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
    have hdir : Continuous fun p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} ↦
        ‖((p : SolidTorus).1 : ℂ)‖⁻¹ • ((p : SolidTorus).1 : ℂ) :=
      (hw.norm.inv₀ fun p ↦ (hr₀.trans_le (mem_ofPred_eq.mp p.property)).ne').smul hw
    exact ((hdir.subtype_mk _).prodMk (continuous_snd.comp continuous_subtypeVal)).prodMk
      (hw.norm.subtype_mk _)

/-- Explicit point-level formula for `PaperLib.LowDimTopology.SolidTorus.annulusHomeomorph`. -/
theorem annulusHomeomorph_def {r : ℝ} (hr₀ : 0 < r) (q : (Circle × Circle) × Set.Icc r 1) :
    (annulusHomeomorph hr₀ q : SolidTorus) =
      (⟨(q.2 : ℝ) • (q.1.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (hr₀.le.trans (mem_Icc.mp q.2.property).1)]
        exact (mem_Icc.mp q.2.property).2⟩, q.1.2) := (rfl)

/-- The complex meridian coordinate of `annulusHomeomorph hr₀ q` is `(q.2 : ℝ) • (q.1.1 : ℂ)`. -/
@[simp, grind =]
theorem coe_annulusHomeomorph_apply_fst {r : ℝ} (hr₀ : 0 < r)
    (q : (Circle × Circle) × Set.Icc r 1) :
    (((annulusHomeomorph hr₀ q : SolidTorus).1 : ℂ)) = (q.2 : ℝ) • (q.1.1 : ℂ) := (rfl)

/-- The longitudinal `Circle` coordinate of `annulusHomeomorph hr₀ q` is `q.1.2`. -/
@[simp, grind =]
theorem annulusHomeomorph_apply_snd {r : ℝ} (hr₀ : 0 < r) (q : (Circle × Circle) × Set.Icc r 1) :
    (annulusHomeomorph hr₀ q : SolidTorus).2 = q.1.2 := (rfl)

/-- The meridian angular coordinate of `(annulusHomeomorph hr₀).symm p` is the unit complex vector
`‖(p.1 : ℂ)‖⁻¹ • (p.1 : ℂ)`. -/
@[simp, grind =]
theorem coe_annulusHomeomorph_symm_apply_fst_fst {r : ℝ} (hr₀ : 0 < r)
    (p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}) :
    (((annulusHomeomorph hr₀).symm p).1.1 : ℂ) =
      ‖((p : SolidTorus).1 : ℂ)‖⁻¹ • ((p : SolidTorus).1 : ℂ) := (rfl)

/-- The longitudinal `Circle` coordinate of `(annulusHomeomorph hr₀).symm p` is `p.2`. -/
@[simp, grind =]
theorem annulusHomeomorph_symm_apply_fst_snd {r : ℝ} (hr₀ : 0 < r)
    (p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}) :
    ((annulusHomeomorph hr₀).symm p).1.2 = (p : SolidTorus).2 := (rfl)

/-- The radial coordinate of `(annulusHomeomorph hr₀).symm p` is `‖(p.1 : ℂ)‖`. -/
@[simp, grind =]
theorem coe_annulusHomeomorph_symm_apply_snd {r : ℝ} (hr₀ : 0 < r)
    (p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}) :
    (((annulusHomeomorph hr₀).symm p).2 : ℝ) = ‖((p : SolidTorus).1 : ℂ)‖ := (rfl)

/-- At `s = r`, `annulusHomeomorph` parametrizes `scale r ∘ boundaryInclusion`. -/
@[simp]
theorem coe_annulusHomeomorph_left {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (q : Circle × Circle) :
    (annulusHomeomorph hr₀ (q, ⟨r, left_mem_Icc.mpr hr₁⟩) : SolidTorus) =
      scale r hr₀.le hr₁ (TauCeti.SolidTorus.boundaryInclusion q) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- At `s = 1`, `annulusHomeomorph` parametrizes `boundaryInclusion`. -/
@[simp]
theorem coe_annulusHomeomorph_right {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (q : Circle × Circle) :
    (annulusHomeomorph hr₀ (q, ⟨1, right_mem_Icc.mpr hr₁⟩) : SolidTorus) =
      TauCeti.SolidTorus.boundaryInclusion q :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

end SolidTorus

namespace IsSolidTorusNeighborhood

variable {X : Type*} [TopologicalSpace X] {f : Circle → X} {Φ : SolidTorus → X}

/-- **Collar union decomposition of a shrunken knot exterior.** For `0 < r ≤ 1`, the exterior of
`Φ ∘ scale r` is the union of `knotExterior (Φ := Φ)` and the annular collar
`Φ '' {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}`. -/
theorem knotExterior_comp_scale_eq_union (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁) =
      knotExterior (Φ := Φ) ∪ Φ '' {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} := by
  ext x; simp only [mem_union, mem_knotExterior, image_comp,
    SolidTorus.image_scale_setOf_norm_lt_one hr₀ hr₁]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hx1 : x ∈ Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}
    · rcases hx1 with ⟨p, _, rfl⟩
      exact Or.inr ⟨p, mem_ofPred_eq.mpr (le_of_not_gt fun hlt ↦ hx ⟨p, hlt, rfl⟩), rfl⟩
    · exact Or.inl hx1
  · rintro (hx1 | ⟨p, hpr, rfl⟩)
    · rintro ⟨p, hpr, rfl⟩; exact hx1 ⟨p, (mem_ofPred_eq.mp hpr).trans_le hr₁, rfl⟩
    · rintro ⟨q, hqr, hqp⟩
      rw [h.isEmbedding.injective hqp] at hqr
      exact not_lt_of_ge (mem_ofPred_eq.mp hpr) (mem_ofPred_eq.mp hqr)

/-- Homeomorphism between `(S¹ × S¹) × [r, 1]` and the embedded annular collar
`Φ '' {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}` inside an ambient space `X` (`0 < r`). -/
def collarHomeomorph (h : TauCeti.IsSolidTorusNeighborhood f Φ) {r : ℝ} (hr₀ : 0 < r) :
    (Circle × Circle) × Set.Icc r 1 ≃ₜ Φ '' {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} :=
  ((h.isEmbedding.comp IsEmbedding.subtypeVal).comp
      (SolidTorus.annulusHomeomorph hr₀).isEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, (SolidTorus.annulusHomeomorph hr₀).surjective.range_eq,
      image_univ, range_comp, Subtype.range_coe]))

/-- The ambient value of `collarHomeomorph hr₀ q` is `Φ (SolidTorus.annulusHomeomorph hr₀ q)`. -/
@[simp, grind =]
theorem coe_collarHomeomorph_apply (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (q : (Circle × Circle) × Set.Icc r 1) :
    (collarHomeomorph h hr₀ q : X) = Φ (SolidTorus.annulusHomeomorph hr₀ q) := (rfl)

/-- At `s = r`, `collarHomeomorph` parametrizes the shrunken boundary torus
`Φ ∘ scale r ∘ boundaryInclusion`. -/
theorem coe_collarHomeomorph_left (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (q : Circle × Circle) :
    (collarHomeomorph h hr₀ (q, ⟨r, left_mem_Icc.mpr hr₁⟩) : X) =
      Φ (SolidTorus.scale r hr₀.le hr₁ (TauCeti.SolidTorus.boundaryInclusion q)) := by
  rw [coe_collarHomeomorph_apply, SolidTorus.coe_annulusHomeomorph_left hr₀ hr₁]

/-- At `s = 1`, `collarHomeomorph` parametrizes the outer boundary torus
`Φ ∘ boundaryInclusion`. -/
theorem coe_collarHomeomorph_right (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (q : Circle × Circle) :
    (collarHomeomorph h hr₀ (q, ⟨1, right_mem_Icc.mpr hr₁⟩) : X) =
      Φ (TauCeti.SolidTorus.boundaryInclusion q) := by
  rw [coe_collarHomeomorph_apply, SolidTorus.coe_annulusHomeomorph_right hr₀ hr₁]

private theorem isClosedEmbedding_inclusion_comp_scale (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    IsClosedEmbedding
      (ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)) := by
  refine ⟨IsEmbedding.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁), ?_⟩
  rw [show range (ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)) =
      ((↑) : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁) → X) ⁻¹'
        knotExterior (Φ := Φ) from
    Set.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩]
  exact h.isClosed_exterior.preimage continuous_subtypeVal

private def collarToShrunkenExterior (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    C({p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖},
      knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)) where
  toFun p :=
    ⟨Φ p.val, (knotExterior_comp_scale_eq_union h hr₀ hr₁).symm ▸ Or.inr ⟨p.val, p.property,
    rfl⟩⟩
  continuous_toFun := (h.isEmbedding.continuous.comp continuous_subtypeVal).subtype_mk _

private theorem range_inclusion_union_collar (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    range (ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)) ∪
      range (collarToShrunkenExterior h hr₀ hr₁) = univ := by
  ext x; simp only [mem_union, mem_range, mem_univ, iff_true]
  rcases (knotExterior_comp_scale_eq_union h hr₀ hr₁).subset x.property with hxE | ⟨p, hp, hpx⟩
  · exact Or.inl ⟨⟨x.val, hxE⟩, rfl⟩
  · exact Or.inr ⟨⟨p, hp⟩, Subtype.ext hpx⟩

private def collarToExterior (h : TauCeti.IsSolidTorusNeighborhood f Φ) {r : ℝ} (hr₀ : 0 < r) :
    C({p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}, knotExterior (Φ := Φ)) where
  toFun p :=
    have hnorm : ‖‖(p.val.1 : ℂ)‖⁻¹ • (p.val.1 : ℂ)‖ = 1 :=
      norm_smul_inv_norm (norm_ne_zero_iff.mp (hr₀.trans_le (mem_ofPred_eq.mp p.property)).ne')
    ⟨Φ (⟨‖(p.val.1 : ℂ)‖⁻¹ • (p.val.1 : ℂ), mem_closedBall_zero_iff.mpr hnorm.le⟩, p.val.2), by
      rw [mem_knotExterior]; rintro ⟨q, hq, hqp⟩
      exact (mem_ofPred_eq.mp hq).ne
        ((congrArg (fun u : SolidTorus ↦ (u.1 : ℂ)) (h.isEmbedding.injective hqp)).symm ▸ hnorm)⟩
  continuous_toFun := by
    have hw : Continuous fun p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} ↦ (p.val.1 : ℂ) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
    exact (h.isEmbedding.continuous.comp
      ((((hw.norm.inv₀ fun p ↦ (hr₀.trans_le (mem_ofPred_eq.mp p.property)).ne').smul hw).subtype_mk
        _).prodMk (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

omit [TopologicalSpace X] in
private theorem norm_eq_one_of_inclusion_eq_collar {r : ℝ}
    {x : knotExterior (Φ := Φ)} {p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}}
    (hxp : (x : X) = Φ p.val) : ‖(p.val.1 : ℂ)‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.mp p.val.1.property)
    (not_lt.mp fun hlt ↦ (mem_knotExterior.mp x.property) ⟨p.val, hlt, hxp.symm⟩)

section Hausdorff

variable [T2Space X]

/-- **Collar intersection identity.** In a Hausdorff space, `knotExterior (Φ := Φ)` meets the
annular collar `Φ '' {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}` (`r ≤ 1`) precisely along
`frontier (knotExterior (Φ := Φ))`. -/
theorem knotExterior_inter_image_norm_ge (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₁ : r ≤ 1) :
    knotExterior (Φ := Φ) ∩ Φ '' {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} =
      frontier (knotExterior (Φ := Φ)) := by
  rw [h.exterior_frontier]; ext x; refine ⟨?_, ?_⟩
  · rintro ⟨hx_ext, p, _, rfl⟩
    rw [mem_knotExterior] at hx_ext
    have heq_one : ‖(p.1 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.property)
      (le_of_not_gt fun hlt ↦ hx_ext ⟨p, hlt, rfl⟩)
    obtain ⟨q, rfl⟩ : p ∈ range TauCeti.SolidTorus.boundaryInclusion := by
      rw [TauCeti.SolidTorus.range_boundaryInclusion]; exact heq_one
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨h.apply_boundaryInclusion_mem_knotExterior q,
      TauCeti.SolidTorus.boundaryInclusion q, by simpa using hr₁, rfl⟩

/-- For `0 < r < 1` in a Hausdorff space, the frontiers of the unshrunken and `r`-shrunken knot
exteriors are disjoint embedded tori. -/
theorem disjoint_frontier_comp_scale (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Disjoint (frontier (knotExterior (Φ := Φ)))
      (frontier (knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁.le))) := by
  rw [h.exterior_frontier, (comp_scale h hr₀ hr₁.le).exterior_frontier, disjoint_iff_inf_le]
  rintro x ⟨⟨q₁, rfl⟩, ⟨q₂, hq⟩⟩
  have hnorm := congrArg (fun p : SolidTorus ↦ ‖(p.1 : ℂ)‖) (h.isEmbedding.injective hq)
  simp only [SolidTorus.norm_coe_scale_fst, TauCeti.SolidTorus.coe_boundaryInclusion_fst,
    Circle.norm_coe, mul_one] at hnorm
  exact hr₁.ne hnorm

private theorem isClosedEmbedding_collarToShrunkenExterior
    (h : TauCeti.IsSolidTorusNeighborhood f Φ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    IsClosedEmbedding (collarToShrunkenExterior h hr₀ hr₁) := by
  have hΦc :
      IsClosedEmbedding (Φ ∘ (Subtype.val : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} → SolidTorus)) :=
    h.isClosedEmbedding.comp (isClosed_le continuous_const
      (continuous_subtypeVal.comp continuous_fst).norm).isClosedEmbedding_subtypeVal
  refine ⟨IsEmbedding.of_comp (collarToShrunkenExterior h hr₀ hr₁).continuous
    continuous_subtypeVal hΦc.isEmbedding, ?_⟩
  rw [show range (collarToShrunkenExterior h hr₀ hr₁) =
      ((↑) : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁) → X) ⁻¹'
        range (Φ ∘ (Subtype.val : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} → SolidTorus)) from
    Set.ext fun x ↦ ⟨by rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩,
      by rintro ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩⟩]
  exact hΦc.isClosed_range.preimage continuous_subtypeVal

/-- Radial retraction collapsing the annular collar `Φ '' {p | r ≤ ‖(p.1 : ℂ)‖}` onto
`Φ(∂D² × S¹)` to retract `E(Φ ∘ scale r)` onto `E(Φ)` while fixing `E(Φ)` pointwise. -/
def collarRetract (h : TauCeti.IsSolidTorusNeighborhood f Φ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    C(knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁), knotExterior (Φ := Φ)) :=
  ContinuousMap.glueClosedEmbeddings (ContinuousMap.id (knotExterior (Φ := Φ)))
    (collarToExterior h hr₀) (isClosedEmbedding_inclusion_comp_scale h hr₀ hr₁)
    (isClosedEmbedding_collarToShrunkenExterior h hr₀ hr₁) (range_inclusion_union_collar h hr₀ hr₁)
    (fun x p hxp ↦ by
      have hxval : (x : X) = Φ p.val := congrArg Subtype.val hxp
      have hpnorm := norm_eq_one_of_inclusion_eq_collar hxval
      apply Subtype.ext; change (x : X) = Φ _; rw [hxval]
      refine congrArg Φ (Prod.ext (Subtype.ext ?_) rfl)
      change (p.val.1 : ℂ) = ‖(p.val.1 : ℂ)‖⁻¹ • (p.val.1 : ℂ); rw [hpnorm, inv_one, one_smul])

/-- `collarRetract` fixes every point of `knotExterior (Φ := Φ)`. -/
@[simp]
theorem collarRetract_inclusion (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (x : knotExterior (Φ := Φ)) :
    collarRetract h hr₀ hr₁
      (ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁) x) = x := by
  rw [collarRetract]; exact ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ x

/-- Composing `collarRetract` with the inclusion `E(Φ) ↪ E(Φ ∘ scale r)` gives `id`. -/
@[simp]
theorem collarRetract_comp_inclusion (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (collarRetract h hr₀ hr₁).comp
        (ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)) =
      ContinuousMap.id (knotExterior (Φ := Φ)) :=
  ContinuousMap.ext (collarRetract_inclusion h hr₀ hr₁)

/-- On an annular-collar point `Φ p` (`r ≤ ‖(p.1 : ℂ)‖`), `collarRetract` radially normalizes the
meridian coordinate to unit modulus. -/
theorem coe_collarRetract_apply_of_eq_Φ (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    {x : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)}
    {p : SolidTorus} (hxp : (x : X) = Φ p) (hp : r ≤ ‖(p.1 : ℂ)‖) :
    (collarRetract h hr₀ hr₁ x : X) = Φ (⟨‖(p.1 : ℂ)‖⁻¹ • (p.1 : ℂ), mem_closedBall_zero_iff.mpr
      (norm_smul_inv_norm (norm_ne_zero_iff.mp (hr₀.trans_le hp).ne')).le⟩, p.2) := by
  have hx : x = collarToShrunkenExterior h hr₀ hr₁ ⟨p, hp⟩ := Subtype.ext hxp
  rw [hx, collarRetract, ContinuousMap.glueClosedEmbeddings_apply_right]; rfl

private def collarHomotopyRight (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    C(I × {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖},
      knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)) where
  toFun q :=
    have hpr : r ≤ ‖(q.2.val.1 : ℂ)‖ := mem_ofPred_eq.mp q.2.property
    have hpos : 0 < ‖(q.2.val.1 : ℂ)‖ := hr₀.trans_le hpr
    let c : ℝ := (1 - (q.1 : ℝ)) + (q.1 : ℝ) / ‖(q.2.val.1 : ℂ)‖
    have hc : 0 ≤ c := add_nonneg (sub_nonneg.mpr (unitInterval.le_one q.1))
      (div_nonneg (unitInterval.nonneg q.1) hpos.le)
    have hnorm_eq : ‖c • (q.2.val.1 : ℂ)‖ = (1 - (q.1 : ℝ)) * ‖(q.2.val.1 : ℂ)‖ + q.1 := by
      rw [norm_smul, Real.norm_of_nonneg hc, add_mul, div_mul_cancel₀ _ hpos.ne']
    have hge : r ≤ ‖c • (q.2.val.1 : ℂ)‖ := by
      rw [hnorm_eq]; nlinarith [hr₁, hpr, unitInterval.nonneg q.1, unitInterval.le_one q.1]
    have hle : ‖c • (q.2.val.1 : ℂ)‖ ≤ 1 := by
      rw [hnorm_eq]; nlinarith [mem_closedBall_zero_iff.mp q.2.val.1.property,
        unitInterval.nonneg q.1, unitInterval.le_one q.1]
    ⟨Φ (⟨c • (q.2.val.1 : ℂ), mem_closedBall_zero_iff.mpr hle⟩, q.2.val.2),
      (knotExterior_comp_scale_eq_union h hr₀ hr₁).symm ▸ Or.inr ⟨_, hge, rfl⟩⟩
  continuous_toFun := by
    have ht : Continuous fun q : I × {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} ↦ (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have hw : Continuous fun q : I × {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} ↦ (q.2.val.1 : ℂ) :=
      continuous_subtypeVal.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
    have hc : Continuous fun q : I × {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖} ↦
        (1 - (q.1 : ℝ)) + (q.1 : ℝ) / ‖(q.2.val.1 : ℂ)‖ :=
      (continuous_const.sub ht).add (ht.div hw.norm fun q ↦
        (hr₀.trans_le (mem_ofPred_eq.mp q.2.property)).ne')
    exact (h.isEmbedding.continuous.comp ((hc.smul hw).subtype_mk _ |>.prodMk
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _

private def collarDeformationMap (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    C(I × knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁),
      knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)) :=
  ContinuousMap.glueClosedEmbeddings
    ((ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)).comp ContinuousMap.snd)
    (collarHomotopyRight h hr₀ hr₁)
    (IsClosedEmbedding.id.prodMap (isClosedEmbedding_inclusion_comp_scale h hr₀ hr₁))
    (IsClosedEmbedding.id.prodMap (isClosedEmbedding_collarToShrunkenExterior h hr₀ hr₁))
    (by ext ⟨t, x⟩; simp only [mem_union, mem_range, Prod.ext_iff, mem_univ, iff_true]
        rcases eq_univ_iff_forall.mp (range_inclusion_union_collar h hr₀ hr₁) x with
          ⟨y, rfl⟩ | ⟨p, rfl⟩
        · exact Or.inl ⟨(t, y), rfl, rfl⟩
        · exact Or.inr ⟨(t, p), rfl, rfl⟩)
    (fun ⟨t, x⟩ ⟨t', p⟩ htp ↦ by
      obtain ⟨rfl, hxp⟩ := Prod.mk.inj htp
      have hxval : (x : X) = Φ p.val := congrArg Subtype.val hxp
      have hpnorm := norm_eq_one_of_inclusion_eq_collar hxval
      apply Subtype.ext; simp only [ContinuousMap.comp_apply, ContinuousMap.snd_apply,
        ContinuousMap.inclusion_apply_coe, hxval, collarHomotopyRight, ContinuousMap.coe_mk,
        hpnorm, div_one, sub_add_cancel, one_smul])

private theorem collarDeformationMap_apply_left (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (t : I) (y : knotExterior (Φ := Φ)) :
    collarDeformationMap h hr₀ hr₁
        (t, ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁) y) =
      ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁) y := by
  change collarDeformationMap h hr₀ hr₁
    ((Prod.map id (ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)))
      (t, y)) = _
  rw [collarDeformationMap, ContinuousMap.glueClosedEmbeddings_apply_left]; rfl

private theorem collarDeformationMap_apply_right (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (t : I) (p : {p : SolidTorus | r ≤ ‖(p.1 : ℂ)‖}) :
    collarDeformationMap h hr₀ hr₁ (t, collarToShrunkenExterior h hr₀ hr₁ p) =
      collarHomotopyRight h hr₀ hr₁ (t, p) := by
  change collarDeformationMap h hr₀ hr₁
    ((Prod.map id (collarToShrunkenExterior h hr₀ hr₁)) (t, p)) = _
  rw [collarDeformationMap, ContinuousMap.glueClosedEmbeddings_apply_right]

/-- Strong deformation retraction homotopy from `id` on `E(Φ ∘ scale r)` to
`inclusion ∘ collarRetract` onto `E(Φ)`, fixing `E(Φ)` pointwise at all `t ∈ [0, 1]`. -/
def collarRetractHomotopy (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (ContinuousMap.id (knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁))).HomotopyRel
      ((ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)).comp
        (collarRetract h hr₀ hr₁))
      {x : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁) |
        (x : X) ∈ knotExterior (Φ := Φ)} where
  toContinuousMap := collarDeformationMap h hr₀ hr₁
  map_zero_left x := by
    rcases eq_univ_iff_forall.mp (range_inclusion_union_collar h hr₀ hr₁) x with
      ⟨y, rfl⟩ | ⟨p, rfl⟩
    · exact collarDeformationMap_apply_left h hr₀ hr₁ 0 y
    · change collarDeformationMap h hr₀ hr₁ (0, collarToShrunkenExterior h hr₀ hr₁ p) = _
      rw [collarDeformationMap_apply_right]
      apply Subtype.ext; simp [collarHomotopyRight, collarToShrunkenExterior]
  map_one_left x := by
    rcases eq_univ_iff_forall.mp (range_inclusion_union_collar h hr₀ hr₁) x with
      ⟨y, rfl⟩ | ⟨p, rfl⟩
    · change collarDeformationMap h hr₀ hr₁ (1, _) = _
      rw [collarDeformationMap_apply_left, ContinuousMap.comp_apply, collarRetract_inclusion]
    · change collarDeformationMap h hr₀ hr₁ (1, collarToShrunkenExterior h hr₀ hr₁ p) = _
      rw [collarDeformationMap_apply_right, ContinuousMap.comp_apply, collarRetract,
        ContinuousMap.glueClosedEmbeddings_apply_right]
      apply Subtype.ext; simp [collarHomotopyRight, collarToExterior, div_eq_inv_mul]
  prop' t x hx := collarDeformationMap_apply_left h hr₀ hr₁ t ⟨(x : X), hx⟩

/-- Explicit radial-collapse formula for `collarRetractHomotopy` on `Φ p` with `r ≤ ‖(p.1 : ℂ)‖`.
-/
theorem coe_collarRetractHomotopy_apply_of_eq_Φ (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (t : I)
    {x : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)}
    {p : SolidTorus} (hxp : (x : X) = Φ p) (hp : r ≤ ‖(p.1 : ℂ)‖) :
    (collarRetractHomotopy h hr₀ hr₁ (t, x) : X) =
      Φ (⟨((1 - (t : ℝ)) + (t : ℝ) / ‖(p.1 : ℂ)‖) • (p.1 : ℂ),
        mem_closedBall_zero_iff.mpr <| by
          have hpos : 0 < ‖(p.1 : ℂ)‖ := hr₀.trans_le hp
          rw [norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr (unitInterval.le_one t))
            (div_nonneg (unitInterval.nonneg t) hpos.le)), add_mul, div_mul_cancel₀ _ hpos.ne']
          nlinarith [mem_closedBall_zero_iff.mp p.1.property, unitInterval.nonneg t,
            unitInterval.le_one t]⟩, p.2) := by
  have hx : x = collarToShrunkenExterior h hr₀ hr₁ ⟨p, hp⟩ := Subtype.ext hxp
  change (collarDeformationMap h hr₀ hr₁ (t, x) : X) = _
  rw [hx, collarDeformationMap_apply_right]; rfl

/-- `collarRetractHomotopy` fixes every point of `knotExterior (Φ := Φ)` at all `t ∈ [0, 1]`. -/
@[simp]
theorem collarRetractHomotopy_apply_of_mem_knotExterior
    (h : TauCeti.IsSolidTorusNeighborhood f Φ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (t : I)
    {x : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)}
    (hx : (x : X) ∈ knotExterior (Φ := Φ)) :
    collarRetractHomotopy h hr₀ hr₁ (t, x) = x :=
  (collarRetractHomotopy h hr₀ hr₁).eq_fst t hx

/-- Homotopy equivalence `knotExterior (Φ := Φ) ≃ₕ knotExterior (Φ := Φ ∘ SolidTorus.scale r)`
induced by inclusion and `collarRetract` for `0 < r ≤ 1`. -/
def collarHomotopyEquiv (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    knotExterior (Φ := Φ) ≃ₕ knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁) where
  toFun := ContinuousMap.inclusion (knotExterior_subset_comp_scale Φ hr₀.le hr₁)
  invFun := collarRetract h hr₀ hr₁
  left_inv := by rw [collarRetract_comp_inclusion]
  right_inv := ⟨(collarRetractHomotopy h hr₀ hr₁).toHomotopy.symm⟩

/-- The forward map of `collarHomotopyEquiv` is the ambient inclusion into `X`. -/
@[simp, grind =]
theorem coe_collarHomotopyEquiv_apply (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (x : knotExterior (Φ := Φ)) :
    (collarHomotopyEquiv h hr₀ hr₁ x : X) = x := (rfl)

/-- The homotopy inverse of `collarHomotopyEquiv` is `collarRetract`. -/
@[simp, grind =]
theorem collarHomotopyEquiv_symm_apply (h : TauCeti.IsSolidTorusNeighborhood f Φ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (x : knotExterior (Φ := Φ ∘ SolidTorus.scale r hr₀.le hr₁)) :
    (collarHomotopyEquiv h hr₀ hr₁).symm x = collarRetract h hr₀ hr₁ x := (rfl)

end Hausdorff

end IsSolidTorusNeighborhood

end AnnularCollar

/-! ### Half-radius logistic bicollar characterization -/

section HalfRadiusBicollar

/-- Point-level formula for `TauCeti.halveBicollar Φ` in terms of `Real.sigmoid`. -/
theorem halveBicollar_apply {X : Type*} (Φ : SolidTorus → X) (u z : Circle) (t : ℝ) :
    TauCeti.halveBicollar Φ ((u, z), t) =
      Φ (⟨t.sigmoid • (u : ℂ), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.sigmoid_pos t).le]
        exact (Real.sigmoid_lt_one t).le⟩, z) := by rfl

/-- At `t = 0`, `TauCeti.halveBicollar Φ` evaluates to `Φ ∘ scale 2⁻¹ ∘ boundaryInclusion`. -/
theorem halveBicollar_zero {X : Type*} (Φ : SolidTorus → X) (q : Circle × Circle) :
    TauCeti.halveBicollar Φ (q, 0) =
      Φ (SolidTorus.scale 2⁻¹ (by norm_num) (by norm_num)
        (TauCeti.SolidTorus.boundaryInclusion q)) := by
  rw [halveBicollar_apply]
  exact congrArg Φ (Prod.ext (Subtype.ext (by simp [Real.sigmoid_zero])) (by simp))

/-- The range of `TauCeti.halveBicollar Φ` equals the punctured open solid-torus image
`Φ '' {p : SolidTorus | 0 < ‖(p.1 : ℂ)‖ ∧ ‖(p.1 : ℂ)‖ < 1}`. -/
theorem range_halveBicollar_eq {X : Type*} (Φ : SolidTorus → X) :
    range (TauCeti.halveBicollar Φ) =
      Φ '' {p : SolidTorus | 0 < ‖(p.1 : ℂ)‖ ∧ ‖(p.1 : ℂ)‖ < 1} := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨u, z⟩, t⟩, rfl⟩; rw [halveBicollar_apply]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;>
      simp [Real.norm_of_nonneg (Real.sigmoid_pos t).le, Real.sigmoid_pos t, Real.sigmoid_lt_one t]
  · rintro ⟨p, ⟨hp₀, hp₁⟩, rfl⟩
    obtain ⟨t, ht⟩ : ‖(p.1 : ℂ)‖ ∈ range Real.sigmoid := Real.range_sigmoid.symm ▸ ⟨hp₀, hp₁⟩
    let u : Circle := ⟨‖(p.1 : ℂ)‖⁻¹ • (p.1 : ℂ),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp hp₀))⟩
    refine ⟨((u, p.2), t), ?_⟩; rw [halveBicollar_apply]
    refine congrArg Φ (Prod.ext (Subtype.ext ?_) rfl)
    change t.sigmoid • (u : ℂ) = (p.1 : ℂ); rw [ht]; exact smul_inv_smul₀ hp₀.ne' (p.1 : ℂ)

namespace IsSolidTorusNeighborhood

/-- For a solid-torus neighbourhood `Φ` of `f`, `range (TauCeti.halveBicollar Φ)` equals the
punctured open tube `Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} \ range f`. -/
theorem range_halveBicollar_eq_image_sdiff_range {X : Type*} [TopologicalSpace X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : TauCeti.IsSolidTorusNeighborhood f Φ) :
    range (TauCeti.halveBicollar Φ) = Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} \ range f := by
  rw [range_halveBicollar_eq Φ]; ext x; refine ⟨?_, ?_⟩
  · rintro ⟨p, ⟨hp₀, hp₁⟩, rfl⟩
    exact ⟨⟨p, hp₁, rfl⟩, (h.apply_mem_range_iff p).not.mpr (norm_pos_iff.mp hp₀)⟩
  · rintro ⟨⟨p, hp₁, rfl⟩, hnot⟩
    exact ⟨p, ⟨norm_pos_iff.mpr ((h.apply_mem_range_iff p).not.mp hnot), hp₁⟩, rfl⟩

/-- The preimage of the half-radius exterior `E(Φ ∘ scale 2⁻¹)` under `TauCeti.halveBicollar Φ` is
`(Circle × Circle) × Set.Ici 0`. -/
theorem preimage_halveBicollar_knotExterior_comp_scale_half {X : Type*} [TopologicalSpace X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : TauCeti.IsSolidTorusNeighborhood f Φ) :
    TauCeti.halveBicollar Φ ⁻¹'
        knotExterior (Φ := Φ ∘ SolidTorus.scale 2⁻¹ (by norm_num) (by norm_num)) =
      univ ×ˢ Ici 0 := by
  simpa only [SolidTorus.coe_scale_half] using h.preimage_halveBicollar_knotExterior

end IsSolidTorusNeighborhood

end HalfRadiusBicollar

end PaperLib.LowDimTopology
