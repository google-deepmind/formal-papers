module

public import PaperLib.KnotTheory.Concordance.ConnectedSum.Basic
public import TauCeti.KnotTheory.ConnectedSum.Commutativity
public import TauCeti.KnotTheory.ConnectedSum.Isotopy
public import TauCeti.KnotTheory.Slice.Concordance

import TauCeti.Analysis.Complex.Inner
import TauCeti.KnotTheory.ConnectedSum.BoostConcordance

/-!
# Algebra of Connected-Sum Concordances, Conformal Sphere Boosts, and Slice Invariants

This module develops the functorial, equivariant, and one-parameter boost algebra of smooth knot
concordances in connected-sum position (`TauCeti.SmoothEmbedding.Concordance.IsConnectedSumPosition`
and `TauCeti.SmoothEmbedding.Concordance.connectedSum`), together with slice-knot, slice-genus, and
cobordism-distance consequences across connected sums:

1. **Connected-sum position, turnover, interchange law, equivariance, and witnesses**:
   characterization and functoriality of
   `TauCeti.SmoothEmbedding.Concordance.IsConnectedSumPosition`, positive/negative witnesses,
   `PaperLib.SmoothEmbedding.Concordance.turnOver`, the middle-four interchange law
   `trans_connectedSum`, hemisphere sign separation `sign_inner_connectedSum`, endpoint reindexing
   `congrEndpoints`, unit and turnover-commutativity laws, and ambient isometry / mirroring
   equivariance.
2. **One-parameter boost group and positioning**: additive group laws (`boost_zero`, `boost_boost`,
   `boostEquiv`), nonnegative boost closure (`IsConnectedSumPosition.boost`), filter-eventual boost
   positioning (`eventually_isConnectedSumPosition_boost`), and first-order arc-straightened
   connected-sum concordances (`concordant_connectedSum_left_of_mfderiv_eq`,
   `concordant_connectedSum_right_of_mfderiv_eq`).
3. **Unknot positioning and slice / cobordism transfer**: ambient-isotopy positioning in $S^3$,
   closure of sliceness and vanishing slice genera, unit cancellation, and both-sided congruence of
   `TauCeti.cobordismDistance` across connected-sum concordances.

## Main definitions

* `PaperLib.SmoothEmbedding.Concordance.congrEndpoints`,
  `PaperLib.SmoothEmbedding.Concordance.turnOver`,
  `PaperLib.SmoothEmbedding.Concordance.mirror`: endpoint reindexing, half-turn turnover, and
  hyperplane mirror reflection of smooth concordances.
* `PaperLib.SmoothCircleEmbedding.boostEquiv`: self-equivalence of smooth knots in `Sⁿ` induced by
  a conformal sphere boost of rapidity `a`.

## Main results

* `PaperLib.SmoothEmbedding.Concordance.isConnectedSumPosition_iff`,
  `PaperLib.SmoothEmbedding.Concordance.isConnectedSumPosition_refl_iff`,
  `PaperLib.SmoothEmbedding.Concordance.isConnectedSumPosition_symm_iff`,
  `PaperLib.SmoothEmbedding.Concordance.exists_concordance_isConnectedSumPosition_and_not`:
  characterizations and positive/negative witnesses on unit spheres.
* `PaperLib.SmoothEmbedding.Concordance.trans_connectedSum`,
  `PaperLib.SmoothEmbedding.Concordance.sign_inner_connectedSum`,
  `PaperLib.SmoothEmbedding.Concordance.connectedSum_refl_greatCircle`,
  `PaperLib.SmoothEmbedding.Concordance.refl_greatCircle_connectedSum`,
  `PaperLib.SmoothEmbedding.Concordance.turnOver_connectedSum`,
  `PaperLib.SmoothEmbedding.Concordance.transDiffeomorph_connectedSum`,
  `PaperLib.SmoothEmbedding.Concordance.mirror_connectedSum`: functoriality, middle-four
  interchange, units, turnover commutativity, and equivariance of glued concordances.
* `PaperLib.SmoothCircleEmbedding.boost_zero`, `PaperLib.SmoothCircleEmbedding.boost_boost`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.boost`,
  `PaperLib.SmoothEmbedding.Concordance.boost_zero`,
  `PaperLib.SmoothEmbedding.Concordance.boost_boost`,
  `PaperLib.SmoothEmbedding.Concordance.IsConnectedSumPosition.boost`,
  `PaperLib.SmoothCircleEmbedding.eventually_isConnectedSumPosition_boost`,
  `PaperLib.SmoothCircleEmbedding.concordant_connectedSum_left_of_mfderiv_eq`,
  `PaperLib.SmoothCircleEmbedding.concordant_connectedSum_right_of_mfderiv_eq`: boost group and
  positioning.
* `PaperLib.SmoothCircleEmbedding.exists_smoothAmbientIsotopic_isConnectedSumPosition_unknot`,
  `PaperLib.SmoothCircleEmbedding.concordant_greatCircle_connectedSum_of_concordance`,
  `PaperLib.SmoothCircleEmbedding.isSmoothlySlice_connectedSum_of_concordance_greatCircle`,
  `PaperLib.SmoothCircleEmbedding.concordant_connectedSum_of_concordance_greatCircle_left`,
  `PaperLib.SmoothCircleEmbedding.concordant_connectedSum_of_concordance_greatCircle_right`,
  `PaperLib.SmoothCircleEmbedding.cobordismDistance_connectedSum_congr`,
  `PaperLib.SmoothCircleEmbedding.cobordismDistance_connectedSum_congr_right`: slice and cobordism
  laws.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, Chapter 8, `doi:10.1007/978-1-4612-0691-0`,
  ISBN 0-387-98254-X.
* C. Livingston, *A Survey of Classical Knot Concordance*, in *Handbook of Knot Theory*,
  Elsevier, 2005, 319–347, `doi:10.1016/b978-044451452-3/50008-3`.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics **20**, American Mathematical Society, 1999, `doi:10.1090/gsm/020`,
  ISBN 0-8218-0994-6.
* R. H. Fox and J. W. Milnor, *Singularities of 2-spheres in 4-space and cobordism of knots*,
  Osaka J. Math. **3** (1966), 257–267, `doi:10.18910/7307`.
-/

public section

noncomputable section

open Metric Module Set Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace PaperLib

namespace SmoothEmbedding.Concordance

open TauCeti TauCeti.SmoothEmbedding.Concordance TauCeti.SmoothCircleEmbedding
open TauCeti.SmoothEmbedding (Concordance)

/-! ### Endpoint reindexing of smooth concordances -/

section CongrEndpoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {k : ℕ∞ω} {f f' g g' : SmoothEmbedding I J k M N}

/-- Reindex the initial and final embeddings of a smooth concordance along equalities of smooth
embeddings, leaving the underlying smooth track unchanged. -/
def congrEndpoints (F : Concordance f g) (hf : f = f') (hg : g = g') : Concordance f' g' where
  toSmoothEmbedding := F.toSmoothEmbedding
  isCollaredTrack_toSmoothEmbedding := hf ▸ hg ▸ F.isCollaredTrack_toSmoothEmbedding

/-- Endpoint reindexing packages the same track embedding with transported collar proofs. -/
theorem congrEndpoints_def (F : Concordance f g) (hf : f = f') (hg : g = g') :
    congrEndpoints F hf hg =
      ⟨F.toSmoothEmbedding, hf ▸ hg ▸ F.isCollaredTrack_toSmoothEmbedding⟩ := by
  rfl

/-- Endpoint reindexing leaves every point of the concordance track unchanged. -/
@[simp, grind =]
theorem congrEndpoints_apply (F : Concordance f g) (hf : f = f') (hg : g = g') (p : M × ℝ) :
    congrEndpoints F hf hg p = F p := by
  rw [← coe_toSmoothEmbedding, congrEndpoints, ← coe_toSmoothEmbedding]

/-- Reindexing endpoints along reflexivity equalities is the identity on concordances. -/
@[simp]
theorem congrEndpoints_rfl (F : Concordance f g) : congrEndpoints F rfl rfl = F :=
  Concordance.ext fun _ ↦ congrEndpoints_apply F rfl rfl _

end CongrEndpoints

/-! ### Functoriality, interchange law, equivariance, and non-vacuity -/

section ConnectedSumAlgebra

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}
  {K K' K₁ K₁' K₁'' K₂ K₂' K₂'' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
  {F : Concordance K K'}

/-- Characterization of connected-sum position for a smooth concordance: it agrees locally with the
standard strip over the closed lower semicircle and maps the open upper semicircle over the open
upper hemisphere. -/
@[grind =]
theorem isConnectedSumPosition_iff :
    F.IsConnectedSumPosition ι ↔
      (∀ {p : Circle × ℝ}, (p.1 : ℂ).im ≤ 0 →
        ⇑F =ᶠ[𝓝 p] Prod.map (greatCircle (n := n) ι) _root_.id) ∧
      (∀ {p : Circle × ℝ}, 0 < (p.1 : ℂ).im → 0 < ⟪((F p).1 : E), ι Complex.I⟫) :=
  ⟨fun h ↦ ⟨fun hp ↦ h.eventuallyEq_prodMap hp, fun hp ↦ h.inner_pos hp⟩,
    fun h ↦ ⟨fun hp ↦ h.1 hp, fun hp ↦ h.2 hp⟩⟩

/-- The constant concordance on `K` is in connected-sum position if and only if `K` is in
connected-sum position. -/
@[simp]
theorem isConnectedSumPosition_refl_iff :
    (Concordance.refl K).IsConnectedSumPosition ι ↔
      SmoothCircleEmbedding.IsConnectedSumPosition ι K :=
  ⟨IsConnectedSumPosition.initial, isConnectedSumPosition_refl⟩

/-- Reversing time preserves and reflects connected-sum position of a concordance. -/
@[simp]
theorem isConnectedSumPosition_symm_iff :
    F.symm.IsConnectedSumPosition ι ↔ F.IsConnectedSumPosition ι :=
  ⟨fun h ↦ F.symm_symm ▸ h.symm, IsConnectedSumPosition.symm⟩

/-- Endpoint reindexing preserves and reflects connected-sum position of a concordance. -/
@[simp]
theorem isConnectedSumPosition_congrEndpoints_iff {L L' :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (hK : K = L) (hK' : K' = L') :
    (congrEndpoints F hK hK').IsConnectedSumPosition ι ↔ F.IsConnectedSumPosition ι := by
  subst hK hK'
  simp

variable (ι) in
/-- Positive witness: the constant concordance of the great circle `ι` is in connected-sum
position. -/
theorem isConnectedSumPosition_refl_greatCircle :
    (Concordance.refl (greatCircle (n := n) ι)).IsConnectedSumPosition ι :=
  isConnectedSumPosition_refl (isConnectedSumPosition_greatCircle ι)

variable (ι) in
/-- Negative witness: the constant concordance of the orientation-reversed great circle `ι` is not
in connected-sum position, because it sends `i` into the lower hemisphere. -/
theorem not_isConnectedSumPosition_refl_reverse_greatCircle :
    ¬ (Concordance.refl (greatCircle (n := n) ι).reverse).IsConnectedSumPosition ι := by
  intro h
  let z₀ : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have hz₀ : 0 < (z₀ : ℂ).im := by simp [z₀]
  have hpos := h.initial.inner_pos hz₀
  rw [reverse_apply, coe_greatCircle_apply, Circle.coe_inv_eq_conj, ι.inner_map_map,
    Complex.real_inner_I_right] at hpos
  have him : ((starRingEnd ℂ) (z₀ : ℂ)).im = -1 := by simp [z₀]
  linarith

variable (ι) in
/-- Non-vacuity and non-tautology witness for `Concordance.IsConnectedSumPosition` on every unit
sphere carrying a great circle `ι`. -/
theorem exists_concordance_isConnectedSumPosition_and_not :
    (∃ (L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (G : Concordance L L),
      G.IsConnectedSumPosition ι) ∧
    (∃ (L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (G : Concordance L L),
      ¬ G.IsConnectedSumPosition ι) :=
  ⟨⟨greatCircle ι, Concordance.refl _, isConnectedSumPosition_refl_greatCircle ι⟩,
    ⟨(greatCircle ι).reverse, Concordance.refl _,
      not_isConnectedSumPosition_refl_reverse_greatCircle ι⟩⟩

variable {F₁ : Concordance K₁ K₁'} {G₁ : Concordance K₁' K₁''}
  {F₂ : Concordance K₂ K₂'} {G₂ : Concordance K₂' K₂''}

/-- **Middle-four interchange law**: stacking two connected sums of concordances in connected-sum
position agrees with the connected sum of the stacked concordances. -/
theorem trans_connectedSum (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι)
    (hG₁ : G₁.IsConnectedSumPosition ι) (hG₂ : G₂.IsConnectedSumPosition ι) :
    (F₁.connectedSum F₂ hF₁ hF₂).trans (G₁.connectedSum G₂ hG₁ hG₂) =
      (F₁.trans G₁).connectedSum (F₂.trans G₂) (hF₁.trans hG₁) (hF₂.trans hG₂) := by
  refine Concordance.ext fun ⟨z, t⟩ ↦ ?_
  rcases le_or_gt t (1 / 2) with ht | ht <;> rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [trans_apply_of_le _ _ _ ht, connectedSum_apply_of_im_nonneg hF₁ hF₂ (p := (z, 3 * t)) hz,
      connectedSum_apply_of_im_nonneg (hF₁.trans hG₁) (hF₂.trans hG₂) (p := (z, t)) hz,
      trans_apply_of_le _ _ _ ht]
  · rw [trans_apply_of_le _ _ _ ht, connectedSum_apply_of_im_neg hF₁ hF₂ (p := (z, 3 * t)) hz,
      connectedSum_apply_of_im_neg (hF₁.trans hG₁) (hF₂.trans hG₂) (p := (z, t)) hz,
      trans_apply_of_le _ _ _ ht]
    simp [Prod.map_apply']
  · rw [trans_apply_of_lt _ _ _ ht,
      connectedSum_apply_of_im_nonneg hG₁ hG₂ (p := (z, 3 * t - 2)) hz,
      connectedSum_apply_of_im_nonneg (hF₁.trans hG₁) (hF₂.trans hG₂) (p := (z, t)) hz,
      trans_apply_of_lt _ _ _ ht]
  · rw [trans_apply_of_lt _ _ _ ht,
      connectedSum_apply_of_im_neg hG₁ hG₂ (p := (z, 3 * t - 2)) hz,
      connectedSum_apply_of_im_neg (hF₁.trans hG₁) (hF₂.trans hG₂) (p := (z, t)) hz,
      trans_apply_of_lt _ _ _ ht]
    simp [Prod.map_apply']

/-- The equatorial hyperplane `⟪x, ι i⟫ = 0` separates the two summands of a connected sum of
concordances: the sign of the height `⟪(F₁ # F₂)(z, t).1, ι i⟫` equals the sign of `Im z`. -/
theorem sign_inner_connectedSum (hF₁ : F₁.IsConnectedSumPosition ι)
    (hF₂ : F₂.IsConnectedSumPosition ι) (p : Circle × ℝ) :
    SignType.sign ⟪((F₁.connectedSum F₂ hF₁ hF₂ p).1 : E), ι Complex.I⟫ =
      SignType.sign (p.1 : ℂ).im := by
  rcases le_or_gt 0 (p.1 : ℂ).im with hp | hp
  · rw [connectedSum_apply_of_im_nonneg hF₁ hF₂ hp, hF₁.sign_inner]
  · have hrefl (x : E) : ⟪(LinearMap.range ι.toLinearMap)ᗮ.reflection x, ι Complex.I⟫ =
        -⟪x, ι Complex.I⟫ :=
      Submodule.inner_reflection_orthogonal_of_mem _ _ (LinearMap.mem_range_self _ _)
    rw [connectedSum_apply_of_im_neg hF₁ hF₂ hp]
    simpa [Prod.map_apply', hrefl, Left.sign_neg, neg_eq_iff_eq_neg] using
      hF₂.sign_inner (-p.1, p.2)

/-- An ambient linear isometry of `E` fixing the plane `ι ℂ` pointwise preserves connected-sum
position of smooth concordances. -/
theorem IsConnectedSumPosition.transDiffeomorph (hF : F.IsConnectedSumPosition ι)
    {e : E ≃ₗᵢ[ℝ] E} (he : ∀ w, e (ι w) = ι w) :
    (F.transDiffeomorph
      (e.unitSphereDiffeomorph (n := n) (k := n) ∞)).IsConnectedSumPosition ι where
  eventuallyEq_prodMap {p} hp := by
    filter_upwards [hF.eventuallyEq_prodMap hp] with q hq
    obtain ⟨z, t⟩ := q
    simp only [Prod.map_apply, id_eq] at hq
    ext <;> simp [hq, he]
  inner_pos {p} hp := by
    rw [transDiffeomorph_apply, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
      ← he, LinearIsometryEquiv.inner_map_map]
    exact hF.inner_pos hp

/-- An ambient linear isometry of `E` fixing the plane `ι ℂ` pointwise commutes with the connected
sum of smooth concordances. -/
theorem transDiffeomorph_connectedSum (hF₁ : F₁.IsConnectedSumPosition ι)
    (hF₂ : F₂.IsConnectedSumPosition ι) {e : E ≃ₗᵢ[ℝ] E} (he : ∀ w, e (ι w) = ι w) :
    (F₁.connectedSum F₂ hF₁ hF₂).transDiffeomorph
        (e.unitSphereDiffeomorph (n := n) (k := n) ∞) =
      congrEndpoints
        ((F₁.transDiffeomorph (e.unitSphereDiffeomorph ∞)).connectedSum
          (F₂.transDiffeomorph (e.unitSphereDiffeomorph ∞))
          (IsConnectedSumPosition.transDiffeomorph hF₁ he)
          (IsConnectedSumPosition.transDiffeomorph hF₂ he))
        (TauCeti.SmoothCircleEmbedding.transDiffeomorph_connectedSum
          hF₁.initial hF₂.initial he).symm
        (TauCeti.SmoothCircleEmbedding.transDiffeomorph_connectedSum
          hF₁.final hF₂.final he).symm := by
  refine Concordance.ext fun ⟨z, t⟩ ↦ ?_
  rw [congrEndpoints_apply]
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [transDiffeomorph_apply, connectedSum_apply_of_im_nonneg hF₁ hF₂ (p := (z, t)) hz,
      connectedSum_apply_of_im_nonneg _ _ (p := (z, t)) hz, transDiffeomorph_apply]
  · rw [transDiffeomorph_apply, connectedSum_apply_of_im_neg hF₁ hF₂ (p := (z, t)) hz,
      connectedSum_apply_of_im_neg _ _ (p := (z, t)) hz]
    have heq : Set.EqOn e _root_.id (LinearMap.range ι.toLinearMap) := by
      rintro _ ⟨w, rfl⟩
      exact he w
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [Prod.map_fst, Prod.map_fst, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, transDiffeomorph_apply,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]
      exact (Submodule.reflection_orthogonal_apply_of_eqOn _ heq _).symm
    · simp [Prod.map_apply']

/-- The **turned-over concordance** `T_ι(F)` of a smooth collared concordance `F` from `K` to `K'`:
transports `F` by the planar half-turn in `ι ℂ` and precomposes the circle parameter with `-1`. -/
def turnOver (ι : ℂ →ₗᵢ[ℝ] E) (F : Concordance K K') :
    Concordance (TauCeti.SmoothCircleEmbedding.turnOver ι K)
      (TauCeti.SmoothCircleEmbedding.turnOver ι K') :=
  congrEndpoints
    ((F.transDiffeomorph ((LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph
      (n := n) (k := n) ∞)).compDiffeomorph (circleRotationHom (-1)))
    (SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp)
    (SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp)

/-- Explicit unfolding equation for `Concordance.turnOver`. -/
theorem turnOver_def (ι : ℂ →ₗᵢ[ℝ] E) (F : Concordance K K') :
    turnOver ι F =
      congrEndpoints
        ((F.transDiffeomorph ((LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph
          (n := n) (k := n) ∞)).compDiffeomorph (circleRotationHom (-1)))
        (SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp)
        (SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp) := by rfl

/-- Evaluating `turnOver ι F` at `(z, t)` reflects `(F (-z, t)).1` across `(ι ℂ)ᗮ` and keeps the
time coordinate `(F (-z, t)).2`. -/
@[simp, grind =]
theorem turnOver_apply (ι : ℂ →ₗᵢ[ℝ] E) (F : Concordance K K') (p : Circle × ℝ) :
    turnOver ι F p =
      Prod.map ((LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph
        (n := n) (k := n) ∞) _root_.id (F (-p.1, p.2)) := by
  rw [turnOver_def, congrEndpoints_apply, compDiffeomorph_apply, transDiffeomorph_apply]
  simp [Prod.map_apply']

/-- Turning a smooth collared concordance over twice recovers the same track pointwise. -/
theorem turnOver_turnOver_apply (ι : ℂ →ₗᵢ[ℝ] E) (F : Concordance K K') (p : Circle × ℝ) :
    turnOver ι (turnOver ι F) p = F p := by
  obtain ⟨z, t⟩ := p
  ext <;> simp

/-- The constant concordance of the great circle `ι` acts as a pointwise right unit for the
connected sum of concordances. -/
@[simp]
theorem connectedSum_refl_greatCircle_apply (hF₁ : F₁.IsConnectedSumPosition ι)
    (h₀ : (Concordance.refl (greatCircle (n := n) ι)).IsConnectedSumPosition ι)
    (p : Circle × ℝ) :
    F₁.connectedSum (Concordance.refl (greatCircle ι)) hF₁ h₀ p = F₁ p := by
  obtain ⟨z, t⟩ := p
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · exact connectedSum_apply_of_im_nonneg hF₁ h₀ hz
  · rw [connectedSum_apply_of_im_neg hF₁ h₀ (p := (z, t)) hz, refl_apply, hF₁.apply_eq hz.le]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [Prod.map_fst, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
      reflection_greatCircle_neg, coe_greatCircle_apply]

/-- Bundled right-unit law for the connected sum of concordances. -/
theorem connectedSum_refl_greatCircle (hF₁ : F₁.IsConnectedSumPosition ι)
    (h₀ : (Concordance.refl (greatCircle (n := n) ι)).IsConnectedSumPosition ι) :
    F₁.connectedSum (Concordance.refl (greatCircle ι)) hF₁ h₀ =
      congrEndpoints F₁ (connectedSum_greatCircle hF₁.initial h₀.initial).symm
        (connectedSum_greatCircle hF₁.final h₀.final).symm :=
  Concordance.ext fun p ↦ by rw [congrEndpoints_apply, connectedSum_refl_greatCircle_apply]

/-- Pointwise left-unit law: summing `refl (greatCircle ι)` on the left with `F₂` evaluates to
`turnOver ι F₂`. -/
@[simp]
theorem refl_greatCircle_connectedSum_apply
    (h₀ : (Concordance.refl (greatCircle (n := n) ι)).IsConnectedSumPosition ι)
    (hF₂ : F₂.IsConnectedSumPosition ι) (p : Circle × ℝ) :
    (Concordance.refl (greatCircle ι)).connectedSum F₂ h₀ hF₂ p = turnOver ι F₂ p := by
  obtain ⟨z, t⟩ := p
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · have hneg : ((-z : Circle) : ℂ).im ≤ 0 := by simpa using hz
    rw [connectedSum_apply_of_im_nonneg h₀ hF₂ (p := (z, t)) hz, refl_apply, turnOver_apply,
      hF₂.apply_eq (p := (-z, t)) hneg]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [Prod.map_fst, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
      reflection_greatCircle_neg, coe_greatCircle_apply]
  · rw [connectedSum_apply_of_im_neg h₀ hF₂ (p := (z, t)) hz, turnOver_apply]

/-- Bundled left-unit law: summing `refl (greatCircle ι)` on the left with `F₂` equals
`turnOver ι F₂` reindexed along the endpoint identities `greatCircle ι # K₂ = turnOver ι K₂`. -/
theorem refl_greatCircle_connectedSum
    (h₀ : (Concordance.refl (greatCircle (n := n) ι)).IsConnectedSumPosition ι)
    (hF₂ : F₂.IsConnectedSumPosition ι) :
    (Concordance.refl (greatCircle ι)).connectedSum F₂ h₀ hF₂ =
      congrEndpoints (turnOver ι F₂)
        (PaperLib.SmoothCircleEmbedding.greatCircle_connectedSum_eq_turnOver
          h₀.initial hF₂.initial).symm
        (PaperLib.SmoothCircleEmbedding.greatCircle_connectedSum_eq_turnOver
          h₀.final hF₂.final).symm :=
  Concordance.ext fun p ↦ by rw [congrEndpoints_apply, refl_greatCircle_connectedSum_apply]

/-- Pointwise turnover commutativity for glued concordances: turning over `F₁ # F₂` swaps the two
concordance summands. -/
theorem turnOver_connectedSum_apply (hF₁ : F₁.IsConnectedSumPosition ι)
    (hF₂ : F₂.IsConnectedSumPosition ι) (p : Circle × ℝ) :
    turnOver ι (F₁.connectedSum F₂ hF₁ hF₂) p = F₂.connectedSum F₁ hF₂ hF₁ p := by
  obtain ⟨z, t⟩ := p
  rcases lt_trichotomy (z : ℂ).im 0 with hz | hz | hz
  · have hneg : 0 ≤ ((-z : Circle) : ℂ).im := by simpa using hz.le
    rw [turnOver_apply, connectedSum_apply_of_im_nonneg hF₁ hF₂ (p := (-z, t)) hneg,
      connectedSum_apply_of_im_neg hF₂ hF₁ (p := (z, t)) hz]
  · have hneg : ((-z : Circle) : ℂ).im ≤ 0 := by simp [hz]
    rw [turnOver_apply, connectedSum_apply_of_im_nonneg hF₁ hF₂ (p := (-z, t)) (by simp [hz]),
      connectedSum_apply_of_im_nonneg hF₂ hF₁ (p := (z, t)) hz.ge,
      hF₁.apply_eq (p := (-z, t)) hneg, hF₂.apply_eq (p := (z, t)) hz.le]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [Prod.map_fst, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
      reflection_greatCircle_neg, coe_greatCircle_apply]
  · have hneg : ((-z : Circle) : ℂ).im < 0 := by simpa using hz
    rw [turnOver_apply, connectedSum_apply_of_im_neg hF₁ hF₂ (p := (-z, t)) hneg,
      connectedSum_apply_of_im_nonneg hF₂ hF₁ (p := (z, t)) hz.le]
    ext <;> simp

/-- Bundled turnover commutativity for glued concordances: `turnOver ι (F₁ # F₂)` equals `F₂ # F₁`
along `TauCeti.SmoothCircleEmbedding.turnOver_connectedSum`. -/
theorem turnOver_connectedSum (hF₁ : F₁.IsConnectedSumPosition ι)
    (hF₂ : F₂.IsConnectedSumPosition ι) :
    turnOver ι (F₁.connectedSum F₂ hF₁ hF₂) =
      congrEndpoints (F₂.connectedSum F₁ hF₂ hF₁)
        (TauCeti.SmoothCircleEmbedding.turnOver_connectedSum ι hF₁.initial hF₂.initial).symm
        (TauCeti.SmoothCircleEmbedding.turnOver_connectedSum ι hF₁.final hF₂.final).symm :=
  Concordance.ext fun p ↦ by rw [congrEndpoints_apply, turnOver_connectedSum_apply]

end ConnectedSumAlgebra

/-! ### Mirroring concordances and connected sums in `S³` -/

section Mirror

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section MirrorGeneral

variable {m : ℕ}
  {L L' : SmoothCircleEmbedding (𝓡 m) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}

/-- The **mirror image** of a smooth concordance between knots in the unit sphere of `ℝᵐ⁺¹`: its
ambient transport along the reflection in the coordinate hyperplane `xₘ = 0`. -/
def mirror (G : Concordance L L') : Concordance L.mirror L'.mirror :=
  congrEndpoints
    (G.transDiffeomorph
      ((ℝ ∙ EuclideanSpace.single (Fin.last m) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph
        (n := m) (k := m) ∞))
    (TauCeti.SmoothCircleEmbedding.mirror_def L).symm
    (TauCeti.SmoothCircleEmbedding.mirror_def L').symm

/-- Mirroring a smooth concordance transports it by the reflection in the last coordinate
hyperplane. -/
theorem mirror_def (G : Concordance L L') :
    mirror G =
      congrEndpoints
        (G.transDiffeomorph
          ((ℝ ∙ EuclideanSpace.single (Fin.last m) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph
            (n := m) (k := m) ∞))
        (TauCeti.SmoothCircleEmbedding.mirror_def L).symm
        (TauCeti.SmoothCircleEmbedding.mirror_def L').symm := by
  rfl

/-- Mirroring a smooth concordance reflects the sphere coordinate in the hyperplane `xₘ = 0` and
preserves the time coordinate. -/
@[simp, grind =]
theorem mirror_apply (G : Concordance L L') (p : Circle × ℝ) :
    mirror G p =
      ((ℝ ∙ EuclideanSpace.single (Fin.last m) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph
        (n := m) (k := m) ∞ (G p).1, (G p).2) := by
  rw [mirror_def, congrEndpoints_apply, transDiffeomorph_apply]

end MirrorGeneral

variable {L L' L₁ L₁' L₂ L₂' :
    SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {G : Concordance L L'} {G₁ : Concordance L₁ L₁'} {G₂ : Concordance L₂ L₂'}

/-- Mirroring preserves connected-sum position for smooth concordances in `S³` relative to the
unknot plane `complexToEuclideanFour`. -/
theorem IsConnectedSumPosition.mirror
    (hG : G.IsConnectedSumPosition complexToEuclideanFour) :
    (mirror G).IsConnectedSumPosition complexToEuclideanFour := by
  rw [mirror_def, isConnectedSumPosition_congrEndpoints_iff]
  exact IsConnectedSumPosition.transDiffeomorph hG mirror_reflection_complexToEuclideanFour

/-- Mirroring commutes with the connected sum of smooth concordances in `S³`. -/
@[simp]
theorem mirror_connectedSum (hG₁ : G₁.IsConnectedSumPosition complexToEuclideanFour)
    (hG₂ : G₂.IsConnectedSumPosition complexToEuclideanFour) :
    mirror (G₁.connectedSum G₂ hG₁ hG₂) =
      congrEndpoints
        ((mirror G₁).connectedSum (mirror G₂)
          (IsConnectedSumPosition.mirror hG₁) (IsConnectedSumPosition.mirror hG₂))
        (TauCeti.SmoothCircleEmbedding.mirror_connectedSum hG₁.initial hG₂.initial).symm
        (TauCeti.SmoothCircleEmbedding.mirror_connectedSum hG₁.final hG₂.final).symm := by
  refine Concordance.ext fun ⟨z, t⟩ ↦ ?_
  rw [mirror_def, congrEndpoints_apply, congrEndpoints_apply,
    transDiffeomorph_connectedSum hG₁ hG₂ mirror_reflection_complexToEuclideanFour,
    congrEndpoints_apply]
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ (p := (z, t)) hz,
      connectedSum_apply_of_im_nonneg
        (IsConnectedSumPosition.mirror hG₁) (IsConnectedSumPosition.mirror hG₂) (p := (z, t)) hz,
      mirror_def, congrEndpoints_apply]
  · rw [connectedSum_apply_of_im_neg _ _ (p := (z, t)) hz,
      connectedSum_apply_of_im_neg
        (IsConnectedSumPosition.mirror hG₁) (IsConnectedSumPosition.mirror hG₂) (p := (z, t)) hz,
      mirror_def, congrEndpoints_apply]

end Mirror

/-! ### Conformal sphere boost laws on smooth concordances -/

section BoostConcordanceGroup

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- Boosting a smooth concordance by rapidity `0` leaves every point of its track unchanged. -/
theorem boost_zero_apply (ι : ℂ →ₗᵢ[ℝ] E) (F : Concordance K K') (p : Circle × ℝ) :
    F.boost ι 0 p = F p := by
  obtain ⟨w, t⟩ := p
  have hw : (circleBoostDiffeotopy (m := ∞) (-0)).final w = w := by
    apply Subtype.ext
    rw [neg_zero, coe_circleBoostDiffeotopy_final_apply, sphereBoost_zero, id_eq]
  rw [boost_apply, hw]
  ext
  · rw [coe_sphereBoostDiffeotopy_final_apply, sphereBoost_zero, id_eq]
  · rfl

/-- Boosting a smooth concordance successively by rapidities `b` and `a` agrees pointwise with
boosting by `a + b`. -/
theorem boost_boost_apply (ι : ℂ →ₗᵢ[ℝ] E) (a b : ℝ) (F : Concordance K K') (p : Circle × ℝ) :
    (F.boost ι b).boost ι a p = F.boost ι (a + b) p := by
  obtain ⟨w, t⟩ := p
  have hw : (circleBoostDiffeotopy (m := ∞) (-b)).final
      ((circleBoostDiffeotopy (m := ∞) (-a)).final w) =
      (circleBoostDiffeotopy (m := ∞) (-(a + b))).final w := by
    apply Subtype.ext
    rw [coe_circleBoostDiffeotopy_final_apply, coe_circleBoostDiffeotopy_final_apply,
      coe_circleBoostDiffeotopy_final_apply,
      sphereBoost_sphereBoost (by simp) (Circle.norm_coe w), neg_add_rev, add_comm]
  rw [boost_apply, boost_apply, boost_apply, hw]
  ext
  · rw [coe_sphereBoostDiffeotopy_final_apply, coe_sphereBoostDiffeotopy_final_apply,
      coe_sphereBoostDiffeotopy_final_apply,
      sphereBoost_sphereBoost ι.norm_map_I (norm_eq_of_mem_sphere _)]
  · rfl

/-- Boosting a smooth concordance in connected-sum position by any nonnegative rapidity `a ≥ 0`
preserves connected-sum position. -/
theorem IsConnectedSumPosition.boost {ι : ℂ →ₗᵢ[ℝ] E} {F : Concordance K K'}
    (hF : F.IsConnectedSumPosition ι) {a : ℝ} (ha : 0 ≤ a) :
    (F.boost ι a).IsConnectedSumPosition ι := by
  set m := (circleBoostDiffeotopy (m := ∞) (-a)).final
  set U := {q : Circle × ℝ | ⇑F =ᶠ[𝓝 q] Prod.map (greatCircle (n := n) ι) _root_.id}
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hgm : Continuous (fun p : Circle × ℝ ↦ (m p.1, p.2)) :=
    m.continuous.comp continuous_fst |>.prodMk continuous_snd
  have him (w : Circle) (hw : (w : ℂ).im ≤ 0) : ((m w : Circle) : ℂ).im ≤ 0 := by
    have hm := monotone_inner_sphereBoost (v := Complex.I) (x := (w : ℂ)) (by simp)
      (Circle.norm_coe w) (neg_nonpos.2 ha)
    simp only [sphereBoost_zero, id_eq, Complex.real_inner_I_right] at hm
    have hmw : ((m w : Circle) : ℂ) = sphereBoost Complex.I (-a) w :=
      coe_circleBoostDiffeotopy_final_apply (-a) w
    rw [hmw]
    linarith
  have hstrip (p : Circle × ℝ) (hp : (m p.1, p.2) ∈ U) :
      F.boost ι a p = (greatCircle (n := n) ι p.1, p.2) := by
    have hFp : F (m p.1, p.2) = (greatCircle (n := n) ι (m p.1), p.2) := hp.eq_of_nhds
    rw [boost_apply, hFp, Diffeotopy.final_apply, Diffeotopy.final_apply,
      sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy]
  refine ⟨fun {p} hp ↦ ?_, fun {p} hp ↦ ?_⟩
  · filter_upwards [(hUo.preimage hgm).mem_nhds (hF.eventuallyEq_prodMap (him p.1 hp))] with q hq
    exact hstrip q hq
  · by_cases hmp : (m p.1, p.2) ∈ U
    · rw [hstrip p hmp]
      simpa [ι.inner_map_map, Complex.inner] using hp
    · have hpos : 0 < ⟪((F (m p.1, p.2)).1 : E), ι Complex.I⟫ :=
        hF.inner_pos (not_le.1 fun h ↦ hmp (hF.eventuallyEq_prodMap h))
      have hmono := monotone_inner_sphereBoost ι.norm_map_I
        (norm_eq_of_mem_sphere (F (m p.1, p.2)).1) ha
      simp only [sphereBoost_zero, id_eq] at hmono
      rw [boost_apply, coe_sphereBoostDiffeotopy_final_apply]
      exact hpos.trans_le hmono

end BoostConcordanceGroup

end SmoothEmbedding.Concordance

namespace SmoothCircleEmbedding

open TauCeti TauCeti.SmoothEmbedding TauCeti.SmoothCircleEmbedding

/-! ### One-parameter group and positivity algebra of conformal sphere boosts -/

section BoostGroup

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- Boosting a knot by rapidity `0` returns the same parametrized knot. -/
@[simp]
theorem boost_zero (ι : ℂ →ₗᵢ[ℝ] E) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    boost ι 0 K = K := by
  ext w : 2
  have hw : (circleBoostDiffeotopy (m := ∞) (-0)).final w = w := by
    apply Subtype.ext
    rw [neg_zero, coe_circleBoostDiffeotopy_final_apply, sphereBoost_zero, id_eq]
  rw [coe_boost_apply, hw, sphereBoost_zero, id_eq]

/-- Conformal boosts of knots form a one-parameter additive action: boosting by `b` and then by `a`
equals boosting by `a + b`. -/
theorem boost_boost (ι : ℂ →ₗᵢ[ℝ] E) (a b : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    boost ι a (boost ι b K) = boost ι (a + b) K := by
  ext w : 2
  have hw : (circleBoostDiffeotopy (m := ∞) (-b)).final
      ((circleBoostDiffeotopy (m := ∞) (-a)).final w) =
      (circleBoostDiffeotopy (m := ∞) (-(a + b))).final w := by
    apply Subtype.ext
    rw [coe_circleBoostDiffeotopy_final_apply, coe_circleBoostDiffeotopy_final_apply,
      coe_circleBoostDiffeotopy_final_apply,
      sphereBoost_sphereBoost (by simp) (Circle.norm_coe w), neg_add_rev, add_comm]
  rw [coe_boost_apply, coe_boost_apply, coe_boost_apply, hw,
    sphereBoost_sphereBoost ι.norm_map_I (norm_eq_of_mem_sphere _)]

/-- Boosting knots along `ι` by a fixed rapidity `a` is injective. -/
theorem boost_injective (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) :
    Function.Injective (boost (n := n) ι a) := by
  have hinv : Function.LeftInverse (boost (n := n) ι (-a)) (boost (n := n) ι a) := fun K ↦ by
    rw [boost_boost, neg_add_cancel, boost_zero]
  exact hinv.injective

/-- Two knots have the same boost of rapidity `a` if and only if they are equal. -/
@[simp]
theorem boost_inj {ι : ℂ →ₗᵢ[ℝ] E} {a : ℝ}
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} :
    boost ι a K₁ = boost ι a K₂ ↔ K₁ = K₂ :=
  (boost_injective ι a).eq_iff

/-- The self-equivalence of smooth knots in `Sⁿ` induced by the conformal boost of rapidity `a`
along `ι`, with explicit inverse given by rapidity `-a`. -/
def boostEquiv (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) ≃
      SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) where
  toFun := boost ι a
  invFun := boost ι (-a)
  left_inv K := by rw [boost_boost, neg_add_cancel, boost_zero]
  right_inv K := by rw [boost_boost, add_neg_cancel, boost_zero]

/-- Explicit unfolding equation for `boostEquiv`. -/
theorem boostEquiv_def (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) :
    boostEquiv (n := n) ι a =
      ⟨boost ι a, boost ι (-a),
        fun K ↦ by rw [boost_boost, neg_add_cancel, boost_zero],
        fun K ↦ by rw [boost_boost, add_neg_cancel, boost_zero]⟩ := by
  rfl

/-- Applying `boostEquiv ι a` evaluates `boost ι a`. -/
@[simp, grind =]
theorem boostEquiv_apply (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    boostEquiv ι a K = boost ι a K := by
  rfl

/-- Applying the inverse of `boostEquiv ι a` evaluates `boost ι (-a)`. -/
@[simp, grind =]
theorem boostEquiv_symm_apply (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    (boostEquiv ι a).symm K = boost ι (-a) K := by
  rfl

/-- At rapidity `0`, `boostEquiv` is the identity equivalence. -/
@[simp]
theorem boostEquiv_zero (ι : ℂ →ₗᵢ[ℝ] E) :
    boostEquiv (n := n) ι 0 = Equiv.refl _ := by
  ext K : 1
  exact boost_zero ι K

/-- Rapidities add contravariantly in `Equiv.trans` order (covariantly as left actions):
`boostEquiv ι (a + b) = (boostEquiv ι b).trans (boostEquiv ι a)`. -/
theorem boostEquiv_add (ι : ℂ →ₗᵢ[ℝ] E) (a b : ℝ) :
    boostEquiv (n := n) ι (a + b) = (boostEquiv ι b).trans (boostEquiv ι a) := by
  ext K : 1
  exact (boost_boost ι a b K).symm

/-- Boosting a knot in connected-sum position by any nonnegative rapidity `a ≥ 0` preserves
connected-sum position. -/
theorem IsConnectedSumPosition.boost {ι : ℂ →ₗᵢ[ℝ] E}
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (hK : IsConnectedSumPosition ι K) {a : ℝ} (ha : 0 ≤ a) :
    IsConnectedSumPosition ι (TauCeti.SmoothCircleEmbedding.boost ι a K) :=
  (hK.boostConcordance ha).final

/-- A knot that agrees locally with `greatCircle ι` near `-i` lies in connected-sum position for
all sufficiently large boost rapidities `a`. -/
theorem eventually_isConnectedSumPosition_boost {ι : ℂ →ₗᵢ[ℝ] E}
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I) (hK : ⇑K =ᶠ[𝓝 z₀] ⇑(greatCircle (n := n) ι)) :
    ∀ᶠ a in atTop, IsConnectedSumPosition ι (boost ι a K) :=
  (Concordance.eventually_isConnectedSumPosition_boost (F := Concordance.refl K) hz₀
    (hK.mono fun z hz t ↦ by rw [Concordance.refl_apply, hz])).mono fun _ ha ↦ ha.initial

/-- Varying the first summand of a connected sum across a smooth concordance that agrees to first
order with the standard strip along `{-i} × ℝ` preserves smooth concordance. -/
theorem concordant_connectedSum_left_of_mfderiv_eq {ι : ℂ →ₗᵢ[ℝ] E}
    {K K' L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (hK : IsConnectedSumPosition ι K) (hK' : IsConnectedSumPosition ι K')
    (hL : IsConnectedSumPosition ι L) {F : Concordance K K'} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I) (h₀ : ∀ t, F (z₀, t) = (greatCircle (n := n) ι z₀, t))
    (h₁ : ∀ t, mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) F (z₀, t) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ))
        (Prod.map (greatCircle (n := n) ι) _root_.id) (z₀, t)) :
    Concordant (connectedSum K L hK hL) (connectedSum K' L hK' hL) :=
  (exists_concordance_isConnectedSumPosition_of_mfderiv_eq hK hK' hz₀ h₀ h₁).elim fun _ hG ↦
    concordant_connectedSum_left hG hL

/-- Varying the second summand of a connected sum across a smooth concordance that agrees to first
order with the standard strip along `{-i} × ℝ` preserves smooth concordance. -/
theorem concordant_connectedSum_right_of_mfderiv_eq {ι : ℂ →ₗᵢ[ℝ] E}
    {K K' L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (hL : IsConnectedSumPosition ι L) (hK : IsConnectedSumPosition ι K)
    (hK' : IsConnectedSumPosition ι K') {F : Concordance K K'} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I) (h₀ : ∀ t, F (z₀, t) = (greatCircle (n := n) ι z₀, t))
    (h₁ : ∀ t, mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) F (z₀, t) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ))
        (Prod.map (greatCircle (n := n) ι) _root_.id) (z₀, t)) :
    Concordant (connectedSum L K hL hK) (connectedSum L K' hL hK') :=
  (exists_concordance_isConnectedSumPosition_of_mfderiv_eq hK hK' hz₀ h₀ h₁).elim fun _ hG ↦
    concordant_connectedSum_right hL hG

end BoostGroup

end SmoothCircleEmbedding

namespace SmoothEmbedding.Concordance

open TauCeti TauCeti.SmoothEmbedding TauCeti.SmoothEmbedding.Concordance

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} in
/-- Bundled identity law for boosting a smooth concordance by rapidity `0`. -/
theorem boost_zero (ι : ℂ →ₗᵢ[ℝ] E) (F : Concordance K K') :
    F.boost ι 0 =
      congrEndpoints F (PaperLib.SmoothCircleEmbedding.boost_zero ι K).symm
        (PaperLib.SmoothCircleEmbedding.boost_zero ι K').symm :=
  Concordance.ext fun p ↦ by rw [congrEndpoints_apply, boost_zero_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} in
/-- Bundled additive group law for boosting a smooth concordance successively by `b` and `a`. -/
theorem boost_boost (ι : ℂ →ₗᵢ[ℝ] E) (a b : ℝ) (F : Concordance K K') :
    (F.boost ι b).boost ι a =
      congrEndpoints (F.boost ι (a + b))
        (PaperLib.SmoothCircleEmbedding.boost_boost ι a b K).symm
        (PaperLib.SmoothCircleEmbedding.boost_boost ι a b K').symm :=
  Concordance.ext fun p ↦ by rw [congrEndpoints_apply, boost_boost_apply]

end SmoothEmbedding.Concordance

namespace SmoothCircleEmbedding

open TauCeti TauCeti.SmoothEmbedding TauCeti.SmoothCircleEmbedding

/-! ### Unknot specialization and ambient-isotopy positioning in `S³` -/

section Unknot

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Boosting preserves the standard unknot in `S³`. -/
@[simp]
theorem boost_unknot (a : ℝ) : boost complexToEuclideanFour a unknot = unknot := by
  rw [unknot_eq_greatCircle, boost_greatCircle]

/-- Every smooth knot in `S³ ⊆ ℝ⁴` is smoothly ambient isotopic to a representative in
connected-sum position with respect to the unknot plane `complexToEuclideanFour`. -/
theorem exists_smoothAmbientIsotopic_isConnectedSumPosition_unknot
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ K', SmoothEmbedding.SmoothAmbientIsotopic K K' ∧
      IsConnectedSumPosition complexToEuclideanFour K' := by
  obtain ⟨K', hK', hpos⟩ :=
    exists_smoothAmbientIsotopic_isConnectedSumPosition_of_two_le (by omega)
      complexToEuclideanFour K
  exact ⟨K', smoothAmbientIsotopic_iff_toContMDiffMap.2 hK', hpos⟩

end Unknot

/-! ### Slice, slice-genus, unit-cancellation, and cobordism-distance consequences -/

section SliceAndCobordism

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}
  {K₁ K₁' K₂ K₂' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- If `K₁` and `K₂` are joined from the great circle `ι` by concordances in connected-sum
position, then their connected sum `K₁ # K₂` is smoothly concordant to the great circle `ι`. -/
theorem concordant_greatCircle_connectedSum_of_concordance
    {F₁ : Concordance (greatCircle ι) K₁} {F₂ : Concordance (greatCircle ι) K₂}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    Concordant (greatCircle ι) (connectedSum K₁ K₂ hF₁.final hF₂.final) := by
  have hsum := concordant_connectedSum hF₁ hF₂
  rwa [connectedSum_greatCircle] at hsum

/-- If `K₁` and `K₂` are joined from the great circle `ι` by concordances in connected-sum
position, then their connected sum `K₁ # K₂` is smoothly slice. -/
theorem isSmoothlySlice_connectedSum_of_concordance_greatCircle
    {F₁ : Concordance (greatCircle ι) K₁} {F₂ : Concordance (greatCircle ι) K₂}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    IsSmoothlySlice (connectedSum K₁ K₂ hF₁.final hF₂.final) :=
  (concordant_greatCircle_connectedSum_of_concordance hF₁ hF₂).isSmoothlySlice

/-- If `K₁` and `K₂` are joined from the great circle `ι` by concordances in connected-sum
position, then their connected sum `K₁ # K₂` is topologically slice. -/
theorem isTopologicallySlice_connectedSum_of_concordance_greatCircle
    {F₁ : Concordance (greatCircle ι) K₁} {F₂ : Concordance (greatCircle ι) K₂}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    IsTopologicallySlice (connectedSum K₁ K₂ hF₁.final hF₂.final) :=
  (isSmoothlySlice_connectedSum_of_concordance_greatCircle hF₁ hF₂).isTopologicallySlice

/-- If `K₁` and `K₂` are joined from the great circle `ι` by concordances in connected-sum
position, then their connected sum `K₁ # K₂` has smooth slice genus `0`. -/
theorem sliceGenus_connectedSum_eq_zero_of_concordance_greatCircle
    {F₁ : Concordance (greatCircle ι) K₁} {F₂ : Concordance (greatCircle ι) K₂}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    sliceGenus (connectedSum K₁ K₂ hF₁.final hF₂.final) = 0 :=
  (isSmoothlySlice_connectedSum_of_concordance_greatCircle hF₁ hF₂).sliceGenus_eq_zero

/-- If `K₁` and `K₂` are joined from the great circle `ι` by concordances in connected-sum
position, then their connected sum `K₁ # K₂` has topological slice genus `0`. -/
theorem topologicalSliceGenus_connectedSum_eq_zero_of_concordance_greatCircle
    {F₁ : Concordance (greatCircle ι) K₁} {F₂ : Concordance (greatCircle ι) K₂}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    topologicalSliceGenus (connectedSum K₁ K₂ hF₁.final hF₂.final) = 0 :=
  (isTopologicallySlice_connectedSum_of_concordance_greatCircle hF₁ hF₂
    ).topologicalSliceGenus_eq_zero

/-- **Left unit cancellation up to smooth concordance**: if `K₁` is concordant from the great
circle `ι` via a concordance in connected-sum position, then `K₁ # K₂` is smoothly concordant to
`K₂`. -/
theorem concordant_connectedSum_of_concordance_greatCircle_left
    {F₁ : Concordance (greatCircle ι) K₁} (hF₁ : F₁.IsConnectedSumPosition ι)
    (h₂ : IsConnectedSumPosition ι K₂) :
    Concordant (connectedSum K₁ K₂ hF₁.final h₂) K₂ :=
  (concordant_connectedSum_left hF₁ h₂).symm.trans
    (concordant_greatCircle_connectedSum ι hF₁.initial h₂)

/-- **Right unit cancellation up to smooth concordance**: if `K₂` is concordant from the great
circle `ι` via a concordance in connected-sum position, then `K₁ # K₂` is smoothly concordant to
`K₁`. -/
theorem concordant_connectedSum_of_concordance_greatCircle_right
    (h₁ : IsConnectedSumPosition ι K₁) {F₂ : Concordance (greatCircle ι) K₂}
    (hF₂ : F₂.IsConnectedSumPosition ι) :
    Concordant (connectedSum K₁ K₂ h₁ hF₂.final) K₁ := by
  have hsum := (concordant_connectedSum_right h₁ hF₂).symm
  rwa [connectedSum_greatCircle] at hsum

/-- Connected sums of knots related by concordances in connected-sum position lie at cobordism
distance `0`. -/
theorem cobordismDistance_connectedSum_eq_zero
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    cobordismDistance (connectedSum K₁ K₂ hF₁.initial hF₂.initial)
      (connectedSum K₁' K₂' hF₁.final hF₂.final) = 0 :=
  (concordant_connectedSum hF₁ hF₂).cobordismDistance_eq_zero

/-- If `K₁` and `K₂` are joined to the great circle `ι` by concordances in connected-sum position,
then `K₁ # K₂` is smoothly concordant to `greatCircle ι`. -/
theorem concordant_connectedSum_greatCircle_of_concordance
    {F₁ : Concordance K₁ (greatCircle ι)} {F₂ : Concordance K₂ (greatCircle ι)}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    Concordant (connectedSum K₁ K₂ hF₁.initial hF₂.initial) (greatCircle ι) :=
  (concordant_greatCircle_connectedSum_of_concordance hF₁.symm hF₂.symm).symm

/-- If `K₁` and `K₂` are joined to the great circle `ι` by concordances in connected-sum position,
then `K₁ # K₂` is smoothly slice. -/
theorem isSmoothlySlice_connectedSum_of_concordance_to_greatCircle
    {F₁ : Concordance K₁ (greatCircle ι)} {F₂ : Concordance K₂ (greatCircle ι)}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    IsSmoothlySlice (connectedSum K₁ K₂ hF₁.initial hF₂.initial) :=
  isSmoothlySlice_connectedSum_of_concordance_greatCircle hF₁.symm hF₂.symm

/-- If `K₁` and `K₂` are joined from the great circle `ι` by concordances in connected-sum
position, then `K₁ # K₂` lies at cobordism distance `0` from `greatCircle ι`. -/
theorem cobordismDistance_connectedSum_greatCircle_eq_zero
    {F₁ : Concordance (greatCircle ι) K₁} {F₂ : Concordance (greatCircle ι) K₂}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    cobordismDistance (connectedSum K₁ K₂ hF₁.final hF₂.final) (greatCircle ι) = 0 :=
  (concordant_greatCircle_connectedSum_of_concordance hF₁ hF₂).symm.cobordismDistance_eq_zero

/-- Left unit cancellation for a concordance oriented from `K₁` to `greatCircle ι`. -/
theorem concordant_connectedSum_of_concordance_to_greatCircle_left
    {F₁ : Concordance K₁ (greatCircle ι)} (hF₁ : F₁.IsConnectedSumPosition ι)
    (h₂ : IsConnectedSumPosition ι K₂) :
    Concordant (connectedSum K₁ K₂ hF₁.initial h₂) K₂ :=
  concordant_connectedSum_of_concordance_greatCircle_left hF₁.symm h₂

/-- Right unit cancellation for a concordance oriented from `K₂` to `greatCircle ι`. -/
theorem concordant_connectedSum_of_concordance_to_greatCircle_right
    (h₁ : IsConnectedSumPosition ι K₁) {F₂ : Concordance K₂ (greatCircle ι)}
    (hF₂ : F₂.IsConnectedSumPosition ι) :
    Concordant (connectedSum K₁ K₂ h₁ hF₂.initial) K₁ :=
  concordant_connectedSum_of_concordance_greatCircle_right h₁ hF₂.symm

/-- Varying both summands of a connected sum across concordances in connected-sum position
preserves cobordism distance to every knot `L` on the right. -/
theorem cobordismDistance_connectedSum_congr
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι)
    (L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    cobordismDistance (connectedSum K₁ K₂ hF₁.initial hF₂.initial) L =
      cobordismDistance (connectedSum K₁' K₂' hF₁.final hF₂.final) L :=
  cobordismDistance_congr_concordant (concordant_connectedSum hF₁ hF₂) (.refl L)

/-- Varying both summands of a connected sum across concordances in connected-sum position
preserves cobordism distance from every knot `L` on the left. -/
theorem cobordismDistance_connectedSum_congr_right
    (L : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι) :
    cobordismDistance L (connectedSum K₁ K₂ hF₁.initial hF₂.initial) =
      cobordismDistance L (connectedSum K₁' K₂' hF₁.final hF₂.final) :=
  cobordismDistance_congr_concordant (.refl L) (concordant_connectedSum hF₁ hF₂)

/-- If `K₁` and `K₂` are concordant in connected-sum position to knots `K₁'` and `K₂'` that are
themselves concordant in connected-sum position to `greatCircle ι`, then `K₁ # K₂` is smoothly
slice. -/
theorem isSmoothlySlice_connectedSum_of_concordance_concordance_greatCircle
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    {G₁ : Concordance K₁' (greatCircle ι)} {G₂ : Concordance K₂' (greatCircle ι)}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι)
    (hG₁ : G₁.IsConnectedSumPosition ι) (hG₂ : G₂.IsConnectedSumPosition ι) :
    IsSmoothlySlice (connectedSum K₁ K₂ hF₁.initial hF₂.initial) :=
  isSmoothlySlice_connectedSum_of_concordance_to_greatCircle (hF₁.trans hG₁) (hF₂.trans hG₂)

/-- Under stacked concordances in connected-sum position to `greatCircle ι`, `K₁ # K₂` is
topologically slice. -/
theorem isTopologicallySlice_connectedSum_of_concordance_concordance_greatCircle
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    {G₁ : Concordance K₁' (greatCircle ι)} {G₂ : Concordance K₂' (greatCircle ι)}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι)
    (hG₁ : G₁.IsConnectedSumPosition ι) (hG₂ : G₂.IsConnectedSumPosition ι) :
    IsTopologicallySlice (connectedSum K₁ K₂ hF₁.initial hF₂.initial) :=
  (isSmoothlySlice_connectedSum_of_concordance_concordance_greatCircle
    hF₁ hF₂ hG₁ hG₂).isTopologicallySlice

/-- Under stacked concordances in connected-sum position to `greatCircle ι`, `K₁ # K₂` has smooth
slice genus `0`. -/
theorem sliceGenus_connectedSum_eq_zero_of_concordance_concordance_greatCircle
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    {G₁ : Concordance K₁' (greatCircle ι)} {G₂ : Concordance K₂' (greatCircle ι)}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι)
    (hG₁ : G₁.IsConnectedSumPosition ι) (hG₂ : G₂.IsConnectedSumPosition ι) :
    sliceGenus (connectedSum K₁ K₂ hF₁.initial hF₂.initial) = 0 :=
  (isSmoothlySlice_connectedSum_of_concordance_concordance_greatCircle
    hF₁ hF₂ hG₁ hG₂).sliceGenus_eq_zero

/-- Under stacked concordances in connected-sum position to `greatCircle ι`, `K₁ # K₂` has
topological slice genus `0`. -/
theorem topologicalSliceGenus_connectedSum_eq_zero_of_concordance_concordance_greatCircle
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    {G₁ : Concordance K₁' (greatCircle ι)} {G₂ : Concordance K₂' (greatCircle ι)}
    (hF₁ : F₁.IsConnectedSumPosition ι) (hF₂ : F₂.IsConnectedSumPosition ι)
    (hG₁ : G₁.IsConnectedSumPosition ι) (hG₂ : G₂.IsConnectedSumPosition ι) :
    topologicalSliceGenus (connectedSum K₁ K₂ hF₁.initial hF₂.initial) = 0 :=
  (isTopologicallySlice_connectedSum_of_concordance_concordance_greatCircle
    hF₁ hF₂ hG₁ hG₂).topologicalSliceGenus_eq_zero

end SliceAndCobordism

end SmoothCircleEmbedding

end PaperLib
