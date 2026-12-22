module

public import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
public import PaperLib.Topology.SurfaceMappingClass.ComplementaryRegions
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
import PaperLib.Geometry.Hyperbolic.CollarInequality
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between

/-!
# Earthquake Twist Cocycles Along Simple Closed Geodesics

This module constructs the canonical `PSL(2, ℝ)`-valued earthquake cocycle and twisted Fuchsian
surface representation associated with a simple closed geodesic on a closed hyperbolic surface of
genus `g ≥ 2`, using only standard Lean axioms.

## Main definitions and results

* `PaperLib.Fuchsian.TeichmullerSpace.collarRadius`: Buser collar half-width
  `arsinh (1 / sinh (ℓ(a) / 2))`, positive for `a ≠ 1` and invariant under `PSL(2, ℝ)`-conjugation.
* `PaperLib.Fuchsian.TeichmullerSpace.IsLiftAxis`: `r.1`-translates of the hyperbolic axis of
  `r.1 a`. Distinct lifts of a simple element have disjoint open `collarRadius`-collars and are
  separated by distance at least `2 * collarRadius r a`.
* `PaperLib.Fuchsian.TeichmullerSpace.liftShear`: canonical `PSL(2, ℝ)` shear along a lift axis
  oriented with a basepoint on its left half-plane.
* `PaperLib.Fuchsian.TeichmullerSpace.separatingLifts`,
  `PaperLib.Fuchsian.TeichmullerSpace.liftBefore`, and
  `PaperLib.Fuchsian.TeichmullerSpace.separatingLiftsList`: the finite set of lift axes separating
  two points of `ℍ`, totally ordered by nested left half-planes, its canonical sorted list, and its
  tripod decomposition.
* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeCocycle` and
  `PaperLib.Fuchsian.TeichmullerSpace.earthquakeRep`: the continuous `r.1`-equivariant cocycle and
  the resulting continuous family of twisted surface-group representations
  `Orientable g 0 →* PSL(2, ℝ)`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise UpperHalfPlane
open Fuchsian Fuchsian.TeichmullerSpace TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
  Matrix.SpecialLinearGroup

namespace PaperLib.Fuchsian.TeichmullerSpace

variable {g : ℕ} {hg : 2 ≤ g}

/-! ### 1. Collar radius and `2w` separation of distinct lifts -/

section CollarAndLifts

variable (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })

/-- The Buser collar half-width `arsinh (1 / sinh (ℓ(a) / 2))` of `a` at `r`. -/
def collarRadius (a : Orientable g 0) : ℝ :=
  Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))

/-- Unfolding lemma for `collarRadius`. -/
theorem collarRadius_def (a : Orientable g 0) :
    collarRadius r a = Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) := by rfl

/-- The collar radius of any nontrivial element `a ≠ 1` is strictly positive. -/
theorem collarRadius_pos {a : Orientable g 0} (ha : a ≠ 1) : 0 < collarRadius r a :=
  Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos (mk r) ha))))

/-- Conjugating a Fuchsian surface representation by `k : PSL(2, ℝ)` preserves `collarRadius`. -/
theorem collarRadius_conj (k : PSL(2, ℝ)) (a : Orientable g 0) :
    collarRadius ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ a =
        collarRadius r a := by
  have hmk : mk (hg := hg) ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ = mk r :=
    mk_eq_mk_iff.mpr ⟨k⁻¹, fun b ↦ by simp [MulAut.conj_apply, mul_assoc]⟩
  simp only [collarRadius_def, hmk]

/-- `IsLiftAxis r a L` asserts that `L ⊆ ℍ` is an `r.1`-translate of the hyperbolic axis of
`r.1 a` (with `a ≠ 1`). -/
def IsLiftAxis (a : Orientable g 0) (L : Set ℍ) : Prop :=
  ∃ (ha : a ≠ 1) (c : Orientable g 0),
    L = r.val c • Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha)))

/-- Unfolding characterization of `IsLiftAxis`. -/
theorem isLiftAxis_def (a : Orientable g 0) (L : Set ℍ) :
    IsLiftAxis r a L ↔ ∃ (ha : a ≠ 1) (c : Orientable g 0),
      L = r.val c • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha))) := by
  rfl

private lemma rep_torsionFree :
    ∀ u ∈ r.val.range, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
  rintro u ⟨a, rfl⟩ n hn hpow
  by_cases ha : a = 1
  · subst ha; simp
  · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
      (TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic
          (r.property.isHyperbolic_of_ne_one ha))

/-- Open `collarRadius r a`-collars of distinct lifts of a simple element are disjoint. -/
theorem disjoint_openCollar_of_ne_lift {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {L₁ L₂ : Set ℍ} (hL₁ : IsLiftAxis r a L₁) (hL₂ : IsLiftAxis r a L₂) (hne : L₁ ≠ L₂) :
    Disjoint {z : ℍ | ∃ p ∈ L₁, dist z p < collarRadius r a}
      {z : ℍ | ∃ p ∈ L₂, dist z p < collarRadius r a} := by
  obtain ⟨ha1, c₁, rfl⟩ := hL₁
  obtain ⟨_, c₂, rfl⟩ := hL₂
  set L₀ := Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha1)))
  have hsimple : UpperHalfPlane.IsSimpleAxis r.val.range
      (r.property.isHyperbolic_of_ne_one ha1) := by
    have hs := ((isSimpleElt_iff_simpleAxis_rep r a).mp ha).2; convert hs
  have hne' : r.val (c₁⁻¹ * c₂) • L₀ ≠ L₀ := fun heq ↦ hne (by
    simpa [map_mul, map_inv, mul_smul] using (congrArg (r.val c₁ • ·) heq).symm)
  have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
  have hdisj := UpperHalfPlane.disjoint_collar_translate_of_isSimpleAxis r.val.range
    (rep_torsionFree r) ⟨a, rfl⟩ (r.property.isHyperbolic_of_ne_one ha1) hsimple ⟨_, rfl⟩ hne'
  have hw : collarRadius r a = Real.arsinh (1 / Real.sinh
      (Matrix.ProjectiveSpecialLinearGroup.translationLength (r.val a) / 2)) := by
    rw [collarRadius_def, lengthFn_mk_eq_pslTranslationLength]
  rw [hw, Set.disjoint_left]
  rintro z ⟨_, ⟨q₁, hq₁, rfl⟩, hz₁⟩ ⟨_, ⟨q₂, hq₂, rfl⟩, hz₂⟩
  rw [Set.disjoint_left] at hdisj
  refine hdisj (a := (r.val c₁)⁻¹ • z) ?_ ?_
  · refine ⟨(r.val c₂)⁻¹ • z, ⟨q₂, hq₂, ?_⟩, by simp [map_mul, map_inv, mul_smul]⟩
    rwa [← (isometry_smul ℍ (r.val c₂)).dist_eq ((r.val c₂)⁻¹ • z) q₂, smul_inv_smul]
  · refine ⟨q₁, hq₁, ?_⟩
    rwa [← (isometry_smul ℍ (r.val c₁)).dist_eq ((r.val c₁)⁻¹ • z) q₁, smul_inv_smul]

/-- Points on distinct lifts of a simple element are separated by at least `2 * collarRadius r a`.
-/
theorem dist_ge_two_mul_collarRadius_of_ne_lift {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {L₁ L₂ : Set ℍ} (hL₁ : IsLiftAxis r a L₁) (hL₂ : IsLiftAxis r a L₂) (hne : L₁ ≠ L₂)
    {z₁ z₂ : ℍ} (hz₁ : z₁ ∈ L₁) (hz₂ : z₂ ∈ L₂) :
    2 * collarRadius r a ≤ dist z₁ z₂ := by
  by_contra hlt; push Not at hlt
  set d := dist z₁ z₂
  set m := geodesicLine (geodesicBetween z₁ z₂) (d / 2)
  have hm₁ : dist m z₁ < collarRadius r a := by
    rw [show z₁ = geodesicLine (geodesicBetween z₁ z₂) 0 from
      (geodesicLine_geodesicBetween_zero z₁ z₂).symm, dist_geodesicLine, sub_zero,
      abs_of_nonneg (div_nonneg dist_nonneg zero_le_two)]; linarith
  have hm₂ : dist m z₂ < collarRadius r a := by
    rw [show z₂ = geodesicLine (geodesicBetween z₁ z₂) d from
      (geodesicLine_geodesicBetween_dist z₁ z₂).symm, dist_geodesicLine,
      show d / 2 - d = -(d / 2) by ring, abs_neg,
      abs_of_nonneg (div_nonneg dist_nonneg zero_le_two)]; linarith
  exact Set.disjoint_left.mp (disjoint_openCollar_of_ne_lift r ha hL₁ hL₂ hne)
    ⟨z₁, hz₁, hm₁⟩ ⟨z₂, hz₂, hm₂⟩

end CollarAndLifts

section LiftAxisDot

variable {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}

/-- Lift axes are invariant under the deck-group action `r.1 γ • ·`. -/
theorem IsLiftAxis.smul {a : Orientable g 0} {L : Set ℍ} (hL : IsLiftAxis r a L)
    (γ : Orientable g 0) : IsLiftAxis r a (r.val γ • L) := by
  obtain ⟨ha, c, rfl⟩ := hL; exact ⟨ha, γ * c, by rw [map_mul, mul_smul]⟩

/-- Every lift axis is the range of some unit-speed hyperbolic geodesic `geodesicLine h`. -/
theorem IsLiftAxis.exists_geodesicLine {a : Orientable g 0} {L : Set ℍ} (hL : IsLiftAxis r a L) :
    ∃ h : PSL(2, ℝ), Set.range (geodesicLine h) = L := by
  obtain ⟨ha, c, rfl⟩ := hL
  exact ⟨r.val c * hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha),
    (smul_range_geodesicLine _ _).symm⟩

/-- Conjugating `r` by `k : PSL(2, ℝ)` transports lift axes via `L ↦ k • L`. -/
theorem IsLiftAxis.conj {a : Orientable g 0} {L : Set ℍ} (hL : IsLiftAxis r a L) (k : PSL(2, ℝ)) :
    IsLiftAxis ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ a (k • L) := by
  obtain ⟨ha, c, rfl⟩ := hL
  refine ⟨ha, c, ?_⟩
  have hax : Set.range (geodesicLine (hyperbolicAxis
      ((r.property.conj k).isHyperbolic_of_ne_one ha))) =
      k • Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha))) := by
    rw [← range_geodesicLine_hyperbolicAxis_conj k (r.property.isHyperbolic_of_ne_one ha)]; congr 3
  rw [hax, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_smul,
    ← mul_smul]
  simp [mul_assoc]

/-- A point belongs to `liftAxesSet r a` iff it lies on some lift axis of `(r, a)`. -/
theorem mem_liftAxesSet_iff_exists_isLiftAxis {a : Orientable g 0} {z : ℍ} :
    z ∈ liftAxesSet r a ↔ ∃ L : Set ℍ, IsLiftAxis r a L ∧ z ∈ L := by
  rw [mem_liftAxesSet_iff]
  exact ⟨fun ⟨ha, c, hz⟩ ↦ ⟨_, ⟨ha, c, rfl⟩, hz⟩, fun ⟨_, ⟨ha, c, rfl⟩, hz⟩ ↦ ⟨ha, c, hz⟩⟩

/-- Distinct lifts of a simple element are disjoint subsets of `ℍ`. -/
theorem IsLiftAxis.disjoint_of_ne {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {L₁ L₂ : Set ℍ} (hL₁ : IsLiftAxis r a L₁) (hL₂ : IsLiftAxis r a L₂) (hne : L₁ ≠ L₂) :
    Disjoint L₁ L₂ := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h1 := dist_ge_two_mul_collarRadius_of_ne_lift r ha hL₁ hL₂ hne hz₁ hz₂
  rw [dist_self] at h1; linarith [collarRadius_pos r ha.ne_one]

end LiftAxisDot

/-! ### 2. Canonical orientation of a lift away from a point, and separating lifts -/

private lemma halfPlane_partition (h : PSL(2, ℝ)) (z : ℍ) :
    z ∈ rightHalfPlane h ∨ z ∈ Set.range (geodesicLine h) ∨ z ∈ leftHalfPlane h := by
  have hu : z ∈ rightHalfPlane h ∪ Set.range (geodesicLine h) ∪ leftHalfPlane h := by
    rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
  rcases hu with (hR | hG) | hL
  · exact Or.inl hR
  · exact Or.inr (Or.inl hG)
  · exact Or.inr (Or.inr hL)

private lemma twistShear_mul_dilation (h : PSL(2, ℝ)) (s t : ℝ) :
    twistShear (h * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))) t = twistShear h t := by
  rw [twistShear_def, twistShear_def]
  have hcomm : ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) *
      ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ = ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      dilation_inv, ← dilation_add, ← dilation_add, show s + t + -s = t by ring]
  calc h * ↑(dilation s) * ↑(dilation t) * (h * ↑(dilation s))⁻¹
      = h * (↑(dilation s) * ↑(dilation t) * (↑(dilation s))⁻¹) * h⁻¹ := by
          rw [mul_inv_rev]; group
    _ = h * ↑(dilation t) * h⁻¹ := by rw [hcomm]

private lemma leftHalfPlane_eq_of_range_eq_and_mem {h₁ h₂ : PSL(2, ℝ)} {x : ℍ}
    (hrange : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂))
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    leftHalfPlane h₁ = leftHalfPlane h₂ ∧ rightHalfPlane h₁ = rightHalfPlane h₂ := by
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange with
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨(leftHalfPlane_mul_dilation h₁ s).symm, (rightHalfPlane_mul_dilation h₁ s).symm⟩
  · rw [leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hx₂
    exact absurd hx₁ (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₁) hx₂)

/-- Two unit-speed parametrizations of the same geodesic placing `x` in their left half-plane
define the same `twistShear`. -/
theorem twistShear_eq_of_range_eq_and_mem_leftHalfPlane {h₁ h₂ : PSL(2, ℝ)} {x : ℍ}
    (hrange : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂))
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) (t : ℝ) :
    twistShear h₁ t = twistShear h₂ t := by
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange with
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact (twistShear_mul_dilation h₁ s t).symm
  · rw [leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hx₂
    exact absurd hx₁ (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₁) hx₂)

/-- Any geodesic `L` not containing `x` admits a parametrization with `x` in its left half-plane.
-/
theorem exists_oriented_geodesicLine_of_notMem {L : Set ℍ} {h : PSL(2, ℝ)}
    (hL : Set.range (geodesicLine h) = L) {x : ℍ} (hx : x ∉ L) :
    ∃ h' : PSL(2, ℝ), Set.range (geodesicLine h') = L ∧ x ∈ leftHalfPlane h' := by
  rcases halfPlane_partition h x with hR | hG | hL'
  · exact ⟨h * TauCeti.pslS, by rw [range_geodesicLine_mul_pslS, hL],
      by rw [leftHalfPlane_mul_pslS]; exact hR⟩
  · exact absurd (hL ▸ hG) hx
  · exact ⟨h, hL, hL'⟩

private lemma continuous_pslDilation :
    Continuous (fun t : ℝ ↦ ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) := by
  have hmat : Continuous (fun t : ℝ ↦ (dilation t : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [coe_dilation, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact Real.continuous_exp.comp (continuous_id.div_const 2)
    · exact continuous_const
    · exact continuous_const
    · exact Real.continuous_exp.comp (continuous_id.div_const 2).neg
  exact QuotientGroup.continuous_mk.comp (continuous_induced_rng.mpr hmat)

private lemma continuous_twistShear (h : PSL(2, ℝ)) :
    Continuous (fun t : ℝ ↦ twistShear h t) := by
  have heq : (fun t : ℝ ↦ twistShear h t) =
      fun t ↦ h * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by
    ext t; exact twistShear_def h t
  rw [heq]; exact ((continuous_const.mul continuous_pslDilation).mul continuous_const)

private lemma mem_leftHalfPlane_iff_of_isPreconnected {S : Set ℍ} (hS : IsPreconnected S)
    {h : PSL(2, ℝ)} (hdisj : Disjoint S (Set.range (geodesicLine h)))
    {p q : ℍ} (hp : p ∈ S) (hq : q ∈ S) :
    p ∈ leftHalfPlane h ↔ q ∈ leftHalfPlane h := by
  have hsub : S ⊆ leftHalfPlane h ∪ rightHalfPlane h := fun z hz ↦ by
    rcases halfPlane_partition h z with hR | hG | hL
    · exact Or.inr hR
    · exact absurd hG (Set.disjoint_left.mp hdisj hz)
    · exact Or.inl hL
  have hfwd : ∀ {u v : ℍ}, u ∈ S → v ∈ S → u ∈ leftHalfPlane h → v ∈ leftHalfPlane h := by
    intro u v hu hv huL
    rcases hsub hv with hvL | hvR
    · exact hvL
    · obtain ⟨w, _, hwL, hwR⟩ := hS (leftHalfPlane h) (rightHalfPlane h)
        (isOpen_leftHalfPlane h) (isOpen_rightHalfPlane h) hsub ⟨u, hu, huL⟩ ⟨v, hv, hvR⟩
      exact absurd hwL (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hwR)
  exact ⟨hfwd hp hq, hfwd hq hp⟩

private lemma mem_rightHalfPlane_iff_of_isPreconnected {S : Set ℍ} (hS : IsPreconnected S)
    {h : PSL(2, ℝ)} (hdisj : Disjoint S (Set.range (geodesicLine h)))
    {p q : ℍ} (hp : p ∈ S) (hq : q ∈ S) :
    p ∈ rightHalfPlane h ↔ q ∈ rightHalfPlane h := by
  rw [← leftHalfPlane_mul_pslS]
  exact mem_leftHalfPlane_iff_of_isPreconnected hS (by rwa [range_geodesicLine_mul_pslS]) hp hq

private lemma fermiCoord_mem_range_iff (h : PSL(2, ℝ)) (u s : ℝ) :
    fermiCoord h (u, s) ∈ Set.range (geodesicLine h) ↔ s = 0 := by
  refine ⟨?_, by rintro rfl; exact ⟨u, (fermiCoord_zero_snd h u).symm⟩⟩
  rintro ⟨t, ht⟩
  rw [← fermiCoord_zero_snd h t] at ht
  exact (Prod.mk.inj ((fermiCoord h).injective ht.symm)).2

private lemma fermiCoord_mem_rightHalfPlane_iff (h : PSL(2, ℝ)) (u s : ℝ) :
    fermiCoord h (u, s) ∈ rightHalfPlane h ↔ s < 0 := by
  constructor
  · intro hR; by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hpos | rfl
    · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hR
        ((fermiCoord_mem_leftHalfPlane_iff h u s).mpr hpos)
    · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine h) hR
        ((fermiCoord_mem_range_iff h u 0).mpr rfl)
  · intro hs
    rcases halfPlane_partition h (fermiCoord h (u, s)) with hR | hG | hL
    · exact hR
    · linarith [(fermiCoord_mem_range_iff h u s).mp hG]
    · linarith [(fermiCoord_mem_leftHalfPlane_iff h u s).mp hL]

private lemma exists_inter_path_of_opposite_sides {h : PSL(2, ℝ)} {γ : ℝ → ℍ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (ha : γ a ∈ leftHalfPlane h) (hb : γ b ∈ rightHalfPlane h) :
    ∃ s ∈ Set.Icc a b, γ s ∈ Set.range (geodesicLine h) := by
  let f : ℝ → ℝ := fun s ↦ ((fermiCoord h).symm (γ s)).2
  have hf : ContinuousOn f (Set.Icc a b) :=
    continuous_snd.comp_continuousOn ((fermiCoord h).symm.continuous.comp_continuousOn hγ)
  have hfa : 0 < f a := (fermiCoord_mem_leftHalfPlane_iff h ((fermiCoord h).symm (γ a)).1
    (f a)).mp (by rwa [Prod.mk.eta, Homeomorph.apply_symm_apply])
  have hfb : f b < 0 := (fermiCoord_mem_rightHalfPlane_iff h ((fermiCoord h).symm (γ b)).1
    (f b)).mp (by rwa [Prod.mk.eta, Homeomorph.apply_symm_apply])
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hab hf ⟨hfb.le, hfa.le⟩
  refine ⟨s, hs, ?_⟩
  have hEq : fermiCoord h (((fermiCoord h).symm (γ s)).1, 0) = γ s := by
    rw [← hfs]; exact (fermiCoord h).apply_symm_apply (γ s)
  rw [← hEq]; exact (fermiCoord_mem_range_iff h _ 0).mpr rfl

section ShearsAndSeparating

variable (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })

private lemma conj_conj_inv (k : PSL(2, ℝ)) :
    (⟨(MulAut.conj k⁻¹).toMonoidHom.comp ((MulAut.conj k).toMonoidHom.comp r.val),
      (r.property.conj k).conj k⁻¹⟩ :
      { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) = r :=
  Subtype.ext (MonoidHom.ext fun b ↦ by simp [MulAut.conj_apply, mul_assoc])

/-- Canonical `PSL(2, ℝ)` twist shear of amount `t` along a lift axis `L` of `(r, a)`, oriented
with `x` in its left half-plane (and returning `1` when `L` is not a lift axis or `x ∈ L`). -/
def liftShear (a : Orientable g 0) (L : Set ℍ) (x : ℍ) (t : ℝ) : PSL(2, ℝ) := by
  classical
  exact if h : IsLiftAxis r a L ∧
      ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = L ∧ x ∈ leftHalfPlane h₀ then
    twistShear h.2.choose t
  else 1

/-- Unfolding lemma for `liftShear`. -/
theorem liftShear_def (a : Orientable g 0) (L : Set ℍ) (x : ℍ) (t : ℝ) :
    liftShear r a L x t = by
      classical
      exact if h : IsLiftAxis r a L ∧
          ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = L ∧ x ∈ leftHalfPlane h₀ then
        twistShear h.2.choose t
      else 1 := by rfl

/-- When `L` is a lift axis parametrized by `h` with `x ∈ leftHalfPlane h`, `liftShear` agrees
with `twistShear h t`. -/
theorem liftShear_eq_twistShear {a : Orientable g 0} {L : Set ℍ} {h : PSL(2, ℝ)} {x : ℍ}
    (hL_ax : IsLiftAxis r a L) (hL : Set.range (geodesicLine h) = L)
    (hx : x ∈ leftHalfPlane h) (t : ℝ) :
    liftShear r a L x t = twistShear h t := by
  have hex : IsLiftAxis r a L ∧
      ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = L ∧ x ∈ leftHalfPlane h₀ :=
    ⟨hL_ax, h, hL, hx⟩
  rw [liftShear_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact twistShear_eq_of_range_eq_and_mem_leftHalfPlane
    (hex.2.choose_spec.1.trans hL.symm) hex.2.choose_spec.2 hx t

/-- Zero shear gives the identity element. -/
@[simp]
theorem liftShear_zero (a : Orientable g 0) (L : Set ℍ) (x : ℍ) :
    liftShear r a L x 0 = 1 := by
  rw [liftShear_def]; split_ifs <;> simp [twistShear_zero]

/-- Evaluating `liftShear` from opposite sides of `L` produces inverse shears. -/
theorem liftShear_inv_of_opposite_sides {a : Orientable g 0} {L : Set ℍ} {h : PSL(2, ℝ)}
    {x y : ℍ} (hL : Set.range (geodesicLine h) = L)
    (hx : x ∈ leftHalfPlane h) (hy : y ∈ rightHalfPlane h) (t : ℝ) :
    liftShear r a L y t = (liftShear r a L x t)⁻¹ := by
  by_cases hax : IsLiftAxis r a L
  · rw [liftShear_eq_twistShear r hax hL hx t,
      liftShear_eq_twistShear r hax (h := h * TauCeti.pslS)
        (by rw [range_geodesicLine_mul_pslS, hL]) (by rw [leftHalfPlane_mul_pslS]; exact hy) t,
      twistShear_mul_pslS, twistShear_inv]
  · simp [liftShear_def, hax]

private lemma liftShear_eq_of_same_side {a : Orientable g 0} {L : Set ℍ} {h : PSL(2, ℝ)}
    {x y : ℍ} (hL : Set.range (geodesicLine h) = L)
    (hx : x ∈ leftHalfPlane h) (hy : y ∈ leftHalfPlane h) (t : ℝ) :
    liftShear r a L y t = liftShear r a L x t := by
  by_cases hax : IsLiftAxis r a L
  · rw [liftShear_eq_twistShear r hax hL hx t, liftShear_eq_twistShear r hax hL hy t]
  · simp [liftShear_def, hax]

/-- Conjugation equivariance of `liftShear` under the deck group `r.1`. -/
theorem liftShear_smul (a γ : Orientable g 0) (L : Set ℍ) (x : ℍ) (t : ℝ) :
    r.val γ * liftShear r a L x t * (r.val γ)⁻¹ =
      liftShear r a (r.val γ • L) (r.val γ • x) t := by
  by_cases hex : IsLiftAxis r a L ∧
      ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = L ∧ x ∈ leftHalfPlane h₀
  · obtain ⟨hax, h₀, hL₀, hx₀⟩ := hex
    rw [liftShear_eq_twistShear r hax hL₀ hx₀ t, twistShear_mul_left,
      liftShear_eq_twistShear r (hax.smul γ) (h := r.val γ * h₀)
        (by rw [← smul_range_geodesicLine, hL₀])
        (by rw [← smul_leftHalfPlane]; exact Set.smul_mem_smul_set hx₀) t]
  · have hex' : ¬ (IsLiftAxis r a (r.val γ • L) ∧
        ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = r.val γ • L ∧
          r.val γ • x ∈ leftHalfPlane h₀) := by
      rintro ⟨hax', h₀, hL₀, hx₀⟩
      refine hex ⟨by simpa [← mul_smul, ← map_mul] using hax'.smul γ⁻¹, (r.val γ)⁻¹ * h₀,
        by rw [← smul_range_geodesicLine, hL₀, inv_smul_smul],
        by rw [← smul_leftHalfPlane]
           simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := (r.val γ)⁻¹) hx₀⟩
    rw [liftShear_def, dite_eq_right_of_eq_false (eq_false hex), liftShear_def,
      dite_eq_right_of_eq_false (eq_false hex'), mul_one, mul_inv_cancel]

/-- Conjugation equivariance of `liftShear` under arbitrary `k : PSL(2, ℝ)`. -/
theorem liftShear_conj (k : PSL(2, ℝ)) (a : Orientable g 0) (L : Set ℍ) (x : ℍ) (t : ℝ) :
    k * liftShear r a L x t * k⁻¹ =
      liftShear ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ a (k • L)
          (k • x) t := by
  set rk : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩
  by_cases hex : IsLiftAxis r a L ∧
      ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = L ∧ x ∈ leftHalfPlane h₀
  · obtain ⟨hax, h₀, hL₀, hx₀⟩ := hex
    rw [liftShear_eq_twistShear r hax hL₀ hx₀ t, twistShear_mul_left,
      liftShear_eq_twistShear rk (hax.conj k) (h := k * h₀)
        (by rw [← smul_range_geodesicLine, hL₀])
        (by rw [← smul_leftHalfPlane]; exact Set.smul_mem_smul_set hx₀) t]
  · have hex' : ¬ (IsLiftAxis rk a (k • L) ∧
        ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = k • L ∧
          k • x ∈ leftHalfPlane h₀) := by
      rintro ⟨hax', h₀, hL₀, hx₀⟩
      have hax : IsLiftAxis r a L := by
        have h1 := hax'.conj k⁻¹; rwa [inv_smul_smul, conj_conj_inv r k] at h1
      refine hex ⟨hax, k⁻¹ * h₀, by rw [← smul_range_geodesicLine, hL₀, inv_smul_smul],
        by rw [← smul_leftHalfPlane]
           simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := k⁻¹) hx₀⟩
    rw [liftShear_def, dite_eq_right_of_eq_false (eq_false hex), liftShear_def,
      dite_eq_right_of_eq_false (eq_false hex'), mul_one, mul_inv_cancel]

/-- `liftShear` varies continuously with the twist parameter `t : ℝ`. -/
theorem continuous_liftShear (a : Orientable g 0) (L : Set ℍ) (x : ℍ) :
    Continuous (fun t : ℝ ↦ liftShear r a L x t) := by
  by_cases hex : IsLiftAxis r a L ∧
      ∃ h₀ : PSL(2, ℝ), Set.range (geodesicLine h₀) = L ∧ x ∈ leftHalfPlane h₀
  · have : (fun t : ℝ ↦ liftShear r a L x t) = fun t ↦ twistShear hex.2.choose t := by
      ext t; rw [liftShear_def, dite_eq_left_of_eq_true (eq_true hex)]
    rw [this]; exact continuous_twistShear _
  · have : (fun t : ℝ ↦ liftShear r a L x t) = fun _ ↦ (1 : PSL(2, ℝ)) := by
      ext t; rw [liftShear_def, dite_eq_right_of_eq_false (eq_false hex)]
    rw [this]; exact continuous_const

/-- The set of lift axes of `(r, a)` strictly separating `x` from `y` in `ℍ`. -/
def separatingLifts (a : Orientable g 0) (x y : ℍ) : Set (Set ℍ) :=
  { L | IsLiftAxis r a L ∧ ∃ h : PSL(2, ℝ),
    Set.range (geodesicLine h) = L ∧ x ∈ leftHalfPlane h ∧ y ∈ rightHalfPlane h }

/-- Unfolding characterization of `separatingLifts`. -/
theorem separatingLifts_def (a : Orientable g 0) (x y : ℍ) :
    separatingLifts r a x y = { L | IsLiftAxis r a L ∧ ∃ h : PSL(2, ℝ),
      Set.range (geodesicLine h) = L ∧ x ∈ leftHalfPlane h ∧ y ∈ rightHalfPlane h } := by rfl

/-- No lift axis separates a point from itself. -/
@[simp]
theorem separatingLifts_self (a : Orientable g 0) (x : ℍ) :
    separatingLifts r a x x = ∅ := by
  ext L; simp only [separatingLifts_def, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h, _, hxL, hxR⟩
  exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hxR hxL

/-- Separating lifts are symmetric in `x` and `y`. -/
theorem separatingLifts_comm (a : Orientable g 0) (x y : ℍ) :
    separatingLifts r a y x = separatingLifts r a x y := by
  ext L
  constructor <;> rintro ⟨hax, h, hL, h1, h2⟩ <;>
    exact ⟨hax, h * TauCeti.pslS, by rw [range_geodesicLine_mul_pslS, hL],
      by rw [leftHalfPlane_mul_pslS]; exact h2, by rw [rightHalfPlane_mul_pslS]; exact h1⟩

/-- Equivariance of `separatingLifts` under the deck group `r.1`. -/
theorem separatingLifts_smul (a γ : Orientable g 0) (x y : ℍ) :
    separatingLifts r a (r.val γ • x) (r.val γ • y) =
      (fun L ↦ r.val γ • L) '' separatingLifts r a x y := by
  ext L'; constructor
  · rintro ⟨hax, h, hL, hx, hy⟩
    refine ⟨(r.val γ)⁻¹ • L', ⟨by simpa [map_inv] using hax.smul γ⁻¹, (r.val γ)⁻¹ * h,
      by rw [← smul_range_geodesicLine, hL],
      by rw [← smul_leftHalfPlane]
         simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := (r.val γ)⁻¹) hx,
      by rw [← smul_rightHalfPlane]
         simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := (r.val γ)⁻¹) hy⟩,
      smul_inv_smul _ _⟩
  · rintro ⟨L, ⟨hax, h, hL, hx, hy⟩, rfl⟩
    exact ⟨hax.smul γ, r.val γ * h, by rw [← smul_range_geodesicLine, hL],
      by rw [← smul_leftHalfPlane]; exact Set.smul_mem_smul_set hx,
      by rw [← smul_rightHalfPlane]; exact Set.smul_mem_smul_set hy⟩

/-- Conjugation equivariance of `separatingLifts` under `k : PSL(2, ℝ)`. -/
theorem separatingLifts_conj (k : PSL(2, ℝ)) (a : Orientable g 0) (x y : ℍ) :
    separatingLifts ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ a (k • x) (k • y) =
      (fun L ↦ k • L) '' separatingLifts r a x y := by
  ext L'; constructor
  · rintro ⟨hax, h, hL, hx, hy⟩
    have hax' : IsLiftAxis r a (k⁻¹ • L') := by
      have h1 := hax.conj k⁻¹; rwa [conj_conj_inv r k] at h1
    refine ⟨k⁻¹ • L', ⟨hax', k⁻¹ * h, by rw [← smul_range_geodesicLine, hL],
      by rw [← smul_leftHalfPlane]
         simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := k⁻¹) hx,
      by rw [← smul_rightHalfPlane]
         simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := k⁻¹) hy⟩, smul_inv_smul _ _⟩
  · rintro ⟨L, ⟨hax, h, hL, hx, hy⟩, rfl⟩
    exact ⟨hax.conj k, k * h, by rw [← smul_range_geodesicLine, hL],
      by rw [← smul_leftHalfPlane]; exact Set.smul_mem_smul_set hx,
      by rw [← smul_rightHalfPlane]; exact Set.smul_mem_smul_set hy⟩

private lemma notMem_liftAxesSet_of_mem_complementaryRegion {a : Orientable g 0} {x x' : ℍ}
    (hx' : x' ∈ complementaryRegion r a x) : x ∉ liftAxesSet r a := by
  intro hx
  rw [complementaryRegion_def, connectedComponentIn_eq_empty (by simpa using hx)] at hx'
  exact hx'

/-- Moving `x` and `y` within their complementary regions preserves `separatingLifts`. -/
theorem separatingLifts_eq_of_mem_complementaryRegion (a : Orientable g 0) {x x' y y' : ℍ}
    (hx' : x' ∈ complementaryRegion r a x) (hy' : y' ∈ complementaryRegion r a y) :
    separatingLifts r a x' y' = separatingLifts r a x y := by
  have hx := notMem_liftAxesSet_of_mem_complementaryRegion r hx'
  have hy := notMem_liftAxesSet_of_mem_complementaryRegion r hy'
  ext L; change (IsLiftAxis r a L ∧ _) ↔ (IsLiftAxis r a L ∧ _)
  refine and_congr_right fun hax ↦ exists_congr fun h ↦ and_congr_right fun hL ↦ ?_
  have hsubL : Set.range (geodesicLine h) ⊆ liftAxesSet r a := fun z hz ↦
    mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L, hax, hL ▸ hz⟩
  have hdisjX : Disjoint (complementaryRegion r a x) (Set.range (geodesicLine h)) :=
    Set.disjoint_left.mpr fun z hz hzg ↦ complementaryRegion_subset_compl r a x hz (hsubL hzg)
  have hdisjY : Disjoint (complementaryRegion r a y) (Set.range (geodesicLine h)) :=
    Set.disjoint_left.mpr fun z hz hzg ↦ complementaryRegion_subset_compl r a y hz (hsubL hzg)
  exact and_congr
    (mem_leftHalfPlane_iff_of_isPreconnected (isConnected_complementaryRegion r a hx).isPreconnected
      hdisjX hx' (mem_complementaryRegion_self hx))
    (mem_rightHalfPlane_iff_of_isPreconnected
      (isConnected_complementaryRegion r a hy).isPreconnected
      hdisjY hy' (mem_complementaryRegion_self hy))

/-- For a simple element `a`, only finitely many lift axes separate any two points `x, y ∈ ℍ`. -/
theorem separatingLifts_finite {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) :
    (separatingLifts r a x y).Finite := by
  by_cases hxy : x = y
  · subst hxy; rw [separatingLifts_self]; exact Set.finite_empty
  set w := collarRadius r a
  have h2w : 0 < 2 * w := by linarith [collarRadius_pos r ha.ne_one]
  set γ := geodesicLine (geodesicBetween x y)
  set D := dist x y
  have hex : ∀ L ∈ separatingLifts r a x y, ∃ s ∈ Set.Icc 0 D, γ s ∈ L := by
    rintro L ⟨_, h, hL, hxL, hyR⟩
    obtain ⟨s, hs, hgs⟩ := exists_inter_path_of_opposite_sides (h := h) (γ := γ) (a := 0) (b := D)
      dist_nonneg (isometry_geodesicLine _).continuous.continuousOn
      (by rwa [show γ 0 = x from geodesicLine_geodesicBetween_zero x y])
      (by rwa [show γ D = y from geodesicLine_geodesicBetween_dist x y])
    exact ⟨s, hs, hL ▸ hgs⟩
  let sOf : separatingLifts r a x y → ℝ := fun L ↦ (hex L.val L.property).choose
  let idx : separatingLifts r a x y → ℕ := fun L ↦ Nat.floor (sOf L / (2 * w))
  have hinj : Function.Injective idx := by
    intro L₁ L₂ hEq; by_contra hne
    have hs₁ := (hex L₁.val L₁.property).choose_spec
    have hs₂ := (hex L₂.val L₂.property).choose_spec
    have hdist : 2 * w ≤ |sOf L₁ - sOf L₂| := by
      rw [← dist_geodesicLine (geodesicBetween x y)]
      exact dist_ge_two_mul_collarRadius_of_ne_lift r ha L₁.property.1 L₂.property.1
        (fun h ↦ hne (Subtype.ext h)) hs₁.2 hs₂.2
    have hle₁ : (idx L₁ : ℝ) ≤ sOf L₁ / (2 * w) := Nat.floor_le (div_nonneg hs₁.1.1 h2w.le)
    have hlt₁ : sOf L₁ / (2 * w) < (idx L₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle₂ : (idx L₂ : ℝ) ≤ sOf L₂ / (2 * w) := Nat.floor_le (div_nonneg hs₂.1.1 h2w.le)
    have hlt₂ : sOf L₂ / (2 * w) < (idx L₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hEq] at hle₁ hlt₁
    have hdiff_lt : |sOf L₁ / (2 * w) - sOf L₂ / (2 * w)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_ge : 1 ≤ |sOf L₁ / (2 * w) - sOf L₂ / (2 * w)| := by
      rw [← sub_div, abs_div, abs_of_pos h2w, one_le_div h2w]; exact hdist
    linarith
  have hrange : Set.range idx ⊆ Set.Iic (Nat.floor (D / (2 * w))) := by
    rintro _ ⟨L, rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hex L.val L.property).choose_spec.1.2 h2w.le)
  have : Finite (Set.range idx) := ((Set.finite_Iic _).subset hrange).to_subtype
  have : Finite (separatingLifts r a x y) := Finite.of_injective_finite_range hinj
  exact Set.toFinite _

end ShearsAndSeparating

/-- Strict nesting order `liftBefore x L₁ L₂` on geodesics relative to `x`: the left half-plane
of `L₁` containing `x` is strictly contained in that of `L₂`. -/
def liftBefore (x : ℍ) (L₁ L₂ : Set ℍ) : Prop :=
  ∃ h₁ h₂ : PSL(2, ℝ),
    Set.range (geodesicLine h₁) = L₁ ∧ Set.range (geodesicLine h₂) = L₂ ∧
    x ∈ leftHalfPlane h₁ ∧ x ∈ leftHalfPlane h₂ ∧ leftHalfPlane h₁ ⊂ leftHalfPlane h₂

/-- Unfolding characterization of `liftBefore`. -/
theorem liftBefore_def (x : ℍ) (L₁ L₂ : Set ℍ) :
    liftBefore x L₁ L₂ ↔ ∃ h₁ h₂ : PSL(2, ℝ),
      Set.range (geodesicLine h₁) = L₁ ∧ Set.range (geodesicLine h₂) = L₂ ∧
      x ∈ leftHalfPlane h₁ ∧ x ∈ leftHalfPlane h₂ ∧ leftHalfPlane h₁ ⊂ leftHalfPlane h₂ := by
  rfl

private lemma liftBefore_iff_of_range {x : ℍ} {L₁ L₂ : Set ℍ} {h₁ h₂ : PSL(2, ℝ)}
    (hL₁ : Set.range (geodesicLine h₁) = L₁) (hL₂ : Set.range (geodesicLine h₂) = L₂)
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    liftBefore x L₁ L₂ ↔ leftHalfPlane h₁ ⊂ leftHalfPlane h₂ := by
  refine ⟨?_, fun hss ↦ ⟨h₁, h₂, hL₁, hL₂, hx₁, hx₂, hss⟩⟩
  rintro ⟨h₁', h₂', hL₁', hL₂', hx₁', hx₂', hss⟩
  have heq₁ := (leftHalfPlane_eq_of_range_eq_and_mem (hL₁.trans hL₁'.symm) hx₁ hx₁').1
  have heq₂ := (leftHalfPlane_eq_of_range_eq_and_mem (hL₂.trans hL₂'.symm) hx₂ hx₂').1
  rwa [heq₁, heq₂]

/-- `liftBefore x` is irreflexive. -/
theorem liftBefore_irrefl (x : ℍ) (L : Set ℍ) : ¬ liftBefore x L L := by
  rintro ⟨h₁, h₂, hL₁, hL₂, hx₁, hx₂, hss⟩
  rw [(leftHalfPlane_eq_of_range_eq_and_mem (hL₁.trans hL₂.symm) hx₁ hx₂).1] at hss
  exact ssubset_irrefl _ hss

/-- `liftBefore x` is transitive. -/
theorem liftBefore_trans {x : ℍ} {L₁ L₂ L₃ : Set ℍ}
    (h12 : liftBefore x L₁ L₂) (h23 : liftBefore x L₂ L₃) : liftBefore x L₁ L₃ := by
  obtain ⟨h₁, h₂, hL₁, hL₂, hx₁, hx₂, hss12⟩ := h12
  obtain ⟨h₂', h₃, hL₂', hL₃, hx₂', hx₃, hss23⟩ := h23
  have heq₂ := (leftHalfPlane_eq_of_range_eq_and_mem (hL₂.trans hL₂'.symm) hx₂ hx₂').1
  exact ⟨h₁, h₃, hL₁, hL₃, hx₁, hx₃, hss12.trans (heq₂ ▸ hss23)⟩

private lemma range_geodesicLine_subset_side_of_disjoint {u v : PSL(2, ℝ)}
    (hdisj : Disjoint (Set.range (geodesicLine u)) (Set.range (geodesicLine v))) :
    Set.range (geodesicLine v) ⊆ rightHalfPlane u ∨
      Set.range (geodesicLine v) ⊆ leftHalfPlane u := by
  have hconn : IsPreconnected (Set.range (geodesicLine v)) := by
    simpa only [Set.image_univ] using
      isPreconnected_univ.image _ (isometry_geodesicLine v).continuous.continuousOn
  have hne : geodesicLine v 0 ∈ Set.range (geodesicLine v) := ⟨0, rfl⟩
  rcases halfPlane_partition u (geodesicLine v 0) with hR | hG | hL
  · exact Or.inl fun z hz ↦
      (mem_rightHalfPlane_iff_of_isPreconnected hconn hdisj.symm hne hz).mp hR
  · exact absurd hG (Set.disjoint_right.mp hdisj hne)
  · exact Or.inr fun z hz ↦
      (mem_leftHalfPlane_iff_of_isPreconnected hconn hdisj.symm hne hz).mp hL

private lemma halfPlane_nest_of_range_subset_right {u v : PSL(2, ℝ)} {x : ℍ}
    (hduv : Disjoint (Set.range (geodesicLine u)) (Set.range (geodesicLine v)))
    (hxu : x ∈ leftHalfPlane u) (hxv : x ∈ leftHalfPlane v)
    (hv_sub : Set.range (geodesicLine v) ⊆ rightHalfPlane u) :
    leftHalfPlane u ⊂ leftHalfPlane v ∧ rightHalfPlane v ⊂ rightHalfPlane u := by
  have hdu : Disjoint (leftHalfPlane u) (Set.range (geodesicLine v)) :=
    (disjoint_rightHalfPlane_leftHalfPlane u).symm.mono_right hv_sub
  have hLsub : leftHalfPlane u ⊆ leftHalfPlane v := fun z hz ↦
    (mem_leftHalfPlane_iff_of_isPreconnected (isPreconnected_leftHalfPlane u) hdu hxu hz).mp hxv
  have hu_in_v : Set.range (geodesicLine u) ⊆ leftHalfPlane v := fun p hp ↦ by
    have hcl : p ∈ closure (leftHalfPlane v) :=
      closure_mono hLsub (by rw [closure_leftHalfPlane]; exact Or.inr hp)
    rw [closure_leftHalfPlane] at hcl
    exact hcl.resolve_right (Set.disjoint_left.mp hduv hp)
  have hLss : leftHalfPlane u ⊂ leftHalfPlane v :=
    ⟨hLsub, fun hle ↦ Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine u)
      (hle (hu_in_v ⟨0, rfl⟩)) ⟨0, rfl⟩⟩
  have hRsub : rightHalfPlane v ⊆ rightHalfPlane u := fun z hz ↦ by
    rcases halfPlane_partition u z with hR | hG | hL
    · exact hR
    · exact absurd (hu_in_v hG) (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane v) hz)
    · exact absurd (hLsub hL) (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane v) hz)
  exact ⟨hLss, hRsub, fun hle ↦ Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine v)
    (hle (hv_sub ⟨0, rfl⟩)) ⟨0, rfl⟩⟩

private lemma rightHalfPlane_subset_leftHalfPlane_of_both_left {u v : PSL(2, ℝ)}
    (hu_in_v : Set.range (geodesicLine u) ⊆ leftHalfPlane v)
    (hv_in_u : Set.range (geodesicLine v) ⊆ leftHalfPlane u) :
    rightHalfPlane u ⊆ leftHalfPlane v := by
  have hcl : geodesicLine u 0 ∈ closure (rightHalfPlane u) := by
    rw [closure_rightHalfPlane]; exact Or.inr ⟨0, rfl⟩
  obtain ⟨p, hpL, hpR⟩ := mem_closure_iff.mp hcl (leftHalfPlane v)
    (isOpen_leftHalfPlane v) (hu_in_v ⟨0, rfl⟩)
  have hdisjR : Disjoint (rightHalfPlane u) (Set.range (geodesicLine v)) :=
    (disjoint_rightHalfPlane_leftHalfPlane u).mono_right hv_in_u
  exact fun z hz ↦ (mem_leftHalfPlane_iff_of_isPreconnected
    (isPreconnected_rightHalfPlane u) hdisjR hpR hz).mp hpL

private lemma disjoint_halfPlane_trichotomy {h₁ h₂ : PSL(2, ℝ)} {x : ℍ}
    (hdisj : Disjoint (Set.range (geodesicLine h₁)) (Set.range (geodesicLine h₂)))
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    (leftHalfPlane h₁ ⊂ leftHalfPlane h₂ ∧ rightHalfPlane h₂ ⊂ rightHalfPlane h₁) ∨
    (leftHalfPlane h₂ ⊂ leftHalfPlane h₁ ∧ rightHalfPlane h₁ ⊂ rightHalfPlane h₂) ∨
    (rightHalfPlane h₁ ⊆ leftHalfPlane h₂ ∧ rightHalfPlane h₂ ⊆ leftHalfPlane h₁) := by
  rcases range_geodesicLine_subset_side_of_disjoint hdisj with h2R | h2L
  · exact Or.inl (halfPlane_nest_of_range_subset_right hdisj hx₁ hx₂ h2R)
  · rcases range_geodesicLine_subset_side_of_disjoint hdisj.symm with h1R | h1L
    · exact Or.inr (Or.inl (halfPlane_nest_of_range_subset_right hdisj.symm hx₂ hx₁ h1R))
    · exact Or.inr (Or.inr ⟨rightHalfPlane_subset_leftHalfPlane_of_both_left h1L h2L,
        rightHalfPlane_subset_leftHalfPlane_of_both_left h2L h1L⟩)

/-- `liftBefore` is invariant under the action of any `k : PSL(2, ℝ)`. -/
theorem liftBefore_smul (k : PSL(2, ℝ)) (x : ℍ) (L₁ L₂ : Set ℍ) :
    liftBefore (k • x) (k • L₁) (k • L₂) ↔ liftBefore x L₁ L₂ := by
  have hfwd : ∀ (m : PSL(2, ℝ)) (p : ℍ) (A B : Set ℍ),
      liftBefore p A B → liftBefore (m • p) (m • A) (m • B) := by
    rintro m p A B ⟨h₁, h₂, hA, hB, hp₁, hp₂, hss⟩
    refine ⟨m * h₁, m * h₂, by rw [← smul_range_geodesicLine, hA],
      by rw [← smul_range_geodesicLine, hB],
      by rw [← smul_leftHalfPlane]; exact Set.smul_mem_smul_set hp₁,
      by rw [← smul_leftHalfPlane]; exact Set.smul_mem_smul_set hp₂, ?_⟩
    rw [← smul_leftHalfPlane, ← smul_leftHalfPlane]
    refine ⟨Set.smul_set_mono hss.1, fun hle ↦ hss.2 fun z hz ↦ ?_⟩
    obtain ⟨w, hw, hmw⟩ := hle (Set.smul_mem_smul_set (a := m) hz)
    exact ((isometry_smul ℍ m).injective hmw) ▸ hw
  exact ⟨fun h ↦ by simpa [inv_smul_smul] using hfwd k⁻¹ (k • x) (k • L₁) (k • L₂) h,
    hfwd k x L₁ L₂⟩

/-! ### 3. Sorted list, `earthquakeCocycle`, and cocycle laws -/

section SortedListAndCocycle

variable (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })

/-- On `separatingLifts r a x y` for simple `a`, `liftBefore x` is trichotomous. -/
theorem liftBefore_trichotomous {a : Orientable g 0} (ha : IsSimpleElt hg a) {x y : ℍ}
    {L₁ L₂ : Set ℍ} (h₁ : L₁ ∈ separatingLifts r a x y) (h₂ : L₂ ∈ separatingLifts r a x y)
    (hne : L₁ ≠ L₂) : liftBefore x L₁ L₂ ∨ liftBefore x L₂ L₁ := by
  obtain ⟨hax₁, g₁, hg₁, hx₁, hy₁⟩ := h₁
  obtain ⟨hax₂, g₂, hg₂, hx₂, hy₂⟩ := h₂
  have hdisj : Disjoint (Set.range (geodesicLine g₁)) (Set.range (geodesicLine g₂)) := by
    rw [hg₁, hg₂]; exact hax₁.disjoint_of_ne ha hax₂ hne
  rcases disjoint_halfPlane_trichotomy hdisj hx₁ hx₂ with ⟨hss, _⟩ | ⟨hss, _⟩ | ⟨hsub, _⟩
  · exact Or.inl ⟨g₁, g₂, hg₁, hg₂, hx₁, hx₂, hss⟩
  · exact Or.inr ⟨g₂, g₁, hg₂, hg₁, hx₂, hx₁, hss⟩
  · exact absurd (hsub hy₁) (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₂) hy₂)

/-- Swapping `x` and `y` reverses `liftBefore` on `separatingLifts r a x y`. -/
theorem liftBefore_swap {a : Orientable g 0} (ha : IsSimpleElt hg a) {x y : ℍ}
    {L₁ L₂ : Set ℍ} (h₁ : L₁ ∈ separatingLifts r a x y) (h₂ : L₂ ∈ separatingLifts r a x y) :
    liftBefore y L₁ L₂ ↔ liftBefore x L₂ L₁ := by
  by_cases heq : L₁ = L₂
  · subst heq; simp [liftBefore_irrefl]
  obtain ⟨hax₁, g₁, hg₁, hx₁, hy₁⟩ := h₁
  obtain ⟨hax₂, g₂, hg₂, hx₂, hy₂⟩ := h₂
  have hdisj : Disjoint (Set.range (geodesicLine g₁)) (Set.range (geodesicLine g₂)) := by
    rw [hg₁, hg₂]; exact hax₁.disjoint_of_ne ha hax₂ heq
  have hy_iff : liftBefore y L₁ L₂ ↔ rightHalfPlane g₁ ⊂ rightHalfPlane g₂ := by
    simpa only [leftHalfPlane_mul_pslS] using liftBefore_iff_of_range (x := y)
      (h₁ := g₁ * TauCeti.pslS) (h₂ := g₂ * TauCeti.pslS)
      (by rw [range_geodesicLine_mul_pslS, hg₁]) (by rw [range_geodesicLine_mul_pslS, hg₂])
      (by rw [leftHalfPlane_mul_pslS]; exact hy₁) (by rw [leftHalfPlane_mul_pslS]; exact hy₂)
  rw [hy_iff, liftBefore_iff_of_range hg₂ hg₁ hx₂ hx₁]
  rcases disjoint_halfPlane_trichotomy hdisj hx₁ hx₂ with
    ⟨hL12, hR21⟩ | ⟨hL21, hR12⟩ | ⟨hsub, _⟩
  · exact ⟨fun h ↦ absurd (h.trans hR21) (ssubset_irrefl _),
      fun h ↦ absurd (h.trans hL12) (ssubset_irrefl _)⟩
  · exact ⟨fun _ ↦ hL21, fun _ ↦ hR12⟩
  · exact absurd (hsub hy₁) (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₂) hy₂)

private abbrev SepOrder (a : Orientable g 0) (x y : ℍ)
    (L₁ L₂ : { L : Set ℍ // L ∈ separatingLifts r a x y }) : Prop :=
  L₁ = L₂ ∨ liftBefore x L₁.val L₂.val

private lemma sepOrder_isTrans (a : Orientable g 0) (x y : ℍ) :
    IsTrans { L : Set ℍ // L ∈ separatingLifts r a x y } (SepOrder r a x y) where
  trans _ _ _ h12 h23 := by
    rcases h12 with rfl | h12
    · exact h23
    · rcases h23 with rfl | h23
      · exact Or.inr h12
      · exact Or.inr (liftBefore_trans h12 h23)

private lemma sepOrder_isAntisymm (a : Orientable g 0) (x y : ℍ) :
    Std.Antisymm (SepOrder r a x y) where
  antisymm L₁ _ h12 h21 := by
    rcases h12 with rfl | h12; · rfl
    rcases h21 with rfl | h21; · rfl
    exact absurd (liftBefore_trans h12 h21) (liftBefore_irrefl x L₁.val)

private lemma sepOrder_isTotal {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) :
    Std.Total (SepOrder r a x y) where
  total L₁ L₂ := by
    by_cases heq : L₁ = L₂
    · exact Or.inl (Or.inl heq)
    · rcases liftBefore_trichotomous r ha L₁.property L₂.property (fun h ↦ heq
        (Subtype.ext h)) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- Canonical list of lift axes in `separatingLifts r a x y`, sorted in strictly increasing
`liftBefore x` order. -/
def separatingLiftsList {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) : List (Set ℍ) := by
  classical
  let s := (separatingLifts_finite r ha x y).toFinset
  let s' : Finset { L : Set ℍ // L ∈ separatingLifts r a x y } :=
    s.attach.map ⟨fun ⟨L, hL⟩ ↦ ⟨L, (Set.Finite.mem_toFinset _).mp hL⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let _ := sepOrder_isTrans r a x y
  let _ := sepOrder_isAntisymm r a x y
  let _ := sepOrder_isTotal r ha x y
  exact (s'.sort (SepOrder r a x y)).map Subtype.val

/-- Membership characterization of `separatingLiftsList`. -/
@[simp]
theorem mem_separatingLiftsList_iff {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ)
    (L : Set ℍ) : L ∈ separatingLiftsList r ha x y ↔ L ∈ separatingLifts r a x y := by
  classical
  let _ := sepOrder_isTrans r a x y; let _ := sepOrder_isAntisymm r a x y
  let _ := sepOrder_isTotal r ha x y
  simp only [separatingLiftsList, List.mem_map, Finset.mem_sort, Finset.mem_map,
    Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, h, _, rfl⟩ ↦ h, fun h ↦ ⟨L, h, ⟨L, (Set.Finite.mem_toFinset _).mpr h, rfl⟩, rfl⟩⟩

/-- `separatingLiftsList r ha x y` has no duplicate entries. -/
theorem nodup_separatingLiftsList {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) :
    (separatingLiftsList r ha x y).Nodup := by
  classical
  let _ := sepOrder_isTrans r a x y; let _ := sepOrder_isAntisymm r a x y
  let _ := sepOrder_isTotal r ha x y
  exact (Finset.sort_nodup _ _).map Subtype.val_injective

/-- `separatingLiftsList r ha x y` is strictly ordered by `liftBefore x`. -/
theorem pairwise_liftBefore_separatingLiftsList {a : Orientable g 0} (ha : IsSimpleElt hg a)
    (x y : ℍ) : (separatingLiftsList r ha x y).Pairwise (liftBefore x) := by
  classical
  let _ := sepOrder_isTrans r a x y; let _ := sepOrder_isAntisymm r a x y
  let _ := sepOrder_isTotal r ha x y
  rw [separatingLiftsList, List.pairwise_map]
  exact ((Finset.pairwise_sort _ (SepOrder r a x y)).and
    (Finset.sort_nodup _ _)).imp fun {u v} ⟨hord, hne⟩ ↦ hord.resolve_left hne

private lemma list_eq_of_pairwise_liftBefore {x : ℍ} {l₁ l₂ : List (Set ℍ)}
    (h₁ : l₁.Pairwise (liftBefore x)) (h₂ : l₂.Pairwise (liftBefore x))
    (hmem : ∀ L, L ∈ l₁ ↔ L ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        by_contra hne
        have hb := (List.mem_cons.mp ((hmem b).mpr (by simp))).resolve_left (Ne.symm hne)
        have ha := (List.mem_cons.mp ((hmem a).mp (by simp))).resolve_left hne
        exact liftBefore_irrefl x a (liftBefore_trans (h₁.1 b hb) (h₂.1 a ha))
      subst hab; congr 1
      refine ih h₁.2 h₂.2 fun L ↦ ?_
      by_cases hLa : L = a
      · subst hLa
        exact ⟨fun h ↦ absurd (h₁.1 L h) (liftBefore_irrefl x L),
          fun h ↦ absurd (h₂.1 L h) (liftBefore_irrefl x L)⟩
      · simpa [List.mem_cons, hLa] using hmem L

/-- Uniqueness of `separatingLiftsList`: any list strictly ordered by `liftBefore x` with the same
entries as `separatingLifts r a x y` equals `separatingLiftsList r ha x y`. -/
theorem separatingLiftsList_unique {a : Orientable g 0} (ha : IsSimpleElt hg a) {x y : ℍ}
    {l : List (Set ℍ)} (hpw : l.Pairwise (liftBefore x))
    (hmem : ∀ L, L ∈ l ↔ L ∈ separatingLifts r a x y) :
    l = separatingLiftsList r ha x y :=
  list_eq_of_pairwise_liftBefore hpw (pairwise_liftBefore_separatingLiftsList r ha x y)
    fun L ↦ (hmem L).trans (mem_separatingLiftsList_iff r ha x y L).symm

/-- Reversing the endpoints reverses `separatingLiftsList`. -/
theorem separatingLiftsList_reverse {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) :
    separatingLiftsList r ha y x = (separatingLiftsList r ha x y).reverse := by
  symm
  refine separatingLiftsList_unique r ha ?_ fun L ↦ by
    rw [List.mem_reverse, mem_separatingLiftsList_iff, separatingLifts_comm]
  rw [List.pairwise_reverse]
  exact (pairwise_liftBefore_separatingLiftsList r ha x y).imp_of_mem fun {L₁ L₂} h1 h2 h12 ↦
    (liftBefore_swap r ha ((mem_separatingLiftsList_iff r ha x y L₂).mp h2)
      ((mem_separatingLiftsList_iff r ha x y L₁).mp h1)).mpr h12

/-- Deck-group equivariance of `separatingLiftsList`. -/
theorem separatingLiftsList_smul {a : Orientable g 0} (ha : IsSimpleElt hg a)
    (γ : Orientable g 0) (x y : ℍ) :
    separatingLiftsList r ha (r.val γ • x) (r.val γ • y) =
      (separatingLiftsList r ha x y).map (r.val γ • ·) := by
  symm
  refine separatingLiftsList_unique r ha ?_ fun L ↦ by
    simp [separatingLifts_smul, Set.mem_smul_set]
  rw [List.pairwise_map]
  exact (pairwise_liftBefore_separatingLiftsList r ha x y).imp fun h ↦
    (liftBefore_smul (r.val γ) x _ _).mpr h

/-- Conjugation equivariance of `separatingLiftsList` under `k : PSL(2, ℝ)`. -/
theorem separatingLiftsList_conj (k : PSL(2, ℝ)) {a : Orientable g 0} (ha : IsSimpleElt hg a)
    (x y : ℍ) :
    separatingLiftsList ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ ha (k • x)
        (k • y) =
      (separatingLiftsList r ha x y).map (k • ·) := by
  symm
  refine separatingLiftsList_unique _ ha ?_ fun L ↦ by
    rw [List.mem_map, separatingLifts_conj r k]
    simp only [mem_separatingLiftsList_iff, Set.mem_image]
  rw [List.pairwise_map]
  exact (pairwise_liftBefore_separatingLiftsList r ha x y).imp fun h ↦
    (liftBefore_smul k x _ _).mpr h

private lemma tripod_mem_partition {a : Orientable g 0} {x y z : ℍ} (hz : z ∉ liftAxesSet r a)
    {L : Set ℍ} (hL : L ∈ separatingLifts r a x y) :
    (L ∈ separatingLifts r a x z ∧ L ∉ separatingLifts r a y z) ∨
      (L ∈ separatingLifts r a y z ∧ L ∉ separatingLifts r a x z) := by
  obtain ⟨hax, h, hLg, hxL, hyR⟩ := hL
  rcases halfPlane_partition h z with hzR | hzG | hzL
  · refine Or.inl ⟨⟨hax, h, hLg, hxL, hzR⟩, ?_⟩
    rintro ⟨_, h', hLg', hyL', hzR'⟩
    have hEq := leftHalfPlane_eq_of_range_eq_and_mem
      (by rw [range_geodesicLine_mul_pslS, hLg, hLg'.symm])
      (by rw [leftHalfPlane_mul_pslS]; exact hyR) hyL'
    rw [rightHalfPlane_mul_pslS] at hEq
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hzR (hEq.2 ▸ hzR')
  · exact absurd (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L, hax, hLg ▸ hzG⟩) hz
  · refine Or.inr ⟨⟨hax, h * TauCeti.pslS, by rw [range_geodesicLine_mul_pslS, hLg],
      by rw [leftHalfPlane_mul_pslS]; exact hyR, by rw [rightHalfPlane_mul_pslS]; exact hzL⟩, ?_⟩
    rintro ⟨_, h', hLg', hxL', hzR'⟩
    have hEq := (leftHalfPlane_eq_of_range_eq_and_mem (hLg.trans hLg'.symm) hxL hxL').1
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h') hzR' (hEq ▸ hzL)

private lemma exists_same_side_of_sep_both {a : Orientable g 0} {x y z : ℍ}
    (hx : x ∉ liftAxesSet r a) (hy : y ∉ liftAxesSet r a) {L : Set ℍ}
    (hLyz : L ∈ separatingLifts r a y z) (hLxz : L ∈ separatingLifts r a x z) :
    ∃ h : PSL(2, ℝ), Set.range (geodesicLine h) = L ∧
      x ∈ leftHalfPlane h ∧ y ∈ leftHalfPlane h := by
  have hLnxy : L ∉ separatingLifts r a x y := by
    have h1 := (tripod_mem_partition r hx hLyz).resolve_left fun h ↦
      h.2 (by rwa [separatingLifts_comm])
    exact fun hxy ↦ h1.2 (by rwa [separatingLifts_comm])
  obtain ⟨hax, h, hLg, hxL, _⟩ := hLxz
  rcases halfPlane_partition h y with hyR | hyG | hyL
  · exact absurd ⟨hax, h, hLg, hxL, hyR⟩ hLnxy
  · exact absurd (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L, hax, hLg ▸ hyG⟩) hy
  · exact ⟨h, hLg, hxL, hyL⟩

private lemma liftBefore_tripod_cross {a : Orientable g 0} (ha : IsSimpleElt hg a) {x y z : ℍ}
    (hz : z ∉ liftAxesSet r a) {L₁ L₂ : Set ℍ}
    (h1xy : L₁ ∈ separatingLifts r a x y) (h1xz : L₁ ∈ separatingLifts r a x z)
    (h2xy : L₂ ∈ separatingLifts r a x y) (h2yz : L₂ ∈ separatingLifts r a y z) :
    liftBefore x L₁ L₂ := by
  have h1nyz : L₁ ∉ separatingLifts r a y z :=
    ((tripod_mem_partition r hz h1xy).resolve_right fun h ↦ h.2 h1xz).2
  have h2nxz : L₂ ∉ separatingLifts r a x z :=
    ((tripod_mem_partition r hz h2xy).resolve_left fun h ↦ h.2 h2yz).2
  obtain ⟨hax₁, h₁, hLg₁, hx₁, hy₁⟩ := h1xy
  obtain ⟨_, h₁', hLg₁', hx₁', hz₁'⟩ := h1xz
  have hz₁ : z ∈ rightHalfPlane h₁ :=
    (leftHalfPlane_eq_of_range_eq_and_mem (hLg₁.trans hLg₁'.symm) hx₁ hx₁').2.symm ▸ hz₁'
  obtain ⟨hax₂, h₂, hLg₂, hx₂, hy₂⟩ := h2xy
  have hz₂ : z ∈ leftHalfPlane h₂ := by
    rcases halfPlane_partition h₂ z with hzR | hzG | hzL
    · exact absurd ⟨hax₂, h₂, hLg₂, hx₂, hzR⟩ h2nxz
    · exact absurd (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L₂, hax₂, hLg₂ ▸ hzG⟩) hz
    · exact hzL
  have hdisj : Disjoint (Set.range (geodesicLine h₁)) (Set.range (geodesicLine h₂)) := by
    rw [hLg₁, hLg₂]; exact hax₁.disjoint_of_ne ha hax₂ fun h ↦ h1nyz (h ▸ h2yz)
  rcases disjoint_halfPlane_trichotomy hdisj hx₁ hx₂ with ⟨hL12, _⟩ | ⟨hL21, _⟩ | ⟨hsub, _⟩
  · exact ⟨h₁, h₂, hLg₁, hLg₂, hx₁, hx₂, hL12⟩
  · exact absurd (hL21.1 hz₂) (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₁) hz₁)
  · exact absurd (hsub hy₁) (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₂) hy₂)

/-- **Tripod decomposition of `separatingLiftsList`**: for `x, y, z ∉ liftAxesSet r a`, the
separating lists decompose as `A ++ B`, `B.reverse ++ C`, and `A ++ C`. -/
theorem separatingLiftsList_tripod {a : Orientable g 0} (ha : IsSimpleElt hg a) {x y z : ℍ}
    (hx : x ∉ liftAxesSet r a) (hy : y ∉ liftAxesSet r a) (hz : z ∉ liftAxesSet r a) :
    let A := (separatingLiftsList r ha x y).filter
      (fun L ↦ @decide (L ∈ separatingLifts r a x z) (Classical.propDecidable _))
    let B := (separatingLiftsList r ha x y).filter
      (fun L ↦ @decide (L ∈ separatingLifts r a y z) (Classical.propDecidable _))
    let C := (separatingLiftsList r ha y z).filter
      (fun L ↦ @decide (L ∈ separatingLifts r a x z) (Classical.propDecidable _))
    separatingLiftsList r ha x y = A ++ B ∧
      separatingLiftsList r ha y z = B.reverse ++ C ∧
      separatingLiftsList r ha x z = A ++ C := by
  intro A B C
  have hA : ∀ L, L ∈ A ↔ L ∈ separatingLifts r a x y ∧ L ∈ separatingLifts r a x z := by
    simp [A]
  have hB : ∀ L, L ∈ B ↔ L ∈ separatingLifts r a x y ∧ L ∈ separatingLifts r a y z := by
    simp [B]
  have hC : ∀ L, L ∈ C ↔ L ∈ separatingLifts r a y z ∧ L ∈ separatingLifts r a x z := by
    simp [C]
  have hA_pw : A.Pairwise (liftBefore x) :=
    (pairwise_liftBefore_separatingLiftsList r ha x y).filter _
  have hB_rev_pw : B.reverse.Pairwise (liftBefore y) := by
    rw [List.pairwise_reverse]
    exact ((pairwise_liftBefore_separatingLiftsList r ha x y).filter _).imp_of_mem
      fun {L₁ L₂} h1 h2 h12 ↦ (liftBefore_swap r ha ((hB L₂).mp h2).1 ((hB L₁).mp h1).1).mpr h12
  have hC_pw_y : C.Pairwise (liftBefore y) :=
    (pairwise_liftBefore_separatingLiftsList r ha y z).filter _
  have hC_pw_x : C.Pairwise (liftBefore x) :=
    hC_pw_y.imp_of_mem fun {L₁ L₂} h1 h2 h12 ↦ by
      obtain ⟨h₁, hLg₁, hx₁, hy₁⟩ :=
        exists_same_side_of_sep_both r hx hy ((hC L₁).mp h1).1 ((hC L₁).mp h1).2
      obtain ⟨h₂, hLg₂, hx₂, hy₂⟩ :=
        exists_same_side_of_sep_both r hx hy ((hC L₂).mp h2).1 ((hC L₂).mp h2).2
      rw [liftBefore_iff_of_range hLg₁ hLg₂ hx₁ hx₂]
      exact (liftBefore_iff_of_range hLg₁ hLg₂ hy₁ hy₂).mp h12
  refine ⟨?_, ?_, ?_⟩
  · symm; refine separatingLiftsList_unique r ha ?_ fun L ↦ ?_
    · rw [List.pairwise_append]
      exact ⟨hA_pw, (pairwise_liftBefore_separatingLiftsList r ha x y).filter _,
        fun L₁ h1 L₂ h2 ↦ liftBefore_tripod_cross r ha hz ((hA L₁).mp h1).1 ((hA L₁).mp h1).2
          ((hB L₂).mp h2).1 ((hB L₂).mp h2).2⟩
    · rw [List.mem_append, hA, hB]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
        (tripod_mem_partition r hz h).elim (fun ⟨hxz, _⟩ ↦ Or.inl ⟨h, hxz⟩)
          (fun ⟨hyz, _⟩ ↦ Or.inr ⟨h, hyz⟩)⟩
  · symm; refine separatingLiftsList_unique r ha ?_ fun L ↦ ?_
    · rw [List.pairwise_append]
      exact ⟨hB_rev_pw, hC_pw_y, fun L₁ h1 L₂ h2 ↦ by
        obtain ⟨h1xy, h1yz⟩ := (hB L₁).mp (List.mem_reverse.mp h1)
        obtain ⟨h2yz, h2xz⟩ := (hC L₂).mp h2
        exact liftBefore_tripod_cross r ha hx h1yz (separatingLifts_comm r a x y ▸ h1xy)
          h2yz (separatingLifts_comm r a x z ▸ h2xz)⟩
    · rw [List.mem_append, List.mem_reverse, hB, hC]
      exact ⟨fun h ↦ h.elim And.right And.left, fun h ↦
        (tripod_mem_partition r hx h).elim
          (fun ⟨hyx, _⟩ ↦ Or.inl ⟨separatingLifts_comm r a y x ▸ hyx, h⟩)
          (fun ⟨hzx, _⟩ ↦ Or.inr ⟨h, separatingLifts_comm r a z x ▸ hzx⟩)⟩
  · symm; refine separatingLiftsList_unique r ha ?_ fun L ↦ ?_
    · rw [List.pairwise_append]
      exact ⟨hA_pw, hC_pw_x, fun L₁ h1 L₂ h2 ↦ by
        obtain ⟨h1xy, h1xz⟩ := (hA L₁).mp h1
        obtain ⟨h2yz, h2xz⟩ := (hC L₂).mp h2
        exact liftBefore_tripod_cross r ha hy h1xz h1xy h2xz
          (separatingLifts_comm r a y z ▸ h2yz)⟩
    · rw [List.mem_append, hA, hC]
      exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦
        (tripod_mem_partition r hy h).elim (fun ⟨hxy, _⟩ ↦ Or.inl ⟨hxy, h⟩)
          (fun ⟨hzy, _⟩ ↦ Or.inr ⟨separatingLifts_comm r a z y ▸ hzy, h⟩)⟩

/-- The `PSL(2, ℝ)`-valued earthquake cocycle along the simple closed geodesic `a` with twist
parameter `t : ℝ`, moving from `x` to `y`. -/
def earthquakeCocycle {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ) (x y : ℍ) :
    PSL(2, ℝ) :=
  ((separatingLiftsList r ha x y).map (fun L ↦ liftShear r a L x t)).prod

/-- Unfolding lemma for `earthquakeCocycle`. -/
theorem earthquakeCocycle_def {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ) (x y : ℍ) :
    earthquakeCocycle r ha t x y =
      ((separatingLiftsList r ha x y).map (fun L ↦ liftShear r a L x t)).prod := by rfl

/-- At `t = 0`, the earthquake cocycle is identically `1`. -/
@[simp]
theorem earthquakeCocycle_zero {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) :
    earthquakeCocycle r ha 0 x y = 1 := by
  simp [earthquakeCocycle_def]

/-- On the diagonal `x = y`, the earthquake cocycle is `1`. -/
@[simp]
theorem earthquakeCocycle_self {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ) (x : ℍ) :
    earthquakeCocycle r ha t x x = 1 := by
  have hnil : separatingLiftsList r ha x x = [] := by
    symm; exact separatingLiftsList_unique r ha List.Pairwise.nil (by simp)
  simp [earthquakeCocycle_def, hnil]

/-- Moving `x` and `y` within their complementary regions preserves `earthquakeCocycle`. -/
theorem earthquakeCocycle_eq_of_mem_complementaryRegion {a : Orientable g 0} (ha : IsSimpleElt hg a)
    (t : ℝ) {x x' y y' : ℍ}
    (hx' : x' ∈ complementaryRegion r a x) (hy' : y' ∈ complementaryRegion r a y) :
    earthquakeCocycle r ha t x' y' = earthquakeCocycle r ha t x y := by
  have hx := notMem_liftAxesSet_of_mem_complementaryRegion r hx'
  have hsame : ∀ {L : Set ℍ}, L ∈ separatingLifts r a x y →
      ∃ h : PSL(2, ℝ), Set.range (geodesicLine h) = L ∧
        x ∈ leftHalfPlane h ∧ x' ∈ leftHalfPlane h := by
    rintro L ⟨hax, h, hLg, hxL, _⟩
    have hdisj : Disjoint (complementaryRegion r a x) (Set.range (geodesicLine h)) :=
      Set.disjoint_left.mpr fun z hz hzg ↦ complementaryRegion_subset_compl r a x hz
        (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L, hax, hLg ▸ hzg⟩)
    exact ⟨h, hLg, hxL, (mem_leftHalfPlane_iff_of_isPreconnected
      (isConnected_complementaryRegion r a hx).isPreconnected hdisj
      (mem_complementaryRegion_self hx) hx').mp hxL⟩
  have hlist : separatingLiftsList r ha x' y' = separatingLiftsList r ha x y := by
    symm
    refine separatingLiftsList_unique r ha ?_ fun L ↦ by
      rw [mem_separatingLiftsList_iff, separatingLifts_eq_of_mem_complementaryRegion r a hx' hy']
    exact (pairwise_liftBefore_separatingLiftsList r ha x y).imp_of_mem fun {L₁ L₂} h1 h2 h12 ↦ by
      obtain ⟨h₁, hLg₁, hx₁, hx₁'⟩ := hsame ((mem_separatingLiftsList_iff r ha x y L₁).mp h1)
      obtain ⟨h₂, hLg₂, hx₂, hx₂'⟩ := hsame ((mem_separatingLiftsList_iff r ha x y L₂).mp h2)
      rw [liftBefore_iff_of_range hLg₁ hLg₂ hx₁' hx₂']
      exact (liftBefore_iff_of_range hLg₁ hLg₂ hx₁ hx₂).mp h12
  rw [earthquakeCocycle_def, earthquakeCocycle_def, hlist]
  congr 1
  refine List.map_congr_left fun L hL ↦ ?_
  obtain ⟨h, hLg, hxL, hx'L⟩ := hsame ((mem_separatingLiftsList_iff r ha x y L).mp hL)
  exact liftShear_eq_of_same_side r hLg hxL hx'L t

/-- If `y` lies in the same complementary region as `x`, the earthquake cocycle is `1`. -/
theorem earthquakeCocycle_eq_one_of_mem_complementaryRegion {a : Orientable g 0}
    (ha : IsSimpleElt hg a) (t : ℝ) {x y : ℍ} (hy : y ∈ complementaryRegion r a x) :
    earthquakeCocycle r ha t x y = 1 := by
  have hx := notMem_liftAxesSet_of_mem_complementaryRegion r hy
  rw [earthquakeCocycle_eq_of_mem_complementaryRegion r ha t (mem_complementaryRegion_self hx) hy,
    earthquakeCocycle_self]

/-- When a single lift axis `L = range (geodesicLine h)` separates `x ∈ leftHalfPlane h` from `y`,
`earthquakeCocycle` equals `twistShear h t`. -/
theorem earthquakeCocycle_single {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ) {x y : ℍ}
    {L : Set ℍ} {h : PSL(2, ℝ)} (hsep : separatingLifts r a x y = {L})
    (hL : Set.range (geodesicLine h) = L) (hx : x ∈ leftHalfPlane h) :
    earthquakeCocycle r ha t x y = twistShear h t := by
  have hax : IsLiftAxis r a L := (show L ∈ separatingLifts r a x y by rw [hsep]; rfl).1
  have hlist : separatingLiftsList r ha x y = [L] := by
    symm; exact separatingLiftsList_unique r ha (List.pairwise_singleton _ _) (by simp [hsep])
  rw [earthquakeCocycle_def, hlist, List.map_singleton, List.prod_singleton,
    liftShear_eq_twistShear r hax hL hx t]

/-- Across a collar of width `δ < collarRadius r a` about a lift axis `range (geodesicLine h)`,
it is the unique separating lift between `fermiCoord h (u, δ)` and `fermiCoord h (u, -δ)`. -/
theorem separatingLifts_fermiCoord_collar_cross {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {h : PSL(2, ℝ)} (hL : IsLiftAxis r a (Set.range (geodesicLine h)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδw : δ < collarRadius r a) (u : ℝ) :
    separatingLifts r a (fermiCoord h (u, δ)) (fermiCoord h (u, -δ)) =
      {Set.range (geodesicLine h)} := by
  ext L'; simp only [Set.mem_singleton_iff]; constructor
  · rintro ⟨hax', h', hLg', hx', hy'⟩; by_contra hne
    let γ : ℝ → ℍ := fun s ↦ fermiCoord h (u, -s)
    have hγ : Continuous γ :=
      (fermiCoord h).continuous.comp (continuous_const.prodMk continuous_neg)
    obtain ⟨s₀, hs₀, hgs₀⟩ := exists_inter_path_of_opposite_sides
      (a := -δ) (b := δ) (by linarith) hγ.continuousOn
      (by simpa [γ] using hx') (by simpa [γ] using hy')
    have hdist_le : dist (γ s₀) (geodesicLine h u) ≤ δ := by
      dsimp only [γ]; rw [dist_fermiCoord_geodesicLine_self, abs_neg]; exact abs_le.mpr hs₀
    have hdist_ge := dist_ge_two_mul_collarRadius_of_ne_lift r ha hax' hL hne (hLg' ▸ hgs₀) ⟨u, rfl⟩
    linarith [collarRadius_pos r ha.ne_one]
  · rintro rfl
    exact ⟨hL, h, rfl, (fermiCoord_mem_leftHalfPlane_iff h u δ).mpr hδ0,
      (fermiCoord_mem_rightHalfPlane_iff h u (-δ)).mpr (neg_lt_zero.mpr hδ0)⟩

/-- Crossing a collar of width `δ < collarRadius r a` about a lift axis `range (geodesicLine h)`
evaluates `earthquakeCocycle` to `twistShear h t`. -/
theorem earthquakeCocycle_collar_cross {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ)
    {h : PSL(2, ℝ)} (hL : IsLiftAxis r a (Set.range (geodesicLine h)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδw : δ < collarRadius r a) (u : ℝ) :
    earthquakeCocycle r ha t (fermiCoord h (u, δ)) (fermiCoord h (u, -δ)) = twistShear h t :=
  earthquakeCocycle_single r ha t
    (separatingLifts_fermiCoord_collar_cross r ha hL hδ0 hδw u) rfl
    ((fermiCoord_mem_leftHalfPlane_iff h u δ).mpr hδ0)

private lemma list_prod_conj {G : Type*} [Group G] (k : G) (l : List G) :
    k * l.prod * k⁻¹ = (l.map (fun g ↦ k * g * k⁻¹)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.prod_cons, List.map_cons]; rw [← ih]; group

/-- **Cocycle law**: for `x, y, z ∉ liftAxesSet r a`,
`earthquakeCocycle r ha t x y * earthquakeCocycle r ha t y z = earthquakeCocycle r ha t x z`. -/
theorem earthquakeCocycle_mul {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ) {x y z : ℍ}
    (hx : x ∉ liftAxesSet r a) (hy : y ∉ liftAxesSet r a) (hz : z ∉ liftAxesSet r a) :
    earthquakeCocycle r ha t x y * earthquakeCocycle r ha t y z =
      earthquakeCocycle r ha t x z := by
  obtain ⟨hxy, hyz, hxz⟩ := separatingLiftsList_tripod r ha hx hy hz
  set A := (separatingLiftsList r ha x y).filter
    (fun L ↦ @decide (L ∈ separatingLifts r a x z) (Classical.propDecidable _))
  set B := (separatingLiftsList r ha x y).filter
    (fun L ↦ @decide (L ∈ separatingLifts r a y z) (Classical.propDecidable _))
  set C := (separatingLiftsList r ha y z).filter
    (fun L ↦ @decide (L ∈ separatingLifts r a x z) (Classical.propDecidable _))
  have hB_inv : (B.reverse.map (fun L ↦ liftShear r a L y t)).prod =
      ((B.map (fun L ↦ liftShear r a L x t)).prod)⁻¹ := by
    have hmap : B.reverse.map (fun L ↦ liftShear r a L y t) =
        ((B.map (fun L ↦ liftShear r a L x t)).map Inv.inv).reverse := by
      rw [← List.map_reverse, ← List.map_reverse, List.map_map]
      refine List.map_congr_left fun L hL ↦ ?_
      obtain ⟨_, h, hLg, hxL, hyR⟩ := (mem_separatingLiftsList_iff r ha x y L).mp
        (List.mem_of_mem_filter (List.mem_reverse.mp hL))
      exact liftShear_inv_of_opposite_sides r hLg hxL hyR t
    rw [hmap, ← List.prod_inv_reverse]
  have hC_eq : C.map (fun L ↦ liftShear r a L y t) = C.map (fun L ↦ liftShear r a L x t) := by
    refine List.map_congr_left fun L hL ↦ ?_
    have hL' : L ∈ separatingLifts r a y z ∧ L ∈ separatingLifts r a x z := by
      simpa [C] using hL
    obtain ⟨h, hLg, hxL, hyL⟩ := exists_same_side_of_sep_both r hx hy hL'.1 hL'.2
    exact liftShear_eq_of_same_side r hLg hxL hyL t
  rw [earthquakeCocycle_def, earthquakeCocycle_def, earthquakeCocycle_def, hxy, hyz, hxz,
    List.map_append, List.prod_append, List.map_append, List.prod_append,
    List.map_append, List.prod_append, hB_inv, hC_eq]
  group

/-- Reversing endpoints inverts the earthquake cocycle. -/
theorem earthquakeCocycle_inv {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ) (x y : ℍ) :
    (earthquakeCocycle r ha t x y)⁻¹ = earthquakeCocycle r ha t y x := by
  rw [earthquakeCocycle_def, earthquakeCocycle_def, separatingLiftsList_reverse r ha x y,
    List.prod_inv_reverse]
  congr 1; rw [← List.map_reverse, ← List.map_reverse, List.map_map]
  refine List.map_congr_left fun L hL ↦ ?_
  obtain ⟨_, h, hLg, hxL, hyR⟩ :=
    (mem_separatingLiftsList_iff r ha x y L).mp (List.mem_reverse.mp hL)
  exact (liftShear_inv_of_opposite_sides r hLg hxL hyR t).symm

/-- Deck-group equivariance of `earthquakeCocycle`. -/
theorem earthquakeCocycle_smul {a : Orientable g 0} (ha : IsSimpleElt hg a) (t : ℝ)
    (γ : Orientable g 0) (x y : ℍ) :
    r.val γ * earthquakeCocycle r ha t x y * (r.val γ)⁻¹ =
      earthquakeCocycle r ha t (r.val γ • x) (r.val γ • y) := by
  rw [earthquakeCocycle_def, earthquakeCocycle_def, separatingLiftsList_smul,
    list_prod_conj, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun L _ ↦ liftShear_smul r a γ L x t

/-- Conjugation equivariance of `earthquakeCocycle` under arbitrary `k : PSL(2, ℝ)`. -/
theorem earthquakeCocycle_conj (k : PSL(2, ℝ)) {a : Orientable g 0} (ha : IsSimpleElt hg a)
    (t : ℝ) (x y : ℍ) :
    earthquakeCocycle ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ ha t (k • x)
        (k • y) =
      k * earthquakeCocycle r ha t x y * k⁻¹ := by
  rw [earthquakeCocycle_def, earthquakeCocycle_def, separatingLiftsList_conj,
    list_prod_conj, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun L _ ↦ (liftShear_conj r k a L x t).symm

/-- `earthquakeCocycle` varies continuously in the twist parameter `t : ℝ`. -/
theorem continuous_earthquakeCocycle {a : Orientable g 0} (ha : IsSimpleElt hg a) (x y : ℍ) :
    Continuous (fun t : ℝ ↦ earthquakeCocycle r ha t x y) := by
  have hgen : ∀ l : List (Set ℍ),
      Continuous (fun t : ℝ ↦ (l.map (fun L ↦ liftShear r a L x t)).prod) := fun l ↦ by
    induction l with
    | nil => simp [continuous_const]
    | cons L tl ih =>
      simp only [List.map_cons, List.prod_cons]; exact (continuous_liftShear r a L x).mul ih
  exact hgen (separatingLiftsList r ha x y)

/-! ### 4. Twisted representation `earthquakeRep` -/

private lemma smul_notMem_liftAxesSet {a : Orientable g 0} {x : ℍ} (hx : x ∉ liftAxesSet r a)
    (b : Orientable g 0) : r.val b • x ∉ liftAxesSet r a := by
  intro hmem; rw [← smul_liftAxesSet_eq r a b] at hmem
  obtain ⟨y, hy, heq⟩ := hmem; exact hx (((isometry_smul ℍ (r.val b)).injective heq) ▸ hy)

/-- Conjugating `r` by `k : PSL(2, ℝ)` preserves avoidance of `liftAxesSet`. -/
theorem smul_notMem_liftAxesSet_conj (k : PSL(2, ℝ)) {a : Orientable g 0} {x : ℍ}
    (hx : x ∉ liftAxesSet r a) :
    k • x ∉ liftAxesSet ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ a := by
  intro hmem
  obtain ⟨L, hax, hxL⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hmem
  have hax' : IsLiftAxis r a (k⁻¹ • L) := by
    have h1 := hax.conj k⁻¹; rwa [conj_conj_inv r k] at h1
  exact hx (mem_liftAxesSet_iff_exists_isLiftAxis.mpr
    ⟨k⁻¹ • L, hax', by simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := k⁻¹) hxL⟩)

/-- Twisted surface-group representation obtained by twisting `r.1` by `earthquakeCocycle` at
basepoint `x₀ ∉ liftAxesSet r a` and twist parameter `t : ℝ`. -/
def earthquakeRep {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) : Orientable g 0 →* PSL(2, ℝ) where
  toFun b := earthquakeCocycle r ha t x₀ (r.val b • x₀) * r.val b
  map_one' := by simp
  map_mul' b₁ b₂ := by
    have h1 := smul_notMem_liftAxesSet r hx₀ b₁
    have h12 := smul_notMem_liftAxesSet r hx₀ (b₁ * b₂)
    calc earthquakeCocycle r ha t x₀ (r.val (b₁ * b₂) • x₀) * r.val (b₁ * b₂)
        = (earthquakeCocycle r ha t x₀ (r.val b₁ • x₀) *
            earthquakeCocycle r ha t (r.val b₁ • x₀) (r.val (b₁ * b₂) • x₀)) *
            (r.val b₁ * r.val b₂) := by rw [earthquakeCocycle_mul r ha t hx₀ h1 h12, map_mul]
      _ = (earthquakeCocycle r ha t x₀ (r.val b₁ • x₀) *
            (r.val b₁ * earthquakeCocycle r ha t x₀ (r.val b₂ • x₀) * (r.val b₁)⁻¹)) *
            (r.val b₁ * r.val b₂) := by rw [earthquakeCocycle_smul, ← mul_smul, ← map_mul]
      _ = (earthquakeCocycle r ha t x₀ (r.val b₁ • x₀) * r.val b₁) *
            (earthquakeCocycle r ha t x₀ (r.val b₂ • x₀) * r.val b₂) := by group

/-- Evaluation formula for `earthquakeRep`. -/
@[simp]
theorem earthquakeRep_apply {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) (b : Orientable g 0) :
    earthquakeRep r ha hx₀ t b = earthquakeCocycle r ha t x₀ (r.val b • x₀) * r.val b := by rfl

/-- At `t = 0`, `earthquakeRep` recovers the original representation `r.1`. -/
@[simp]
theorem earthquakeRep_zero {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) : earthquakeRep r ha hx₀ 0 = r.val :=
  MonoidHom.ext fun b ↦ by simp

/-- For every `b`, `t ↦ earthquakeRep r ha hx₀ t b` is continuous. -/
theorem continuous_earthquakeRep_apply {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (b : Orientable g 0) :
    Continuous (fun t : ℝ ↦ earthquakeRep r ha hx₀ t b) :=
  (continuous_earthquakeCocycle r ha x₀ (r.val b • x₀)).mul continuous_const

/-- `earthquakeRep` agrees with `r.1` on the stabilizer of the basepoint's complementary region. -/
theorem earthquakeRep_eq_of_mem_regionStabilizer {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {b : Orientable g 0}
    (hb : r.val b ∈ regionStabilizer r (complementaryRegion r a x₀)) :
    earthquakeRep r ha hx₀ t b = r.val b := by
  have hmem : r.val b • x₀ ∈ complementaryRegion r a x₀ := by
    rw [← (mem_regionStabilizer_iff.mp hb).2]
    exact Set.smul_mem_smul_set (mem_complementaryRegion_self hx₀)
  rw [earthquakeRep_apply, earthquakeCocycle_eq_one_of_mem_complementaryRegion r ha t hmem, one_mul]

/-- Changing the basepoint conjugates `earthquakeRep` by `earthquakeCocycle r ha t x₀ x₁`. -/
theorem earthquakeRep_change_basepoint {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ x₁ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (hx₁ : x₁ ∉ liftAxesSet r a)
    (t : ℝ) (b : Orientable g 0) :
    earthquakeRep r ha hx₁ t b =
      (earthquakeCocycle r ha t x₀ x₁)⁻¹ * earthquakeRep r ha hx₀ t b *
        earthquakeCocycle r ha t x₀ x₁ := by
  have h0b := smul_notMem_liftAxesSet r hx₀ b
  have h1b := smul_notMem_liftAxesSet r hx₁ b
  rw [earthquakeRep_apply, earthquakeRep_apply, earthquakeCocycle_inv]
  calc earthquakeCocycle r ha t x₁ (r.val b • x₁) * r.val b
      = (earthquakeCocycle r ha t x₁ (r.val b • x₀) *
          earthquakeCocycle r ha t (r.val b • x₀) (r.val b • x₁)) * r.val b := by
        rw [earthquakeCocycle_mul r ha t hx₁ h0b h1b]
    _ = ((earthquakeCocycle r ha t x₁ x₀ * earthquakeCocycle r ha t x₀ (r.val b • x₀)) *
          (r.val b * earthquakeCocycle r ha t x₀ x₁ * (r.val b)⁻¹)) * r.val b := by
        rw [earthquakeCocycle_mul r ha t hx₁ hx₀ h0b, earthquakeCocycle_smul]
    _ = earthquakeCocycle r ha t x₁ x₀ *
          (earthquakeCocycle r ha t x₀ (r.val b • x₀) * r.val b) *
          earthquakeCocycle r ha t x₀ x₁ := by group

/-- Conjugating `r` by `k : PSL(2, ℝ)` conjugates `earthquakeRep` by `k`. -/
theorem earthquakeRep_conj (k : PSL(2, ℝ)) {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) (b : Orientable g 0) :
    earthquakeRep ⟨(MulAut.conj k).toMonoidHom.comp r.val, r.property.conj k⟩ ha
      (smul_notMem_liftAxesSet_conj r k hx₀) t b = k * earthquakeRep r ha hx₀ t b * k⁻¹ := by
  rw [earthquakeRep_apply, earthquakeRep_apply]
  have hsmul : ((MulAut.conj k).toMonoidHom.comp r.val) b • (k • x₀) = k • (r.val b • x₀) := by
    simp [MulAut.conj_apply, mul_smul]
  rw [hsmul, earthquakeCocycle_conj]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group

end SortedListAndCocycle

end PaperLib.Fuchsian.TeichmullerSpace
