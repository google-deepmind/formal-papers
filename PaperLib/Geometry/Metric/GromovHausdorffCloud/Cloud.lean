module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.MetricSpace.Length

/-!
# Gromov–Hausdorff Clouds, Bounded Cloud Geometry, and $\ell^1$-Stabilized Rays

This module develops universe-polymorphic Gromov–Hausdorff clouds modulo zero-distance equivalence,
the metric geometry, homothety contraction, contractibility, and basepoint geodesic-interior
obstruction of the bounded cloud, Mikhailov's $\ell^1$-stabilized geodesic rays
$\mathbb{R} \times_{\ell^1} (t X)$, and quantitative diameter-sensitivity and
$\ell^1$-versus-$\ell^2$ strip sharpness bounds.

## Main declarations

- `Metric.NonemptyMetricSpace`, `Metric.GHZeroClass`, `Metric.GHCloud`, `Metric.BoundedGHCloud`:
  zero-distance equivalence, cloud equivalence, and Gromov–Hausdorff clouds as metric spaces.
- `Metric.BoundedGHCloud.homothety`, `Metric.BoundedGHCloud.continuous_homothety`,
  `Metric.BoundedGHCloud.instContractibleSpace`,
  `Metric.BoundedGHCloud.isGeodesicSegment_homothety`,
  `Metric.BoundedGHCloud.not_isGeodesicSegment_basepoint_interior`: bounded-cloud diameter and
  ultrametric bounds, homothety contraction, and basepoint geodesic-interior impossibility.
- `Metric.RealL1Scaled`, `Metric.correspondenceEGHDist_prodL1_real_scaledMetric`,
  `Metric.correspondenceEGHDist_realL1Scaled`: exact distance formula along
  $\mathbb{R} \times_{\ell^1} (t X)$.
- `Metric.prodL2RealIccIsometryEquivWithLp`,
  `Metric.correspondenceEGHDist_prodL1_Icc_withLp_two_le_half`,
  `Metric.ofReal_three_sqrt_two_sub_four_div_two_le_correspondenceEGHDist_prodL1_Icc_withLp_two`,
  `Metric.correspondenceEGHDist_prodL1_Icc_withLp_two_pos`: `[0, 2]` diameter sensitivity and
  quantitative $\ell^1$-versus-$\ell^2$ strip bounds.

## Source correspondence

- `Metric.NonemptyMetricSpace`, `Metric.ghZeroSetoid`,
  `Metric.GHZeroClass`, `Metric.ghCloudRel`, `Metric.ghCloudRel_mk`, `Metric.ghCloudSetoid`,
  `Metric.GHCloud`, `Metric.GHCloud.mkOfFinite`, `Metric.GHCloud.basepoint`,
  `Metric.GHCloud.basepoint_def`, `Metric.BoundedGHCloud`
- `Metric.equivalence_ghCloudRel`,
  `Metric.GHCloud.correspondenceEGHDist_ne_top_of_lt_top`, `Metric.GHCloud.instMetricSpace`,
  `Metric.GHCloud.edist_mkOfFinite`, `Metric.GHCloud.dist_mkOfFinite`,
  `Metric.GHCloud.mkOfFinite_eq_iff`, `Metric.correspondenceEGHDist_punit_eq_ediam_div_two`,
  `Metric.correspondenceEGHDist_punit_lt_top_iff`, `Metric.correspondenceEGHDist_punit_eq`
- `Metric.ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist`,
  `Metric.correspondenceEGHDist_le_max_punit`, `Metric.max_correspondenceEGHDist_punit_eq`,
  `Metric.correspondenceEGHDist_scaledMetric_self`, `Metric.correspondenceEGHDist_scaledMetric`,
  `Metric.BoundedGHCloud.correspondenceEGHDist_scaled_lt_top`, `Metric.BoundedGHCloud.homothety`,
  `Metric.BoundedGHCloud.homothety_zero`, `Metric.BoundedGHCloud.homothety_one`,
  `Metric.BoundedGHCloud.dist_homothety_same_scale`, `Metric.BoundedGHCloud.dist_homothety_eq`,
  `Metric.BoundedGHCloud.dist_le_max_dist_basepoint`, `Metric.BoundedGHCloud.continuous_homothety`,
  `Metric.BoundedGHCloud.tendsto_homothety_zero`, `Metric.BoundedGHCloud.instContractibleSpace`,
  `Metric.BoundedGHCloud.isGeodesicSegment_homothety_of_scales`,
  `Metric.BoundedGHCloud.isGeodesicSegment_homothety`,
  `Metric.BoundedGHCloud.not_isGeodesicSegment_basepoint_interior`,
  `Metric.BoundedGHCloud.not_exists_isGeodesicSegment_basepoint_interior`
- `Metric.RealL1Scaled`,
  `Metric.correspondenceEGHDist_realL1Scaled_prodL1`, `Metric.realL1ScaledZeroIsometryEquiv`,
  `Metric.nonempty_realL1Scaled_zero_isometryEquiv`, `Metric.realL1ScaledIsometryEquiv`,
  `Metric.correspondenceEGHDist_prodL1_real_scaledMetric`,
  `Metric.correspondenceEGHDist_realL1Scaled`
-
  `Metric.correspondenceEGHDist_realL1Scaled_Icc_zero_two`,
  `Metric.correspondenceEGHDist_realL1Scaled_Icc_zero_two_ne_half`,
  `Metric.prodL2RealIccIsometryEquivWithLp`,
  `Metric.correspondenceEGHDist_prodL1_Icc_withLp_two_le_half`,
  `Metric.ofReal_three_sqrt_two_sub_four_div_two_le_correspondenceEGHDist_prodL1_Icc_withLp_two`,
  `Metric.correspondenceEGHDist_prodL1_Icc_withLp_two_pos`,
  `Metric.correspondenceEGHDist_prodL1_prodL2_Icc_bounds`

## References

* Ivan N. Mikhailov, *Geodesic in the Gromov-Hausdorff class for which the real line is an
  interior point*, arXiv:2510.22707 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Topology

universe u w

namespace Metric

/-! ### Gromov–Hausdorff Clouds and the Bounded Cloud -/

/-- Bundled nonempty metric space in universe `u`. -/
structure NonemptyMetricSpace : Type (u + 1) where
  /-- Underlying carrier type in `Type u`. -/
  Carrier : Type u
  /-- Metric space structure on `Carrier`. -/
  [instMetric : MetricSpace Carrier]
  /-- Nonemptiness witness for `Carrier`. -/
  [instNonempty : Nonempty Carrier]

attribute [instance] NonemptyMetricSpace.instMetric NonemptyMetricSpace.instNonempty

/-- Setoid on `NonemptyMetricSpace.{u}` identifying spaces at zero Gromov–Hausdorff distance. -/
def ghZeroSetoid : Setoid NonemptyMetricSpace.{u} where
  r X Y := correspondenceEGHDist X.Carrier Y.Carrier = 0
  iseqv := ⟨fun X ↦ correspondenceEGHDist_self X.Carrier,
    fun h ↦ by rwa [correspondenceEGHDist_comm], @fun X Y Z h₁ h₂ ↦ le_antisymm
      ((correspondenceEGHDist_triangle X.Carrier Y.Carrier Z.Carrier).trans (by simp [h₁, h₂]))
      bot_le⟩

/-- Quotient of nonempty metric spaces in universe `u` modulo zero Gromov–Hausdorff distance. -/
def GHZeroClass : Type (u + 1) := Quotient ghZeroSetoid.{u}

/-- `GHZeroClass` is inhabited by the class of `ULift PUnit`. -/
instance instInhabitedGHZeroClass : Inhabited GHZeroClass.{u} :=
  ⟨Quotient.mk ghZeroSetoid.{u} ⟨ULift.{u} PUnit⟩⟩

/-- Cloud equivalence relation on `GHZeroClass.{u}` given by finite Gromov–Hausdorff distance. -/
def ghCloudRel : GHZeroClass.{u} → GHZeroClass.{u} → Prop :=
  Quotient.lift₂ (fun X Y : NonemptyMetricSpace.{u} ↦ correspondenceEGHDist X.Carrier Y.Carrier < ⊤)
    fun _ _ _ _ hX hY ↦ propext <| by
      rw [correspondenceEGHDist_eq_of_zero_left hX, correspondenceEGHDist_eq_of_zero_right hY]

@[simp, grind =] theorem ghCloudRel_mk (X Y : NonemptyMetricSpace.{u}) :
    ghCloudRel (Quotient.mk ghZeroSetoid.{u} X) (Quotient.mk ghZeroSetoid.{u} Y) ↔
      correspondenceEGHDist X.Carrier Y.Carrier < ⊤ := Iff.rfl

/-- `ghCloudRel` is an equivalence relation on `GHZeroClass.{u}`. -/
theorem equivalence_ghCloudRel : Equivalence ghCloudRel.{u} :=
  ⟨Quotient.ind fun _ ↦ by simp,
   @fun A B ↦ Quotient.inductionOn₂ A B fun _ _ h ↦ by
     rwa [ghCloudRel_mk, correspondenceEGHDist_comm],
   @fun A B C ↦ Quotient.inductionOn₃ A B C fun X Y Z hXY hYZ ↦
     (correspondenceEGHDist_triangle X.Carrier Y.Carrier Z.Carrier).trans_lt
       (ENNReal.add_lt_top.mpr ⟨hXY, hYZ⟩)⟩

/-- Setoid on finite-distance representatives over `X₀`, identifying zero-distance spaces. -/
def ghCloudSetoid (X₀ : Type u) [MetricSpace X₀] :
    Setoid {M : NonemptyMetricSpace.{u} // correspondenceEGHDist M.Carrier X₀ < ⊤} where
  r M₁ M₂ := correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier = 0
  iseqv := ⟨fun M ↦ correspondenceEGHDist_self M.val.Carrier,
    fun h ↦ by rwa [correspondenceEGHDist_comm], @fun M₁ M₂ M₃ h₁ h₂ ↦ le_antisymm
      ((correspondenceEGHDist_triangle M₁.val.Carrier M₂.val.Carrier M₃.val.Carrier).trans
        (by simp [h₁, h₂])) bot_le⟩

/-- Gromov–Hausdorff cloud $[X_0]$ in universe `u`: nonempty metric spaces in `Type u` at finite
Gromov–Hausdorff distance from `X₀`, modulo zero Gromov–Hausdorff distance. -/
def GHCloud (X₀ : Type u) [MetricSpace X₀] : Type (u + 1) := Quotient (ghCloudSetoid X₀)

namespace GHCloud

/-- Two spaces at finite Gromov–Hausdorff distance from `X₀` lie at finite distance from each
other. -/
theorem correspondenceEGHDist_ne_top_of_lt_top {X₀ M₁ M₂ : Type*} [PseudoMetricSpace X₀]
    [PseudoMetricSpace M₁] [PseudoMetricSpace M₂] (h₁ : correspondenceEGHDist M₁ X₀ < ⊤)
    (h₂ : correspondenceEGHDist M₂ X₀ < ⊤) : correspondenceEGHDist M₁ M₂ ≠ ⊤ := by
  have h₂' : correspondenceEGHDist X₀ M₂ < ⊤ := by rwa [correspondenceEGHDist_comm]
  exact ((correspondenceEGHDist_triangle M₁ X₀ M₂).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂'⟩)).ne

section GeneralCloud
variable {X₀ : Type u} [MetricSpace X₀]

/-- Metric space structure on `GHCloud X₀` induced by `correspondenceEGHDist`. -/
instance instMetricSpace : MetricSpace (GHCloud X₀) where
  edist := Quotient.lift₂ (s₁ := ghCloudSetoid X₀) (s₂ := ghCloudSetoid X₀)
    (fun M₁ M₂ ↦ correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier) fun _ _ _ _ h₁ h₂ ↦ by
      rw [correspondenceEGHDist_eq_of_zero_left h₁, correspondenceEGHDist_eq_of_zero_right h₂]
  dist := Quotient.lift₂ (s₁ := ghCloudSetoid X₀) (s₂ := ghCloudSetoid X₀)
    (fun M₁ M₂ ↦ (correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier).toReal) fun _ _ _ _ h₁ h₂ ↦
        by
      rw [correspondenceEGHDist_eq_of_zero_left h₁, correspondenceEGHDist_eq_of_zero_right h₂]
  dist_self := Quotient.ind fun M ↦ by
    change (correspondenceEGHDist M.val.Carrier M.val.Carrier).toReal = 0; simp
  dist_comm := Quotient.ind₂ fun M₁ M₂ ↦ by
    change (correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier).toReal =
      (correspondenceEGHDist M₂.val.Carrier M₁.val.Carrier).toReal
    rw [correspondenceEGHDist_comm]
  dist_triangle A B C := Quotient.inductionOn₃ A B C fun M₁ M₂ M₃ ↦ by
    change (correspondenceEGHDist M₁.val.Carrier M₃.val.Carrier).toReal ≤
      (correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier).toReal +
        (correspondenceEGHDist M₂.val.Carrier M₃.val.Carrier).toReal
    have h12 := correspondenceEGHDist_ne_top_of_lt_top M₁.property M₂.property
    have h23 := correspondenceEGHDist_ne_top_of_lt_top M₂.property M₃.property
    rw [← ENNReal.toReal_add h12 h23]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩)
      (correspondenceEGHDist_triangle _ _ _)
  edist_dist := Quotient.ind₂ fun M₁ M₂ ↦
    (ENNReal.ofReal_toReal (correspondenceEGHDist_ne_top_of_lt_top M₁.property M₂.property)).symm
  eq_of_dist_eq_zero := @fun A B ↦ Quotient.inductionOn₂ A B fun M₁ M₂ h ↦
    Quotient.sound (s := ghCloudSetoid X₀) (((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right
      (correspondenceEGHDist_ne_top_of_lt_top M₁.property M₂.property))

/-- Construct an element of `GHCloud X₀` from `M` at finite Gromov–Hausdorff distance from `X₀`. -/
def mkOfFinite (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M X₀ < ⊤) : GHCloud X₀ :=
  Quotient.mk (ghCloudSetoid X₀) ⟨⟨M⟩, hM⟩

/-- Canonical basepoint $[X_0] \in \mathrm{GHCloud}(X_0)$. -/
def basepoint [Nonempty X₀] : GHCloud X₀ := mkOfFinite X₀ (by simp)

/-- Equational unfolding of `Metric.GHCloud.basepoint`. -/
theorem basepoint_def [Nonempty X₀] : (basepoint : GHCloud X₀) = mkOfFinite X₀ (by simp) := rfl

/-- `GHCloud X₀` is inhabited by `GHCloud.basepoint` when `X₀` is nonempty. -/
instance instInhabited [Nonempty X₀] : Inhabited (GHCloud X₀) := ⟨basepoint⟩

section MkAPI
variable {M₁ M₂ : Type u} [MetricSpace M₁] [Nonempty M₁] [MetricSpace M₂] [Nonempty M₂]

/-- Extended distance between cloud elements constructed via `GHCloud.mkOfFinite`. -/
@[simp, grind =] theorem edist_mkOfFinite (h₁ : correspondenceEGHDist M₁ X₀ < ⊤)
    (h₂ : correspondenceEGHDist M₂ X₀ < ⊤) :
    edist (mkOfFinite M₁ h₁) (mkOfFinite M₂ h₂) = correspondenceEGHDist M₁ M₂ := rfl

/-- Distance between cloud elements constructed via `GHCloud.mkOfFinite`. -/
@[simp, grind =] theorem dist_mkOfFinite (h₁ : correspondenceEGHDist M₁ X₀ < ⊤)
    (h₂ : correspondenceEGHDist M₂ X₀ < ⊤) :
    dist (mkOfFinite M₁ h₁) (mkOfFinite M₂ h₂) = (correspondenceEGHDist M₁ M₂).toReal := rfl

/-- Equality criterion for cloud elements constructed via `GHCloud.mkOfFinite`. -/
@[simp, grind =] theorem mkOfFinite_eq_iff (h₁ : correspondenceEGHDist M₁ X₀ < ⊤)
    (h₂ : correspondenceEGHDist M₂ X₀ < ⊤) :
    mkOfFinite M₁ h₁ = mkOfFinite M₂ h₂ ↔ correspondenceEGHDist M₁ M₂ = 0 :=
  Quotient.eq (r := ghCloudSetoid X₀)
end MkAPI
end GeneralCloud
end GHCloud

/-- The Gromov–Hausdorff cloud $[\Delta_1]$ of nonempty bounded metric spaces in universe `u`. -/
abbrev BoundedGHCloud : Type (u + 1) := GHCloud.{u} (ULift.{u} PUnit)

section BoundedCloudGeometry

/-- The extended Gromov–Hausdorff distance from any nonempty pseudometric space `X` to `PUnit`
equals half the extended diameter of `X`. -/
theorem correspondenceEGHDist_punit_eq_ediam_div_two (X : Type*) [PseudoMetricSpace X]
    [Nonempty X] : correspondenceEGHDist X PUnit = ediam (Set.univ : Set X) / 2 := by
  rw [correspondenceEGHDist_def]; congr 1
  have huniv : IsCorrespondence (Set.univ : Set (X × PUnit)) :=
    ⟨fun _ ↦ ⟨PUnit.unit, trivial⟩, fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩
  have huniq : ∀ R : Set (X × PUnit), IsCorrespondence R → R = Set.univ := fun R hR ↦ by
    ext ⟨x, u⟩; obtain ⟨v, hv⟩ := hR.1 x; simpa [Subsingleton.elim v u] using hv
  have hed : edistortion (Set.univ : Set (X × PUnit)) = ediam (Set.univ : Set X) :=
    le_antisymm (edistortion_le_iff.mpr fun ⟨x, _⟩ _ ⟨x', _⟩ _ ↦ by
      rw [edist_dist, Real.dist_eq, show dist (_ : PUnit) _ = 0 from rfl, sub_zero,
        abs_of_nonneg dist_nonneg, ← edist_dist]
      exact edist_le_ediam_of_mem trivial trivial)
      (ediam_le fun x _ x' _ ↦ by
        simpa [edist_dist, Real.dist_eq, abs_of_nonneg dist_nonneg] using
          edist_dist_le_edistortion (R := (Set.univ : Set (X × PUnit)))
            (p := (x, PUnit.unit)) (q := (x', PUnit.unit)) trivial trivial)
  exact le_antisymm (iInf₂_le_of_le Set.univ huniv hed.le)
    (le_iInf₂ fun R hR ↦ by rw [huniq R hR, hed])

@[simp] theorem correspondenceEGHDist_ulift_right (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] : correspondenceEGHDist X (ULift.{w} Y) = correspondenceEGHDist X Y :=
  correspondenceEGHDist_isometryEquiv_right
    ⟨⟨ULift.down, ULift.up, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩

/-- A nonempty pseudometric space has finite Gromov–Hausdorff distance to `PUnit` iff bounded. -/
theorem correspondenceEGHDist_punit_lt_top_iff {X : Type*} [PseudoMetricSpace X] [Nonempty X] :
    correspondenceEGHDist X PUnit < ⊤ ↔ BoundedSpace X := by
  rw [correspondenceEGHDist_punit_eq_ediam_div_two, lt_top_iff_ne_top, Ne, ENNReal.div_eq_top_iff,
    ← Bornology.isBounded_univ, isBounded_iff_ediam_ne_top]
  exact ⟨fun h hc ↦ h (Or.inr ⟨hc, ENNReal.ofNat_ne_top⟩),
    fun h hc ↦ hc.elim (fun h1 ↦ two_ne_zero h1.2) (fun h2 ↦ h h2.1)⟩

/-- The Gromov–Hausdorff distance from a nonempty bounded `X` to `PUnit` equals half its diameter.
-/
theorem correspondenceEGHDist_punit_eq {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    [BoundedSpace X] :
    correspondenceEGHDist X PUnit = ENNReal.ofReal (diam (Set.univ : Set X) / 2) := by
  rw [correspondenceEGHDist_punit_eq_ediam_div_two, diam, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_toReal (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ),
    ENNReal.ofReal_ofNat]

private lemma diam_le_diam_add_distortion {X Y : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [PseudoMetricSpace Y] [BoundedSpace Y] {R : Set (X × Y)} (hR : ∀ x, ∃ y, (x, y) ∈ R) :
    diam (Set.univ : Set X) ≤ diam (Set.univ : Set Y) + distortion R := by
  have hDY : 0 ≤ diam (Set.univ : Set Y) := diam_nonneg; have hdis := distortion_nonneg R
  refine diam_le_of_forall_dist_le (by positivity) fun x _ x' _ ↦ ?_
  obtain ⟨y, hxy⟩ := hR x; obtain ⟨y', hxy'⟩ := hR x'
  linarith [abs_le.mp (abs_dist_sub_le_distortion (edistortion_ne_top_of_boundedSpace R) hxy hxy'),
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ y) (Set.mem_univ y')]

/-- Diameter difference lower bound on `correspondenceEGHDist` between bounded spaces. -/
theorem ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist {X Y : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y] :
    ENNReal.ofReal (|diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2) ≤
      correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  gcongr; refine le_iInf₂ fun R hR ↦ ?_
  rw [← ofReal_distortion (edistortion_ne_top_of_boundedSpace R)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
    ⟨by linarith [diam_le_diam_add_distortion hR.1],
     by linarith [distortion_inv R ▸ diam_le_diam_add_distortion hR.inv.1]⟩)

/-- Ultrametric upper bound relative to `PUnit` on nonempty pseudometric spaces. -/
theorem correspondenceEGHDist_le_max_punit {X Y : Type*} [PseudoMetricSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [Nonempty Y] :
    correspondenceEGHDist X Y ≤ max (correspondenceEGHDist X PUnit)
      (correspondenceEGHDist Y PUnit) := by
  rw [correspondenceEGHDist_punit_eq_ediam_div_two, correspondenceEGHDist_punit_eq_ediam_div_two,
    correspondenceEGHDist_def, ← Monotone.map_max fun _ _ h ↦ ENNReal.div_le_div_right h 2]
  gcongr
  refine iInf₂_le_of_le Set.univ
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩, fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩
    (edistortion_le_iff.mpr fun ⟨x, y⟩ _ ⟨x', y'⟩ _ ↦ ?_)
  have habs : |dist x x' - dist y y'| ≤ max (dist x x') (dist y y') := abs_sub_le_iff.mpr
    ⟨by linarith [dist_nonneg (x := y) (y := y'), le_max_left (dist x x') (dist y y')],
     by linarith [dist_nonneg (x := x) (y := x'), le_max_right (dist x x') (dist y y')]⟩
  calc
    edist (dist x x') (dist y y') ≤ ENNReal.ofReal (max (dist x x') (dist y y')) := by
      rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal habs
    _ = max (edist x x') (edist y y') := by
      rw [Monotone.map_max fun _ _ h ↦ ENNReal.ofReal_le_ofReal h, edist_dist, edist_dist]
    _ ≤ max (ediam (Set.univ : Set X)) (ediam (Set.univ : Set Y)) :=
      max_le_max (edist_le_ediam_of_mem trivial trivial) (edist_le_ediam_of_mem trivial trivial)

/-- Explicit formula for the ultrametric upper bound in terms of the maximum diameter. -/
theorem max_correspondenceEGHDist_punit_eq {X Y : Type*} [PseudoMetricSpace X] [Nonempty X]
    [BoundedSpace X] [PseudoMetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    max (correspondenceEGHDist X PUnit) (correspondenceEGHDist Y PUnit) =
      ENNReal.ofReal (max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) / 2) := by
  rw [correspondenceEGHDist_punit_eq, correspondenceEGHDist_punit_eq,
    ← Monotone.map_max fun _ _ h ↦ ENNReal.ofReal_le_ofReal h,
    ← Monotone.map_max fun _ _ h ↦ div_le_div_of_nonneg_right h zero_le_two]

/-- Exact Gromov–Hausdorff distance between rescalings $a X$ and $b X$ of a bounded space. -/
theorem correspondenceEGHDist_scaledMetric_self {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] (a b : ℝ≥0) :
    correspondenceEGHDist (ScaledMetric a X) (ScaledMetric b X) =
      ENNReal.ofReal (|(a : ℝ) - (b : ℝ)| * diam (Set.univ : Set X) / 2) := by
  refine le_antisymm ?_ ?_
  · rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    gcongr
    refine iInf₂_le_of_le {p | p.1.val = p.2.val}
      ⟨fun x ↦ ⟨⟨x.val⟩, rfl⟩, fun y ↦ ⟨⟨y.val⟩, rfl⟩⟩ (edistortion_le_iff.mpr ?_)
    rintro ⟨⟨x₁⟩, ⟨y₁⟩⟩ (h₁ : x₁ = y₁) ⟨⟨x₂⟩, ⟨y₂⟩⟩ (h₂ : x₂ = y₂); subst h₁ h₂
    rw [edist_dist, Real.dist_eq, ScaledMetric.dist_mk, ScaledMetric.dist_mk, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial) (abs_nonneg _))
  · simpa only [ScaledMetric.diam_univ, ← sub_mul, abs_mul,
      abs_of_nonneg (diam_nonneg (s := (Set.univ : Set X)))] using
      ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist (X := ScaledMetric a X)
        (Y := ScaledMetric b X)

private lemma correspondenceEGHDist_scaledMetric_le {X Y : Type*} [PseudoMetricSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y] (a : ℝ≥0) :
    correspondenceEGHDist (ScaledMetric a X) (ScaledMetric a Y) ≤
      (a : ℝ≥0∞) * correspondenceEGHDist X Y := by
  rcases eq_or_ne a 0 with rfl | _
  · simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, correspondenceEGHDist_def]
    have hed : edistortion (Set.univ : Set (ScaledMetric 0 X × ScaledMetric 0 Y)) ≤ 0 :=
      edistortion_le_iff.mpr fun ⟨_, _⟩ _ ⟨_, _⟩ _ ↦ by simp
    have hle : (⨅ (R : Set (ScaledMetric 0 X × ScaledMetric 0 Y)) (_ : IsCorrespondence R),
        edistortion R) ≤ 0 := iInf₂_le_of_le Set.univ
      ⟨fun _ ↦ ⟨Classical.arbitrary _, trivial⟩, fun _ ↦ ⟨Classical.arbitrary _, trivial⟩⟩ hed
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.zero_div]
  · rw [correspondenceEGHDist_def, correspondenceEGHDist_def,
      show (a : ℝ≥0∞) * ((⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2) =
        ((a : ℝ≥0∞) * ⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2 by
        simp only [div_eq_mul_inv, mul_assoc]]
    gcongr
    let _ : Nonempty {R : Set (X × Y) // IsCorrespondence R} :=
      ⟨⟨Set.univ, ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩,
        fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩⟩⟩
    have hrw : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) =
        ⨅ R : {R : Set (X × Y) // IsCorrespondence R}, edistortion R.val :=
      le_antisymm (le_iInf fun R ↦ iInf₂_le R.val R.property)
        (le_iInf₂ fun R hR ↦ iInf_le (fun S : {R // IsCorrespondence R} ↦ edistortion S.val)
          ⟨R, hR⟩)
    rw [hrw, ENNReal.mul_iInf (by simp)]
    refine le_iInf fun R ↦ iInf₂_le_of_le {p | (p.1.val, p.2.val) ∈ R.val}
      ⟨fun x ↦ let ⟨y, hy⟩ := R.property.1 x.val; ⟨⟨y⟩, hy⟩,
       fun y ↦ let ⟨x, hx⟩ := R.property.2 y.val; ⟨⟨x⟩, hx⟩⟩ (edistortion_le_iff.mpr ?_)
    rintro ⟨⟨x⟩, ⟨y⟩⟩ hp ⟨⟨x'⟩, ⟨y'⟩⟩ hq
    rw [edist_dist, Real.dist_eq, ScaledMetric.dist_mk, ScaledMetric.dist_mk, ← mul_sub, abs_mul,
      abs_of_nonneg a.coe_nonneg, ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← Real.dist_eq, ← edist_dist]
    exact mul_le_mul_of_nonneg_left
      (edist_dist_le_edistortion (p := (x, y)) (q := (x', y')) hp hq) bot_le

private def scaledMetricInvMulIsometryEquiv {a : ℝ≥0} (ha : a ≠ 0) (Z : Type*)
    [PseudoMetricSpace Z] : ScaledMetric a⁻¹ (ScaledMetric a Z) ≃ᵢ Z :=
  ⟨⟨fun z ↦ z.val.val, fun z ↦ ⟨⟨z⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Isometry.of_dist_eq fun x y ↦ by
      rw [ScaledMetric.dist_eq, ScaledMetric.dist_eq, ← mul_assoc, NNReal.coe_inv,
        inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr ha), one_mul]⟩

/-- Positive-homogeneity scaling law $\mathrm{ed}_{\mathrm{GH}}(a X, a Y) =
a \cdot \mathrm{ed}_{\mathrm{GH}}(X, Y)$ on nonempty pseudometric spaces. -/
theorem correspondenceEGHDist_scaledMetric {X Y : Type*} [PseudoMetricSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [Nonempty Y] (a : ℝ≥0) :
    correspondenceEGHDist (ScaledMetric a X) (ScaledMetric a Y) =
      (a : ℝ≥0∞) * correspondenceEGHDist X Y := by
  refine le_antisymm (correspondenceEGHDist_scaledMetric_le a) ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  calc
    (a : ℝ≥0∞) * correspondenceEGHDist X Y
      = (a : ℝ≥0∞) * correspondenceEGHDist (ScaledMetric a⁻¹ (ScaledMetric a X))
          (ScaledMetric a⁻¹ (ScaledMetric a Y)) := by
        rw [correspondenceEGHDist_isometryEquiv_left (scaledMetricInvMulIsometryEquiv ha X),
          correspondenceEGHDist_isometryEquiv_right (scaledMetricInvMulIsometryEquiv ha Y)]
    _ ≤ (a : ℝ≥0∞) * ((a⁻¹ : ℝ≥0) * correspondenceEGHDist (ScaledMetric a X) (ScaledMetric a Y)) :=
        mul_le_mul_of_nonneg_left (correspondenceEGHDist_scaledMetric_le a⁻¹) bot_le
    _ = correspondenceEGHDist (ScaledMetric a X) (ScaledMetric a Y) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ ha, ENNReal.coe_one, one_mul]

end BoundedCloudGeometry

namespace BoundedGHCloud

private lemma boundedSpace_of_rep
    (M : {M : NonemptyMetricSpace.{u} // correspondenceEGHDist M.Carrier (ULift.{u} PUnit) < ⊤}) :
    BoundedSpace M.val.Carrier := by
  have h := M.property
  rwa [correspondenceEGHDist_ulift_right, correspondenceEGHDist_punit_lt_top_iff] at h

/-- Rescaling a metric space at finite Gromov–Hausdorff distance from `PUnit` preserves finiteness
of its Gromov–Hausdorff distance to `ULift PUnit`. -/
theorem correspondenceEGHDist_scaled_lt_top (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M (ULift.{u} PUnit) < ⊤) (a : ℝ≥0) :
    correspondenceEGHDist (SeparationQuotient (ScaledMetric a M)) (ULift.{u} PUnit) < ⊤ := by
  let _ : BoundedSpace M := boundedSpace_of_rep ⟨⟨M⟩, hM⟩
  rw [correspondenceEGHDist_ulift_right, correspondenceEGHDist_punit_lt_top_iff]
  infer_instance

/-- Homothety action $\Phi([M], a) = [a M]$ on `BoundedGHCloud.{u}` via `SeparationQuotient`. -/
def homothety (p : BoundedGHCloud.{u} × ℝ≥0) : BoundedGHCloud.{u} :=
  Quotient.liftOn p.1
    (fun M ↦ GHCloud.mkOfFinite (SeparationQuotient (ScaledMetric p.2 M.val.Carrier))
      (correspondenceEGHDist_scaled_lt_top M.val.Carrier M.property p.2))
    fun M₁ M₂ (hM : correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier = 0) ↦ by
      rw [GHCloud.mkOfFinite_eq_iff,
        correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_separationQuotient _),
        correspondenceEGHDist_eq_of_zero_right (correspondenceEGHDist_separationQuotient _),
        correspondenceEGHDist_scaledMetric, hM, mul_zero]

@[simp] theorem homothety_mkOfFinite {M : Type u} [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M (ULift.{u} PUnit) < ⊤) (a : ℝ≥0) :
    homothety (GHCloud.mkOfFinite M hM, a) =
      GHCloud.mkOfFinite (SeparationQuotient (ScaledMetric a M))
        (correspondenceEGHDist_scaled_lt_top M hM a) := rfl

private lemma edist_homothety_mk {M₁ M₂ : Type u} [MetricSpace M₁] [Nonempty M₁] [MetricSpace M₂]
    [Nonempty M₂] (h₁ : correspondenceEGHDist M₁ (ULift.{u} PUnit) < ⊤)
    (h₂ : correspondenceEGHDist M₂ (ULift.{u} PUnit) < ⊤) (a b : ℝ≥0) :
    edist (homothety (GHCloud.mkOfFinite M₁ h₁, a)) (homothety (GHCloud.mkOfFinite M₂ h₂, b)) =
      correspondenceEGHDist (ScaledMetric a M₁) (ScaledMetric b M₂) := by
  rw [homothety_mkOfFinite, homothety_mkOfFinite, GHCloud.edist_mkOfFinite,
    correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_separationQuotient _),
    correspondenceEGHDist_eq_of_zero_right (correspondenceEGHDist_separationQuotient _)]

/-- At scale $0$, `BoundedGHCloud.homothety` sends every bounded space class to `basepoint`. -/
@[simp] theorem homothety_zero (A : BoundedGHCloud.{u}) : homothety (A, 0) = GHCloud.basepoint := by
  refine Quotient.inductionOn A fun M ↦ ?_
  let _ : BoundedSpace M.val.Carrier := boundedSpace_of_rep M
  rw [GHCloud.basepoint_def]; change homothety (GHCloud.mkOfFinite M.val.Carrier M.property, 0) = _
  rw [homothety_mkOfFinite, GHCloud.mkOfFinite_eq_iff, correspondenceEGHDist_ulift_right,
    correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_separationQuotient _),
    correspondenceEGHDist_punit_eq, ScaledMetric.diam_univ]; simp

/-- At scale $1$, `BoundedGHCloud.homothety` is the identity on `BoundedGHCloud.{u}`. -/
@[simp] theorem homothety_one (A : BoundedGHCloud.{u}) : homothety (A, 1) = A :=
  Quotient.inductionOn A fun M ↦ by
    change homothety (GHCloud.mkOfFinite M.val.Carrier M.property, 1) =
        GHCloud.mkOfFinite M.val.Carrier M.property
    rw [homothety_mkOfFinite, GHCloud.mkOfFinite_eq_iff,
      correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_separationQuotient _)]
    exact correspondenceEGHDist_eq_zero_of_isometryEquiv
      ⟨⟨ScaledMetric.val, ScaledMetric.ofVal 1, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Isometry.of_dist_eq fun _ _ ↦ by simp⟩

/-- Positive homogeneity of `BoundedGHCloud.homothety` at a fixed scale $a \in \mathbb{R}_{\ge 0}$.
-/
theorem dist_homothety_same_scale (A B : BoundedGHCloud.{u}) (a : ℝ≥0) :
    dist (homothety (A, a)) (homothety (B, a)) = (a : ℝ) * dist A B :=
  Quotient.inductionOn₂ A B fun M₁ M₂ ↦ by
    change (edist (homothety (GHCloud.mkOfFinite M₁.val.Carrier M₁.property, a))
        (homothety (GHCloud.mkOfFinite M₂.val.Carrier M₂.property, a))).toReal =
      (a : ℝ) * (correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier).toReal
    rw [edist_homothety_mk, correspondenceEGHDist_scaledMetric, ENNReal.toReal_mul,
      ENNReal.coe_toReal]

/-- Geodesic ray distance law on `BoundedGHCloud.{u}`:
$\mathrm{dist}(\Phi(A, a), \Phi(A, b)) = |a - b| \cdot \mathrm{dist}(A, [\Delta_1])$. -/
theorem dist_homothety_eq (A : BoundedGHCloud.{u}) (a b : ℝ≥0) :
    dist (homothety (A, a)) (homothety (A, b)) =
      |(a : ℝ) - (b : ℝ)| * dist A GHCloud.basepoint := by
  refine Quotient.inductionOn A fun M ↦ ?_
  let _ : BoundedSpace M.val.Carrier := boundedSpace_of_rep M
  have hDM : 0 ≤ diam (Set.univ : Set M.val.Carrier) := diam_nonneg
  rw [dist_edist, GHCloud.basepoint_def]
  change (edist (homothety (GHCloud.mkOfFinite M.val.Carrier M.property, a))
      (homothety (GHCloud.mkOfFinite M.val.Carrier M.property, b))).toReal =
    |(a : ℝ) - (b : ℝ)| * (correspondenceEGHDist M.val.Carrier (ULift.{u} PUnit)).toReal
  rw [edist_homothety_mk, correspondenceEGHDist_scaledMetric_self,
    correspondenceEGHDist_ulift_right, correspondenceEGHDist_punit_eq,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Ultrametric inequality on `BoundedGHCloud.{u}` relative to `GHCloud.basepoint`. -/
theorem dist_le_max_dist_basepoint (A B : BoundedGHCloud.{u}) :
    dist A B ≤ max (dist A GHCloud.basepoint) (dist B GHCloud.basepoint) := by
  refine Quotient.inductionOn₂ A B fun M₁ M₂ ↦ ?_
  let _ : BoundedSpace M₁.val.Carrier := boundedSpace_of_rep M₁
  let _ : BoundedSpace M₂.val.Carrier := boundedSpace_of_rep M₂
  rw [GHCloud.basepoint_def]
  change (correspondenceEGHDist M₁.val.Carrier M₂.val.Carrier).toReal ≤
    max (correspondenceEGHDist M₁.val.Carrier (ULift.{u} PUnit)).toReal
      (correspondenceEGHDist M₂.val.Carrier (ULift.{u} PUnit)).toReal
  rw [correspondenceEGHDist_ulift_right, correspondenceEGHDist_ulift_right]
  have h1 : correspondenceEGHDist M₁.val.Carrier PUnit.{u + 1} ≠ ⊤ :=
    correspondenceEGHDist_punit_eq (X := M₁.val.Carrier) ▸ ENNReal.ofReal_ne_top
  have h2 : correspondenceEGHDist M₂.val.Carrier PUnit.{u + 1} ≠ ⊤ :=
    correspondenceEGHDist_punit_eq (X := M₂.val.Carrier) ▸ ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (max_lt_iff.mpr ⟨h1.lt_top, h2.lt_top⟩).ne
    correspondenceEGHDist_le_max_punit).trans_eq ?_
  rcases le_total (correspondenceEGHDist M₁.val.Carrier PUnit.{u + 1})
    (correspondenceEGHDist M₂.val.Carrier PUnit.{u + 1}) with h | h
  · rw [max_eq_right h, max_eq_right (ENNReal.toReal_mono h2 h)]
  · rw [max_eq_left h, max_eq_left (ENNReal.toReal_mono h1 h)]

/-- Joint continuity of `BoundedGHCloud.homothety`. -/
theorem continuous_homothety : Continuous (homothety : BoundedGHCloud.{u} × ℝ≥0 → _) := by
  rw [Metric.continuous_iff]; rintro ⟨A₀, a₀⟩ ε hε
  let K : ℝ := (a₀ : ℝ) + 1 + dist A₀ GHCloud.basepoint + 1
  have hK : 0 < K := by
    have := a₀.coe_nonneg; have : 0 ≤ dist A₀ GHCloud.basepoint := dist_nonneg; positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun ⟨A, a⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist; obtain ⟨hA, ha⟩ := hdist
  have ha_real : |(a : ℝ) - (a₀ : ℝ)| < min 1 (ε / K) := by simpa [NNReal.dist_eq] using ha
  have ha_ub : (a : ℝ) ≤ (a₀ : ℝ) + 1 := by linarith [(abs_lt.mp ha_real).2, min_le_left 1 (ε / K)]
  have hpos : 0 < min 1 (ε / K) := lt_min zero_lt_one (div_pos hε hK)
  calc
    dist (homothety (A, a)) (homothety (A₀, a₀))
      ≤ (a : ℝ) * dist A A₀ + |(a : ℝ) - (a₀ : ℝ)| * dist A₀ GHCloud.basepoint := by
        simpa only [dist_homothety_same_scale, dist_homothety_eq] using
          dist_triangle (homothety (A, a)) (homothety (A₀, a)) (homothety (A₀, a₀))
    _ ≤ ((a₀ : ℝ) + 1) * min 1 (ε / K) + min 1 (ε / K) * dist A₀ GHCloud.basepoint :=
        add_le_add (mul_le_mul ha_ub hA.le dist_nonneg (by positivity [a₀.coe_nonneg]))
          (mul_le_mul_of_nonneg_right ha_real.le dist_nonneg)
    _ < min 1 (ε / K) * K := by dsimp only [K]; nlinarith
    _ ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans_eq
        (div_mul_cancel₀ ε hK.ne')

/-- As $a \to 0$, `BoundedGHCloud.homothety (A, a)` tends to `GHCloud.basepoint`. -/
theorem tendsto_homothety_zero (A : BoundedGHCloud.{u}) :
    Filter.Tendsto (fun a : ℝ≥0 ↦ homothety (A, a)) (𝓝 0) (𝓝 GHCloud.basepoint) := by
  simpa only [Function.comp_def, homothety_zero] using
    (continuous_homothety.comp (Continuous.prodMk_right A)).tendsto 0

/-- `BoundedGHCloud.{u}` is contractible via the homothety retraction onto `GHCloud.basepoint`. -/
instance instContractibleSpace : ContractibleSpace BoundedGHCloud.{u} := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨GHCloud.basepoint, ⟨{
    toFun := fun p ↦ homothety (p.2, (⟨1 - (p.1 : ℝ), sub_nonneg.mpr p.1.property.2⟩ : ℝ≥0))
    continuous_toFun := continuous_homothety.comp <| continuous_snd.prodMk
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).nonnegMk _)
    map_zero_left := fun A ↦ by
      have h1 : (⟨1 -
          ((0 : unitInterval) : ℝ), sub_nonneg.mpr (0 : unitInterval).property.2⟩ : ℝ≥0) =
          1 := by ext; simp
      exact (congrArg (fun r ↦ homothety (A, r)) h1).trans (homothety_one A)
    map_one_left := fun A ↦ by
      have h0 : (⟨1 -
          ((1 : unitInterval) : ℝ), sub_nonneg.mpr (1 : unitInterval).property.2⟩ : ℝ≥0) =
          0 := by ext; simp
      exact (congrArg (fun r ↦ homothety (A, r)) h0).trans (homothety_zero A) }⟩⟩

/-- On $[0, 1]$, `t ↦ homothety (A, ((1 - t) * a + t * b).toNNReal)` is a
`TauCeti.IsGeodesicSegment` joining `homothety (A, a)` to `homothety (A, b)`. -/
theorem isGeodesicSegment_homothety_of_scales (A : BoundedGHCloud.{u}) (a b : ℝ≥0) :
    TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ homothety (A, ((1 - t) * (a : ℝ) + t * (b : ℝ)).toNNReal))
      (homothety (A, a)) (homothety (A, b)) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hs_nn := add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) a.coe_nonneg)
      (mul_nonneg hs.1 b.coe_nonneg)
    have ht_nn := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) a.coe_nonneg)
      (mul_nonneg ht.1 b.coe_nonneg)
    rw [dist_homothety_eq, dist_homothety_eq, Real.coe_toNNReal _ hs_nn,
      Real.coe_toNNReal _ ht_nn,
      show ((1 - s) * (a : ℝ) + s * (b : ℝ)) - ((1 - t) * (a : ℝ) + t * (b : ℝ)) =
        (s - t) * ((b : ℝ) - (a : ℝ)) by ring,
      abs_mul, abs_sub_comm (b : ℝ) (a : ℝ), mul_assoc]

/-- On $[0, 1]$, `t ↦ homothety (A, t.toNNReal)` is a `TauCeti.IsGeodesicSegment` from
`GHCloud.basepoint` to `A`. -/
theorem isGeodesicSegment_homothety (A : BoundedGHCloud.{u}) :
    TauCeti.IsGeodesicSegment (fun t : ℝ ↦ homothety (A, t.toNNReal)) GHCloud.basepoint A := by
  simpa using isGeodesicSegment_homothety_of_scales A 0 1

/-- No geodesic segment between distinct points in `BoundedGHCloud.{u}` passes through
`GHCloud.basepoint` at an interior parameter $\tau \in (0, 1)$. -/
theorem not_isGeodesicSegment_basepoint_interior {x y : BoundedGHCloud.{u}} (hxy : x ≠ y)
    {γ : ℝ → BoundedGHCloud.{u}} (hγ : TauCeti.IsGeodesicSegment γ x y) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : γ τ ≠ GHCloud.basepoint := fun h0 ↦ by
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hx : dist x GHCloud.basepoint = τ * dist x y := h0 ▸ hγ.dist_source_apply hτ_Icc
  have hy : dist y GHCloud.basepoint = (1 - τ) * dist x y :=
    h0 ▸ (dist_comm y (γ τ)).trans (hγ.dist_apply_target hτ_Icc)
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hmax : dist x y ≤ max (τ * dist x y) ((1 - τ) * dist x y) := by
    simpa only [hx, hy] using dist_le_max_dist_basepoint x y
  exact hmax.not_gt
    (max_lt (mul_lt_of_lt_one_left hd hτ.2) (mul_lt_of_lt_one_left hd (by linarith [hτ.1])))

/-- Existential non-existence form: `BoundedGHCloud.{u}` admits no geodesic segment between
distinct endpoints containing `GHCloud.basepoint` in its interior $(0, 1)$. -/
theorem not_exists_isGeodesicSegment_basepoint_interior :
    ¬ ∃ (x y : BoundedGHCloud.{u}) (γ : ℝ → BoundedGHCloud.{u}) (τ : ℝ),
      x ≠ y ∧ TauCeti.IsGeodesicSegment γ x y ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
        γ τ = GHCloud.basepoint :=
  fun ⟨_, _, _, _, hxy, hγ, hτ, h0⟩ ↦ not_isGeodesicSegment_basepoint_interior hxy hγ hτ h0

end BoundedGHCloud

/-! ### Mikhailov's $\mathbb{R} \times_{\ell^1} (t X)$ Geodesic Ray -/

/-- Metric space realization of $\mathbb{R} \times_{\ell^1} (t X)$ via `SeparationQuotient` on the
second factor, yielding a genuine `MetricSpace` for all $t \in \mathbb{R}_{\ge 0}$. -/
abbrev RealL1Scaled (X : Type u) [PseudoMetricSpace X] (t : ℝ≥0) : Type u :=
  ProdL1 ℝ (SeparationQuotient (ScaledMetric t X))

section RealL1Ray

/-- `RealL1Scaled X t` has zero correspondence Gromov–Hausdorff distance from
`ProdL1 ℝ (ScaledMetric t X)`. -/
@[simp] theorem correspondenceEGHDist_realL1Scaled_prodL1 (X : Type u) [PseudoMetricSpace X]
    (t : ℝ≥0) : correspondenceEGHDist (RealL1Scaled X t) (ProdL1 ℝ (ScaledMetric t X)) = 0 :=
  correspondenceEGHDist_eq_zero_of_surjective_dist_eq
    (f := fun p : ProdL1 ℝ (ScaledMetric t X) ↦ ⟨p.fst, SeparationQuotient.mk p.snd⟩)
    (fun ⟨r, q⟩ ↦ let ⟨x, hx⟩ := SeparationQuotient.surjective_mk q; ⟨⟨r, x⟩, by simp [hx]⟩)
    fun _ _ ↦ by simp [SeparationQuotient.dist_mk]

/-- At $t = 0$, `RealL1Scaled X 0` is isometric to $\mathbb{R}$ when `X` is nonempty. -/
def realL1ScaledZeroIsometryEquiv (X : Type u) [PseudoMetricSpace X] [Nonempty X] :
    RealL1Scaled X 0 ≃ᵢ ℝ :=
  (ProdL1.isometryEquivOfIsometryEquiv (IsometryEquiv.refl ℝ)
    (separationQuotientScaledMetricZeroIsometryEquiv X : _ ≃ᵢ (PUnit : Type))).trans
    ProdL1.realPUnitIsometryEquiv

/-- Witness that `RealL1Scaled X 0` is isometric to $\mathbb{R}$ when `X` is nonempty. -/
theorem nonempty_realL1Scaled_zero_isometryEquiv (X : Type u) [PseudoMetricSpace X] [Nonempty X] :
    Nonempty (RealL1Scaled X 0 ≃ᵢ ℝ) := ⟨realL1ScaledZeroIsometryEquiv X⟩

/-- When `X` is a metric space and $t \ne 0$, `RealL1Scaled X t` is isometric to
`ProdL1 ℝ (ScaledMetric t X)`. -/
def realL1ScaledIsometryEquiv (X : Type u) [MetricSpace X] (t : ℝ≥0) [NeZero t] :
    RealL1Scaled X t ≃ᵢ ProdL1 ℝ (ScaledMetric t X) :=
  ProdL1.isometryEquivOfIsometryEquiv (IsometryEquiv.refl ℝ)
    (separationQuotientScaledMetricIsometryEquiv t X)

private lemma prodL1_real_scaledMetric_edistortion_ge_of_le {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂)
    {R : Set (ProdL1 ℝ (ScaledMetric t₁ X) × ProdL1 ℝ (ScaledMetric t₂ X))}
    (hR : IsCorrespondence R) :
    ENNReal.ofReal (((t₂ : ℝ) - (t₁ : ℝ)) * diam (Set.univ : Set X)) ≤ edistortion R := by
  by_cases hfin : edistortion R = ⊤
  · rw [hfin]; exact le_top
  rw [← ofReal_distortion hfin]; refine ENNReal.ofReal_le_ofReal ?_
  set σ := distortion R; set D := diam (Set.univ : Set X)
  have hσ : 0 ≤ σ := distortion_nonneg R; have hD : 0 ≤ D := diam_nonneg
  have hpair : ∀ x₀ x₁ : X, (t₂ : ℝ) * dist x₀ x₁ ≤ σ + (t₁ : ℝ) * D := fun x₀ x₁ ↦ by
    set Δ := dist x₀ x₁; have hΔ0 : 0 ≤ Δ := dist_nonneg
    have hΔD : Δ ≤ D := dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial
    set L : ℝ := 3 * σ + 3 * (t₂ : ℝ) * D + 3 * (t₁ : ℝ) * D + 1
    have hL : 0 ≤ L := by positivity [t₁.coe_nonneg, t₂.coe_nonneg]
    let y : ℕ → ProdL1 ℝ (ScaledMetric t₂ X) :=
      fun k ↦ if Even k then ⟨(k : ℝ) * L, ⟨x₀⟩⟩ else ⟨(k : ℝ) * L, ⟨x₁⟩⟩
    have hy_fst (k : ℕ) : (y k).fst = (k : ℝ) * L := by dsimp only [y]; split_ifs <;> rfl
    have hy_adj (k : ℕ) : dist (y k) (y (k + 1)) = L + (t₂ : ℝ) * Δ := by
      rw [ProdL1.dist_eq, hy_fst, hy_fst, Real.dist_eq]
      have h1 : |(k : ℝ) * L - ((k + 1 : ℕ) : ℝ) * L| = L := by
        push_cast; rw [show (k : ℝ) * L - ((k : ℝ) + 1) * L = -L by ring, abs_neg, abs_of_nonneg hL]
      have h2 : dist (y k).snd (y (k + 1)).snd = (t₂ : ℝ) * Δ := by
        dsimp only [y]; by_cases hk : Even k
        · simp [hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk, Δ]
        · simp [hk, Nat.even_add_one.mpr hk, dist_comm x₁ x₀, Δ]
      rw [h1, h2]
    have hy_two (k : ℕ) : 2 * L ≤ dist (y k) (y (k + 2)) := by
      rw [ProdL1.dist_eq, hy_fst, hy_fst, Real.dist_eq]
      have h1 : |(k : ℝ) * L - ((k + 2 : ℕ) : ℝ) * L| = 2 * L := by
        push_cast; rw [show (k : ℝ) * L - ((k : ℝ) + 2) * L = -(2 * L) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      linarith [dist_nonneg (x := (y k).snd) (y := (y (k + 2)).snd)]
    have hy_even (n : ℕ) : dist (y 0) (y (2 * n)) = 2 * (n : ℝ) * L := by
      have hsnd : (y 0).snd = ⟨x₀⟩ ∧ (y (2 * n)).snd = ⟨x₀⟩ := by simp [y]
      rw [ProdL1.dist_eq, hy_fst, hy_fst, hsnd.1, hsnd.2, dist_self, add_zero, Real.dist_eq]
      simp only [Nat.cast_zero, zero_mul, Nat.cast_mul, Nat.cast_ofNat, zero_sub, abs_neg]
      exact abs_of_nonneg (by positivity)
    let w : ℕ → ProdL1 ℝ (ScaledMetric t₁ X) := fun k ↦ (hR.2 (y k)).choose
    have hw (k : ℕ) : (w k, y k) ∈ R := (hR.2 (y k)).choose_spec
    let a : ℕ → ℝ := fun k ↦ (w k).fst
    have ha_ub (i j : ℕ) : |a j - a i| ≤ dist (y i) (y j) + σ := by
      have hfst : |a j - a i| ≤ dist (w i) (w j) := by
        rw [ProdL1.dist_eq, Real.dist_eq, abs_sub_comm]
        linarith [dist_nonneg (x := (w i).snd) (y := (w j).snd)]
      linarith [(abs_le.mp (abs_dist_sub_le_distortion hfin (hw i) (hw j))).2]
    have ha_lb (i j : ℕ) : dist (y i) (y j) - σ - (t₁ : ℝ) * D ≤ |a j - a i| := by
      have hsnd : dist (w i).snd (w j).snd ≤ (t₁ : ℝ) * D := by
        rw [ScaledMetric.dist_eq]
        exact mul_le_mul_of_nonneg_left
          (dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial) t₁.coe_nonneg
      have hw_eq : dist (w i) (w j) = |a j - a i| + dist (w i).snd (w j).snd := by
        rw [ProdL1.dist_eq, Real.dist_eq, abs_sub_comm]
      linarith [(abs_le.mp (abs_dist_sub_le_distortion hfin (hw i) (hw j))).1]
    have ht_nn : 0 ≤ (t₂ : ℝ) * Δ ∧ 0 ≤ (t₂ : ℝ) * D ∧ 0 ≤ (t₁ : ℝ) * D :=
      ⟨mul_nonneg t₂.coe_nonneg hΔ0, mul_nonneg t₂.coe_nonneg hD, mul_nonneg t₁.coe_nonneg hD⟩
    let b : ℕ → ℝ := fun k ↦ if a 0 ≤ a 1 then a k else -a k
    have hb_abs (i j : ℕ) : |b j - b i| = |a j - a i| := by
      dsimp only [b]; split_ifs
      · rfl
      · rw [show -a j - -a i = -(a j - a i) by ring, abs_neg]
    have hb_step_lb (k : ℕ) : L + (t₂ : ℝ) * Δ - (t₁ : ℝ) * D - σ ≤ |b (k + 1) - b k| := by
      rw [hb_abs]; linarith [ha_lb k (k + 1), hy_adj k]
    have hb_step_ub (k : ℕ) : |b (k + 1) - b k| ≤ L + (t₂ : ℝ) * D + σ := by
      rw [hb_abs]; linarith [ha_ub k (k + 1), hy_adj k, mul_le_mul_of_nonneg_left hΔD t₂.coe_nonneg]
    have hb0 : b 0 < b 1 := lt_of_le_of_ne (by dsimp only [b]; split_ifs <;> linarith) fun h ↦ by
      have hlb := hb_step_lb 0; rw [h, sub_self, abs_zero] at hlb; dsimp only [L] at hlb; linarith
    have hb_inc : ∀ k : ℕ, b k < b (k + 1) := Nat.rec hb0 fun k hk ↦ by
      by_contra hnot
      have hu1 := hb_step_ub k; rw [abs_of_pos (sub_pos.mpr hk)] at hu1
      have hu2 := hb_step_ub (k + 1); rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hnot))] at hu2
      have hl2 : 2 * L - σ - (t₁ : ℝ) * D ≤ |b (k + 2) - b k| := by
        rw [hb_abs]; linarith [ha_lb k (k + 2), hy_two k]
      have habs2 : |b (k + 2) - b k| ≤ L + (t₂ : ℝ) * D + σ := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [L] at hl2 habs2; linarith
    by_contra hgt; push Not at hgt
    set δ : ℝ := (t₂ : ℝ) * Δ - (t₁ : ℝ) * D - σ; have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (σ / (2 * δ))
    have hn_ineq : σ < 2 * (n : ℝ) * δ := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hn]
    have hsum_lb : 2 * (n : ℝ) * (L + δ) ≤ b (2 * n) - b 0 := by
      have hcard : ((Finset.range (2 * n)).card : ℝ) = 2 * (n : ℝ) := by simp
      rw [← Finset.sum_range_sub b (2 * n), ← hcard, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum (Finset.range (2 * n)) _ _ fun k _ ↦ by
        have := hb_step_lb k; rw [abs_of_pos (sub_pos.mpr (hb_inc k))] at this
        dsimp only [δ]; linarith
    have hsum_ub : b (2 * n) - b 0 ≤ 2 * (n : ℝ) * L + σ :=
      (le_abs_self _).trans ((hb_abs 0 (2 * n)).trans_le (hy_even n ▸ ha_ub 0 (2 * n)))
    linarith
  rcases eq_or_lt_of_le t₂.coe_nonneg with ht2_zero | ht2_pos
  · rw [← ht2_zero, le_antisymm (ht2_zero ▸ NNReal.coe_le_coe.mpr ht) t₁.coe_nonneg, sub_self,
      zero_mul]
    exact hσ
  · have hD_le : D ≤ (σ + (t₁ : ℝ) * D) / (t₂ : ℝ) :=
      diam_le_of_forall_dist_le (by positivity [t₁.coe_nonneg]) fun x₀ _ x₁ _ ↦
        (le_div_iff₀ ht2_pos).mpr (by linarith [hpair x₀ x₁])
    linarith [(le_div_iff₀ ht2_pos).mp hD_le]

/-- Exact Gromov–Hausdorff distance between $\mathbb{R} \times_{\ell^1} (t_1 X)$ and
$\mathbb{R} \times_{\ell^1} (t_2 X)$ for any bounded pseudometric space `X`. -/
theorem correspondenceEGHDist_prodL1_real_scaledMetric {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] (t₁ t₂ : ℝ≥0) :
    correspondenceEGHDist (ProdL1 ℝ (ScaledMetric t₁ X)) (ProdL1 ℝ (ScaledMetric t₂ X)) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * diam (Set.univ : Set X) / 2) := by
  refine le_antisymm ?_ ?_
  · rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    gcongr
    refine iInf₂_le_of_le {q | q.1.fst = q.2.fst ∧ q.1.snd.val = q.2.snd.val}
      ⟨fun p ↦ ⟨⟨p.fst, ⟨p.snd.val⟩⟩, rfl, rfl⟩, fun p ↦ ⟨⟨p.fst, ⟨p.snd.val⟩⟩, rfl, rfl⟩⟩
      (edistortion_le_iff.mpr ?_)
    rintro ⟨⟨s₁, ⟨x₁⟩⟩, ⟨s₂, ⟨y₁⟩⟩⟩ ⟨hs : s₁ = s₂, hx : x₁ = y₁⟩
      ⟨⟨s₁', ⟨x₁'⟩⟩, ⟨s₂', ⟨y₁'⟩⟩⟩ ⟨hs' : s₁' = s₂', hx' : x₁' = y₁'⟩
    subst hs hx hs' hx'
    rw [edist_dist, Real.dist_eq, ProdL1.dist_eq, ProdL1.dist_eq, ScaledMetric.dist_mk,
      ScaledMetric.dist_mk, show dist s₁ s₁' + (t₁ : ℝ) * dist x₁ x₁' -
        (dist s₁ s₁' + (t₂ : ℝ) * dist x₁ x₁') = ((t₁ : ℝ) - (t₂ : ℝ)) * dist x₁ x₁' by ring,
      abs_mul, abs_of_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial) (abs_nonneg _))
  · rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rcases le_total t₁ t₂ with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
      gcongr; exact le_iInf₂ fun _ hR ↦ prodL1_real_scaledMetric_edistortion_ge_of_le ht hR
    · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
      gcongr; refine le_iInf₂ fun R hR ↦ ?_
      rw [← edistortion_inv R]; exact prodL1_real_scaledMetric_edistortion_ge_of_le ht hR.inv

/-- Exact Gromov–Hausdorff distance between `RealL1Scaled X t₁` and `RealL1Scaled X t₂` for any
bounded pseudometric space `X` and all $t_1, t_2 \in \mathbb{R}_{\ge 0}$. -/
theorem correspondenceEGHDist_realL1Scaled {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] (t₁ t₂ : ℝ≥0) :
    correspondenceEGHDist (RealL1Scaled X t₁) (RealL1Scaled X t₂) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * diam (Set.univ : Set X) / 2) := by
  rw [correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_realL1Scaled_prodL1 X t₁),
    correspondenceEGHDist_eq_of_zero_right (correspondenceEGHDist_realL1Scaled_prodL1 X t₂),
    correspondenceEGHDist_prodL1_real_scaledMetric]

/-! ### Sharpness Witnesses and $\ell^1$-versus-$\ell^2$ Strip Bounds -/

private lemma diam_univ_Icc {a b : ℝ} (hab : a ≤ b) :
    diam (Set.univ : Set (Set.Icc a b)) = b - a := by
  let _ : BoundedSpace (Set.Icc a b) := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  refine le_antisymm (diam_le_of_forall_dist_le (sub_nonneg.mpr hab) fun x _ y _ ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [x.property.1, y.property.2], by linarith [x.property.2, y.property.1]⟩) ?_
  let p₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  let p₁ : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
  have hdist : dist p₀ p₁ = b - a := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hdist ▸ dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial

/-- Sharpness of the $\mathrm{diam}(X)$ factor: on $X = [0, 2]$ of diameter $2$,
$\mathrm{ed}_{\mathrm{GH}}(\mathbb{R} \times_{\ell^1} (0 \cdot [0, 2]),
\mathbb{R} \times_{\ell^1} (1 \cdot [0, 2])) = 1$. -/
theorem correspondenceEGHDist_realL1Scaled_Icc_zero_two :
    correspondenceEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1) = 1 := by
  let _ : BoundedSpace (Set.Icc (0 : ℝ) 2) :=
    Bornology.isBounded_univ.mp isBounded_of_compactSpace
  rw [correspondenceEGHDist_realL1Scaled, diam_univ_Icc (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Sharpness corollary: on $X = [0, 2]$, the Gromov–Hausdorff distance from $t_1 = 0$ to $t_2 = 1$
along `RealL1Scaled` is $1 \ne \frac{1}{2}$. -/
theorem correspondenceEGHDist_realL1Scaled_Icc_zero_two_ne_half :
    correspondenceEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1) ≠ ENNReal.ofReal (1 / 2) := by
  rw [correspondenceEGHDist_realL1Scaled_Icc_zero_two]; intro h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)] at hreal; norm_num at hreal

private lemma withLp_two_strip_dist_sq (u v : {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1}) :
    dist u v ^ 2 = (u.val.fst - v.val.fst) ^ 2 + (u.val.snd - v.val.snd) ^ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Canonical isometric equivalence between the Euclidean $\ell^2$-product strip
`ProdL2 ℝ (Set.Icc 0 1)` and `{p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc 0 1}`. -/
def prodL2RealIccIsometryEquivWithLp :
    ProdL2 ℝ (Set.Icc (0 : ℝ) 1) ≃ᵢ {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1} where
  toFun q := ⟨WithLp.toLp 2 (q.fst, (q.snd : ℝ)), q.snd.property⟩
  invFun u := ⟨u.val.fst, ⟨u.val.snd, u.property⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    rw [← Real.sqrt_sq (dist_nonneg (x := (⟨WithLp.toLp 2 (q₁.fst, (q₁.snd : ℝ)), q₁.snd.property⟩ :
        {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1}))),
      withLp_two_strip_dist_sq, ProdL2.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs]
    rfl

/-- Upper bound $\mathrm{ed}_{\mathrm{GH}}(\mathbb{R} \times_{\ell^1} [0, 1],
\mathbb{R} \times_{\ell^2} [0, 1]) \le \frac{1}{2}$ realized by the identity correspondence. -/
theorem correspondenceEGHDist_prodL1_Icc_withLp_two_le_half :
    correspondenceEGHDist (ProdL1 ℝ (Set.Icc (0 : ℝ) 1))
      {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1} ≤ ENNReal.ofReal (1 / 2) := by
  rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  gcongr
  refine iInf₂_le_of_le {q | q.1.fst = q.2.val.fst ∧ (q.1.snd : ℝ) = q.2.val.snd}
    ⟨fun p ↦ ⟨⟨WithLp.toLp 2 (p.fst, (p.snd : ℝ)), p.snd.property⟩, rfl, rfl⟩,
     fun u ↦ ⟨⟨u.val.fst, ⟨u.val.snd, u.property⟩⟩, rfl, rfl⟩⟩ (edistortion_le_iff.mpr ?_)
  rintro ⟨p, u⟩ ⟨hfp : p.fst = u.val.fst, hsp : (p.snd : ℝ) = u.val.snd⟩
    ⟨p', u'⟩ ⟨hfp' : p'.fst = u'.val.fst, hsp' : (p'.snd : ℝ) = u'.val.snd⟩
  set a := |p.fst - p'.fst|; set b := |(p.snd : ℝ) - (p'.snd : ℝ)|
  have ha : 0 ≤ a := abs_nonneg _; have hb : 0 ≤ b := abs_nonneg _
  have hb1 : b ≤ 1 := abs_le.mpr ⟨by linarith [p.snd.property.1, p'.snd.property.2],
    by linarith [p.snd.property.2, p'.snd.property.1]⟩
  have hdp : dist p p' = a + b := by
    rw [ProdL1.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  have hdu : dist u u' = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg, withLp_two_strip_dist_sq, ← hfp, ← hfp', ← hsp, ← hsp',
      sq_abs (p.fst - p'.fst), sq_abs ((p.snd : ℝ) - (p'.snd : ℝ))]
  have hle_sum : Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [edist_dist, Real.dist_eq, hdp, hdu]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Quantitative Euler-parallelogram lower bound
$\frac{3\sqrt{2} - 4}{2} \le \mathrm{ed}_{\mathrm{GH}}(\mathbb{R} \times_{\ell^1} [0, 1],
\mathbb{R} \times_{\ell^2} [0, 1])$. -/
theorem ofReal_three_sqrt_two_sub_four_div_two_le_correspondenceEGHDist_prodL1_Icc_withLp_two :
    ENNReal.ofReal ((3 * Real.sqrt 2 - 4) / 2) ≤
      correspondenceEGHDist (ProdL1 ℝ (Set.Icc (0 : ℝ) 1))
        {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1} := by
  rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  gcongr; refine le_iInf₂ fun R hR ↦ ?_
  by_cases hfin : edistortion R = ⊤
  · rw [hfin]; exact le_top
  rw [← ofReal_distortion hfin]; refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt
  set σ := distortion R; have hσ0 : 0 ≤ σ := distortion_nonneg R
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hσ2 : σ < 2 := by nlinarith [hsq2, hsqrt2_pos, hlt]
  let p₀₀ : ProdL1 ℝ (Set.Icc (0 : ℝ) 1) := ⟨0, ⟨0, by norm_num⟩⟩
  let p₁₀ : ProdL1 ℝ (Set.Icc (0 : ℝ) 1) := ⟨1, ⟨0, by norm_num⟩⟩
  let p₁₁ : ProdL1 ℝ (Set.Icc (0 : ℝ) 1) := ⟨1, ⟨1, by norm_num⟩⟩
  let p₀₁ : ProdL1 ℝ (Set.Icc (0 : ℝ) 1) := ⟨0, ⟨1, by norm_num⟩⟩
  obtain ⟨q₀₀, h₀₀⟩ := hR.1 p₀₀; obtain ⟨q₁₀, h₁₀⟩ := hR.1 p₁₀
  obtain ⟨q₁₁, h₁₁⟩ := hR.1 p₁₁; obtain ⟨q₀₁, h₀₁⟩ := hR.1 p₀₁
  have hbnd : ∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → |dist p p' - dist q q'| ≤ σ :=
    fun hp hp' ↦ abs_dist_sub_le_distortion hfin hp hp'
  have hd : dist p₀₀ p₁₁ = 2 ∧ dist p₁₀ p₀₁ = 2 ∧ dist p₀₀ p₁₀ = 1 ∧ dist p₁₀ p₁₁ = 1 ∧
      dist p₁₁ p₀₁ = 1 ∧ dist p₀₁ p₀₀ = 1 := by
    simp only [p₀₀, p₁₀, p₁₁, p₀₁, ProdL1.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  have euler1d (a b c d : ℝ) :
      (a - c) ^ 2 + (b - d) ^ 2 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - d) ^ 2 + (d - a) ^ 2 := by
    nlinarith [sq_nonneg (a - b + c - d)]
  have hpara : dist q₀₀ q₁₁ ^ 2 + dist q₁₀ q₀₁ ^ 2 ≤
      dist q₀₀ q₁₀ ^ 2 + dist q₁₀ q₁₁ ^ 2 + dist q₁₁ q₀₁ ^ 2 + dist q₀₁ q₀₀ ^ 2 := by
    simp only [withLp_two_strip_dist_sq]
    linarith [euler1d q₀₀.val.fst q₁₀.val.fst q₁₁.val.fst q₀₁.val.fst,
      euler1d q₀₀.val.snd q₁₀.val.snd q₁₁.val.snd q₀₁.val.snd]
  have hqd1 : 2 - σ ≤ dist q₀₀ q₁₁ := by linarith [(abs_le.mp (hbnd h₀₀ h₁₁)).2, hd.1]
  have hqd2 : 2 - σ ≤ dist q₁₀ q₀₁ := by linarith [(abs_le.mp (hbnd h₁₀ h₀₁)).2, hd.2.1]
  have hqs1 : dist q₀₀ q₁₀ ≤ 1 + σ := by linarith [(abs_le.mp (hbnd h₀₀ h₁₀)).1, hd.2.2.1]
  have hqs2 : dist q₁₀ q₁₁ ≤ 1 + σ := by linarith [(abs_le.mp (hbnd h₁₀ h₁₁)).1, hd.2.2.2.1]
  have hqs3 : dist q₁₁ q₀₁ ≤ 1 + σ := by linarith [(abs_le.mp (hbnd h₁₁ h₀₁)).1, hd.2.2.2.2.1]
  have hqs4 : dist q₀₁ q₀₀ ≤ 1 + σ := by linarith [(abs_le.mp (hbnd h₀₁ h₀₀)).1, hd.2.2.2.2.2]
  have hsq_ineq : (2 - σ) ^ 2 ≤ (Real.sqrt 2 * (1 + σ)) ^ 2 := by
    rw [mul_pow, hsq2]
    nlinarith [dist_nonneg (x := q₀₀) (y := q₁₀), dist_nonneg (x := q₁₀) (y := q₁₁),
      dist_nonneg (x := q₁₁) (y := q₀₁), dist_nonneg (x := q₀₁) (y := q₀₀)]
  have hlin : 2 - σ ≤ Real.sqrt 2 * (1 + σ) := by
    have : 0 < Real.sqrt 2 * (1 + σ) := by positivity
    nlinarith
  have h1 : 1 < Real.sqrt 2 := by nlinarith [hsq2, hsqrt2_pos]
  have hid : (Real.sqrt 2 - 1) * (Real.sqrt 2 * (1 + σ) - (2 - σ)) =
      (Real.sqrt 2 ^ 2 - 1) * σ - (3 * Real.sqrt 2 - 2 - Real.sqrt 2 ^ 2) := by ring
  rw [hsq2] at hid
  nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hlin)]

/-- Sharpness of the $\ell^1$-product norm: $\mathbb{R} \times_{\ell^1} [0, 1]$ and the Euclidean
$\ell^2$-strip $\{p \in \mathbb{R} \times_{\ell^2} \mathbb{R} \mid p_2 \in [0, 1]\}$ lie at
strictly positive Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_prodL1_Icc_withLp_two_pos :
    0 < correspondenceEGHDist (ProdL1 ℝ (Set.Icc (0 : ℝ) 1))
      {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1} := by
  have hpos : 0 < (3 * Real.sqrt 2 - 4) / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le
    ofReal_three_sqrt_two_sub_four_div_two_le_correspondenceEGHDist_prodL1_Icc_withLp_two

/-- Two-sided Gromov–Hausdorff bounds between `ProdL1 ℝ (Set.Icc 0 1)` and
`ProdL2 ℝ (Set.Icc 0 1)`:
$0 < \frac{3\sqrt{2} - 4}{2} \le \mathrm{ed}_{\mathrm{GH}}(\mathbb{R} \times_{\ell^1} [0, 1],
\mathbb{R} \times_{\ell^2} [0, 1]) \le \frac{1}{2}$. -/
theorem correspondenceEGHDist_prodL1_prodL2_Icc_bounds :
    0 < ENNReal.ofReal ((3 * Real.sqrt 2 - 4) / 2) ∧
      ENNReal.ofReal ((3 * Real.sqrt 2 - 4) / 2) ≤
        correspondenceEGHDist (ProdL1 ℝ (Set.Icc (0 : ℝ) 1)) (ProdL2 ℝ (Set.Icc (0 : ℝ) 1)) ∧
      correspondenceEGHDist (ProdL1 ℝ (Set.Icc (0 : ℝ) 1)) (ProdL2 ℝ (Set.Icc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (1 / 2) := by
  have hpos : 0 < (3 * Real.sqrt 2 - 4) / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [correspondenceEGHDist_isometryEquiv_right prodL2RealIccIsometryEquivWithLp]
  exact ⟨ENNReal.ofReal_pos.mpr hpos,
    ofReal_three_sqrt_two_sub_four_div_two_le_correspondenceEGHDist_prodL1_Icc_withLp_two,
    correspondenceEGHDist_prodL1_Icc_withLp_two_le_half⟩

end RealL1Ray
end Metric
