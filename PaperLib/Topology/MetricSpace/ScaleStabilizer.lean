module

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic

/-!
# Scaled Metric Spaces, Scale Stabilizers, and Realization Gromov–Hausdorff Bridges

Building on `PaperLib.Metric.setEDist` from `PaperLib.Geometry.Metric.FermatSteiner.Basic` and
`Metric.realizationEGHDist` from `PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic`, this
module develops real infimum characterizations of extended set-to-set distance, universe-polymorphic
subset realization bounds and pseudometric/compact bridges for realization Gromov–Hausdorff
distance, and positive-unit rescaled pseudometric spaces `Metric.Scaled c X` alongside the
multiplicative scale stabilizer subgroup `Metric.scaleStabilizer X ≤ ℝ≥0ˣ`.

## Main declarations

- `Metric.setEDist_singleton`, `Metric.setEDist_image`, `Metric.ofReal_le_setEDist_iff`,
  `Metric.forall_lt_dist_of_ofReal_lt_setEDist`, `Metric.setEDist_eq_ofReal_sInf`,
  `Metric.ofReal_lt_setEDist_iff_sInf`: singleton evaluation, isometric invariance, and real `sInf`
  characterizations of `PaperLib.Metric.setEDist`.
- `Metric.IsMetricRealization`, `Metric.realizationEGHDist_le_of_isMetricRealization`,
  `Metric.realizationEGHDist_subtype_le_hausdorffEDist`, `Metric.realizationEGHDist_self`,
  `Metric.realizationEGHDist_comm`, `Metric.realizationEGHDist_triangle`,
  `GromovHausdorff.realizationEGHDist_eq_ofReal_ghDist`,
  `GromovHausdorff.ghDist_eq_toReal_realizationEGHDist`: subset-pair metric realizations in
  arbitrary ambient universes, extended pseudometric laws, and compatibility with
  `GromovHausdorff.ghDist` on nonempty compact metric spaces.
- `Metric.Scaled`, `Metric.scaleStabilizer`: rescaled pseudometric space $cX$ for $c \in
  \mathbb{R}_{\ge 0}^\times$ and the multiplicative scale stabilizer subgroup
  $\mathrm{St}(X) \le \mathbb{R}_{\ge 0}^\times$, together with similarity scaling laws for
  extended diameter and set-to-set distance and benchmark computations on real seminormed spaces,
  nontrivial bounded metric spaces, and $\mathbb{Z}$.

## Source correspondence

-
  `PaperLib.Metric.setEDist`, `Metric.hausdorffEDist_eq_iInf_thickening`,
  `Metric.IsMetricRealization`, `Metric.realizationEGHDist`,
  `Metric.realizationEGHDist_eq_correspondenceEGHDist`, `Metric.Scaled`, `Metric.scaleStabilizer`
-
  `PaperLib.Metric.setEDist`, `PaperLib.Metric.setEDist_def` (re-exported from
  `PaperLib.Geometry.Metric.FermatSteiner.Basic`)
-
  `PaperLib.Metric.setEDist_empty_left`, `PaperLib.Metric.setEDist_empty_right`,
  `PaperLib.Metric.setEDist_comm`, `Metric.setEDist_singleton`,
  `PaperLib.Metric.le_setEDist_iff`, `PaperLib.Metric.setEDist_le_edist_of_mem`,
  `PaperLib.Metric.setEDist_mono`, `Metric.setEDist_image`, `Metric.ofReal_le_setEDist_iff`,
  `Metric.forall_lt_dist_of_ofReal_lt_setEDist`, `Metric.setEDist_eq_ofReal_sInf`,
  `Metric.ofReal_lt_setEDist_iff_sInf`, `Metric.hausdorffEDist_eq_iInf_thickening`
-
  `Metric.IsMetricRealization`, `Metric.isMetricRealization_def`,
  `Metric.isMetricRealization_iff`, `Metric.IsMetricRealization.symm`,
  `Metric.IsMetricRealization.of_isometry`, `Metric.realizationEGHDist`,
  `Metric.realizationEGHDist_def`
-
  `Metric.realizationEGHDist_le_of_isMetricRealization`,
  `Metric.realizationEGHDist_subtype_le_hausdorffEDist`,
  `Metric.realizationEGHDist_eq_correspondenceEGHDist`,
  `Metric.two_mul_realizationEGHDist_eq_iInf_edistortion`, `Metric.realizationEGHDist_self`,
  `Metric.realizationEGHDist_comm`, `Metric.realizationEGHDist_triangle`,
  `GromovHausdorff.realizationEGHDist_eq_ofReal_ghDist`,
  `GromovHausdorff.ghDist_eq_toReal_realizationEGHDist`
-
  `Metric.Scaled`, `Metric.Scaled.equiv`, `Metric.scaleStabilizer`, `Metric.scaleStabilizer_def`,
  `Metric.mem_scaleStabilizer_iff`
-
  `Metric.Scaled.instPseudoMetricSpace`, `Metric.Scaled.instMetricSpace`, `Metric.Scaled.dist_mk`,
  `Metric.Scaled.edist_mk`, `Metric.Scaled.oneIsometryEquiv`, `Metric.Scaled.mulIsometryEquiv`,
  `Metric.Scaled.congr`, `Metric.ediam_image_of_dist_mul`, `Metric.setEDist_image_of_dist_mul`,
  `Metric.mem_scaleStabilizer_iff_exists_equiv`, `IsometryEquiv.scaleStabilizer_eq`,
  `Metric.scaleStabilizer_ne_bot_iff_exists_one_lt`
-
  `Metric.scaleStabilizer_of_normedSpace`, `Metric.scaleStabilizer_ne_bot_of_normedSpace`,
  `Metric.scaleStabilizer_eq_bot_of_bounded_nontrivial`, `Metric.scaleStabilizer_int`

## References

* Ivan N. Mikhailov, *Calculating Gromov-Hausdorff distance by means of asymptotic dimension*,
  arXiv:2505.18158 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal

universe u v w

namespace Metric

section SetEDistEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- The extended set-to-set distance between two singletons coincides with `edist`. -/
theorem setEDist_singleton (x y : X) :
    PaperLib.Metric.setEDist ({x} : Set X) ({y} : Set X) = edist x y := by
  simp [edist_comm]

/-- `PaperLib.Metric.setEDist` is preserved under isometric maps. -/
theorem setEDist_image {Y : Type*} [PseudoEMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (A B : Set X) :
    PaperLib.Metric.setEDist (f '' A) (f '' B) = PaperLib.Metric.setEDist A B := by
  simp only [PaperLib.Metric.setEDist_def, iInf_image, infEDist_image hf]

end SetEDistEMetric

section SetEDistMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- On a pseudometric space, `ENNReal.ofReal r ≤ setEDist A B` holds if and only if every pair
$(a, b) \in A \times B$ satisfies $r \le \mathrm{dist}(a, b)$. -/
theorem ofReal_le_setEDist_iff {r : ℝ} {A B : Set X} :
    ENNReal.ofReal r ≤ PaperLib.Metric.setEDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b := by
  rw [PaperLib.Metric.le_setEDist_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- If `ENNReal.ofReal r < setEDist A B`, then every $a \in A$ and $b \in B$ satisfy
$r < \mathrm{dist}(a, b)$. -/
theorem forall_lt_dist_of_ofReal_lt_setEDist {r : ℝ} {A B : Set X}
    (h : ENNReal.ofReal r < PaperLib.Metric.setEDist A B) : ∀ a ∈ A, ∀ b ∈ B, r < dist a b := by
  intro a ha b hb
  have hlt : ENNReal.ofReal r < ENNReal.ofReal (dist a b) := by
    simpa only [edist_dist] using h.trans_le (PaperLib.Metric.setEDist_le_edist_of_mem ha hb)
  exact not_le.mp fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hlt

/-- For nonempty subsets $A, B \subseteq X$ of a pseudometric space, `setEDist A B` equals
`ENNReal.ofReal (sInf (Set.image2 dist A B))`. -/
theorem setEDist_eq_ofReal_sInf {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    PaperLib.Metric.setEDist A B = ENNReal.ofReal (sInf (Set.image2 dist A B)) := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hne : (Set.image2 dist A B).Nonempty := ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hbdd : BddBelow (Set.image2 dist A B) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, _, b, _, rfl⟩
    exact dist_nonneg
  have hfin : PaperLib.Metric.setEDist A B ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top a₀ b₀) (PaperLib.Metric.setEDist_le_edist_of_mem ha₀ hb₀)
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (le_csInf hne ?_)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ofReal_le_setEDist_iff.mp (ENNReal.ofReal_toReal hfin).le) a ha b hb
  · refine ofReal_le_setEDist_iff.mpr fun a ha b hb ↦ ?_
    exact csInf_le hbdd (Set.mem_image2_of_mem ha hb)

/-- For nonempty subsets $A, B \subseteq X$ of a pseudometric space and $r \ge 0$, strict
separation `ENNReal.ofReal r < setEDist A B` is equivalent to `r < sInf (Set.image2 dist A B)`. -/
theorem ofReal_lt_setEDist_iff_sInf {r : ℝ} {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hr : 0 ≤ r) :
    ENNReal.ofReal r < PaperLib.Metric.setEDist A B ↔ r < sInf (Set.image2 dist A B) := by
  rw [setEDist_eq_ofReal_sInf hA hB]
  constructor
  · intro h
    exact not_le.mp fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt h
  · intro h
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr h) |>.mpr h

end SetEDistMetric

section RealizationGromovHausdorff

/-- A pair of subsets $(A, B)$ of an ambient pseudometric space $Z$ is a metric realization of
$(X, Y)$ if $X$ is isometric to $A$ and $Y$ is isometric to $B$. -/
def IsMetricRealization (X : Type u) (Y : Type v) (Z : Type w)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (A B : Set Z) : Prop :=
  Nonempty (X ≃ᵢ A) ∧ Nonempty (Y ≃ᵢ B)

/-- Equational unfolding of `Metric.IsMetricRealization`. -/
theorem isMetricRealization_def (X : Type u) (Y : Type v) (Z : Type w)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (A B : Set Z) :
    IsMetricRealization X Y Z A B = (Nonempty (X ≃ᵢ A) ∧ Nonempty (Y ≃ᵢ B)) :=
  rfl

/-- Logical characterization of `Metric.IsMetricRealization`. -/
@[simp, grind =]
theorem isMetricRealization_iff {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {A B : Set Z} :
    IsMetricRealization X Y Z A B ↔ Nonempty (X ≃ᵢ A) ∧ Nonempty (Y ≃ᵢ B) :=
  Iff.rfl

/-- Swapping $(X, A)$ and $(Y, B)$ preserves `Metric.IsMetricRealization`. -/
theorem IsMetricRealization.symm {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {A B : Set Z} (h : IsMetricRealization X Y Z A B) :
    IsMetricRealization Y X Z B A :=
  ⟨h.2, h.1⟩

/-- Isometric embeddings $f : X \to Z$ and $g : Y \to Z$ from metric spaces into a pseudometric
space induce a metric realization `(Set.range f, Set.range g)` of `(X, Y)` in `Z`. -/
theorem IsMetricRealization.of_isometry {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    IsMetricRealization X Y Z (Set.range f) (Set.range g) :=
  ⟨⟨hf.isometryEquivOnRange⟩, ⟨hg.isometryEquivOnRange⟩⟩

/-- Universe-polymorphic realization upper bound: for any metric realization $(A, B)$ of metric
spaces $(X, Y)$ in an ambient pseudometric space $Z$ (in any universe), `realizationEGHDist X Y` is
bounded above by `Metric.hausdorffEDist A B`. -/
theorem realizationEGHDist_le_of_isMetricRealization
    {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] {A B : Set Z}
    (h : IsMetricRealization X Y Z A B) :
    realizationEGHDist X Y ≤ Metric.hausdorffEDist A B := by
  obtain ⟨⟨eX⟩, ⟨eY⟩⟩ := h
  have hrf : Set.range (Subtype.val ∘ eX) = A := by
    rw [Set.range_comp, eX.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  have hrg : Set.range (Subtype.val ∘ eY) = B := by
    rw [Set.range_comp, eY.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  rw [realizationEGHDist_eq_correspondenceEGHDist, ← hrf, ← hrg]
  exact correspondenceEGHDist_le_hausdorffEDist_of_isometry
    (isometry_subtypeVal.comp eX.isometry) (isometry_subtypeVal.comp eY.isometry)

/-- Subset realization upper bound: for any subset $A \subseteq Z$ of a metric space $Z$, the
realization Gromov–Hausdorff distance between $A$ and $Z$ is at most
`Metric.hausdorffEDist A Set.univ`. -/
theorem realizationEGHDist_subtype_le_hausdorffEDist {Z : Type u} [MetricSpace Z] (A : Set Z) :
    realizationEGHDist A Z ≤ Metric.hausdorffEDist A Set.univ := by
  let eZ : Z ≃ᵢ (Set.univ : Set Z) :=
    { toEquiv := (Equiv.Set.univ Z).symm
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact realizationEGHDist_le_of_isMetricRealization ⟨⟨IsometryEquiv.refl A⟩, ⟨eZ⟩⟩

/-- Self-distance zero for `Metric.realizationEGHDist` on any metric space $X$. -/
@[simp]
theorem realizationEGHDist_self (X : Type u) [MetricSpace X] :
    realizationEGHDist X X = 0 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_self]

/-- Symmetry of `Metric.realizationEGHDist` on arbitrary metric spaces $X$ and $Y$. -/
theorem realizationEGHDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y = realizationEGHDist Y X := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist,
    correspondenceEGHDist_comm]

/-- Triangle inequality for `Metric.realizationEGHDist` on arbitrary metric spaces $X$, $Y$,
and $Z$. -/
theorem realizationEGHDist_triangle (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    realizationEGHDist X Z ≤ realizationEGHDist X Y + realizationEGHDist Y Z := by
  simpa only [realizationEGHDist_eq_correspondenceEGHDist] using
    correspondenceEGHDist_triangle X Y Z

end RealizationGromovHausdorff

section ScaledAndStabilizer

/-- Copy of a type `X` tagged with a positive scaling unit `c : ℝ≥0ˣ`, whose metric structure
multiplies all distances by `c`. -/
@[ext]
structure Scaled (c : ℝ≥0ˣ) (X : Type u) : Type u where
  /-- Wrap an element of `X` into `Scaled c X`. -/
  mk ::
  /-- Underlying element of `X`. -/
  val : X

namespace Scaled

@[simp]
theorem val_mk (c : ℝ≥0ˣ) {X : Type u} (x : X) : (Scaled.mk (c := c) x).val = x :=
  rfl

@[simp]
theorem mk_val {c : ℝ≥0ˣ} {X : Type u} (x : Scaled c X) : Scaled.mk (c := c) x.val = x :=
  rfl

/-- Canonical bijection between `X` and `Metric.Scaled c X`. -/
def equiv (c : ℝ≥0ˣ) (X : Type u) : X ≃ Scaled c X where
  toFun := Scaled.mk
  invFun := Scaled.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (c : ℝ≥0ˣ) (X : Type u) (x : X) :
    equiv c X x = Scaled.mk x :=
  rfl

@[simp]
theorem equiv_symm_apply (c : ℝ≥0ˣ) (X : Type u) (x : Scaled c X) :
    (equiv c X).symm x = x.val :=
  rfl

/-- Pseudometric space structure on `Metric.Scaled c X` scaling distances by `(c : ℝ)`. -/
instance instPseudoMetricSpace (c : ℝ≥0ˣ) {X : Type u} [PseudoMetricSpace X] :
    PseudoMetricSpace (Scaled c X) where
  dist x y := (c : ℝ) * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have hc : (0 : ℝ) ≤ (c : ℝ) := (c : ℝ≥0).coe_nonneg
    calc
      (c : ℝ) * dist x.val z.val ≤ (c : ℝ) * (dist x.val y.val + dist y.val z.val) :=
        mul_le_mul_of_nonneg_left (dist_triangle x.val y.val z.val) hc
      _ = (c : ℝ) * dist x.val y.val + (c : ℝ) * dist y.val z.val := mul_add _ _ _

/-- Metric space structure on `Metric.Scaled c X` when `X` is a metric space. -/
instance instMetricSpace (c : ℝ≥0ˣ) {X : Type u} [MetricSpace X] :
    MetricSpace (Scaled c X) where
  toPseudoMetricSpace := instPseudoMetricSpace c
  eq_of_dist_eq_zero {x y} h := by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr c.ne_zero
    have h0 : dist x.val y.val = 0 := (mul_eq_zero.mp h).resolve_left hc
    exact Scaled.ext (eq_of_dist_eq_zero h0)

/-- Equational formula for `dist` on `Metric.Scaled c X` in terms of `.val`. -/
theorem dist_eq {c : ℝ≥0ˣ} {X : Type u} [PseudoMetricSpace X] (x y : Scaled c X) :
    dist x y = (c : ℝ) * dist x.val y.val :=
  rfl

/-- Distance between wrapped elements in `Metric.Scaled c X`. -/
@[simp]
theorem dist_mk (c : ℝ≥0ˣ) {X : Type u} [PseudoMetricSpace X] (x y : X) :
    dist (Scaled.mk (c := c) x) (Scaled.mk y) = (c : ℝ) * dist x y :=
  rfl

/-- Extended distance between wrapped elements in `Metric.Scaled c X`. -/
@[simp]
theorem edist_mk (c : ℝ≥0ˣ) {X : Type u} [PseudoMetricSpace X] (x y : X) :
    edist (Scaled.mk (c := c) x) (Scaled.mk y) = ((c : ℝ≥0) : ℝ≥0∞) * edist x y := by
  rw [edist_dist, dist_mk, ENNReal.ofReal_mul (c : ℝ≥0).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← edist_dist]

/-- Equational formula for `edist` on `Metric.Scaled c X` in terms of `.val`. -/
theorem edist_eq {c : ℝ≥0ˣ} {X : Type u} [PseudoMetricSpace X] (x y : Scaled c X) :
    edist x y = ((c : ℝ≥0) : ℝ≥0∞) * edist x.val y.val :=
  edist_mk c x.val y.val

/-- Canonical isometric equivalence `Scaled 1 X ≃ᵢ X`. -/
def oneIsometryEquiv {X : Type u} [PseudoMetricSpace X] : Scaled 1 X ≃ᵢ X where
  toEquiv := (equiv 1 X).symm
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    cases x; cases y; simp

@[simp]
theorem oneIsometryEquiv_apply {X : Type u} [PseudoMetricSpace X] (x : Scaled 1 X) :
    oneIsometryEquiv x = x.val :=
  rfl

@[simp]
theorem oneIsometryEquiv_symm_apply {X : Type u} [PseudoMetricSpace X] (x : X) :
    oneIsometryEquiv.symm x = Scaled.mk x :=
  rfl

/-- Canonical associative isometric equivalence `Scaled c (Scaled d X) ≃ᵢ Scaled (c * d) X`. -/
def mulIsometryEquiv {c d : ℝ≥0ˣ} {X : Type u} [PseudoMetricSpace X] :
    Scaled c (Scaled d X) ≃ᵢ Scaled (c * d) X where
  toFun x := Scaled.mk x.val.val
  invFun y := Scaled.mk (Scaled.mk y.val)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    cases x with | mk x => cases x with | mk x =>
    cases y with | mk y => cases y with | mk y =>
    simp [Units.val_mul, NNReal.coe_mul, mul_assoc]

@[simp]
theorem mulIsometryEquiv_apply {c d : ℝ≥0ˣ} {X : Type u} [PseudoMetricSpace X]
    (x : Scaled c (Scaled d X)) :
    mulIsometryEquiv x = Scaled.mk x.val.val :=
  rfl

@[simp]
theorem mulIsometryEquiv_symm_apply {c d : ℝ≥0ˣ} {X : Type u} [PseudoMetricSpace X]
    (x : Scaled (c * d) X) :
    (mulIsometryEquiv (c := c) (d := d)).symm x = Scaled.mk (Scaled.mk x.val) :=
  rfl

/-- Functorial isometric equivalence `Scaled c X ≃ᵢ Scaled c Y` induced by `X ≃ᵢ Y`. -/
def congr {c : ℝ≥0ˣ} {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : Scaled c X ≃ᵢ Scaled c Y where
  toFun x := Scaled.mk (e x.val)
  invFun y := Scaled.mk (e.symm y.val)
  left_inv x := Scaled.ext (e.symm_apply_apply x.val)
  right_inv y := Scaled.ext (e.apply_symm_apply y.val)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    cases x; cases y; simp [e.dist_eq]

@[simp]
theorem congr_apply {c : ℝ≥0ˣ} {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (x : Scaled c X) :
    congr (c := c) e x = Scaled.mk (e x.val) :=
  rfl

@[simp]
theorem congr_symm_apply {c : ℝ≥0ˣ} {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (y : Scaled c Y) :
    (congr (c := c) e).symm y = Scaled.mk (e.symm y.val) :=
  rfl

end Scaled

/-- If $f : X \to Y$ scales all distances by a positive unit `c : ℝ≥0ˣ`, then `Metric.ediam` of any
image `f '' s` scales by `((c : ℝ≥0) : ℝ≥0∞)`. -/
theorem ediam_image_of_dist_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {c : ℝ≥0ˣ} {f : X → Y} (hf : ∀ x y : X, dist (f x) (f y) = (c : ℝ) * dist x y) (s : Set X) :
    Metric.ediam (f '' s) = ((c : ℝ≥0) : ℝ≥0∞) * Metric.ediam s := by
  have hed : ∀ x y : X, edist (f x) (f y) = ((c : ℝ≥0) : ℝ≥0∞) * edist x y := fun x y ↦ by
    rw [edist_dist, hf x y, ENNReal.ofReal_mul (c : ℝ≥0).coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← edist_dist]
  simp only [ediam, iSup_image, hed, ← ENNReal.mul_iSup]

/-- If $f : X \to Y$ scales all distances by a positive unit `c : ℝ≥0ˣ`, then
`PaperLib.Metric.setEDist` between images `f '' A` and `f '' B` scales by
`((c : ℝ≥0) : ℝ≥0∞)`. -/
theorem setEDist_image_of_dist_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {c : ℝ≥0ˣ} {f : X → Y} (hf : ∀ x y : X, dist (f x) (f y) = (c : ℝ) * dist x y)
    (A B : Set X) :
    PaperLib.Metric.setEDist (f '' A) (f '' B) =
      ((c : ℝ≥0) : ℝ≥0∞) * PaperLib.Metric.setEDist A B := by
  have hc0 : ((c : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr c.ne_zero
  have hctop : ((c : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hed : ∀ x y : X, edist (f x) (f y) = edist x y * ((c : ℝ≥0) : ℝ≥0∞) := fun x y ↦ by
    rw [edist_dist, hf x y, ENNReal.ofReal_mul (c : ℝ≥0).coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← edist_dist, mul_comm]
  rw [mul_comm]
  refine eq_of_forall_le_iff fun d ↦ ?_
  rw [PaperLib.Metric.le_setEDist_iff, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
    PaperLib.Metric.le_setEDist_iff]
  simp only [Set.forall_mem_image, hed, ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop)]

/-- Multiplicative scale stabilizer subgroup $\mathrm{St}(X) \le \mathbb{R}_{\ge 0}^\times$ of a
pseudometric space $X$, consisting of all positive units $c \in \mathbb{R}_{\ge 0}^\times$ such that
`Metric.Scaled c X` is isometric to $X$. -/
def scaleStabilizer (X : Type*) [PseudoMetricSpace X] : Subgroup ℝ≥0ˣ where
  carrier := {c : ℝ≥0ˣ | Nonempty (Scaled c X ≃ᵢ X)}
  one_mem' := ⟨Scaled.oneIsometryEquiv⟩
  mul_mem' {c d} := fun ⟨ec⟩ ⟨ed⟩ ↦
    ⟨Scaled.mulIsometryEquiv.symm.trans ((Scaled.congr ed).trans ec)⟩
  inv_mem' {c} := fun ⟨ec⟩ ↦ by
    have hmul : Nonempty (Scaled (c⁻¹ * c) X ≃ᵢ X) := by
      rw [inv_mul_cancel]
      exact ⟨Scaled.oneIsometryEquiv⟩
    obtain ⟨e1⟩ := hmul
    exact ⟨(Scaled.congr (c := c⁻¹) ec.symm).trans (Scaled.mulIsometryEquiv.trans e1)⟩

/-- Equational characterization of the carrier of `Metric.scaleStabilizer`. -/
theorem scaleStabilizer_def (X : Type*) [PseudoMetricSpace X] :
    (scaleStabilizer X : Set ℝ≥0ˣ) = {c : ℝ≥0ˣ | Nonempty (Scaled c X ≃ᵢ X)} :=
  rfl

/-- Membership characterization for `Metric.scaleStabilizer`. -/
@[simp, grind =]
theorem mem_scaleStabilizer_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ≥0ˣ} :
    c ∈ scaleStabilizer X ↔ Nonempty (Scaled c X ≃ᵢ X) :=
  Iff.rfl

/-- Characterization of membership in `Metric.scaleStabilizer X` via bijective similarities on $X$
scaling distances by `(c : ℝ)`. -/
theorem mem_scaleStabilizer_iff_exists_equiv {X : Type*} [PseudoMetricSpace X] {c : ℝ≥0ˣ} :
    c ∈ scaleStabilizer X ↔ ∃ e : X ≃ X, ∀ x y : X, dist (e x) (e y) = (c : ℝ) * dist x y := by
  rw [mem_scaleStabilizer_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨(Scaled.equiv c X).trans f.toEquiv, fun x y ↦ ?_⟩
    simpa only [Equiv.trans_apply, Scaled.equiv_apply, IsometryEquiv.coe_toEquiv,
      ← Scaled.dist_mk c x y] using f.dist_eq (Scaled.mk x) (Scaled.mk y)
  · rintro ⟨e, he⟩
    refine ⟨{ toEquiv := (Scaled.equiv c X).symm.trans e, isometry_toFun := ?_ }⟩
    refine Isometry.of_dist_eq fun x y ↦ ?_
    cases x; cases y
    exact he _ _

/-- Isometric pseudometric spaces have equal scale stabilizers. -/
theorem _root_.IsometryEquiv.scaleStabilizer_eq {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    scaleStabilizer X = scaleStabilizer Y := by
  ext c
  simp only [mem_scaleStabilizer_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨(Scaled.congr e.symm).trans (f.trans e)⟩,
    fun ⟨g⟩ ↦ ⟨(Scaled.congr e).trans (g.trans e.symm)⟩⟩

/-- The scale stabilizer of $X$ is nontrivial (`scaleStabilizer X ≠ ⊥`) if and only if it contains
an expanding scale $c$ with `(1 : ℝ) < (c : ℝ)`. -/
theorem scaleStabilizer_ne_bot_iff_exists_one_lt {X : Type*} [PseudoMetricSpace X] :
    scaleStabilizer X ≠ ⊥ ↔ ∃ c ∈ scaleStabilizer X, (1 : ℝ) < (c : ℝ) := by
  constructor
  · intro hne
    obtain ⟨⟨c, hc⟩, hc1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hc1' : c ≠ 1 := fun h ↦ hc1 (Subtype.ext h)
    rcases lt_trichotomy (c : ℝ≥0) 1 with hlt | heq | hgt
    · have hpos : (0 : ℝ≥0) < (c : ℝ≥0) := pos_iff_ne_zero.mpr c.ne_zero
      have hinv_gt : (1 : ℝ≥0) < ((c⁻¹ : ℝ≥0ˣ) : ℝ≥0) := by
        rw [Units.val_inv_eq_inv_val]
        exact (one_lt_inv₀ hpos).mpr hlt
      exact ⟨c⁻¹, (scaleStabilizer X).inv_mem hc, by exact_mod_cast hinv_gt⟩
    · exact absurd (Units.ext heq) hc1'
    · exact ⟨c, hc, by exact_mod_cast hgt⟩
  · rintro ⟨c, hc, h1c⟩ hbot
    rw [hbot, Subgroup.mem_bot] at hc
    subst hc
    norm_num at h1c

/-- Every real seminormed space $E$ has full scale stabilizer `scaleStabilizer E = ⊤`. -/
theorem scaleStabilizer_of_normedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    scaleStabilizer E = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro c
  rw [mem_scaleStabilizer_iff_exists_equiv]
  have hmul : ((c⁻¹ : ℝ≥0ˣ) : ℝ) * (c : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, NNReal.coe_one]
  have hmul' : (c : ℝ) * ((c⁻¹ : ℝ≥0ˣ) : ℝ) = 1 := by
    rw [mul_comm, hmul]
  refine ⟨{
    toFun := fun x ↦ (c : ℝ) • x
    invFun := fun y ↦ ((c⁻¹ : ℝ≥0ˣ) : ℝ) • y
    left_inv := fun x ↦ by dsimp only; rw [smul_smul, hmul, one_smul]
    right_inv := fun y ↦ by dsimp only; rw [smul_smul, hmul', one_smul] }, fun x y ↦ ?_⟩
  simp only [Equiv.coe_fn_mk, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (c : ℝ≥0).coe_nonneg]

/-- Every real seminormed space $E$ has nontrivial scale stabilizer `scaleStabilizer E ≠ ⊥`. -/
theorem scaleStabilizer_ne_bot_of_normedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : scaleStabilizer E ≠ ⊥ := by
  rw [scaleStabilizer_ne_bot_iff_exists_one_lt]
  let c : ℝ≥0ˣ := Units.mk0 2 (by norm_num)
  refine ⟨c, ?_, ?_⟩
  · rw [scaleStabilizer_of_normedSpace]
    exact Subgroup.mem_top c
  · change (1 : ℝ) < (2 : ℝ)
    norm_num

/-- Every bounded metric space containing at least two distinct points has trivial scale stabilizer
`scaleStabilizer X = ⊥`. -/
theorem scaleStabilizer_eq_bot_of_bounded_nontrivial (X : Type*) [MetricSpace X]
    [BoundedSpace X] [Nontrivial X] : scaleStabilizer X = ⊥ := by
  by_contra hne
  obtain ⟨c, hc, h1c⟩ := scaleStabilizer_ne_bot_iff_exists_one_lt.mp hne
  obtain ⟨e, he⟩ := mem_scaleStabilizer_iff_exists_equiv.mp hc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hD_pos : 0 < diam (Set.univ : Set X) :=
    (dist_pos.mpr hxy).trans_le
      (dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ y))
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hD_le : diam (Set.univ : Set X) ≤ diam (Set.univ : Set X) / (c : ℝ) := by
    refine diam_le_of_forall_dist_le (div_nonneg hD_pos.le hc_pos.le) fun u _ v _ ↦ ?_
    rw [le_div_iff₀' hc_pos, ← he u v]
    exact dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ (e u)) (Set.mem_univ (e v))
  have hmul_le : (c : ℝ) * diam (Set.univ : Set X) ≤ diam (Set.univ : Set X) :=
    (le_div_iff₀' hc_pos).mp hD_le
  linarith [lt_mul_of_one_lt_left hD_pos h1c]

/-- The integer lattice $\mathbb{Z}$ with its standard metric has trivial scale stabilizer
`scaleStabilizer ℤ = ⊥`. -/
theorem scaleStabilizer_int : scaleStabilizer ℤ = ⊥ := by
  by_contra hne
  obtain ⟨c, hc, h1c⟩ := scaleStabilizer_ne_bot_iff_exists_one_lt.mp hne
  obtain ⟨e, he⟩ := mem_scaleStabilizer_iff_exists_equiv.mp ((scaleStabilizer ℤ).inv_mem hc)
  have h01 : dist (e 0) (e 1) = ((c⁻¹ : ℝ≥0ˣ) : ℝ) * dist (0 : ℤ) 1 := he 0 1
  have hdist01 : dist (0 : ℤ) 1 = 1 := by
    rw [Int.dist_eq]
    norm_num
  have hmul : ((c⁻¹ : ℝ≥0ˣ) : ℝ) * (c : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, NNReal.coe_one]
  have hprod : dist (e 0) (e 1) * (c : ℝ) = 1 := by
    rw [h01, hdist01, mul_one, hmul]
  have hne01 : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr (e.injective.ne (by decide))
  have habs : (1 : ℝ) ≤ dist (e 0) (e 1) := by
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne01
  have hge : (c : ℝ) ≤ dist (e 0) (e 1) * (c : ℝ) := by
    have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := (c : ℝ≥0).coe_nonneg
    nlinarith [hc_nonneg]
  linarith

end ScaledAndStabilizer

end Metric

namespace GromovHausdorff

/-- On nonempty compact metric spaces $X$ and $Y$, `Metric.realizationEGHDist X Y` coincides with
`ENNReal.ofReal (GromovHausdorff.ghDist X Y)`. -/
theorem realizationEGHDist_eq_ofReal_ghDist (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    Metric.realizationEGHDist X Y = ENNReal.ofReal (ghDist X Y) := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_eq_ofReal_ghDist]

/-- Real Gromov–Hausdorff distance recovered as the `.toReal` projection of
`Metric.realizationEGHDist X Y` on nonempty compact metric spaces. -/
theorem ghDist_eq_toReal_realizationEGHDist (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = (Metric.realizationEGHDist X Y).toReal := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, ghDist_eq_toReal_correspondenceEGHDist]

end GromovHausdorff
