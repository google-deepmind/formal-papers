module

public import Mathlib.Topology.MetricSpace.Cover
public import Mathlib.Topology.MetricSpace.GromovHausdorff


/-!
# Metric Correspondences, Distortion, and the Gromov–Hausdorff Distance

This module develops the relational formulation of Gromov–Hausdorff geometry due to
Kalton–Ostrovskii and Burago–Burago–Ivanov on arbitrary pseudometric spaces, together with its
exact realization of Mathlib's coupling-based Gromov–Hausdorff distance `GromovHausdorff.ghDist`
on nonempty compact metric spaces.

## Main declarations

- `Metric.IsCorrespondence`: predicate asserting that a binary relation $R \subseteq X \times Y$ is
  left-total and right-total.
- `Metric.edistortion`, `Metric.distortion`: extended distortion $\mathrm{edis}(R) \in [0, \infty]$
  and real distortion $\mathrm{dis}(R) \in \mathbb{R}_{\ge 0}$ of a relation
  $R \subseteq X \times Y$.
- `Metric.mapEDistortion`, `Metric.pairECodistortion`: extended map distortion $\mathrm{edis}(f)$
  and extended pair codistortion $\mathrm{ecodis}(f, g)$.
- `Metric.correspondenceEGHDist`, `Metric.kaltonOstrovskiiEGHDist`: intrinsic $[0, \infty]$-valued
  correspondence and Kalton–Ostrovskii Gromov–Hausdorff distances on arbitrary pseudometric spaces.
- `Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist`, `Metric.correspondenceEGHDist_self`,
  `Metric.correspondenceEGHDist_comm`, `Metric.correspondenceEGHDist_triangle`: unconditional
  Kalton–Ostrovskii identity and extended pseudometric axioms across arbitrary (possibly empty)
  pseudometric spaces.
- `Metric.coverCorrespondence`, `Metric.IsCover.correspondenceEGHDist_subtype_le`: canonical
  correspondence induced by an $\varepsilon$-cover $s \subseteq X$ and the net approximation bound
  $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(s, X) \le \varepsilon$.
- `GromovHausdorff.ghDist_le_half_distortion`, `GromovHausdorff.optimalCorrespondence`,
  `GromovHausdorff.edistortion_optimalCorrespondence`,
  `GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist`,
  `GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist`: Burago–Burago–Ivanov realization of
  `GromovHausdorff.ghDist` via optimal correspondences on nonempty compact metric spaces, along
  with compact-interval witnesses `GromovHausdorff.ghDist_Icc_zero_one_one_two` and
  `GromovHausdorff.ghDist_Icc_zero_one_zero_two_pos`.

## Source correspondence

-
  `Metric.IsCorrespondence`,
  `Metric.edistortion`,
  `Metric.correspondenceEGHDist`,
  `Metric.kaltonOstrovskiiEGHDist`,
  `Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist`,
  `GromovHausdorff.optimalCorrespondence`,
  `GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist`
-
  `Metric.IsCorrespondence`,
  `Metric.isCorrespondence_def`,
  `Metric.isCorrespondence_iff`,
  `Metric.IsCorrespondence.exists_right`,
  `Metric.IsCorrespondence.exists_left`,
  `Metric.isCorrespondence_iff_dom_cod`,
  `Metric.isCorrespondence_empty_iff`,
  `Metric.IsCorrespondence.nonempty_iff`,
  `Metric.edistortion`,
  `Metric.edistortion_def`,
  `Metric.edistortion_empty`,
  `Metric.edist_dist_le_edistortion`,
  `Metric.edistortion_le_iff`,
  `Metric.edistortion_mono`,
  `Metric.distortion`,
  `Metric.distortion_def`,
  `Metric.distortion_empty`,
  `Metric.distortion_nonneg`,
  `Metric.ofReal_distortion`,
  `Metric.abs_dist_sub_le_distortion`,
  `Metric.mapEDistortion`,
  `Metric.mapEDistortion_def`,
  `Metric.edist_dist_le_mapEDistortion`,
  `Metric.mapEDistortion_le_iff`,
  `Metric.pairECodistortion`,
  `Metric.pairECodistortion_def`,
  `Metric.edist_dist_le_pairECodistortion`,
  `Metric.pairECodistortion_le_iff`,
  `Metric.pairECodistortion_comm`,
  `Metric.correspondenceEGHDist`,
  `Metric.correspondenceEGHDist_def`,
  `Metric.kaltonOstrovskiiEGHDist`,
  `Metric.kaltonOstrovskiiEGHDist_def`
-
  `Metric.isCorrespondence_diagonal`,
  `Metric.edistortion_diagonal`,
  `Metric.distortion_diagonal`,
  `Metric.IsCorrespondence.inv`,
  `Metric.edistortion_inv`,
  `Metric.distortion_inv`,
  `Metric.IsCorrespondence.comp`,
  `Metric.edistortion_comp_le`,
  `Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist`,
  `Metric.correspondenceEGHDist_self`,
  `Metric.correspondenceEGHDist_comm`,
  `Metric.correspondenceEGHDist_triangle`,
  `Metric.coverCorrespondence`,
  `Metric.coverCorrespondence_def`,
  `Metric.mem_coverCorrespondence_iff`,
  `Metric.IsCover.isCorrespondence_coverCorrespondence`,
  `Metric.edistortion_coverCorrespondence_le`,
  `Metric.IsCover.correspondenceEGHDist_subtype_le`
-
  `Metric.edistortion_ne_top_of_boundedSpace`,
  `Metric.edistortion_ne_top_of_compactSpace`,
  `GromovHausdorff.ghDist_le_half_distortion`,
  `GromovHausdorff.optimalCorrespondence`,
  `GromovHausdorff.optimalCorrespondence_def`,
  `GromovHausdorff.mem_optimalCorrespondence_iff`,
  `GromovHausdorff.isCorrespondence_optimalCorrespondence`,
  `GromovHausdorff.edistortion_optimalCorrespondence`,
  `GromovHausdorff.distortion_optimalCorrespondence`,
  `GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist`,
  `GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist`,
  `GromovHausdorff.instNonemptyIccZeroTwo`,
  `GromovHausdorff.instNonemptyIccOneTwo`,
  `GromovHausdorff.ghDist_Icc_zero_one_one_two`,
  `GromovHausdorff.ghDist_Icc_zero_one_zero_two_pos`

## References

* I. N. Mikhailov, *Ultrametric approximation and Gromov--Hausdorff clouds*, arXiv:2501.19346
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Metric

section Definitions

/-- A binary relation $R \subseteq X \times Y$ is a metric correspondence between $X$ and $Y$ if
every $x \in X$ is related to some $y \in Y$ and every $y \in Y$ is related to some $x \in X$. -/
def IsCorrespondence {X Y : Type*} (R : Set (X × Y)) : Prop :=
  (∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R)

/-- Equational unfolding of `Metric.IsCorrespondence`. -/
theorem isCorrespondence_def {X Y : Type*} (R : Set (X × Y)) :
    IsCorrespondence R = ((∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R)) :=
  rfl

/-- Logical characterization of `Metric.IsCorrespondence` by left-totality and right-totality. -/
@[simp, grind =]
theorem isCorrespondence_iff {X Y : Type*} {R : Set (X × Y)} :
    IsCorrespondence R ↔ (∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R) :=
  Iff.rfl

/-- Left-totality of a correspondence: every $x \in X$ admits $y \in Y$ with $(x, y) \in R$. -/
theorem IsCorrespondence.exists_right {X Y : Type*} {R : Set (X × Y)}
    (hR : IsCorrespondence R) (x : X) : ∃ y : Y, (x, y) ∈ R :=
  hR.1 x

/-- Right-totality of a correspondence: every $y \in Y$ admits $x \in X$ with $(x, y) \in R$. -/
theorem IsCorrespondence.exists_left {X Y : Type*} {R : Set (X × Y)}
    (hR : IsCorrespondence R) (y : Y) : ∃ x : X, (x, y) ∈ R :=
  hR.2 y

/-- Characterization of `Metric.IsCorrespondence` via full relational domain `SetRel.dom` and
codomain `SetRel.cod`. -/
theorem isCorrespondence_iff_dom_cod {X Y : Type*} {R : Set (X × Y)} :
    IsCorrespondence R ↔ SetRel.dom R = Set.univ ∧ SetRel.cod R = Set.univ := by
  simp only [isCorrespondence_iff, Set.eq_univ_iff_forall, SetRel.mem_dom, SetRel.mem_cod]

/-- The empty relation $\emptyset \subseteq X \times Y$ is a correspondence if and only if both
$X$ and $Y$ are empty. -/
theorem isCorrespondence_empty_iff {X Y : Type*} :
    IsCorrespondence (∅ : Set (X × Y)) ↔ IsEmpty X ∧ IsEmpty Y := by
  simp only [isCorrespondence_iff, Set.mem_empty_iff_false, exists_false, isEmpty_iff]

/-- If $R \subseteq X \times Y$ is a correspondence, then $X$ is nonempty if and only if $Y$ is
nonempty. -/
theorem IsCorrespondence.nonempty_iff {X Y : Type*} {R : Set (X × Y)}
    (hR : IsCorrespondence R) : Nonempty X ↔ Nonempty Y :=
  ⟨fun ⟨x⟩ ↦ let ⟨y, _⟩ := hR.1 x; ⟨y⟩, fun ⟨y⟩ ↦ let ⟨x, _⟩ := hR.2 y; ⟨x⟩⟩

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Extended metric distortion $\mathrm{edis}(R) \in [0, \infty]$ of a relation
$R \subseteq X \times Y$ between pseudometric spaces. -/
noncomputable def edistortion (R : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ (p ∈ R) (q ∈ R), edist (dist p.1 q.1) (dist p.2 q.2)

/-- Real metric distortion $\mathrm{dis}(R) = \mathrm{edis}(R).\mathrm{toReal} \in \mathbb{R}$ of a
relation $R \subseteq X \times Y$ between pseudometric spaces. -/
noncomputable def distortion (R : Set (X × Y)) : ℝ :=
  (edistortion R).toReal

/-- Extended map distortion $\mathrm{edis}(f) \in [0, \infty]$ of a map $f : X \to Y$ between
pseudometric spaces. -/
noncomputable def mapEDistortion (f : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (x' : X), edist (dist x x') (dist (f x) (f x'))

/-- Extended pair codistortion $\mathrm{ecodis}(f, g) \in [0, \infty]$ of maps $f : X \to Y$ and
$g : Y \to X$ between pseudometric spaces. -/
noncomputable def pairECodistortion (f : X → Y) (g : Y → X) : ℝ≥0∞ :=
  ⨆ (x : X) (y : Y), edist (dist x (g y)) (dist (f x) y)

/-- Equational unfolding of `Metric.edistortion`. -/
theorem edistortion_def (R : Set (X × Y)) :
    edistortion R = ⨆ (p ∈ R) (q ∈ R), edist (dist p.1 q.1) (dist p.2 q.2) :=
  rfl

/-- Equational unfolding of `Metric.distortion`. -/
theorem distortion_def (R : Set (X × Y)) :
    distortion R = (edistortion R).toReal :=
  rfl

/-- Equational unfolding of `Metric.mapEDistortion`. -/
theorem mapEDistortion_def (f : X → Y) :
    mapEDistortion f = ⨆ (x : X) (x' : X), edist (dist x x') (dist (f x) (f x')) :=
  rfl

/-- Equational unfolding of `Metric.pairECodistortion`. -/
theorem pairECodistortion_def (f : X → Y) (g : Y → X) :
    pairECodistortion f g = ⨆ (x : X) (y : Y), edist (dist x (g y)) (dist (f x) y) :=
  rfl

/-- The extended distortion of the empty relation is zero. -/
@[simp]
theorem edistortion_empty : edistortion (∅ : Set (X × Y)) = 0 := by
  simp [edistortion_def]

/-- The real distortion of the empty relation is zero. -/
@[simp]
theorem distortion_empty : distortion (∅ : Set (X × Y)) = 0 := by
  simp [distortion_def]

/-- Pairwise extended distance deviation of elements in $R$ is bounded by `edistortion R`. -/
theorem edist_dist_le_edistortion {R : Set (X × Y)} {p q : X × Y} (hp : p ∈ R) (hq : q ∈ R) :
    edist (dist p.1 q.1) (dist p.2 q.2) ≤ edistortion R :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)

/-- Universal property of `edistortion R` as a least upper bound in $[0, \infty]$. -/
theorem edistortion_le_iff {R : Set (X × Y)} {c : ℝ≥0∞} :
    edistortion R ≤ c ↔ ∀ p ∈ R, ∀ q ∈ R, edist (dist p.1 q.1) (dist p.2 q.2) ≤ c := by
  simp only [edistortion_def, iSup_le_iff]

/-- Extended distortion is monotone with respect to inclusion of relations. -/
theorem edistortion_mono {R₁ R₂ : Set (X × Y)} (h : R₁ ⊆ R₂) :
    edistortion R₁ ≤ edistortion R₂ :=
  edistortion_le_iff.mpr fun _ hp _ hq ↦ edist_dist_le_edistortion (h hp) (h hq)

/-- Real distortion is always nonnegative. -/
theorem distortion_nonneg (R : Set (X × Y)) : 0 ≤ distortion R :=
  ENNReal.toReal_nonneg

/-- When `edistortion R ≠ ⊤`, `ENNReal.ofReal (distortion R)` recovers `edistortion R`. -/
theorem ofReal_distortion {R : Set (X × Y)} (hR : edistortion R ≠ ⊤) :
    ENNReal.ofReal (distortion R) = edistortion R :=
  ENNReal.ofReal_toReal hR

/-- When `edistortion R ≠ ⊤`, every pair of elements in $R$ has real distance discrepancy at most
`distortion R`. -/
theorem abs_dist_sub_le_distortion {R : Set (X × Y)} (hR : edistortion R ≠ ⊤) {p q : X × Y}
    (hp : p ∈ R) (hq : q ∈ R) :
    |dist p.1 q.1 - dist p.2 q.2| ≤ distortion R := by
  rw [distortion_def]
  have hed : ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ edistortion R := by
    simpa only [edist_dist, Real.dist_eq] using edist_dist_le_edistortion hp hq
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hR hed

/-- Pairwise extended distance deviation under $f$ is bounded by `mapEDistortion f`. -/
theorem edist_dist_le_mapEDistortion (f : X → Y) (x x' : X) :
    edist (dist x x') (dist (f x) (f x')) ≤ mapEDistortion f :=
  le_iSup₂ (f := fun a a' ↦ edist (dist a a') (dist (f a) (f a'))) x x'

/-- Universal property of `mapEDistortion f` as a least upper bound in $[0, \infty]$. -/
theorem mapEDistortion_le_iff {f : X → Y} {c : ℝ≥0∞} :
    mapEDistortion f ≤ c ↔ ∀ x x' : X, edist (dist x x') (dist (f x) (f x')) ≤ c := by
  simp only [mapEDistortion_def, iSup_le_iff]

/-- Cross-distance deviation of $(x, y)$ under $(f, g)$ is bounded by `pairECodistortion f g`. -/
theorem edist_dist_le_pairECodistortion (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    edist (dist x (g y)) (dist (f x) y) ≤ pairECodistortion f g :=
  le_iSup₂ (f := fun a b ↦ edist (dist a (g b)) (dist (f a) b)) x y

/-- Universal property of `pairECodistortion f g` as a least upper bound in $[0, \infty]$. -/
theorem pairECodistortion_le_iff {f : X → Y} {g : Y → X} {c : ℝ≥0∞} :
    pairECodistortion f g ≤ c ↔ ∀ x : X, ∀ y : Y, edist (dist x (g y)) (dist (f x) y) ≤ c := by
  simp only [pairECodistortion_def, iSup_le_iff]

/-- Symmetry of extended pair codistortion under swapping $(f, g) \leftrightarrow (g, f)$. -/
theorem pairECodistortion_comm (f : X → Y) (g : Y → X) :
    pairECodistortion g f = pairECodistortion f g := by
  simp only [pairECodistortion_def]
  rw [iSup_comm]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ ?_
  rw [edist_comm, dist_comm y (f x), dist_comm (g y) x]

end PseudoMetricSpace

/-- Extended correspondence Gromov–Hausdorff distance
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y) \in [0, \infty]$ between pseudometric spaces $X$
and $Y$. -/
noncomputable def correspondenceEGHDist (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : ℝ≥0∞ :=
  (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2

/-- Equational unfolding of `Metric.correspondenceEGHDist`. -/
theorem correspondenceEGHDist_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    correspondenceEGHDist X Y =
      (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2 :=
  rfl

/-- Extended Kalton–Ostrovskii Gromov–Hausdorff distance
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{KO}}(X, Y) \in [0, \infty]$ between pseudometric spaces $X$
and $Y$. -/
noncomputable def kaltonOstrovskiiEGHDist (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : ℝ≥0∞ :=
  (⨅ (f : X → Y) (g : Y → X),
    max (max (mapEDistortion f) (mapEDistortion g)) (pairECodistortion f g)) / 2

/-- Equational unfolding of `Metric.kaltonOstrovskiiEGHDist`. -/
theorem kaltonOstrovskiiEGHDist_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    kaltonOstrovskiiEGHDist X Y =
      (⨅ (f : X → Y) (g : Y → X),
        max (max (mapEDistortion f) (mapEDistortion g)) (pairECodistortion f g)) / 2 :=
  rfl

end Definitions

section CalculusAndKaltonOstrovskii

/-- The diagonal relation $\Delta_X \subseteq X \times X$ is a correspondence on $X$. -/
theorem isCorrespondence_diagonal {X : Type*} : IsCorrespondence (Set.diagonal X) :=
  ⟨fun x ↦ ⟨x, rfl⟩, fun x ↦ ⟨x, rfl⟩⟩

/-- The extended distortion of the diagonal relation $\Delta_X$ is zero. -/
@[simp]
theorem edistortion_diagonal {X : Type*} [PseudoMetricSpace X] :
    edistortion (Set.diagonal X) = 0 := by
  rw [← nonpos_iff_eq_zero, edistortion_le_iff]
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
  obtain rfl : x = x' := hx
  obtain rfl : y = y' := hy
  simp

/-- The real distortion of the diagonal relation $\Delta_X$ is zero. -/
@[simp]
theorem distortion_diagonal {X : Type*} [PseudoMetricSpace X] :
    distortion (Set.diagonal X) = 0 := by
  simp [distortion_def]

/-- The relational inverse `SetRel.inv R` of a correspondence $R \subseteq X \times Y$ is a
correspondence between $Y$ and $X$. -/
theorem IsCorrespondence.inv {X Y : Type*} {R : Set (X × Y)} (hR : IsCorrespondence R) :
    IsCorrespondence (SetRel.inv R) :=
  ⟨hR.2, hR.1⟩

private lemma edistortion_inv_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : edistortion (SetRel.inv R) ≤ edistortion R := by
  rw [edistortion_le_iff]
  rintro ⟨y, x⟩ hp ⟨y', x'⟩ hq
  rw [edist_comm]
  exact edist_dist_le_edistortion (p := (x, y)) (q := (x', y')) hp hq

/-- Relational inversion preserves extended metric distortion. -/
@[simp]
theorem edistortion_inv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : edistortion (SetRel.inv R) = edistortion R :=
  le_antisymm (edistortion_inv_le R)
    (by simpa only [SetRel.inv_inv] using edistortion_inv_le (SetRel.inv R))

/-- Relational inversion preserves real metric distortion. -/
@[simp]
theorem distortion_inv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : distortion (SetRel.inv R) = distortion R := by
  simp [distortion_def]

/-- The relational composite `SetRel.comp R S` of correspondences $R \subseteq X \times Y$ and
$S \subseteq Y \times Z$ is a correspondence between $X$ and $Z$. -/
theorem IsCorrespondence.comp {X Y Z : Type*} {R : Set (X × Y)} {S : Set (Y × Z)}
    (hR : IsCorrespondence R) (hS : IsCorrespondence S) :
    IsCorrespondence (SetRel.comp R S) :=
  ⟨fun x ↦ let ⟨y, hxy⟩ := hR.1 x; let ⟨z, hyz⟩ := hS.1 y; ⟨z, y, hxy, hyz⟩,
   fun z ↦ let ⟨y, hyz⟩ := hS.2 z; let ⟨x, hxy⟩ := hR.2 y; ⟨x, y, hxy, hyz⟩⟩

/-- Subadditivity of extended distortion under relational composition:
$\mathrm{edis}(R \circ S) \le \mathrm{edis}(R) + \mathrm{edis}(S)$. -/
theorem edistortion_comp_le {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (R : Set (X × Y)) (S : Set (Y × Z)) :
    edistortion (SetRel.comp R S) ≤ edistortion R + edistortion S := by
  rw [edistortion_le_iff]
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩ ⟨x', z'⟩ ⟨y', hxy', hyz'⟩
  exact (edist_triangle (dist x x') (dist y y') (dist z z')).trans
    (add_le_add (edist_dist_le_edistortion hxy hxy') (edist_dist_le_edistortion hyz hyz'))

/-- Kalton–Ostrovskii identity: on arbitrary pseudometric spaces $X$ and $Y$ (empty or nonempty),
the extended Kalton–Ostrovskii distance coincides with the extended correspondence
Gromov–Hausdorff distance. -/
theorem kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    kaltonOstrovskiiEGHDist X Y = correspondenceEGHDist X Y := by
  rw [kaltonOstrovskiiEGHDist_def, correspondenceEGHDist_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun R hR ↦ ?_
    let f : X → Y := fun x ↦ (hR.1 x).choose
    let g : Y → X := fun y ↦ (hR.2 y).choose
    have hf : ∀ x : X, (x, f x) ∈ R := fun x ↦ (hR.1 x).choose_spec
    have hg : ∀ y : Y, (g y, y) ∈ R := fun y ↦ (hR.2 y).choose_spec
    refine iInf₂_le_of_le f g (max_le (max_le ?_ ?_) ?_)
    · exact mapEDistortion_le_iff.mpr fun x x' ↦ edist_dist_le_edistortion (hf x) (hf x')
    · refine mapEDistortion_le_iff.mpr fun y y' ↦ ?_
      rw [edist_comm]
      exact edist_dist_le_edistortion (hg y) (hg y')
    · exact pairECodistortion_le_iff.mpr fun x y ↦ edist_dist_le_edistortion (hf x) (hg y)
  · refine le_iInf₂ fun f g ↦ ?_
    let R : Set (X × Y) := Set.range (fun x : X ↦ (x, f x)) ∪ Set.range (fun y : Y ↦ (g y, y))
    have hR : IsCorrespondence R :=
      ⟨fun x ↦ ⟨f x, Or.inl ⟨x, rfl⟩⟩, fun y ↦ ⟨g y, Or.inr ⟨y, rfl⟩⟩⟩
    refine iInf₂_le_of_le R hR (edistortion_le_iff.mpr ?_)
    rintro p (⟨x, rfl⟩ | ⟨y, rfl⟩) q (⟨x', rfl⟩ | ⟨y', rfl⟩)
    · exact (edist_dist_le_mapEDistortion f x x').trans
        (le_max_of_le_left (le_max_left _ _))
    · exact (edist_dist_le_pairECodistortion f g x y').trans (le_max_right _ _)
    · rw [dist_comm (g y) x', dist_comm y (f x')]
      exact (edist_dist_le_pairECodistortion f g x' y).trans (le_max_right _ _)
    · rw [edist_comm]
      exact (edist_dist_le_mapEDistortion g y y').trans
        (le_max_of_le_left (le_max_right _ _))

/-- Self-distance zero for `Metric.correspondenceEGHDist` on any pseudometric space $X$. -/
@[simp]
theorem correspondenceEGHDist_self (X : Type*) [PseudoMetricSpace X] :
    correspondenceEGHDist X X = 0 := by
  rw [correspondenceEGHDist_def]
  have h0 : (⨅ (R : Set (X × X)) (_ : IsCorrespondence R), edistortion R) ≤ 0 :=
    iInf₂_le_of_le (Set.diagonal X) isCorrespondence_diagonal edistortion_diagonal.le
  rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]

private lemma correspondenceEGHDist_comm_le (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    correspondenceEGHDist Y X ≤ correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, correspondenceEGHDist_def]
  gcongr
  exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le (SetRel.inv R) hR.inv (edistortion_inv R).le

/-- Symmetry of `Metric.correspondenceEGHDist` on arbitrary pseudometric spaces $X$ and $Y$. -/
theorem correspondenceEGHDist_comm (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    correspondenceEGHDist X Y = correspondenceEGHDist Y X :=
  le_antisymm (correspondenceEGHDist_comm_le Y X) (correspondenceEGHDist_comm_le X Y)

/-- Triangle inequality for `Metric.correspondenceEGHDist` on arbitrary pseudometric spaces
$X$, $Y$, and $Z$. -/
theorem correspondenceEGHDist_triangle (X Y Z : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] :
    correspondenceEGHDist X Z ≤ correspondenceEGHDist X Y + correspondenceEGHDist Y Z := by
  rw [correspondenceEGHDist_def, correspondenceEGHDist_def, correspondenceEGHDist_def,
    ← ENNReal.add_div]
  gcongr
  by_cases hXY : ∃ R : Set (X × Y), IsCorrespondence R
  · by_cases hYZ : ∃ S : Set (Y × Z), IsCorrespondence S
    · obtain ⟨R₀, hR₀⟩ := hXY
      obtain ⟨S₀, hS₀⟩ := hYZ
      let _ : Nonempty {R : Set (X × Y) // IsCorrespondence R} := ⟨⟨R₀, hR₀⟩⟩
      let _ : Nonempty {S : Set (Y × Z) // IsCorrespondence S} := ⟨⟨S₀, hS₀⟩⟩
      have hsub₁ : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) =
          ⨅ R : {R : Set (X × Y) // IsCorrespondence R}, edistortion R.val :=
        le_antisymm (le_iInf fun R ↦ iInf₂_le R.val R.property)
          (le_iInf₂ fun R hR ↦ iInf_le (fun R : {R : Set (X × Y) // IsCorrespondence R} ↦
            edistortion R.val) ⟨R, hR⟩)
      have hsub₂ : (⨅ (S : Set (Y × Z)) (_ : IsCorrespondence S), edistortion S) =
          ⨅ S : {S : Set (Y × Z) // IsCorrespondence S}, edistortion S.val :=
        le_antisymm (le_iInf fun S ↦ iInf₂_le S.val S.property)
          (le_iInf₂ fun S hS ↦ iInf_le (fun S : {S : Set (Y × Z) // IsCorrespondence S} ↦
            edistortion S.val) ⟨S, hS⟩)
      rw [hsub₁, hsub₂, ENNReal.iInf_add]
      refine le_iInf fun R ↦ ?_
      rw [ENNReal.add_iInf]
      exact le_iInf fun S ↦ iInf₂_le_of_le (SetRel.comp R.val S.val) (R.property.comp S.property)
        (edistortion_comp_le R.val S.val)
    · push Not at hYZ
      have htop : (⨅ (S : Set (Y × Z)) (_ : IsCorrespondence S), edistortion S) = ⊤ :=
        iInf_eq_top.mpr fun S ↦ iInf_eq_top.mpr fun hS ↦ (hYZ S hS).elim
      rw [htop, add_top]
      exact le_top
  · push Not at hXY
    have htop : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) = ⊤ :=
      iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦ (hXY R hR).elim
    rw [htop, top_add]
    exact le_top

end CalculusAndKaltonOstrovskii

section CoverApproximation

variable {X : Type*} [PseudoMetricSpace X]

/-- Canonical proximity relation $\{(u, x) \in s \times X : \mathrm{dist}(u, x) \le \varepsilon\}$
between a subset $s \subseteq X$ and the ambient pseudometric space $X$. -/
def coverCorrespondence (ε : ℝ≥0) (s : Set X) : Set (s × X) :=
  {p | dist (p.1 : X) p.2 ≤ ε}

/-- Equational unfolding of `Metric.coverCorrespondence`. -/
theorem coverCorrespondence_def (ε : ℝ≥0) (s : Set X) :
    coverCorrespondence ε s = {p | dist (p.1 : X) p.2 ≤ ε} :=
  rfl

/-- Membership characterization for `Metric.coverCorrespondence`. -/
@[simp, grind =]
theorem mem_coverCorrespondence_iff {ε : ℝ≥0} {s : Set X} {p : s × X} :
    p ∈ coverCorrespondence ε s ↔ dist (p.1 : X) p.2 ≤ ε :=
  Iff.rfl

/-- If $s \subseteq X$ is an $\varepsilon$-cover of `Set.univ`, then `coverCorrespondence ε s` is a
correspondence between the subspace $s$ and $X$. -/
theorem IsCover.isCorrespondence_coverCorrespondence {ε : ℝ≥0} {s : Set X}
    (hs : IsCover ε Set.univ s) : IsCorrespondence (coverCorrespondence ε s) := by
  refine ⟨fun u ↦ ⟨(u : X), by simp⟩, fun x ↦ ?_⟩
  have hx := hs.subset_iUnion_closedBall (Set.mem_univ x)
  simp only [Set.mem_iUnion, mem_closedBall, exists_prop] at hx
  obtain ⟨y, hys, hxy⟩ := hx
  exact ⟨⟨y, hys⟩, by simpa only [mem_coverCorrespondence_iff, dist_comm] using hxy⟩

/-- The extended distortion of `coverCorrespondence ε s` is at most $2\varepsilon$. -/
theorem edistortion_coverCorrespondence_le (ε : ℝ≥0) (s : Set X) :
    edistortion (coverCorrespondence ε s) ≤ 2 * (ε : ℝ≥0∞) := by
  rw [edistortion_le_iff]
  rintro ⟨u, x⟩ hux ⟨u', x'⟩ hux'
  rw [mem_coverCorrespondence_iff] at hux hux'
  have habs : |dist u u' - dist x x'| ≤ 2 * (ε : ℝ) := by
    rw [Subtype.dist_eq, abs_sub_le_iff]
    constructor
    · linarith [dist_triangle4 (u : X) x x' (u' : X), dist_comm x' (u' : X)]
    · linarith [dist_triangle4 x (u : X) (u' : X) x', dist_comm x (u : X)]
  calc
    edist (dist u u') (dist x x') = ENNReal.ofReal |dist u u' - dist x x'| := by
      rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (2 * (ε : ℝ)) := ENNReal.ofReal_le_ofReal habs
    _ = 2 * (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

/-- If $s \subseteq X$ is an $\varepsilon$-cover of $X$, then the extended correspondence
Gromov–Hausdorff distance between the subspace $s$ and $X$ is at most $\varepsilon$. -/
theorem IsCover.correspondenceEGHDist_subtype_le {ε : ℝ≥0} {s : Set X}
    (hs : IsCover ε Set.univ s) : correspondenceEGHDist s X ≤ ε := by
  rw [correspondenceEGHDist_def]
  calc
    (⨅ (R : Set (s × X)) (_ : IsCorrespondence R), edistortion R) / 2
      ≤ edistortion (coverCorrespondence ε s) / 2 := by
        gcongr
        exact iInf₂_le (coverCorrespondence ε s) hs.isCorrespondence_coverCorrespondence
    _ ≤ (2 * (ε : ℝ≥0∞)) / 2 := by
        gcongr
        exact edistortion_coverCorrespondence_le ε s
    _ = ε := by
        rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end CoverApproximation

section BoundedFiniteness

/-- Any binary relation $R \subseteq X \times Y$ between bounded pseudometric spaces has finite
extended distortion `edistortion R ≠ ⊤`. -/
theorem edistortion_ne_top_of_boundedSpace {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [BoundedSpace X] [BoundedSpace Y] (R : Set (X × Y)) :
    edistortion R ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (b := ENNReal.ofReal (max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))))
    ENNReal.ofReal_ne_top (edistortion_le_iff.mpr ?_)
  rintro ⟨x, y⟩ - ⟨x', y'⟩ -
  have hx : dist x x' ≤ diam (Set.univ : Set X) :=
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ x')
  have hy : dist y y' ≤ diam (Set.univ : Set Y) :=
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ y) (Set.mem_univ y')
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [ (dist_nonneg : 0 ≤ dist x x'),
      le_max_right (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) ]
  · linarith [ (dist_nonneg : 0 ≤ dist y y'),
      le_max_left (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) ]

/-- Any binary relation $R \subseteq X \times Y$ between compact pseudometric spaces has finite
extended distortion `edistortion R ≠ ⊤`. -/
theorem edistortion_ne_top_of_compactSpace {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [CompactSpace X] [CompactSpace Y] (R : Set (X × Y)) :
    edistortion R ≠ ⊤ := by
  let _ : BoundedSpace X := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  let _ : BoundedSpace Y := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  exact edistortion_ne_top_of_boundedSpace R

end BoundedFiniteness

end Metric

namespace GromovHausdorff

section Realization

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Burago–Burago–Ivanov upper bound: for any correspondence $R \subseteq X \times Y$ between
nonempty compact metric spaces, $\mathrm{d}_{\mathrm{GH}}(X, Y) \le \frac{1}{2}\mathrm{dis}(R)$. -/
theorem ghDist_le_half_distortion {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) :
    ghDist X Y ≤ Metric.distortion R / 2 := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hxy₀⟩ := hR.1 x₀
  let _ : Nonempty R := ⟨⟨(x₀, y₀), hxy₀⟩⟩
  have hD : 0 ≤ Metric.distortion R := Metric.distortion_nonneg R
  have hε : 0 < Metric.distortion R / 2 + δ := by linarith
  let Φ : R → X := fun p ↦ p.val.1
  let Ψ : R → Y := fun p ↦ p.val.2
  have hfin : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_compactSpace R
  have H : ∀ p q : R,
      |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * (Metric.distortion R / 2 + δ) := fun p q ↦ by
    have hpq := Metric.abs_dist_sub_le_distortion hfin p.property q.property
    dsimp only [Φ, Ψ]
    linarith
  let _ : MetricSpace (X ⊕ Y) :=
    Metric.glueMetricApprox Φ Ψ (Metric.distortion R / 2 + δ) hε H
  let Fl : X → X ⊕ Y := Sum.inl
  let Fr : Y → X ⊕ Y := Sum.inr
  have hIl : Isometry Fl := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hIr : Isometry Fr := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine (ghDist_le_hausdorffDist hIl hIr).trans
    (Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hxy⟩ := hR.1 x
    refine ⟨Fr y, Set.mem_range_self y, ?_⟩
    exact (Metric.glueDist_glued_points Φ Ψ (Metric.distortion R / 2 + δ) ⟨(x, y), hxy⟩).le
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hxy⟩ := hR.2 y
    refine ⟨Fl x, Set.mem_range_self x, ?_⟩
    rw [dist_comm]
    exact (Metric.glueDist_glued_points Φ Ψ (Metric.distortion R / 2 + δ) ⟨(x, y), hxy⟩).le

variable (X Y) in
/-- Optimal metric correspondence between nonempty compact metric spaces $X$ and $Y$, cut out in
$X \times Y$ by pairs at distance at most `ghDist X Y` in `OptimalGHCoupling X Y`. -/
noncomputable def optimalCorrespondence : Set (X × Y) :=
  {p | dist (optimalGHInjl X Y p.1) (optimalGHInjr X Y p.2) ≤ ghDist X Y}

variable (X Y) in
/-- Equational unfolding of `GromovHausdorff.optimalCorrespondence`. -/
theorem optimalCorrespondence_def :
    optimalCorrespondence X Y =
      {p | dist (optimalGHInjl X Y p.1) (optimalGHInjr X Y p.2) ≤ ghDist X Y} :=
  rfl

/-- Membership characterization for `GromovHausdorff.optimalCorrespondence`. -/
@[simp, grind =]
theorem mem_optimalCorrespondence_iff {p : X × Y} :
    p ∈ optimalCorrespondence X Y ↔
      dist (optimalGHInjl X Y p.1) (optimalGHInjr X Y p.2) ≤ ghDist X Y :=
  Iff.rfl

variable (X Y) in
/-- `GromovHausdorff.optimalCorrespondence X Y` is a metric correspondence between $X$ and $Y$. -/
theorem isCorrespondence_optimalCorrespondence :
    Metric.IsCorrespondence (optimalCorrespondence X Y) := by
  let i := optimalGHInjl X Y
  let j := optimalGHInjr X Y
  have hi : Isometry i := isometry_optimalGHInjl X Y
  have hj : Isometry j := isometry_optimalGHInjr X Y
  have hcomp_i : IsCompact (Set.range i) := isCompact_range hi.continuous
  have hcomp_j : IsCompact (Set.range j) := isCompact_range hj.continuous
  have hfin : Metric.hausdorffEDist (Set.range i) (Set.range j) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty i)
      (Set.range_nonempty j) hcomp_i.isBounded hcomp_j.isBounded
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, ⟨y, rfl⟩, hdist⟩ := hcomp_j.exists_infDist_eq_dist (Set.range_nonempty j) (i x)
    refine ⟨y, ?_⟩
    rw [mem_optimalCorrespondence_iff, ← hausdorffDist_optimal, ← hdist]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) hfin
  · have hfin' : Metric.hausdorffEDist (Set.range j) (Set.range i) ≠ ⊤ := by
      rwa [Metric.hausdorffEDist_comm]
    obtain ⟨z, ⟨x, rfl⟩, hdist⟩ := hcomp_i.exists_infDist_eq_dist (Set.range_nonempty i) (j y)
    refine ⟨x, ?_⟩
    rw [mem_optimalCorrespondence_iff, dist_comm, ← hausdorffDist_optimal,
      Metric.hausdorffDist_comm, ← hdist]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfin'

private lemma edistortion_optimalCorrespondence_le :
    Metric.edistortion (optimalCorrespondence X Y) ≤ ENNReal.ofReal (2 * ghDist X Y) := by
  rw [Metric.edistortion_le_iff]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
  rw [mem_optimalCorrespondence_iff] at hp hq
  have hi := (isometry_optimalGHInjl X Y).dist_eq x x'
  have hj := (isometry_optimalGHInjr X Y).dist_eq y y'
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
  · linarith [dist_triangle4 (optimalGHInjl X Y x) (optimalGHInjr X Y y)
      (optimalGHInjr X Y y') (optimalGHInjl X Y x'),
      dist_comm (optimalGHInjr X Y y') (optimalGHInjl X Y x')]
  · linarith [dist_triangle4 (optimalGHInjr X Y y) (optimalGHInjl X Y x)
      (optimalGHInjl X Y x') (optimalGHInjr X Y y'),
      dist_comm (optimalGHInjr X Y y) (optimalGHInjl X Y x)]

variable (X Y) in
/-- The extended distortion of `optimalCorrespondence X Y` equals
`ENNReal.ofReal (2 * ghDist X Y)`. -/
theorem edistortion_optimalCorrespondence :
    Metric.edistortion (optimalCorrespondence X Y) = ENNReal.ofReal (2 * ghDist X Y) := by
  refine le_antisymm edistortion_optimalCorrespondence_le ?_
  have hle := ghDist_le_half_distortion (isCorrespondence_optimalCorrespondence X Y)
  have hfin : Metric.edistortion (optimalCorrespondence X Y) ≠ ⊤ :=
    Metric.edistortion_ne_top_of_compactSpace (optimalCorrespondence X Y)
  rw [← Metric.ofReal_distortion hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable (X Y) in
/-- The real distortion of `optimalCorrespondence X Y` equals `2 * ghDist X Y`. -/
theorem distortion_optimalCorrespondence :
    Metric.distortion (optimalCorrespondence X Y) = 2 * ghDist X Y := by
  have hgh : 0 ≤ ghDist X Y := dist_nonneg
  rw [Metric.distortion_def, edistortion_optimalCorrespondence,
    ENNReal.toReal_ofReal (by positivity)]

variable (X Y) in
/-- Burago–Burago–Ivanov correspondence realization: on nonempty compact metric spaces $X$ and $Y$,
`Metric.correspondenceEGHDist X Y` coincides with `ENNReal.ofReal (ghDist X Y)`. -/
theorem correspondenceEGHDist_eq_ofReal_ghDist :
    Metric.correspondenceEGHDist X Y = ENNReal.ofReal (ghDist X Y) := by
  have h2 : ENNReal.ofReal (2 * ghDist X Y) / 2 = ENNReal.ofReal (ghDist X Y) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [Metric.correspondenceEGHDist_def, ← h2]
  refine le_antisymm ?_ ?_
  · gcongr
    exact iInf₂_le_of_le (optimalCorrespondence X Y)
      (isCorrespondence_optimalCorrespondence X Y) edistortion_optimalCorrespondence_le
  · gcongr
    refine le_iInf₂ fun R hR ↦ ?_
    have hle := ghDist_le_half_distortion hR
    rw [← Metric.ofReal_distortion (Metric.edistortion_ne_top_of_compactSpace R)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

variable (X Y) in
/-- Real Gromov–Hausdorff distance recovered as the `.toReal` projection of
`Metric.correspondenceEGHDist X Y`. -/
theorem ghDist_eq_toReal_correspondenceEGHDist :
    ghDist X Y = (Metric.correspondenceEGHDist X Y).toReal := by
  have hgh : 0 ≤ ghDist X Y := dist_nonneg
  rw [correspondenceEGHDist_eq_ofReal_ghDist, ENNReal.toReal_ofReal hgh]

end Realization

section IntervalWitnesses

/-- The compact real interval $[0, 2]$ is nonempty. -/
scoped instance instNonemptyIccZeroTwo : Nonempty (Set.Icc (0 : ℝ) 2) :=
  ⟨⟨0, by norm_num⟩⟩

/-- The compact real interval $[1, 2]$ is nonempty. -/
scoped instance instNonemptyIccOneTwo : Nonempty (Set.Icc (1 : ℝ) 2) :=
  ⟨⟨1, by norm_num⟩⟩

/-- The compact intervals $[0, 1]$ and $[1, 2]$ are isometric and therefore have Gromov–Hausdorff
distance zero. -/
theorem ghDist_Icc_zero_one_one_two :
    ghDist (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 2) = 0 := by
  let e : Set.Icc (0 : ℝ) 1 ≃ᵢ Set.Icc (1 : ℝ) 2 :=
    { toFun := fun x ↦ ⟨(x : ℝ) + 1, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩
      invFun := fun y ↦ ⟨(y : ℝ) - 1, ⟨by linarith [y.property.1], by linarith [y.property.2]⟩⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right (x : ℝ) 1)
      right_inv := fun y ↦ Subtype.ext (sub_add_cancel (y : ℝ) 1)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        simp only [Subtype.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub] }
  have heq : toGHSpace (Set.Icc (0 : ℝ) 1) = toGHSpace (Set.Icc (1 : ℝ) 2) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩
  simp [ghDist, heq]

/-- The compact intervals $[0, 1]$ and $[0, 2]$ have strictly positive Gromov–Hausdorff distance. -/
theorem ghDist_Icc_zero_one_zero_two_pos :
    0 < ghDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) := by
  rw [ghDist, dist_pos, Ne, toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  rintro ⟨e⟩
  let p₀ : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num⟩
  let p₂ : Set.Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
  let u : Set.Icc (0 : ℝ) 1 := e.symm p₀
  let v : Set.Icc (0 : ℝ) 1 := e.symm p₂
  have hdist : dist u v = 2 := by
    rw [e.symm.dist_eq p₀ p₂, Subtype.dist_eq, Real.dist_eq]
    norm_num [p₀, p₂]
  have hle : dist u v ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [u.property.1, v.property.2], by linarith [u.property.2, v.property.1]⟩
  linarith

end IntervalWitnesses

end GromovHausdorff
