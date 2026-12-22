module

public import PaperLib.Topology.MetricSpace.Correspondence
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.MetricSpace.Thickening

/-!
# Canonical Hausdorff Geodesics and Subset Realizations Over the Real Line

This module develops closed $r$-ball thickenings, the Ivanov–Mikhailov–Tuzhilin canonical Hausdorff
geodesic between nonempty closed subsets of a proper geodesic metric space, coarse surjectivity of
rough isometric maps $g: \mathbb{R} \to \mathbb{R}$ with optimal radius $\sigma / 2$, the exact
Gromov–Hausdorff vs. Hausdorff distance identity $d_{\mathrm{GH}}(X, \mathbb{R}) =
d_{\mathrm{H}}(X, \mathbb{R})$ for arbitrary subsets $X \subseteq \mathbb{R}$, and periodic integer
interval thickenings $\mathbb{Z}_t = \bigcup_{n \in \mathbb{Z}} [n - t, n + t]$.

## Main declarations

- `Metric.closedBallUnion`: closed $r$-neighborhood $B_r(A) = \bigcup_{a \in A} B_r(a)$, with
  `Metric.closedBallUnion_eq_cthickening`, `Metric.isClosed_closedBallUnion`,
  `Metric.closedBallUnion_zero`, `Metric.hausdorffEDist_le_ofReal_iff_subset_closedBallUnion`,
  `Metric.hausdorffDist_le_iff_subset_closedBallUnion`,
  `Metric.hausdorffEDist_eq_zero_iff_eq_of_isClosed`, and
  `Metric.hausdorffDist_eq_zero_iff_eq_of_isClosed`.
- `Metric.canonicalHausdorffGeodesic`, `Metric.canonicalHausdorffGeodesicCloseds`: canonical
  Hausdorff geodesic $C_t = B_t(A) \cap B_{d - t}(B)$ bundled in `TopologicalSpace.Closeds X`.
- `Metric.isClosed_canonicalHausdorffGeodesic`, `Metric.canonicalHausdorffGeodesic_nonempty`,
  `Metric.canonicalHausdorffGeodesic_zero`, `Metric.canonicalHausdorffGeodesic_self`,
  `Metric.canonicalHausdorffGeodesic_subset_closedBallUnion_right`,
  `Metric.canonicalHausdorffGeodesic_subset_closedBallUnion_left`,
  `Metric.hausdorffEDist_canonicalHausdorffGeodesic`,
  `Metric.hausdorffDist_canonicalHausdorffGeodesic`,
  `Metric.edist_canonicalHausdorffGeodesicCloseds`: the Ivanov–Mikhailov–Tuzhilin theorem showing
  that $t \mapsto C_t$ is a shortest curve in $\mathcal{C}(X)$.
- `Metric.exists_abs_sub_le_half_add_of_abs_sub_le`,
  `Metric.correspondenceEGHDist_subtype_le_hausdorffEDist`,
  `Metric.correspondenceEGHDist_subtype_real_eq_hausdorffEDist`: coarse surjectivity of rough
  isometric self-maps of $\mathbb{R}$ within $\sigma / 2 + \varepsilon$, general subset realization
  upper bound, and the identity $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, \mathbb{R}) =
  \mathrm{ed}_{\mathrm{H}}(X, \mathbb{R})$ for every subset $X \subseteq \mathbb{R}$.
- `Metric.nonempty_of_correspondenceEGHDist_real_lt_top`,
  `Metric.correspondenceEGHDist_canonicalHausdorffGeodesic_real`: the Ivanov–Mikhailov–Tuzhilin
  real-line Hausdorff geodesic theorem showing that for every closed subset $X \subseteq \mathbb{R}$
  at finite Gromov–Hausdorff distance from $\mathbb{R}$, the canonical Hausdorff geodesic from $X$
  to $\mathbb{R}$ is a shortest curve for the Gromov–Hausdorff distance.
- `Metric.intIntervalUnion`, `Metric.isClosed_intIntervalUnion`,
  `Metric.intIntervalUnion_one_half`, `Metric.hausdorffEDist_intIntervalUnion_univ`,
  `Metric.closedBallUnion_intIntervalUnion`, `Metric.correspondenceEGHDist_intIntervalUnion`,
  `Metric.correspondenceEGHDist_intIntervalUnion_real`: periodic integer interval thickenings
  $\mathbb{Z}_t$ for $t \in [0, 1 / 2]$ and their exact Gromov–Hausdorff distances.

## Source correspondence

-
  `Metric.closedBallUnion`, `Metric.closedBallUnion_def`, `Metric.mem_closedBallUnion_iff`,
  `Metric.self_subset_closedBallUnion`, `Metric.closedBallUnion_mono`,
  `Metric.closedBallUnion_subset_closedBallUnion`, `Metric.closedBallUnion_univ`,
  `Metric.canonicalHausdorffGeodesic`, `Metric.canonicalHausdorffGeodesic_def`,
  `Metric.mem_canonicalHausdorffGeodesic_iff`, `Metric.canonicalHausdorffGeodesicCloseds`,
  `Metric.canonicalHausdorffGeodesicCloseds_def`, `Metric.coe_canonicalHausdorffGeodesicCloseds`
-
  `Metric.closedBallUnion_eq_cthickening`, `Metric.isClosed_closedBallUnion`,
  `Metric.closedBallUnion_zero`,
  `Metric.hausdorffEDist_le_ofReal_iff_subset_closedBallUnion`,
  `Metric.hausdorffDist_le_iff_subset_closedBallUnion`,
  `Metric.hausdorffEDist_eq_zero_iff_eq_of_isClosed`,
  `Metric.hausdorffDist_eq_zero_iff_eq_of_isClosed`
-
  `Metric.isClosed_canonicalHausdorffGeodesic`, `Metric.canonicalHausdorffGeodesic_zero`,
  `Metric.canonicalHausdorffGeodesic_self`,
  `Metric.canonicalHausdorffGeodesic_subset_closedBallUnion_right`,
  `Metric.canonicalHausdorffGeodesic_subset_closedBallUnion_left`,
  `Metric.canonicalHausdorffGeodesic_nonempty`,
  `Metric.hausdorffEDist_canonicalHausdorffGeodesic_le`,
  `Metric.hausdorffEDist_canonicalHausdorffGeodesic`,
  `Metric.hausdorffDist_canonicalHausdorffGeodesic`,
  `Metric.edist_canonicalHausdorffGeodesicCloseds`
-
  `Metric.exists_abs_sub_le_half_add_of_abs_sub_le`, `Metric.correspondenceEGHDist_congr_right`,
  `Metric.correspondenceEGHDist_subtype_le_hausdorffEDist`,
  `Metric.correspondenceEGHDist_subtype_real_eq_hausdorffEDist`
-
  `Metric.nonempty_of_correspondenceEGHDist_real_lt_top`,
  `Metric.canonicalHausdorffGeodesic_univ_right`,
  `Metric.correspondenceEGHDist_canonicalHausdorffGeodesic_real`
-
  `Metric.intIntervalUnion`, `Metric.intIntervalUnion_def`, `Metric.mem_intIntervalUnion_iff`,
  `Metric.intIntervalUnion_nonempty`, `Metric.isClosed_intIntervalUnion`,
  `Metric.intIntervalUnion_one_half`, `Metric.closedBallUnion_intIntervalUnion`,
  `Metric.hausdorffEDist_intIntervalUnion_univ`, `Metric.hausdorffDist_intIntervalUnion_univ`,
  `Metric.canonicalHausdorffGeodesic_intIntervalUnion_zero`,
  `Metric.correspondenceEGHDist_intIntervalUnion`,
  `Metric.correspondenceEGHDist_intIntervalUnion_real`

## References

* Ivan N. Mikhailov, *Geodesic in the Gromov-Hausdorff class for which the real line is an
  interior point*, arXiv:2510.22707 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Metric

/-! ### Closed $r$-neighborhoods and canonical Hausdorff geodesics -/

section ClosedBallUnionPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed $r$-neighborhood $B_r(A) = \bigcup_{a \in A} B_r(a)$ of a subset $A \subseteq X$ in a
pseudometric space. -/
def closedBallUnion (r : ℝ) (A : Set X) : Set X := ⋃ a ∈ A, Metric.closedBall a r

/-- Equational unfolding of `Metric.closedBallUnion`. -/
theorem closedBallUnion_def (r : ℝ) (A : Set X) :
    closedBallUnion r A = ⋃ a ∈ A, Metric.closedBall a r := rfl

/-- Membership characterization for `Metric.closedBallUnion`. -/
@[simp, grind =]
theorem mem_closedBallUnion_iff {r : ℝ} {A : Set X} {x : X} :
    x ∈ closedBallUnion r A ↔ ∃ a ∈ A, dist x a ≤ r := by simp [closedBallUnion_def]

/-- For $r \ge 0$, every subset $A \subseteq X$ is contained in `closedBallUnion r A`. -/
theorem self_subset_closedBallUnion {r : ℝ} (hr : 0 ≤ r) (A : Set X) : A ⊆ closedBallUnion r A :=
  fun a ha ↦ mem_closedBallUnion_iff.mpr ⟨a, ha, by simpa using hr⟩

/-- Monotonicity of `closedBallUnion` in the radius $r$. -/
theorem closedBallUnion_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (A : Set X) :
    closedBallUnion r₁ A ⊆ closedBallUnion r₂ A :=
  fun _ hx ↦ let ⟨a, ha, hxa⟩ := mem_closedBallUnion_iff.mp hx
    mem_closedBallUnion_iff.mpr ⟨a, ha, hxa.trans hr⟩

/-- Monotonicity of `closedBallUnion` with respect to set inclusion. -/
theorem closedBallUnion_subset_closedBallUnion (r : ℝ) {A B : Set X} (hAB : A ⊆ B) :
    closedBallUnion r A ⊆ closedBallUnion r B :=
  fun _ hx ↦ let ⟨a, ha, hxa⟩ := mem_closedBallUnion_iff.mp hx
    mem_closedBallUnion_iff.mpr ⟨a, hAB ha, hxa⟩

/-- For $r \ge 0$, the closed $r$-neighborhood of `Set.univ` is `Set.univ`. -/
theorem closedBallUnion_univ {r : ℝ} (hr : 0 ≤ r) :
    closedBallUnion r (Set.univ : Set X) = Set.univ :=
  Set.eq_univ_of_univ_subset (self_subset_closedBallUnion hr Set.univ)

/-- For any closed subset $A \subseteq X$ of a pseudometric space, `closedBallUnion 0 A = A`. -/
theorem closedBallUnion_zero {A : Set X} (hA : IsClosed A) : closedBallUnion 0 A = A := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (self_subset_closedBallUnion le_rfl A)
  obtain ⟨a, ha, hxa⟩ := mem_closedBallUnion_iff.mp hx
  rw [mem_iff_infEDist_zero_of_closed hA, ← nonpos_iff_eq_zero]
  exact (infEDist_le_edist_of_mem ha).trans (edist_dist x a ▸ (ENNReal.ofReal_eq_zero.mpr hxa).le)

/-- Canonical Hausdorff geodesic $C_t = B_t(A) \cap B_{d - t}(B)$ at time $t \in \mathbb{R}$
joining subsets $A, B \subseteq X$, where $d = \mathrm{d}_{\mathrm{H}}(A, B)$. -/
noncomputable def canonicalHausdorffGeodesic (A B : Set X) (t : ℝ) : Set X :=
  closedBallUnion t A ∩ closedBallUnion (Metric.hausdorffDist A B - t) B

/-- Equational unfolding of `Metric.canonicalHausdorffGeodesic`. -/
theorem canonicalHausdorffGeodesic_def (A B : Set X) (t : ℝ) :
    canonicalHausdorffGeodesic A B t =
      closedBallUnion t A ∩ closedBallUnion (Metric.hausdorffDist A B - t) B :=
  rfl

/-- Membership characterization for `Metric.canonicalHausdorffGeodesic`. -/
@[simp, grind =]
theorem mem_canonicalHausdorffGeodesic_iff {A B : Set X} {t : ℝ} {x : X} :
    x ∈ canonicalHausdorffGeodesic A B t ↔
      (∃ a ∈ A, dist x a ≤ t) ∧ ∃ b ∈ B, dist x b ≤ Metric.hausdorffDist A B - t := by
  simp [canonicalHausdorffGeodesic_def]

/-- When the target set is `Set.univ` and $t \le \mathrm{d}_{\mathrm{H}}(X, \mathrm{Set.univ})$,
`canonicalHausdorffGeodesic X Set.univ t` reduces to `closedBallUnion t X`. -/
theorem canonicalHausdorffGeodesic_univ_right (A : Set X) {t : ℝ}
    (ht : t ≤ Metric.hausdorffDist A (Set.univ : Set X)) :
    canonicalHausdorffGeodesic A (Set.univ : Set X) t = closedBallUnion t A := by
  rw [canonicalHausdorffGeodesic_def, closedBallUnion_univ (sub_nonneg.mpr ht), Set.inter_univ]

end ClosedBallUnionPseudo

section ClosedBallUnionMetric

variable {X : Type*} [MetricSpace X]

/-- Two closed subsets of a metric space have extended Hausdorff distance zero if and only if they
are equal. -/
theorem hausdorffEDist_eq_zero_iff_eq_of_isClosed {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) : Metric.hausdorffEDist A B = 0 ↔ A = B := by
  rw [Metric.hausdorffEDist_zero_iff_closure_eq_closure, hA.closure_eq, hB.closure_eq]

/-- Two closed subsets of a metric space at finite extended Hausdorff distance have real Hausdorff
distance zero if and only if they are equal. -/
theorem hausdorffDist_eq_zero_iff_eq_of_isClosed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) : Metric.hausdorffDist A B = 0 ↔ A = B := by
  rw [Metric.hausdorffDist, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    hausdorffEDist_eq_zero_iff_eq_of_isClosed hA hB]

end ClosedBallUnionMetric

section ClosedBallUnionProper

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space, for any nonempty closed subset $A \subseteq X$ and $r \ge 0$, the
union of closed balls `closedBallUnion r A` coincides with `Metric.cthickening r A`. -/
theorem closedBallUnion_eq_cthickening {A : Set X} {r : ℝ} (hA : IsClosed A) (hAne : A.Nonempty)
    (hr : 0 ≤ r) : closedBallUnion r A = Metric.cthickening r A := by
  ext x
  rw [mem_closedBallUnion_iff, TauCeti.mem_cthickening_iff_infDist_le hAne hr]
  refine ⟨fun ⟨a, ha, hxa⟩ ↦ (infDist_le_dist_of_mem ha).trans hxa, fun hx ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := hA.exists_infDist_eq_dist hAne x
  exact ⟨a, ha, hxa ▸ hx⟩

/-- In a proper metric space, for any nonempty closed subset $A \subseteq X$ and $r \ge 0$,
`closedBallUnion r A` is closed. -/
theorem isClosed_closedBallUnion {A : Set X} {r : ℝ} (hA : IsClosed A) (hAne : A.Nonempty)
    (hr : 0 ≤ r) : IsClosed (closedBallUnion r A) :=
  closedBallUnion_eq_cthickening hA hAne hr ▸ isClosed_cthickening

/-- In a proper metric space, nonempty closed subsets $A, B \subseteq X$ satisfy
$\mathrm{ed}_{\mathrm{H}}(A, B) \le \mathrm{ENNReal.ofReal}(r)$ for $r \ge 0$ if and only if
$A \subseteq B_r(B)$ and $B \subseteq B_r(A)$. -/
theorem hausdorffEDist_le_ofReal_iff_subset_closedBallUnion {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffEDist A B ≤ ENNReal.ofReal r ↔
      A ⊆ closedBallUnion r B ∧ B ⊆ closedBallUnion r A := by
  rw [closedBallUnion_eq_cthickening hB hBne hr, closedBallUnion_eq_cthickening hA hAne hr]
  refine ⟨fun h ↦ ⟨fun a ha ↦ mem_cthickening_iff.mpr
      ((Metric.infEDist_le_hausdorffEDist_of_mem ha).trans h),
    fun b hb ↦ mem_cthickening_iff.mpr
      ((Metric.infEDist_le_hausdorffEDist_of_mem hb).trans (by rwa [Metric.hausdorffEDist_comm]))⟩,
    fun ⟨hAB, hBA⟩ ↦ Metric.hausdorffEDist_le_of_infEDist
      (fun a ha ↦ mem_cthickening_iff.mp (hAB ha))
      (fun b hb ↦ mem_cthickening_iff.mp (hBA hb))⟩

/-- In a proper metric space, nonempty closed subsets $A, B \subseteq X$ at finite extended
Hausdorff distance satisfy $\mathrm{d}_{\mathrm{H}}(A, B) \le r$ for $r \ge 0$ if and only if
$A \subseteq B_r(B)$ and $B \subseteq B_r(A)$. -/
theorem hausdorffDist_le_iff_subset_closedBallUnion {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffDist A B ≤ r ↔ A ⊆ closedBallUnion r B ∧ B ⊆ closedBallUnion r A := by
  rw [Metric.hausdorffDist, ← ENNReal.le_ofReal_iff_toReal_le hfin hr,
    hausdorffEDist_le_ofReal_iff_subset_closedBallUnion hA hB hAne hBne hr]

private lemma subset_closedBallUnion_hausdorffDist {A B : Set X} (hB : IsClosed B)
    (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    A ⊆ closedBallUnion (Metric.hausdorffDist A B) B := fun a ha ↦
  let ⟨b, hb, hab⟩ := hB.exists_infDist_eq_dist hBne a
  mem_closedBallUnion_iff.mpr ⟨b, hb, hab ▸ Metric.infDist_le_hausdorffDist_of_mem ha hfin⟩

/-- In a proper metric space, for nonempty closed subsets $A, B \subseteq X$ and
$t \in [0, \mathrm{d}_{\mathrm{H}}(A, B)]$, `canonicalHausdorffGeodesic A B t` is closed. -/
theorem isClosed_canonicalHausdorffGeodesic {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    IsClosed (canonicalHausdorffGeodesic A B t) :=
  (isClosed_closedBallUnion hA hAne ht.1).inter
    (isClosed_closedBallUnion hB hBne (sub_nonneg.mpr ht.2))

/-- At $t = 0$, the canonical Hausdorff geodesic between closed subsets $A, B \subseteq X$ with
$B$ nonempty and $\mathrm{ed}_{\mathrm{H}}(A, B) < \infty$ equals $A$. -/
theorem canonicalHausdorffGeodesic_zero {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    canonicalHausdorffGeodesic A B 0 = A := by
  rw [canonicalHausdorffGeodesic_def, closedBallUnion_zero hA, sub_zero]
  exact Set.inter_eq_left.mpr (subset_closedBallUnion_hausdorffDist hB hBne hfin)

/-- At $t = \mathrm{d}_{\mathrm{H}}(A, B)$, the canonical Hausdorff geodesic between closed subsets
$A, B \subseteq X$ with $A$ nonempty and $\mathrm{ed}_{\mathrm{H}}(A, B) < \infty$ equals $B$. -/
theorem canonicalHausdorffGeodesic_self {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    canonicalHausdorffGeodesic A B (Metric.hausdorffDist A B) = B := by
  rw [canonicalHausdorffGeodesic_def, sub_self, closedBallUnion_zero hB, Metric.hausdorffDist_comm]
  exact Set.inter_eq_right.mpr
    (subset_closedBallUnion_hausdorffDist hA hAne (by rwa [Metric.hausdorffEDist_comm]))

/-- Canonical Hausdorff geodesic bundled as a curve in `TopologicalSpace.Closeds X` on the
parameter interval $[0, \mathrm{d}_{\mathrm{H}}(A, B)]$. -/
noncomputable def canonicalHausdorffGeodesicCloseds {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (t : Set.Icc 0 (Metric.hausdorffDist A B)) : TopologicalSpace.Closeds X :=
  ⟨canonicalHausdorffGeodesic A B t, isClosed_canonicalHausdorffGeodesic hA hB hAne hBne t.property⟩

/-- Equational unfolding of `Metric.canonicalHausdorffGeodesicCloseds`. -/
theorem canonicalHausdorffGeodesicCloseds_def {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (t : Set.Icc 0 (Metric.hausdorffDist A B)) :
    canonicalHausdorffGeodesicCloseds hA hB hAne hBne t =
      ⟨canonicalHausdorffGeodesic A B t, isClosed_canonicalHausdorffGeodesic hA hB hAne hBne
          t.property⟩ :=
  rfl

/-- Coercion of `canonicalHausdorffGeodesicCloseds` to `Set X`. -/
@[simp, grind =]
theorem coe_canonicalHausdorffGeodesicCloseds {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (t : Set.Icc 0 (Metric.hausdorffDist A B)) :
    (canonicalHausdorffGeodesicCloseds hA hB hAne hBne t : Set X) =
      canonicalHausdorffGeodesic A B t := rfl

end ClosedBallUnionProper

section HausdorffGeodesicSpace

private lemma exists_dist_eq_sub_of_lt_dist {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {x z : X} {r : ℝ} (hr : 0 ≤ r) (hlt : r < dist x z) :
    ∃ y : X, dist x y = dist x z - r ∧ dist y z = r := by
  have hL : 0 < dist x z := lt_of_le_of_lt hr hlt
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z
  let lam : ℝ := (dist x z - r) / dist x z
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hlt.le) hL.le, (div_le_one hL).mpr (by linarith)⟩
  refine ⟨γ lam, ?_, ?_⟩
  · rw [hγ.dist_source_apply hlam]
    exact div_mul_cancel₀ _ hL.ne'
  · rw [hγ.dist_apply_target hlam]
    have h1 : 1 - lam = r / dist x z := by dsimp only [lam]; field_simp [hL.ne']; ring
    rw [h1, div_mul_cancel₀ _ hL.ne']

private lemma eq_ofReal_abs_sub_of_le {F : ℝ → ℝ → ℝ≥0∞} {d : ℝ} (hd : 0 ≤ d)
    (hcomm : ∀ u v, F u v = F v u) (htri : ∀ u v w, F u w ≤ F u v + F v w)
    (h0d : F 0 d = ENNReal.ofReal d)
    (hub : ∀ {u v}, u ∈ Set.Icc 0 d → v ∈ Set.Icc 0 d → F u v ≤ ENNReal.ofReal |u - v|)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 d) (ht : t ∈ Set.Icc 0 d) :
    F s t = ENNReal.ofReal |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [hcomm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have h0s : F 0 s ≤ ENNReal.ofReal s := by
    simpa [abs_of_nonneg hs.1] using hub ⟨le_rfl, hd⟩ hs
  have hst_le : F s t ≤ ENNReal.ofReal (t - s) := by
    have h := hub hs ht; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  have htd : F t d ≤ ENNReal.ofReal (d - t) := by
    have h := hub ht ⟨hd, le_rfl⟩; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  have hsum_eq : ENNReal.ofReal s + ENNReal.ofReal (t - s) + ENNReal.ofReal (d - t) =
      ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_add hs.1 (sub_nonneg.mpr hst),
      ← ENNReal.ofReal_add (by linarith [hs.1]) (sub_nonneg.mpr ht.2)]
    congr 1; ring
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases hst_le.lt_or_eq with hlt | heq
  · exfalso
    have hac : F 0 s + F t d ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
        (add_le_add h0s htd)
    have hstrict : F 0 s + F t d + F s t <
        ENNReal.ofReal s + ENNReal.ofReal (d - t) + ENNReal.ofReal (t - s) :=
      (ENNReal.add_lt_add_left hac hlt).trans_le (add_le_add (add_le_add h0s htd) le_rfl)
    have hle : ENNReal.ofReal s + ENNReal.ofReal (d - t) + ENNReal.ofReal (t - s) ≤
        F 0 s + F t d + F s t := by
      calc
        ENNReal.ofReal s + ENNReal.ofReal (d - t) + ENNReal.ofReal (t - s)
          = ENNReal.ofReal s + ENNReal.ofReal (t - s) + ENNReal.ofReal (d - t) := by ac_rfl
        _ = F 0 d := hsum_eq.trans h0d.symm
        _ ≤ (F 0 s + F s t) + F t d := (htri 0 t d).trans (add_le_add (htri 0 s t) le_rfl)
        _ = F 0 s + F t d + F s t := by ac_rfl
    exact hstrict.not_ge hle
  · exact heq

section GeodesicStepping

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- Forward stepping inclusion along the canonical Hausdorff geodesic: in a geodesic space, for
$s \le t \le \mathrm{d}_{\mathrm{H}}(A, B)$, $C_s \subseteq B_{t - s}(C_t)$. -/
theorem canonicalHausdorffGeodesic_subset_closedBallUnion_right (A B : Set X) {s t : ℝ}
    (hst : s ≤ t) (ht : t ≤ Metric.hausdorffDist A B) :
    canonicalHausdorffGeodesic A B s ⊆
      closedBallUnion (t - s) (canonicalHausdorffGeodesic A B t) := by
  intro x hx
  obtain ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩ := mem_canonicalHausdorffGeodesic_iff.mp hx
  set d := Metric.hausdorffDist A B
  rcases le_or_gt (dist x b) (d - t) with hle | hgt
  · refine mem_closedBallUnion_iff.mpr ⟨x, mem_canonicalHausdorffGeodesic_iff.mpr
      ⟨⟨a, ha, hxa.trans hst⟩, ⟨b, hb, hle⟩⟩, ?_⟩
    simpa using sub_nonneg.mpr hst
  · obtain ⟨y, hxy, hyb⟩ := exists_dist_eq_sub_of_lt_dist (sub_nonneg.mpr ht) hgt
    have hxy_le : dist x y ≤ t - s := by linarith
    have hya : dist y a ≤ t := by
      linarith [dist_triangle y x a, dist_comm y x]
    exact mem_closedBallUnion_iff.mpr
      ⟨y, mem_canonicalHausdorffGeodesic_iff.mpr ⟨⟨a, ha, hya⟩, ⟨b, hb, hyb.le⟩⟩, hxy_le⟩

/-- Backward stepping inclusion along the canonical Hausdorff geodesic: in a geodesic space, for
$0 \le s \le t$, $C_t \subseteq B_{t - s}(C_s)$. -/
theorem canonicalHausdorffGeodesic_subset_closedBallUnion_left (A B : Set X) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    canonicalHausdorffGeodesic A B t ⊆
      closedBallUnion (t - s) (canonicalHausdorffGeodesic A B s) := by
  intro y hy
  obtain ⟨⟨a, ha, hya⟩, ⟨b, hb, hyb⟩⟩ := mem_canonicalHausdorffGeodesic_iff.mp hy
  set d := Metric.hausdorffDist A B
  rcases le_or_gt (dist y a) s with hle | hgt
  · refine mem_closedBallUnion_iff.mpr ⟨y, mem_canonicalHausdorffGeodesic_iff.mpr
      ⟨⟨a, ha, hle⟩, ⟨b, hb, hyb.trans (by linarith)⟩⟩, ?_⟩
    simpa using sub_nonneg.mpr hst
  · obtain ⟨x, hyx, hxa⟩ := exists_dist_eq_sub_of_lt_dist hs hgt
    have hyx_le : dist y x ≤ t - s := by linarith
    have hxb : dist x b ≤ d - s := by
      linarith [dist_triangle x y b, dist_comm x y]
    exact mem_closedBallUnion_iff.mpr
      ⟨x, mem_canonicalHausdorffGeodesic_iff.mpr ⟨⟨a, ha, hxa.le⟩, ⟨b, hb, hxb⟩⟩, hyx_le⟩

/-- 1-Lipschitz upper bound for the canonical Hausdorff geodesic in any geodesic pseudometric
space: for $s, t \in [0, \mathrm{d}_{\mathrm{H}}(A, B)]$,
$\mathrm{ed}_{\mathrm{H}}(C_s, C_t) \le \mathrm{ENNReal.ofReal}|s - t|$. -/
theorem hausdorffEDist_canonicalHausdorffGeodesic_le (A B : Set X) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist A B))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    Metric.hausdorffEDist (canonicalHausdorffGeodesic A B s)
      (canonicalHausdorffGeodesic A B t) ≤ ENNReal.ofReal |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [Metric.hausdorffEDist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨y, hy, hxy⟩ := mem_closedBallUnion_iff.mp
      (canonicalHausdorffGeodesic_subset_closedBallUnion_right A B hst ht.2 hx)
    exact ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal hxy⟩
  · obtain ⟨x, hx, hyx⟩ := mem_closedBallUnion_iff.mp
      (canonicalHausdorffGeodesic_subset_closedBallUnion_left A B hs.1 hst hy)
    exact ⟨x, hx, edist_dist y x ▸ ENNReal.ofReal_le_ofReal hyx⟩

end GeodesicStepping

section ProperGeodesicSpace

variable {X : Type*} [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X]

/-- Ivanov–Mikhailov–Tuzhilin nonemptiness: in a proper geodesic metric space, for nonempty closed
subsets $A, B \subseteq X$ with $\mathrm{ed}_{\mathrm{H}}(A, B) < \infty$ and
$t \in [0, \mathrm{d}_{\mathrm{H}}(A, B)]$, `canonicalHausdorffGeodesic A B t` is nonempty. -/
theorem canonicalHausdorffGeodesic_nonempty {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    (canonicalHausdorffGeodesic A B t).Nonempty := by
  obtain ⟨a, ha⟩ := hAne
  rw [← canonicalHausdorffGeodesic_zero hA hB hBne hfin] at ha
  obtain ⟨y, hy, -⟩ := mem_closedBallUnion_iff.mp
    (canonicalHausdorffGeodesic_subset_closedBallUnion_right A B ht.1 ht.2 ha)
  exact ⟨y, hy⟩

/-- Ivanov–Mikhailov–Tuzhilin theorem (extended Hausdorff distance form): in a proper geodesic
metric space, for nonempty closed subsets $A, B \subseteq X$ with
$\mathrm{ed}_{\mathrm{H}}(A, B) < \infty$, the canonical Hausdorff geodesic satisfies
$\mathrm{ed}_{\mathrm{H}}(C_s, C_t) = \mathrm{ENNReal.ofReal}|s - t|$ for all
$s, t \in [0, \mathrm{d}_{\mathrm{H}}(A, B)]$. -/
theorem hausdorffEDist_canonicalHausdorffGeodesic {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist A B))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    Metric.hausdorffEDist (canonicalHausdorffGeodesic A B s)
      (canonicalHausdorffGeodesic A B t) = ENNReal.ofReal |s - t| := by
  refine eq_ofReal_abs_sub_of_le
    (F := fun u v ↦ Metric.hausdorffEDist
      (canonicalHausdorffGeodesic A B u) (canonicalHausdorffGeodesic A B v))
    Metric.hausdorffDist_nonneg (fun _ _ ↦ Metric.hausdorffEDist_comm)
    (fun _ _ _ ↦ Metric.hausdorffEDist_triangle) ?_
    (fun hu hv ↦ hausdorffEDist_canonicalHausdorffGeodesic_le A B hu hv) hs ht
  rw [canonicalHausdorffGeodesic_zero hA hB hBne hfin,
    canonicalHausdorffGeodesic_self hA hB hAne hfin, Metric.hausdorffDist,
    ENNReal.ofReal_toReal hfin]

/-- Ivanov–Mikhailov–Tuzhilin theorem (real Hausdorff distance form): in a proper geodesic metric
space, for nonempty closed subsets $A, B \subseteq X$ with
$\mathrm{ed}_{\mathrm{H}}(A, B) < \infty$, $\mathrm{d}_{\mathrm{H}}(C_s, C_t) = |s - t|$ for all
$s, t \in [0, \mathrm{d}_{\mathrm{H}}(A, B)]$. -/
theorem hausdorffDist_canonicalHausdorffGeodesic {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist A B))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    Metric.hausdorffDist (canonicalHausdorffGeodesic A B s)
      (canonicalHausdorffGeodesic A B t) = |s - t| := by
  rw [Metric.hausdorffDist, hausdorffEDist_canonicalHausdorffGeodesic hA hB hAne hBne hfin hs ht,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Ivanov–Mikhailov–Tuzhilin shortest-curve identity in `TopologicalSpace.Closeds X`:
`canonicalHausdorffGeodesicCloseds` is an isometric embedding of
$[0, \mathrm{d}_{\mathrm{H}}(A, B)]$ into `Closeds X`. -/
theorem edist_canonicalHausdorffGeodesicCloseds {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    (s t : Set.Icc 0 (Metric.hausdorffDist A B)) :
    edist (canonicalHausdorffGeodesicCloseds hA hB hAne hBne s)
      (canonicalHausdorffGeodesicCloseds hA hB hAne hBne t) =
      ENNReal.ofReal |(s : ℝ) - (t : ℝ)| :=
  hausdorffEDist_canonicalHausdorffGeodesic hA hB hAne hBne hfin s.property t.property

end ProperGeodesicSpace

end HausdorffGeodesicSpace

/-! ### Coarse surjectivity on $\mathbb{R}$ and subset realizations -/

section RealSubsetDistance

private lemma exists_abs_sub_le_on_Icc {g : ℝ → ℝ} {σ z ε a b : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hg : ∀ s t : ℝ, |(|g s - g t| - |s - t|)| ≤ σ) (hab : a ≤ b)
    (ha : g a < z - (σ / 2 + ε)) (hb : z + (σ / 2 + ε) < g b) :
    ∃ t : ℝ, |g t - z| ≤ σ / 2 + ε := by
  by_contra hno
  push Not at hno
  let E : Set ℝ := {t ∈ Set.Icc a b | g t < z - (σ / 2 + ε)}
  have haE : a ∈ E := ⟨⟨le_rfl, hab⟩, ha⟩
  have hEne : E.Nonempty := ⟨a, haE⟩
  have hEbdd : BddAbove E := ⟨b, fun t ht ↦ ht.1.2⟩
  set c := sSup E
  have hc_le_b : c ≤ b := csSup_le hEne fun t ht ↦ ht.1.2
  obtain ⟨s, hsE, hcs⟩ := exists_lt_of_lt_csSup hEne (by linarith : c - ε / 2 < c)
  have hsc : s ≤ c := le_csSup hEbdd hsE
  let t : ℝ := min b (c + ε / 2)
  have hct : c ≤ t := le_min hc_le_b (by linarith)
  have htIcc : t ∈ Set.Icc a b := ⟨(le_csSup hEbdd haE).trans hct, min_le_left b (c + ε / 2)⟩
  have ht_gt : z + (σ / 2 + ε) < g t := by
    have hnotE : t ∉ E := by
      rcases eq_or_lt_of_le hc_le_b with hcb | hcb
      · have htb : t = b := le_antisymm (min_le_left _ _) (hcb ▸ hct)
        rw [htb]
        exact fun hbE ↦ by linarith [hbE.2, hb]
      · exact fun htE ↦ (lt_min hcb (by linarith)).not_ge (le_csSup hEbdd htE)
    have hbig := hno t
    rcases lt_or_ge (g t) z with hltz | hgez
    · rw [abs_of_neg (by linarith)] at hbig
      exact False.elim (hnotE ⟨htIcc, by linarith⟩)
    · rw [abs_of_nonneg (by linarith)] at hbig
      linarith
  have hst_abs : |s - t| ≤ ε := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [min_le_right b (c + ε / 2)]
  have hs_lt : g s < z - (σ / 2 + ε) := hsE.2
  have hg_diff : σ + 2 * ε < |g s - g t| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  linarith [(abs_le.mp (hg s t)).2]

/-- Coarse surjectivity on $\mathbb{R}$ with sharp radius $\sigma / 2$: any function
$g : \mathbb{R} \to \mathbb{R}$ whose pairwise distance distortion is bounded by $\sigma \ge 0$
comes within $\sigma / 2 + \varepsilon$ of every real target $z \in \mathbb{R}$. -/
theorem exists_abs_sub_le_half_add_of_abs_sub_le {g : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hg : ∀ s t : ℝ, |(|g s - g t| - |s - t|)| ≤ σ) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |g t - z| ≤ σ / 2 + ε := by
  let L : ℝ := 2 * σ + |g 0 - z| + (σ / 2 + ε) + 1
  have hL_eq : L = 2 * σ + |g 0 - z| + (σ / 2 + ε) + 1 := rfl
  have hL : 0 < L := by positivity
  have hL0 : L - σ ≤ |g L - g 0| ∧ |g L - g 0| ≤ L + σ := by
    have h := abs_le.mp (hg L 0)
    rw [sub_zero, abs_of_pos hL] at h
    exact ⟨by linarith, by linarith⟩
  have hmL0 : L - σ ≤ |g (-L) - g 0| ∧ |g (-L) - g 0| ≤ L + σ := by
    have h := abs_le.mp (hg (-L) 0)
    rw [sub_zero, abs_neg, abs_of_pos hL] at h
    exact ⟨by linarith, by linarith⟩
  have h2L : 2 * L - σ ≤ |g L - g (-L)| := by
    have h := (abs_le.mp (hg L (-L))).1
    have hsub : L - -L = 2 * L := by ring
    rw [hsub, abs_of_pos (mul_pos zero_lt_two hL)] at h
    linarith
  have hgz1 : g 0 - z ≤ |g 0 - z| := le_abs_self _
  have hgz2 : z - g 0 ≤ |g 0 - z| := by simpa only [neg_sub] using neg_le_abs (g 0 - z)
  rcases le_or_gt (g L) (g 0) with hL_s | hL_s <;>
    rcases le_or_gt (g (-L)) (g 0) with hmL_s | hmL_s
  · rw [abs_of_nonpos (by linarith)] at hL0 hmL0
    have hdiff : |g L - g (-L)| ≤ 2 * σ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_nonneg (g 0 - z)]
  · rw [abs_of_nonpos (by linarith)] at hL0
    rw [abs_of_pos (by linarith)] at hmL0
    have hg' : ∀ s t : ℝ, |(|g (-s) - g (-t)| - |s - t|)| ≤ σ := fun s t ↦ by
      have h := hg (-s) (-t)
      have hsub : -s - -t = -(s - t) := by ring
      rwa [hsub, abs_neg] at h
    obtain ⟨u, hu⟩ := exists_abs_sub_le_on_Icc hσ hε hg' (by linarith : -L ≤ L)
      (by simpa using (by linarith : g L < z - (σ / 2 + ε)))
      (by simpa using (by linarith : z + (σ / 2 + ε) < g (-L)))
    exact ⟨-u, hu⟩
  · rw [abs_of_nonpos (by linarith)] at hmL0
    rw [abs_of_pos (by linarith)] at hL0
    exact exists_abs_sub_le_on_Icc hσ hε hg (by linarith : -L ≤ L) (by linarith) (by linarith)
  · rw [abs_of_pos (by linarith)] at hL0 hmL0
    have hdiff : |g L - g (-L)| ≤ 2 * σ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_nonneg (g 0 - z)]

private lemma correspondenceEGHDist_eq_zero_of_isometryEquiv {Y Y' : Type*}
    [PseudoMetricSpace Y] [PseudoMetricSpace Y'] (e : Y ≃ᵢ Y') :
    correspondenceEGHDist Y Y' = 0 := by
  rw [correspondenceEGHDist_def]
  let R : Set (Y × Y') := {p | p.2 = e p.1}
  have hR : IsCorrespondence R := by
    rw [isCorrespondence_iff]
    exact ⟨fun y ↦ ⟨e y, rfl⟩, fun y' ↦ ⟨e.symm y', (e.apply_symm_apply y').symm⟩⟩
  have hed : edistortion R = 0 := by
    rw [← nonpos_iff_eq_zero, edistortion_le_iff]
    rintro ⟨y₁, y₁'⟩ (rfl : y₁' = e y₁) ⟨y₂, y₂'⟩ (rfl : y₂' = e y₂)
    simp [e.dist_eq]
  have h0 : (⨅ (S : Set (Y × Y')) (_ : IsCorrespondence S), edistortion S) ≤ 0 :=
    iInf₂_le_of_le R hR hed.le
  rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]

/-- Isometric invariance of `Metric.correspondenceEGHDist` in the second argument. -/
theorem correspondenceEGHDist_congr_right {X Y Y' : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Y'] (e : Y ≃ᵢ Y') :
    correspondenceEGHDist X Y = correspondenceEGHDist X Y' := by
  refine le_antisymm ?_ ?_
  · simpa [correspondenceEGHDist_eq_zero_of_isometryEquiv e.symm] using
      correspondenceEGHDist_triangle X Y' Y
  · simpa [correspondenceEGHDist_eq_zero_of_isometryEquiv e] using
      correspondenceEGHDist_triangle X Y Y'

/-- General ambient-realization upper bound: for any subsets $A, B \subseteq Z$ of a pseudometric
space $Z$, the extended correspondence Gromov–Hausdorff distance between the subspaces $A$ and $B$
is bounded above by their ambient extended Hausdorff distance `Metric.hausdorffEDist A B`. -/
theorem correspondenceEGHDist_subtype_le_hausdorffEDist {Z : Type*} [PseudoMetricSpace Z]
    (A B : Set Z) : correspondenceEGHDist A B ≤ Metric.hausdorffEDist A B := by
  by_cases hfin : Metric.hausdorffEDist A B = ⊤
  · exact hfin ▸ le_top
  rcases Metric.empty_or_nonempty_of_hausdorffEDist_ne_top hfin with ⟨rfl, rfl⟩ | ⟨hAne, hBne⟩
  · rw [correspondenceEGHDist_def]
    have hempty : IsCorrespondence (∅ : Set ((∅ : Set Z) × (∅ : Set Z))) :=
      isCorrespondence_empty_iff.mpr ⟨Set.isEmpty_coe_sort.mpr rfl, Set.isEmpty_coe_sort.mpr rfl⟩
    have h0 : (⨅ (R : Set ((∅ : Set Z) × (∅ : Set Z))) (_ : IsCorrespondence R), edistortion R) ≤
        0 := iInf₂_le_of_le ∅ hempty edistortion_empty.le
    rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]
    exact bot_le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let d : ℝ := Metric.hausdorffDist A B
    have hd : 0 ≤ d := Metric.hausdorffDist_nonneg
    let r : ℝ := d + ε
    have hr_gt : Metric.hausdorffDist A B < r := lt_add_of_pos_right d (NNReal.coe_pos.mpr hε)
    let R : Set (A × B) := {p | dist (p.1 : Z) (p.2 : Z) ≤ r}
    have hR : IsCorrespondence R := by
      rw [isCorrespondence_iff]
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · obtain ⟨y, hyB, hay⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt a.property hr_gt hfin
        exact ⟨⟨y, hyB⟩, hay.le⟩
      · obtain ⟨x, hxA, hxb⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' b.property hr_gt hfin
        exact ⟨⟨x, hxA⟩, hxb.le⟩
    have hed : edistortion R ≤ 2 * ENNReal.ofReal r := by
      rw [edistortion_le_iff]
      rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab'
      have habs : |dist a a' - dist b b'| ≤ 2 * r := by
        rw [Subtype.dist_eq, Subtype.dist_eq, abs_sub_le_iff]
        have h1 : dist (a : Z) (b : Z) ≤ r := hab
        have h2 : dist (a' : Z) (b' : Z) ≤ r := hab'
        exact ⟨by linarith [dist_triangle4 (a : Z) (b : Z) (b' : Z) (a' : Z),
            dist_comm (b' : Z) (a' : Z)],
          by linarith [dist_triangle4 (b : Z) (a : Z) (a' : Z) (b' : Z),
            dist_comm (b : Z) (a : Z)]⟩
      calc
        edist (dist a a') (dist b b') = ENNReal.ofReal |dist a a' - dist b b'| := by
          rw [edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal habs
        _ = 2 * ENNReal.ofReal r := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [correspondenceEGHDist_def]
    calc
      (⨅ (S : Set (A × B)) (_ : IsCorrespondence S), edistortion S) / 2
        ≤ edistortion R / 2 := ENNReal.div_le_div_right (iInf₂_le R hR) 2
      _ ≤ (2 * ENNReal.ofReal r) / 2 := ENNReal.div_le_div_right hed 2
      _ = ENNReal.ofReal r := by
        rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
      _ = Metric.hausdorffEDist A B + ε := by
        rw [ENNReal.ofReal_add hd ε.coe_nonneg,
          show d = (Metric.hausdorffEDist A B).toReal from rfl,
          ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal]

private def isometryEquivUnivReal : (Set.univ : Set ℝ) ≃ᵢ ℝ where
  toFun u := (u : ℝ)
  invFun y := ⟨y, Set.mem_univ y⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- For every subset $X \subseteq \mathbb{R}$, the extended correspondence Gromov–Hausdorff
distance between the subspace $X$ and $\mathbb{R}$ equals the ambient extended Hausdorff distance
$\mathrm{ed}_{\mathrm{H}}(X, \mathbb{R})$. -/
theorem correspondenceEGHDist_subtype_real_eq_hausdorffEDist (X : Set ℝ) :
    correspondenceEGHDist X ℝ = Metric.hausdorffEDist X (Set.univ : Set ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [← correspondenceEGHDist_congr_right isometryEquivUnivReal]
    exact correspondenceEGHDist_subtype_le_hausdorffEDist X (Set.univ : Set ℝ)
  · rw [correspondenceEGHDist_def]
    suffices h2 : 2 * Metric.hausdorffEDist X (Set.univ : Set ℝ) ≤
        ⨅ (R : Set (X × ℝ)) (_ : IsCorrespondence R), edistortion R by
      calc
        Metric.hausdorffEDist X (Set.univ : Set ℝ)
          = (Metric.hausdorffEDist X (Set.univ : Set ℝ) * 2) / 2 :=
            (ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top).symm
        _ = (2 * Metric.hausdorffEDist X (Set.univ : Set ℝ)) / 2 := by rw [mul_comm]
        _ ≤ (⨅ (R : Set (X × ℝ)) (_ : IsCorrespondence R), edistortion R) / 2 := by gcongr
    refine le_iInf₂ fun R hR ↦ ?_
    by_cases hed : edistortion R = ⊤
    · exact hed ▸ le_top
    set σ := distortion R
    have hσ : 0 ≤ σ := distortion_nonneg R
    let g₀ : ℝ → X := fun t ↦ (hR.exists_left t).choose
    have hg₀ : ∀ t : ℝ, (g₀ t, t) ∈ R := fun t ↦ (hR.exists_left t).choose_spec
    let g : ℝ → ℝ := fun t ↦ (g₀ t : ℝ)
    have hg : ∀ s t : ℝ, |(|g s - g t| - |s - t|)| ≤ σ := fun s t ↦ by
      simpa only [g, Subtype.dist_eq, Real.dist_eq] using
        abs_dist_sub_le_distortion hed (hg₀ s) (hg₀ t)
    have hH : Metric.hausdorffEDist X (Set.univ : Set ℝ) ≤ ENNReal.ofReal (σ / 2) := by
      refine Metric.hausdorffEDist_le_of_infEDist
        (fun x _ ↦ by simp [infEDist_zero_of_mem (Set.mem_univ x)]) (fun z _ ↦ ?_)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨t, ht⟩ := exists_abs_sub_le_half_add_of_abs_sub_le hσ hg z (NNReal.coe_pos.mpr hε)
      calc
        infEDist z X ≤ edist z (g t) := infEDist_le_edist_of_mem (g₀ t).property
        _ = ENNReal.ofReal |g t - z| := by rw [edist_dist, Real.dist_eq, abs_sub_comm]
        _ ≤ ENNReal.ofReal (σ / 2 + ε) := ENNReal.ofReal_le_ofReal ht
        _ = ENNReal.ofReal (σ / 2) + ε := by
          rw [ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    calc
      2 * Metric.hausdorffEDist X (Set.univ : Set ℝ) ≤ 2 * ENNReal.ofReal (σ / 2) := by gcongr
      _ = ENNReal.ofReal σ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
      _ = edistortion R := ofReal_distortion hed

end RealSubsetDistance

/-! ### Real-line Gromov–Hausdorff geodesics and periodic integer interval thickenings -/

section RealCloudGeodesics

/-- Any subset $X \subseteq \mathbb{R}$ at finite Gromov–Hausdorff distance from $\mathbb{R}$ is
nonempty. -/
theorem nonempty_of_correspondenceEGHDist_real_lt_top {X : Set ℝ}
    (hfin : correspondenceEGHDist X ℝ < ⊤) : X.Nonempty := by
  have hH : Metric.hausdorffEDist (Set.univ : Set ℝ) X ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm, ← correspondenceEGHDist_subtype_real_eq_hausdorffEDist]
    exact hfin.ne
  exact Metric.nonempty_of_hausdorffEDist_ne_top Set.univ_nonempty hH

/-- Ivanov–Mikhailov–Tuzhilin real-line Hausdorff geodesic theorem: for every closed subset
$X \subseteq \mathbb{R}$ at finite Gromov–Hausdorff distance from $\mathbb{R}$, with
$d = \mathrm{d}_{\mathrm{H}}(X, \mathbb{R})$, the canonical Hausdorff geodesic connecting $X$ and
$\mathbb{R}$ is a shortest curve for the Gromov–Hausdorff distance:
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(C_s, C_t) = \mathrm{ENNReal.ofReal}|s - t|$ for all
$s, t \in [0, d]$. -/
theorem correspondenceEGHDist_canonicalHausdorffGeodesic_real {X : Set ℝ} (hX : IsClosed X)
    (hfin : correspondenceEGHDist X ℝ < ⊤) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ)))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) :
    correspondenceEGHDist (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) s)
      (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t) = ENNReal.ofReal |s - t| := by
  have hXne : X.Nonempty := nonempty_of_correspondenceEGHDist_real_lt_top hfin
  have hHfin : Metric.hausdorffEDist X (Set.univ : Set ℝ) ≠ ⊤ := by
    rw [← correspondenceEGHDist_subtype_real_eq_hausdorffEDist]
    exact hfin.ne
  refine eq_ofReal_abs_sub_of_le
    (F := fun u v ↦ correspondenceEGHDist
      (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) u)
      (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) v))
    Metric.hausdorffDist_nonneg
    (fun _ _ ↦ correspondenceEGHDist_comm _ _)
    (fun _ _ _ ↦ correspondenceEGHDist_triangle _ _ _) ?_
    (fun hu hv ↦ (correspondenceEGHDist_subtype_le_hausdorffEDist _ _).trans_eq
      (hausdorffEDist_canonicalHausdorffGeodesic hX isClosed_univ hXne Set.univ_nonempty hHfin
        hu hv)) hs ht
  rw [canonicalHausdorffGeodesic_zero hX isClosed_univ Set.univ_nonempty hHfin,
    canonicalHausdorffGeodesic_self hX isClosed_univ hXne hHfin,
    correspondenceEGHDist_congr_right isometryEquivUnivReal,
    correspondenceEGHDist_subtype_real_eq_hausdorffEDist, Metric.hausdorffDist,
    ENNReal.ofReal_toReal hHfin]

/-- Periodic integer interval thickening $\mathbb{Z}_t = \bigcup_{n \in \mathbb{Z}} [n - t, n + t]
\subseteq \mathbb{R}$. -/
def intIntervalUnion (t : ℝ) : Set ℝ :=
  ⋃ n : ℤ, Set.Icc ((n : ℝ) - t) ((n : ℝ) + t)

/-- Equational unfolding of `Metric.intIntervalUnion`. -/
theorem intIntervalUnion_def (t : ℝ) :
    intIntervalUnion t = ⋃ n : ℤ, Set.Icc ((n : ℝ) - t) ((n : ℝ) + t) :=
  rfl

/-- Membership characterization for `Metric.intIntervalUnion`. -/
@[simp, grind =]
theorem mem_intIntervalUnion_iff {t x : ℝ} :
    x ∈ intIntervalUnion t ↔ ∃ n : ℤ, (n : ℝ) - t ≤ x ∧ x ≤ (n : ℝ) + t := by
  simp [intIntervalUnion_def]

private lemma isClosed_range_intCast : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hlt1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx ⟨⌊x⌋, heq⟩
  have hlt2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨min (x - ⌊x⌋) ((⌊x⌋ : ℝ) + 1 - x), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hy1 := abs_lt.mp (hy.trans_le (min_le_left _ _))
  have hy2 := abs_lt.mp (hy.trans_le (min_le_right _ _))
  rintro ⟨n, rfl⟩
  have hn1 : ⌊x⌋ < n := by exact_mod_cast (by linarith : (⌊x⌋ : ℝ) < (n : ℝ))
  have hn2 : n < ⌊x⌋ + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (⌊x⌋ : ℝ) + 1)
  omega

private lemma intIntervalUnion_eq_closedBallUnion (t : ℝ) :
    intIntervalUnion t = closedBallUnion t (Set.range ((↑) : ℤ → ℝ)) := by
  ext x
  simp only [mem_intIntervalUnion_iff, mem_closedBallUnion_iff, Set.mem_range,
    exists_exists_eq_and, Real.dist_eq, abs_le]
  exact exists_congr fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For $t \ge 0$, `intIntervalUnion t` is nonempty. -/
theorem intIntervalUnion_nonempty {t : ℝ} (ht : 0 ≤ t) : (intIntervalUnion t).Nonempty :=
  ⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by simpa using ht, by simpa using ht⟩⟩

/-- For $t \ge 0$, `intIntervalUnion t` is a closed subset of $\mathbb{R}$. -/
theorem isClosed_intIntervalUnion {t : ℝ} (ht : 0 ≤ t) : IsClosed (intIntervalUnion t) :=
  intIntervalUnion_eq_closedBallUnion t ▸
    isClosed_closedBallUnion isClosed_range_intCast ⟨0, 0, Int.cast_zero⟩ ht

/-- At $t = 1 / 2$, `intIntervalUnion (1 / 2)` covers the entire real line $\mathbb{R}$. -/
theorem intIntervalUnion_one_half : intIntervalUnion (1 / 2) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ mem_intIntervalUnion_iff.mpr
    ⟨⌊x + 1 / 2⌋, by linarith [Int.floor_le (x + 1 / 2)],
      by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩

/-- Semigroup property of closed ball thickenings on `intIntervalUnion`: for $t_0 \ge 0$ and
$s \ge 0$, `closedBallUnion s (intIntervalUnion t₀) = intIntervalUnion (t₀ + s)`. -/
theorem closedBallUnion_intIntervalUnion {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) :
    closedBallUnion s (intIntervalUnion t₀) = intIntervalUnion (t₀ + s) := by
  ext x
  simp only [mem_closedBallUnion_iff, mem_intIntervalUnion_iff, Real.dist_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨n, hy1, hy2⟩, hxy⟩
    obtain ⟨h1, h2⟩ := abs_le.mp hxy
    exact ⟨n, by linarith, by linarith⟩
  · rintro ⟨n, hx1, hx2⟩
    rcases lt_or_ge x ((n : ℝ) - t₀) with hlt | hge
    · refine ⟨(n : ℝ) - t₀, ⟨n, le_rfl, by linarith⟩, ?_⟩
      rw [abs_of_neg (by linarith)]
      linarith
    · rcases le_or_gt x ((n : ℝ) + t₀) with hle | hgt
      · exact ⟨x, ⟨n, hge, hle⟩, by simpa using hs⟩
      · refine ⟨(n : ℝ) + t₀, ⟨n, by linarith, le_rfl⟩, ?_⟩
        rw [abs_of_pos (by linarith)]
        linarith

/-- For $0 \le t \le 1 / 2$, the ambient extended Hausdorff distance between `intIntervalUnion t`
and `Set.univ` in $\mathbb{R}$ equals `ENNReal.ofReal (1 / 2 - t)`. -/
theorem hausdorffEDist_intIntervalUnion_univ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Metric.hausdorffEDist (intIntervalUnion t) Set.univ = ENNReal.ofReal (1 / 2 - t) := by
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffEDist_le_of_mem_edist
      (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩) (fun x _ ↦ ?_)
    have hcov : x ∈ closedBallUnion (1 / 2 - t) (intIntervalUnion t) := by
      rw [closedBallUnion_intIntervalUnion ht0 (by linarith), add_sub_cancel,
        intIntervalUnion_one_half]
      exact Set.mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_closedBallUnion_iff.mp hcov
    exact ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal hxy⟩
  · rw [Metric.hausdorffEDist_comm]
    refine (Metric.le_infEDist.mpr fun y hy ↦ ?_).trans
      (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ (1 / 2 : ℝ)))
    obtain ⟨n, hn1, hn2⟩ := mem_intIntervalUnion_iff.mp hy
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt n 0 with hn | hn
    · have hn' : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn
      exact (by linarith : 1 / 2 - t ≤ 1 / 2 - y).trans (le_abs_self _)
    · have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hle : 1 / 2 - t ≤ y - 1 / 2 := by linarith
      exact hle.trans (by simpa only [neg_sub] using neg_le_abs (1 / 2 - y))

/-- For $0 \le t \le 1 / 2$, the real Hausdorff distance between `intIntervalUnion t` and
`Set.univ` in $\mathbb{R}$ equals $1 / 2 - t$. -/
theorem hausdorffDist_intIntervalUnion_univ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Metric.hausdorffDist (intIntervalUnion t) Set.univ = 1 / 2 - t := by
  rw [Metric.hausdorffDist, hausdorffEDist_intIntervalUnion_univ ht0 ht1,
    ENNReal.toReal_ofReal (by linarith)]

/-- For $t \in [0, 1 / 2]$, the canonical Hausdorff geodesic from $\mathbb{Z}_0$ to $\mathbb{R}$
at parameter $t$ coincides with `intIntervalUnion t`. -/
theorem canonicalHausdorffGeodesic_intIntervalUnion_zero {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    canonicalHausdorffGeodesic (intIntervalUnion 0) (Set.univ : Set ℝ) t = intIntervalUnion t := by
  have hd : Metric.hausdorffDist (intIntervalUnion 0) (Set.univ : Set ℝ) = 1 / 2 := by
    simpa using hausdorffDist_intIntervalUnion_univ le_rfl (by norm_num)
  rw [canonicalHausdorffGeodesic_univ_right _ (hd ▸ ht.2),
    closedBallUnion_intIntervalUnion le_rfl ht.1, zero_add]

/-- For $t_1, t_2 \in [0, 1 / 2]$, the extended correspondence Gromov–Hausdorff distance between
`intIntervalUnion t₁` and `intIntervalUnion t₂` equals `ENNReal.ofReal |t₁ - t₂|`. -/
theorem correspondenceEGHDist_intIntervalUnion {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) (1 / 2)) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    correspondenceEGHDist (intIntervalUnion t₁) (intIntervalUnion t₂) =
      ENNReal.ofReal |t₁ - t₂| := by
  have hd : Metric.hausdorffDist (intIntervalUnion 0) (Set.univ : Set ℝ) = 1 / 2 := by
    simpa using hausdorffDist_intIntervalUnion_univ le_rfl (by norm_num)
  have hfin : correspondenceEGHDist (intIntervalUnion 0) ℝ < ⊤ := by
    rw [correspondenceEGHDist_subtype_real_eq_hausdorffEDist,
      hausdorffEDist_intIntervalUnion_univ le_rfl (by norm_num)]
    exact ENNReal.ofReal_lt_top
  rw [← canonicalHausdorffGeodesic_intIntervalUnion_zero ht₁,
    ← canonicalHausdorffGeodesic_intIntervalUnion_zero ht₂]
  exact correspondenceEGHDist_canonicalHausdorffGeodesic_real
    (isClosed_intIntervalUnion le_rfl) hfin (hd ▸ ht₁) (hd ▸ ht₂)

/-- For $0 \le t \le 1 / 2$, the extended correspondence Gromov–Hausdorff distance between
`intIntervalUnion t` and $\mathbb{R}$ equals `ENNReal.ofReal (1 / 2 - t)`. -/
theorem correspondenceEGHDist_intIntervalUnion_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    correspondenceEGHDist (intIntervalUnion t) ℝ = ENNReal.ofReal (1 / 2 - t) :=
  (correspondenceEGHDist_subtype_real_eq_hausdorffEDist _).trans
    (hausdorffEDist_intIntervalUnion_univ ht0 ht1)

end RealCloudGeodesics

end Metric
