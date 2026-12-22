module

public import PaperLib.Topology.Separation.Semiregular

import Mathlib.Topology.Separation.NotNormal

/-!
# The Niemytzky Plane (Moore Tangent-Disc Space)

This module constructs the Niemytzky plane (`TopologicalSpace.NiemytzkyPlane`), also known as the
Moore tangent-disc space, on the closed upper half-plane
$\Gamma = \{(u, v) \in \mathbb{R} \times \mathbb{R} \mid v \ge 0\}$, formalized under standard Lean
axioms. Points in the open upper half-plane $H_+ = \{p \in \Gamma \mid v(p) > 0\}$ carry Euclidean
metric ball neighborhoods, while each boundary point $b(x) = (x, 0)$ on the horizontal axis
$L = \{p \in \Gamma \mid v(p) = 0\}$ carries open tangent-disc neighborhoods
$D(x, r) = \{b(x)\} \cup \{q \in \Gamma \mid v(q) > 0 \wedge (u(q) - x)^2 + v(q)^2 < 2 r v(q)\}$
($r > 0$).

We establish the tangent-disc geometry, unified point-centered basic neighborhoods
(`TopologicalSpace.niemytzkyBasicSet`) and countable local bases
(`TopologicalSpace.niemytzkyLocalBase`), first-countability, continuity of the coordinate inclusion
into $\mathbb{R} \times \mathbb{R}$ (yielding submetrizability) together with failure of
topological induction, explicit Urysohn functions proving complete regularity and the Tychonoff
($T_{3\frac{1}{2}}$) separation property (alongside $T_2$, regularity, $T_3$, and functional
Hausdorffness), separability via rational points in the open upper half-plane, closedness and
discreteness of the continuum-sized boundary axis (including closedness of every subset of the
axis and non-separability of a closed subspace of a separable Tychonoff space), and non-normality
(hence failure of $T_4$, second-countability, and metrizability) via Jones's continuum-discrete
obstruction.

## Main declarations

- `TopologicalSpace.NiemytzkyPlane`, `TopologicalSpace.niemytzkyBoundaryPt`,
  `TopologicalSpace.niemytzkyUpperHalfPlane`, `TopologicalSpace.niemytzkyAxis`,
  `TopologicalSpace.niemytzkyTangentDisc`, `TopologicalSpace.niemytzkyBasicSet`,
  `TopologicalSpace.niemytzkyLocalBase`:
  closed upper half-plane carrier, projection and constructor helpers, horizontal boundary axis,
  open upper half-plane, open tangent discs, unified basic neighborhoods, and countable local bases.
- `TopologicalSpace.instTopologicalSpaceNiemytzkyPlane`,
  `TopologicalSpace.isOpen_niemytzkyPlane_iff`,
  `TopologicalSpace.isOpen_niemytzkyPlane_iff_basicSet`,
  `TopologicalSpace.continuous_val_niemytzkyPlane`,
  `TopologicalSpace.isOpen_niemytzkyTangentDisc`,
  `TopologicalSpace.isOpen_niemytzkyBasicSet`,
  `TopologicalSpace.hasBasis_nhds_of_snd_pos`,
  `TopologicalSpace.hasBasis_nhds_niemytzkyBoundaryPt`,
  `TopologicalSpace.hasBasis_nhds_niemytzkyBasicSet`,
  `TopologicalSpace.hasCountableBasis_nhds_niemytzkyLocalBase`,
  `TopologicalSpace.instFirstCountableTopologyNiemytzkyPlane`,
  `TopologicalSpace.closure_niemytzkyTangentDisc_half_subset`,
  `TopologicalSpace.closure_niemytzkyBasicSet_half_subset`,
  `TopologicalSpace.isSubmetrizableSpace_niemytzkyPlane`,
  `TopologicalSpace.not_continuous_niemytzkyBoundaryPt`,
  `TopologicalSpace.not_isInducing_val_niemytzkyPlane`:
  Niemytzky topology, openness of tangent discs and basic sets, neighborhood bases,
  first-countability, closure inclusions, submetrizability, and strict fineness over the Euclidean
  upper half-plane.
- `TopologicalSpace.instCompletelyRegularSpaceNiemytzkyPlane`,
  `TopologicalSpace.instT0SpaceNiemytzkyPlane`,
  `TopologicalSpace.instT2SpaceNiemytzkyPlane`,
  `TopologicalSpace.instRegularSpaceNiemytzkyPlane`,
  `TopologicalSpace.instT3SpaceNiemytzkyPlane`,
  `TopologicalSpace.instT35SpaceNiemytzkyPlane`,
  `TopologicalSpace.isFunctionallyHausdorff_niemytzkyPlane`:
  complete regularity, $T_0$, $T_2$, regularity, $T_3$, Tychonoff ($T_{3\frac{1}{2}}$), and
  functional Hausdorff separation.
- `TopologicalSpace.instSeparableSpaceNiemytzkyPlane`,
  `TopologicalSpace.isClosed_niemytzkyAxis`,
  `TopologicalSpace.isClosed_of_subset_niemytzkyAxis`,
  `TopologicalSpace.instDiscreteTopologyNiemytzkyAxis`,
  `TopologicalSpace.mk_niemytzkyAxis`,
  `TopologicalSpace.instUncountableNiemytzkyAxis`,
  `TopologicalSpace.not_separableSpace_niemytzkyAxis`,
  `TopologicalSpace.not_normalSpace_niemytzkyPlane`,
  `TopologicalSpace.not_t4Space_niemytzkyPlane`,
  `TopologicalSpace.not_secondCountableTopology_niemytzkyPlane`,
  `TopologicalSpace.not_metrizableSpace_niemytzkyPlane`:
  separability, closed discrete continuum boundary axis, closedness of all boundary subsets,
  non-separability of the boundary axis, and non-normality, non-second-countability, and
  non-metrizability of the Niemytzky plane.

## References

- Ryszard Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, Vol. 6,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.
- Lynn Arthur Steen and J. Arthur Seebach, Jr., *Counterexamples in Topology*, 2nd ed.,
  Springer-Verlag, New York, 1978, Example 82, doi:10.1007/978-1-4612-6290-9.
* Sagarmoy Bag, Ram Chandra Manna, Sourav Kanti Patra, *Almost separable spaces*,
  arXiv:2002.05078 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open Cardinal Filter Set Topology

/-! ### Carrier, boundary points, and open tangent discs (``) -/

/-- The Niemytzky plane (Moore tangent-disc space): the closed upper half-plane
$\{(u, v) \in \mathbb{R} \times \mathbb{R} \mid 0 \le v\}$ equipped with Euclidean neighborhoods in
the open upper half-plane and open tangent-disc neighborhoods along the horizontal axis. -/
@[expose]
def NiemytzkyPlane : Type :=
  {p : ℝ × ℝ // 0 ≤ p.2}

namespace NiemytzkyPlane

/-- Underlying coordinate pair in $\mathbb{R} \times \mathbb{R}$ of a point in `NiemytzkyPlane`. -/
@[expose]
def val (p : NiemytzkyPlane) : ℝ × ℝ :=
  Subtype.val p

/-- Explicit equational unfolding of `NiemytzkyPlane.val`. -/
lemma val_def (p : NiemytzkyPlane) : p.val = Subtype.val p := rfl

@[simp, grind =]
lemma val_apply (p : NiemytzkyPlane) : p.val = p.val := rfl

/-- First (horizontal) coordinate of a point in `NiemytzkyPlane`. -/
@[expose]
def fst (p : NiemytzkyPlane) : ℝ :=
  p.val.1

/-- Explicit equational unfolding of `NiemytzkyPlane.fst`. -/
lemma fst_def (p : NiemytzkyPlane) : p.fst = p.val.1 := rfl

@[simp, grind =]
lemma fst_apply (p : NiemytzkyPlane) : p.fst = p.val.1 := rfl

/-- Second (vertical) coordinate of a point in `NiemytzkyPlane`. -/
@[expose]
def snd (p : NiemytzkyPlane) : ℝ :=
  p.val.2

/-- Explicit equational unfolding of `NiemytzkyPlane.snd`. -/
lemma snd_def (p : NiemytzkyPlane) : p.snd = p.val.2 := rfl

@[simp, grind =]
lemma snd_apply (p : NiemytzkyPlane) : p.snd = p.val.2 := rfl

/-- Every point of `NiemytzkyPlane` has nonnegative vertical coordinate. -/
lemma snd_nonneg (p : NiemytzkyPlane) : 0 ≤ p.val.2 :=
  p.property

/-- Constructor building a point of `NiemytzkyPlane` from coordinates $(u, v)$ with $0 \le v$. -/
@[expose]
def mk (u v : ℝ) (hv : 0 ≤ v) : NiemytzkyPlane :=
  ⟨(u, v), hv⟩

/-- Explicit equational unfolding of `NiemytzkyPlane.mk`. -/
lemma mk_def (u v : ℝ) (hv : 0 ≤ v) : mk u v hv = ⟨(u, v), hv⟩ := rfl

@[simp, grind =]
lemma val_mk (u v : ℝ) (hv : 0 ≤ v) : (mk u v hv).val = (u, v) := rfl

@[simp]
lemma mk_eta (p : NiemytzkyPlane) : mk p.val.1 p.val.2 p.property = p :=
  Subtype.ext (Prod.ext rfl rfl)

/-- Two points of `NiemytzkyPlane` are equal if their coordinate pairs in
$\mathbb{R} \times \mathbb{R}$ coincide. -/
@[ext]
lemma ext {p q : NiemytzkyPlane} (h : p.val = q.val) : p = q :=
  Subtype.ext h

/-- The coordinate inclusion `Subtype.val` from `NiemytzkyPlane` to $\mathbb{R} \times \mathbb{R}$
is injective. -/
lemma val_injective : Function.Injective (α := NiemytzkyPlane) Subtype.val :=
  Subtype.val_injective

/-- For every point $p$ in `NiemytzkyPlane`, either $p.1.2 = 0$ or $0 < p.1.2$. -/
lemma snd_eq_zero_or_pos (p : NiemytzkyPlane) : p.val.2 = 0 ∨ 0 < p.val.2 :=
  (lt_or_eq_of_le p.property).symm.imp Eq.symm id

end NiemytzkyPlane

/-- Boundary point $(x, 0)$ on the horizontal axis of `NiemytzkyPlane`. -/
@[expose]
def niemytzkyBoundaryPt (x : ℝ) : NiemytzkyPlane :=
  ⟨(x, 0), le_rfl⟩

/-- Explicit equational unfolding of `TopologicalSpace.niemytzkyBoundaryPt`. -/
lemma niemytzkyBoundaryPt_def (x : ℝ) : niemytzkyBoundaryPt x = ⟨(x, 0), le_rfl⟩ := rfl

@[simp, grind =]
lemma val_niemytzkyBoundaryPt (x : ℝ) : (niemytzkyBoundaryPt x).val = (x, 0) := rfl

/-- Horizontal coordinate of `niemytzkyBoundaryPt x`. -/
lemma fst_niemytzkyBoundaryPt (x : ℝ) : (niemytzkyBoundaryPt x).fst = x := rfl

/-- Vertical coordinate of `niemytzkyBoundaryPt x`. -/
lemma snd_niemytzkyBoundaryPt (x : ℝ) : (niemytzkyBoundaryPt x).snd = 0 := rfl

/-- The boundary embedding `niemytzkyBoundaryPt : ℝ → NiemytzkyPlane` is injective. -/
lemma niemytzkyBoundaryPt_injective : Function.Injective niemytzkyBoundaryPt := by
  intro x y h
  exact (Prod.mk.inj (congrArg Subtype.val h)).1

@[simp, grind =]
lemma niemytzkyBoundaryPt_inj {x y : ℝ} :
    niemytzkyBoundaryPt x = niemytzkyBoundaryPt y ↔ x = y :=
  niemytzkyBoundaryPt_injective.eq_iff

lemma eq_niemytzkyBoundaryPt_iff {p : NiemytzkyPlane} {x : ℝ} :
    p = niemytzkyBoundaryPt x ↔ p.val.1 = x ∧ p.val.2 = 0 := by
  rw [NiemytzkyPlane.ext_iff, val_niemytzkyBoundaryPt, Prod.ext_iff]

/-- `NiemytzkyPlane` is inhabited by the origin `niemytzkyBoundaryPt 0`. -/
instance instInhabitedNiemytzkyPlane : Inhabited NiemytzkyPlane :=
  ⟨niemytzkyBoundaryPt 0⟩

/-- `NiemytzkyPlane` is nontrivial (`niemytzkyBoundaryPt 0 ≠ niemytzkyBoundaryPt 1`). -/
instance instNontrivialNiemytzkyPlane : Nontrivial NiemytzkyPlane :=
  ⟨⟨niemytzkyBoundaryPt 0, niemytzkyBoundaryPt 1, niemytzkyBoundaryPt_injective.ne zero_ne_one⟩⟩

/-- The open upper half-plane $\{p \in \Gamma \mid 0 < p.1.2\}$ inside `NiemytzkyPlane`. -/
@[expose]
def niemytzkyUpperHalfPlane : Set NiemytzkyPlane :=
  {p : NiemytzkyPlane | 0 < p.val.2}

/-- Explicit equational unfolding of `TopologicalSpace.niemytzkyUpperHalfPlane`. -/
lemma niemytzkyUpperHalfPlane_def :
    niemytzkyUpperHalfPlane = {p : NiemytzkyPlane | 0 < p.val.2} := rfl

@[simp, grind =]
lemma mem_niemytzkyUpperHalfPlane {p : NiemytzkyPlane} :
    p ∈ niemytzkyUpperHalfPlane ↔ 0 < p.val.2 := Iff.rfl

/-- The horizontal boundary axis $\{p \in \Gamma \mid p.1.2 = 0\}$ of `NiemytzkyPlane`. -/
@[expose]
def niemytzkyAxis : Set NiemytzkyPlane :=
  {p : NiemytzkyPlane | p.val.2 = 0}

/-- Explicit equational unfolding of `TopologicalSpace.niemytzkyAxis`. -/
lemma niemytzkyAxis_def : niemytzkyAxis = {p : NiemytzkyPlane | p.val.2 = 0} := rfl

@[simp, grind =]
lemma mem_niemytzkyAxis {p : NiemytzkyPlane} : p ∈ niemytzkyAxis ↔ p.val.2 = 0 := Iff.rfl

/-- The horizontal boundary axis `niemytzkyAxis` equals the range of `niemytzkyBoundaryPt`. -/
lemma niemytzkyAxis_eq_range : niemytzkyAxis = Set.range niemytzkyBoundaryPt := by
  ext p
  simp only [mem_niemytzkyAxis, Set.mem_range]
  refine ⟨fun hp ↦ ⟨p.val.1, ?_⟩, ?_⟩
  · exact NiemytzkyPlane.ext (Prod.ext rfl hp.symm)
  · rintro ⟨x, rfl⟩
    rfl

/-- Open tangent disc at $(x, 0)$ of radius parameter $r$: the boundary point
`niemytzkyBoundaryPt x` together with all points $q$ in the open upper half-plane satisfying
$(q.1.1 - x)^2 + q.1.2^2 < 2 r q.1.2$. -/
@[expose]
def niemytzkyTangentDisc (x r : ℝ) : Set NiemytzkyPlane :=
  {niemytzkyBoundaryPt x} ∪
    {q : NiemytzkyPlane | 0 < q.val.2 ∧ (q.val.1 - x) ^ 2 + q.val.2 ^ 2 < 2 * r * q.val.2}

/-- Explicit equational unfolding of `TopologicalSpace.niemytzkyTangentDisc`. -/
lemma niemytzkyTangentDisc_def (x r : ℝ) :
    niemytzkyTangentDisc x r =
      {niemytzkyBoundaryPt x} ∪
        {q : NiemytzkyPlane | 0 < q.val.2 ∧
            (q.val.1 - x) ^ 2 + q.val.2 ^ 2 < 2 * r * q.val.2} := rfl

/-- Membership characterization for `niemytzkyTangentDisc x r`. -/
@[grind =]
lemma mem_niemytzkyTangentDisc {x r : ℝ} {q : NiemytzkyPlane} :
    q ∈ niemytzkyTangentDisc x r ↔
      q = niemytzkyBoundaryPt x ∨ (0 < q.val.2 ∧
          (q.val.1 - x) ^ 2 + q.val.2 ^ 2 < 2 * r * q.val.2) :=
  Iff.rfl

@[simp]
lemma niemytzkyBoundaryPt_mem_niemytzkyTangentDisc (x r : ℝ) :
    niemytzkyBoundaryPt x ∈ niemytzkyTangentDisc x r :=
  Or.inl rfl

/-- A boundary point `niemytzkyBoundaryPt y` belongs to `niemytzkyTangentDisc x r` if and only if
$y = x$. -/
@[simp]
lemma niemytzkyBoundaryPt_mem_niemytzkyTangentDisc_iff {x y r : ℝ} :
    niemytzkyBoundaryPt y ∈ niemytzkyTangentDisc x r ↔ y = x := by
  rw [mem_niemytzkyTangentDisc, niemytzkyBoundaryPt_inj, val_niemytzkyBoundaryPt]
  simp

/-- Unified basic Niemytzky neighborhood of `p : NiemytzkyPlane` of radius `r`: the open Euclidean
disc centered at `p` of radius `r` within `NiemytzkyPlane` when `0 < p.1.2`, and the open tangent
disc `niemytzkyTangentDisc p.1.1 r` when `p.1.2 = 0`. -/
@[expose]
def niemytzkyBasicSet (p : NiemytzkyPlane) (r : ℝ) : Set NiemytzkyPlane :=
  {q : NiemytzkyPlane |
    (0 < p.val.2 ∧ (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < r ^ 2) ∨
      (p.val.2 = 0 ∧ q ∈ niemytzkyTangentDisc p.val.1 r)}

/-- Explicit equational unfolding of `TopologicalSpace.niemytzkyBasicSet`. -/
lemma niemytzkyBasicSet_def (p : NiemytzkyPlane) (r : ℝ) :
    niemytzkyBasicSet p r =
      {q : NiemytzkyPlane |
        (0 < p.val.2 ∧ (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < r ^ 2) ∨
          (p.val.2 = 0 ∧ q ∈ niemytzkyTangentDisc p.val.1 r)} := rfl

/-- Membership characterization for `TopologicalSpace.niemytzkyBasicSet`. -/
@[grind =]
lemma mem_niemytzkyBasicSet_iff {p q : NiemytzkyPlane} {r : ℝ} :
    q ∈ niemytzkyBasicSet p r ↔
      (0 < p.val.2 ∧ (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < r ^ 2) ∨
        (p.val.2 = 0 ∧ q ∈ niemytzkyTangentDisc p.val.1 r) := Iff.rfl

/-- For an interior point $0 < p.1.2$, `niemytzkyBasicSet p r` is the open Euclidean disc of
radius $r$ within `NiemytzkyPlane`. -/
lemma niemytzkyBasicSet_of_snd_pos {p : NiemytzkyPlane} (hp : 0 < p.val.2) (r : ℝ) :
    niemytzkyBasicSet p r =
      {q : NiemytzkyPlane | (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < r ^ 2} := by
  ext q
  simp [mem_niemytzkyBasicSet_iff, hp, hp.ne']

/-- For a boundary point $p.1.2 = 0$, `niemytzkyBasicSet p r` coincides with
`niemytzkyTangentDisc p.1.1 r`. -/
lemma niemytzkyBasicSet_of_snd_zero {p : NiemytzkyPlane} (hp : p.val.2 = 0) (r : ℝ) :
    niemytzkyBasicSet p r = niemytzkyTangentDisc p.val.1 r := by
  ext q
  simp [mem_niemytzkyBasicSet_iff, hp]

/-- At a boundary point `niemytzkyBoundaryPt x`, `niemytzkyBasicSet` simplifies to
`niemytzkyTangentDisc x r`. -/
@[simp]
lemma niemytzkyBasicSet_niemytzkyBoundaryPt (x r : ℝ) :
    niemytzkyBasicSet (niemytzkyBoundaryPt x) r = niemytzkyTangentDisc x r :=
  niemytzkyBasicSet_of_snd_zero rfl r

/-- Countable local neighborhood base
`niemytzkyLocalBase n p = niemytzkyBasicSet p (1 / ((n : ℝ) + 1))` at `p : NiemytzkyPlane`. -/
@[expose]
noncomputable def niemytzkyLocalBase (n : ℕ) (p : NiemytzkyPlane) : Set NiemytzkyPlane :=
  niemytzkyBasicSet p (1 / ((n : ℝ) + 1))

/-- Explicit equational unfolding of `TopologicalSpace.niemytzkyLocalBase`. -/
lemma niemytzkyLocalBase_def (n : ℕ) (p : NiemytzkyPlane) :
    niemytzkyLocalBase n p = niemytzkyBasicSet p (1 / ((n : ℝ) + 1)) := rfl

/-- Membership characterization for `TopologicalSpace.niemytzkyLocalBase`. -/
@[simp, grind =]
lemma mem_niemytzkyLocalBase_iff {n : ℕ} {p q : NiemytzkyPlane} :
    q ∈ niemytzkyLocalBase n p ↔ q ∈ niemytzkyBasicSet p (1 / ((n : ℝ) + 1)) := Iff.rfl

/-! ### Tangent-disc geometry, topology, and neighborhood bases
(``) -/

/-- Each tangent disc `niemytzkyTangentDisc x r` intersects `niemytzkyAxis` solely at
`niemytzkyBoundaryPt x`. -/
lemma niemytzkyTangentDisc_inter_niemytzkyAxis (x r : ℝ) :
    niemytzkyTangentDisc x r ∩ niemytzkyAxis = {niemytzkyBoundaryPt x} := by
  ext q
  simp only [Set.mem_inter_iff, mem_niemytzkyTangentDisc, mem_niemytzkyAxis,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩
  rintro ⟨rfl | ⟨hq_pos, _⟩, hq0⟩
  · rfl
  · linarith

/-- For every $x, r \in \mathbb{R}$, `niemytzkyTangentDisc x r` equals `{niemytzkyBoundaryPt x}`
union the open Euclidean disc $\{q \mid (q.1.1 - x)^2 + (q.1.2 - r)^2 < r^2\}$ in
`NiemytzkyPlane`. -/
theorem niemytzkyTangentDisc_eq_union_openDisc (x r : ℝ) :
    niemytzkyTangentDisc x r =
      {niemytzkyBoundaryPt x} ∪
        {q : NiemytzkyPlane | (q.val.1 - x) ^ 2 + (q.val.2 - r) ^ 2 < r ^ 2} := by
  ext q
  simp only [niemytzkyTangentDisc_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨fun ⟨_, hlt⟩ ↦ by linarith, fun hlt ↦ ⟨?_, by linarith⟩⟩
  have hne : q.val.2 ≠ 0 := by
    intro h0
    rw [h0] at hlt
    nlinarith [sq_nonneg (q.val.1 - x)]
  exact lt_of_le_of_ne q.property hne.symm

/-- Monotonicity of `niemytzkyTangentDisc x r` in the radius parameter $r$. -/
theorem niemytzkyTangentDisc_mono (x : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    niemytzkyTangentDisc x r₁ ⊆ niemytzkyTangentDisc x r₂ := by
  rintro q (rfl | ⟨hq_pos, hlt⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨hq_pos, hlt.trans_le (by nlinarith)⟩

/-- Every point `p : NiemytzkyPlane` belongs to `niemytzkyBasicSet p r` whenever $0 < r$. -/
theorem self_mem_niemytzkyBasicSet {p : NiemytzkyPlane} {r : ℝ} (hr : 0 < r) :
    p ∈ niemytzkyBasicSet p r := by
  rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
  · rw [niemytzkyBasicSet_of_snd_zero hp0, eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp0⟩]
    exact niemytzkyBoundaryPt_mem_niemytzkyTangentDisc p.val.1 r
  · rw [niemytzkyBasicSet_of_snd_pos hp_pos]
    simpa using sq_pos_of_pos hr

/-- Monotonicity of `niemytzkyBasicSet p r` in the radius parameter for $0 \le r_1 \le r_2$. -/
theorem niemytzkyBasicSet_mono {p : NiemytzkyPlane} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    niemytzkyBasicSet p r₁ ⊆ niemytzkyBasicSet p r₂ := by
  rintro q (⟨hp_pos, hball⟩ | ⟨hp0, hdisc⟩)
  · refine Or.inl ⟨hp_pos, hball.trans_le ?_⟩
    nlinarith
  · exact Or.inr ⟨hp0, niemytzkyTangentDisc_mono p.val.1 hle hdisc⟩

/-- On a boundary point $p.1.2 = 0$, `niemytzkyBasicSet p r` meets `niemytzkyAxis` solely at
`p`. -/
lemma niemytzkyBasicSet_inter_niemytzkyAxis {p : NiemytzkyPlane} (hp : p.val.2 = 0) (r : ℝ) :
    niemytzkyBasicSet p r ∩ niemytzkyAxis = {p} := by
  have hp_eq : niemytzkyBoundaryPt p.val.1 = p := (eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp⟩).symm
  rw [niemytzkyBasicSet_of_snd_zero hp, niemytzkyTangentDisc_inter_niemytzkyAxis, hp_eq]

/-- Every point $q$ in `niemytzkyTangentDisc x r` ($r > 0$) lies within product distance $2 r$ of
$(x, 0)$ in $\mathbb{R} \times \mathbb{R}$. -/
theorem dist_lt_two_mul_of_mem_niemytzkyTangentDisc {x r : ℝ} (hr : 0 < r) {q : NiemytzkyPlane}
    (hq : q ∈ niemytzkyTangentDisc x r) : dist q.val (x, 0) < 2 * r := by
  rcases hq with rfl | ⟨hq_pos, hlt⟩
  · simp [hr]
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hq_pos]
    have hsq₁ : (q.val.1 - x) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (q.val.2 - r)]
    have habs_u : |q.val.1 - x| < r := by
      simpa [abs_of_pos hr] using sq_lt_sq.mp hsq₁
    have hv_lt : q.val.2 < 2 * r := by nlinarith [sq_nonneg (q.val.1 - x)]
    exact max_lt (by linarith) hv_lt

/-- For distinct abscissas $x \neq y$ and any $r > 0$, choosing
$s = \min(\lvert y - x \rvert / 4, \lvert y - x \rvert^2 / (16 r)) > 0$ yields an open tangent disc
`niemytzkyTangentDisc y s` disjoint from `niemytzkyTangentDisc x r`. -/
theorem disjoint_niemytzkyTangentDisc_of_ne {x y r : ℝ} (hxy : x ≠ y) (hr : 0 < r) :
    Disjoint (niemytzkyTangentDisc y (min (|y - x| / 4) (|y - x| ^ 2 / (16 * r))))
      (niemytzkyTangentDisc x r) := by
  let d : ℝ := |y - x|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  let s : ℝ := min (d / 4) (d ^ 2 / (16 * r))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs₁ : s ≤ d / 4 := min_le_left _ _
  have hs₂ : s * (16 * r) ≤ d ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  rw [Set.disjoint_left]
  rintro q (rfl | ⟨hq_pos, hq_y⟩) hq_x
  · exact hxy (niemytzkyBoundaryPt_mem_niemytzkyTangentDisc_iff.mp hq_x).symm
  · rcases hq_x with rfl | ⟨_, hq_x⟩
    · simp at hq_pos
    · have hsq_u : (q.val.1 - y) ^ 2 < s ^ 2 := by nlinarith [sq_nonneg (q.val.2 - s)]
      have habs_uy : |q.val.1 - y| < s := by
        simpa [abs_of_pos hs] using sq_lt_sq.mp hsq_u
      have hv_lt : q.val.2 < 2 * s := by nlinarith [sq_nonneg (q.val.1 - y)]
      have htri : d ≤ |q.val.1 - y| + |q.val.1 - x| := by
        simpa [d, abs_sub_comm] using abs_sub_le y q.val.1 x
      have habs_ux : d / 2 < |q.val.1 - x| := by linarith
      have hlow : d ^ 2 < 4 * ((q.val.1 - x) ^ 2 + q.val.2 ^ 2) := by
        nlinarith [sq_abs (q.val.1 - x), sq_nonneg q.val.2]
      have hhigh : 4 * (2 * r * q.val.2) < d ^ 2 := by nlinarith
      linarith

/-- The Niemytzky (tangent-disc) topology on `NiemytzkyPlane`: a subset $W$ is open iff every point
$p \in W$ with $0 < p.1.2$ admits a metric ball neighborhood in $W$ and every boundary point
`niemytzkyBoundaryPt x ∈ W` admits a tangent-disc neighborhood `niemytzkyTangentDisc x r ⊆ W` with
$r > 0$. -/
instance instTopologicalSpaceNiemytzkyPlane : TopologicalSpace NiemytzkyPlane where
  IsOpen W :=
    (∀ p ∈ W, 0 < p.val.2 → ∃ ε > 0, {q : NiemytzkyPlane | dist q.val p.val < ε} ⊆ W) ∧
      (∀ x : ℝ, niemytzkyBoundaryPt x ∈ W → ∃ r > 0, niemytzkyTangentDisc x r ⊆ W)
  isOpen_univ :=
    ⟨fun _ _ _ ↦ ⟨1, zero_lt_one, Set.subset_univ _⟩,
      fun _ _ ↦ ⟨1, zero_lt_one, Set.subset_univ _⟩⟩
  isOpen_inter W₁ W₂ hW₁ hW₂ := by
    refine ⟨fun p ⟨hp₁, hp₂⟩ hp_pos ↦ ?_, fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
    · rcases hW₁.1 p hp₁ hp_pos with ⟨ε₁, hε₁, hsub₁⟩
      rcases hW₂.1 p hp₂ hp_pos with ⟨ε₂, hε₂, hsub₂⟩
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq ↦ ?_⟩
      have hq' : dist q.val p.val < min ε₁ ε₂ := hq
      exact ⟨hsub₁ (lt_min_iff.mp hq').1, hsub₂ (lt_min_iff.mp hq').2⟩
    · rcases hW₁.2 x hx₁ with ⟨r₁, hr₁, hsub₁⟩
      rcases hW₂.2 x hx₂ with ⟨r₂, hr₂, hsub₂⟩
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq ↦ ?_⟩
      exact ⟨hsub₁ (niemytzkyTangentDisc_mono x (min_le_left _ _) hq),
        hsub₂ (niemytzkyTangentDisc_mono x (min_le_right _ _) hq)⟩
  isOpen_sUnion S hS := by
    refine ⟨fun p ⟨W, hWS, hpW⟩ hp_pos ↦ ?_, fun x ⟨W, hWS, hxW⟩ ↦ ?_⟩
    · rcases (hS W hWS).1 p hpW hp_pos with ⟨ε, hε, hsub⟩
      exact ⟨ε, hε, hsub.trans (Set.subset_sUnion_of_mem hWS)⟩
    · rcases (hS W hWS).2 x hxW with ⟨r, hr, hsub⟩
      exact ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem hWS)⟩

/-- Explicit equational unfolding of `IsOpen` on `NiemytzkyPlane`. -/
lemma isOpen_niemytzkyPlane_def (W : Set NiemytzkyPlane) :
    IsOpen W =
      ((∀ p ∈ W, 0 < p.val.2 → ∃ ε > 0, {q : NiemytzkyPlane | dist q.val p.val < ε} ⊆ W) ∧
        (∀ x : ℝ, niemytzkyBoundaryPt x ∈ W → ∃ r > 0, niemytzkyTangentDisc x r ⊆ W)) := rfl

/-- Characterization of open subsets of `NiemytzkyPlane`. -/
@[grind =]
lemma isOpen_niemytzkyPlane_iff {W : Set NiemytzkyPlane} :
    IsOpen W ↔
      (∀ p ∈ W, 0 < p.val.2 → ∃ ε > 0, {q : NiemytzkyPlane | dist q.val p.val < ε} ⊆ W) ∧
        (∀ x : ℝ, niemytzkyBoundaryPt x ∈ W → ∃ r > 0, niemytzkyTangentDisc x r ⊆ W) := Iff.rfl

/-- The coordinate inclusion `Subtype.val` on `NiemytzkyPlane` is continuous. -/
theorem continuous_val_niemytzkyPlane : Continuous (X := NiemytzkyPlane) Subtype.val := by
  refine continuous_def.mpr fun U hU ↦ ?_
  rw [isOpen_niemytzkyPlane_iff]
  refine ⟨fun p hpU _ ↦ ?_, fun x hxU ↦ ?_⟩
  · rcases Metric.isOpen_iff.mp hU p.val hpU with ⟨ε, hε, hball⟩
    exact ⟨ε, hε, fun q hq ↦ hball hq⟩
  · rcases Metric.isOpen_iff.mp hU (x, 0) hxU with ⟨δ, hδ, hball⟩
    refine ⟨δ / 3, by positivity, fun q hq ↦ hball ?_⟩
    rw [Metric.mem_ball]
    exact (dist_lt_two_mul_of_mem_niemytzkyTangentDisc (by positivity) hq).trans (by linarith)

/-- The coordinate map `NiemytzkyPlane.val : NiemytzkyPlane → ℝ × ℝ` is continuous. -/
theorem NiemytzkyPlane.continuous_val : Continuous NiemytzkyPlane.val :=
  continuous_val_niemytzkyPlane

/-- The horizontal projection $p \mapsto p.1.1$ on `NiemytzkyPlane` is continuous. -/
theorem continuous_fst_niemytzkyPlane : Continuous (fun p : NiemytzkyPlane ↦ p.val.1) :=
  continuous_fst.comp continuous_val_niemytzkyPlane

/-- The vertical projection $p \mapsto p.1.2$ on `NiemytzkyPlane` is continuous. -/
theorem continuous_snd_niemytzkyPlane : Continuous (fun p : NiemytzkyPlane ↦ p.val.2) :=
  continuous_snd.comp continuous_val_niemytzkyPlane

/-- The open upper half-plane `niemytzkyUpperHalfPlane` is open in `NiemytzkyPlane`. -/
theorem isOpen_niemytzkyUpperHalfPlane : IsOpen niemytzkyUpperHalfPlane :=
  (isOpen_lt continuous_const continuous_snd_niemytzkyPlane)

/-- Every tangent disc `niemytzkyTangentDisc x r` of positive radius $r > 0$ is open in
`NiemytzkyPlane`. -/
theorem isOpen_niemytzkyTangentDisc (x : ℝ) {r : ℝ} (hr : 0 < r) :
    IsOpen (niemytzkyTangentDisc x r) := by
  rw [isOpen_niemytzkyPlane_iff]
  refine ⟨fun p hp hp_pos ↦ ?_, fun y hy ↦ ?_⟩
  · have hp_disc : (p.val.1 - x) ^ 2 + p.val.2 ^ 2 < 2 * r * p.val.2 := by
      rcases hp with rfl | ⟨_, hlt⟩
      · simp at hp_pos
      · exact hlt
    let V : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2 ∧ (z.1 - x) ^ 2 + z.2 ^ 2 < 2 * r * z.2}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))
          (continuous_const.mul continuous_snd))
    rcases Metric.isOpen_iff.mp hV_open p.val ⟨hp_pos, hp_disc⟩ with ⟨ε, hε, hball⟩
    exact ⟨ε, hε, fun q hq ↦ Or.inr (hball hq)⟩
  · rw [niemytzkyBoundaryPt_mem_niemytzkyTangentDisc_iff] at hy
    subst hy
    exact ⟨r, hr, Subset.rfl⟩

/-- At any point $p$ in the open upper half-plane ($0 < p.1.2$), metric balls of positive radius
form a basis of $\mathcal{N}(p)$ in `NiemytzkyPlane`. -/
theorem hasBasis_nhds_of_snd_pos {p : NiemytzkyPlane} (hp : 0 < p.val.2) :
    (𝓝 p).HasBasis ((0 : ℝ) < ·) (fun ε ↦ {q : NiemytzkyPlane | dist q.val p.val < ε}) := by
  rw [Filter.hasBasis_iff]
  intro S
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rcases mem_nhds_iff.mp hS with ⟨W, hWS, hW_open, hpW⟩
    rcases (isOpen_niemytzkyPlane_iff.mp hW_open).1 p hpW hp with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, hsub.trans hWS⟩
  · rintro ⟨ε, hε, hsub⟩
    have hball_open : IsOpen {q : NiemytzkyPlane | dist q.val p.val < ε} :=
      Metric.isOpen_ball.preimage continuous_val_niemytzkyPlane
    exact mem_of_superset (hball_open.mem_nhds (by simp [hε])) hsub

/-- At any boundary point `niemytzkyBoundaryPt x`, open tangent discs of positive radius form a
basis of $\mathcal{N}(\mathrm{niemytzkyBoundaryPt}\,x)$ in `NiemytzkyPlane`. -/
theorem hasBasis_nhds_niemytzkyBoundaryPt (x : ℝ) :
    (𝓝 (niemytzkyBoundaryPt x)).HasBasis ((0 : ℝ) < ·) (niemytzkyTangentDisc x) := by
  rw [Filter.hasBasis_iff]
  intro S
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rcases mem_nhds_iff.mp hS with ⟨W, hWS, hW_open, hxW⟩
    rcases (isOpen_niemytzkyPlane_iff.mp hW_open).2 x hxW with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans hWS⟩
  · rintro ⟨r, hr, hsub⟩
    have hmem : niemytzkyBoundaryPt x ∈ niemytzkyTangentDisc x r :=
      niemytzkyBoundaryPt_mem_niemytzkyTangentDisc x r
    exact mem_of_superset ((isOpen_niemytzkyTangentDisc x hr).mem_nhds hmem) hsub

/-- Every basic Niemytzky set `niemytzkyBasicSet p r` of positive radius $0 < r$ is open in
`NiemytzkyPlane`. -/
theorem isOpen_niemytzkyBasicSet {p : NiemytzkyPlane} {r : ℝ} (hr : 0 < r) :
    IsOpen (niemytzkyBasicSet p r) := by
  rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
  · rw [niemytzkyBasicSet_of_snd_zero hp0]
    exact isOpen_niemytzkyTangentDisc p.val.1 hr
  · rw [niemytzkyBasicSet_of_snd_pos hp_pos]
    exact isOpen_lt
      (((continuous_fst_niemytzkyPlane.sub continuous_const).pow 2).add
        ((continuous_snd_niemytzkyPlane.sub continuous_const).pow 2))
      continuous_const

/-- Characterization of open subsets of `NiemytzkyPlane` in terms of `niemytzkyBasicSet`: $W$ is
open if and only if every $p \in W$ admits $r > 0$ with `niemytzkyBasicSet p r ⊆ W`. -/
theorem isOpen_niemytzkyPlane_iff_basicSet {W : Set NiemytzkyPlane} :
    IsOpen W ↔ ∀ p ∈ W, ∃ r > 0, niemytzkyBasicSet p r ⊆ W := by
  constructor
  · intro hW p hpW
    rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
    · rcases (isOpen_niemytzkyPlane_iff.mp hW).2 p.val.1
          ((eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp0⟩) ▸ hpW) with ⟨r, hr, hrW⟩
      exact ⟨r, hr, by rwa [niemytzkyBasicSet_of_snd_zero hp0]⟩
    · rcases (isOpen_niemytzkyPlane_iff.mp hW).1 p hpW hp_pos with ⟨ε, hε, hball⟩
      refine ⟨ε, hε, fun q hq ↦ hball ?_⟩
      rw [niemytzkyBasicSet_of_snd_pos hp_pos] at hq
      have hq' : (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < ε ^ 2 := hq
      have hx_lt : |q.val.1 - p.val.1| < ε :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.val.2 - p.val.2)]) hε.le
      have hy_lt : |q.val.2 - p.val.2| < ε :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.val.1 - p.val.1)]) hε.le
      change dist q.val p.val < ε
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hx_lt hy_lt
  · intro h
    rw [isOpen_niemytzkyPlane_iff]
    refine ⟨fun p hpW hp_pos ↦ ?_, fun x hxW ↦ ?_⟩
    · rcases h p hpW with ⟨r, hr, hrW⟩
      refine ⟨r / 2, half_pos hr, fun q hq ↦ hrW ?_⟩
      rw [niemytzkyBasicSet_of_snd_pos hp_pos]
      have hq' : dist q.val p.val < r / 2 := hq
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq'
      rcases max_lt_iff.mp hq' with ⟨hx, hy⟩
      have hx_sq : (q.val.1 - p.val.1) ^ 2 < (r / 2) ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2
      have hy_sq : (q.val.2 - p.val.2) ^ 2 < (r / 2) ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (abs_lt.mp hy).1 (abs_lt.mp hy).2
      change (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < r ^ 2
      nlinarith
    · rcases h (niemytzkyBoundaryPt x) hxW with ⟨r, hr, hrW⟩
      exact ⟨r, hr, by rwa [niemytzkyBasicSet_niemytzkyBoundaryPt] at hrW⟩

/-- The neighborhoods of any `p : NiemytzkyPlane` admit the positive-radius sets
`niemytzkyBasicSet p r` ($0 < r$) as a filter basis. -/
theorem hasBasis_nhds_niemytzkyBasicSet (p : NiemytzkyPlane) :
    (𝓝 p).HasBasis ((0 : ℝ) < ·) (niemytzkyBasicSet p) := by
  refine Filter.HasBasis.mk fun s ↦ ?_
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨t, hts, hto, hpt⟩
    rcases isOpen_niemytzkyPlane_iff_basicSet.mp hto p hpt with ⟨r, hr, hrt⟩
    exact ⟨r, hr, hrt.trans hts⟩
  · rintro ⟨r, hr, hrs⟩
    exact ⟨niemytzkyBasicSet p r, hrs, isOpen_niemytzkyBasicSet hr, self_mem_niemytzkyBasicSet hr⟩

/-- The countable family `niemytzkyLocalBase n p = niemytzkyBasicSet p (1 / (n + 1))` (`n : ℕ`)
forms a countable neighborhood basis at `p : NiemytzkyPlane`. -/
theorem hasCountableBasis_nhds_niemytzkyLocalBase (p : NiemytzkyPlane) :
    (𝓝 p).HasCountableBasis (fun _ : ℕ ↦ True) (fun n ↦ niemytzkyLocalBase n p) where
  countable := to_countable _
  toHasBasis := by
    refine Filter.HasBasis.mk fun s ↦ ?_
    rw [(hasBasis_nhds_niemytzkyBasicSet p).mem_iff]
    constructor
    · rintro ⟨r, hr, hrs⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      have hn_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨n, trivial, (niemytzkyBasicSet_mono hn_pos.le hn.le).trans hrs⟩
    · rintro ⟨n, -, hns⟩
      exact ⟨1 / ((n : ℝ) + 1), by positivity, hns⟩

private lemma isClosed_euclid_le (a b c : ℝ) :
    IsClosed {w : NiemytzkyPlane | (w.val.1 - a) ^ 2 + (w.val.2 - b) ^ 2 ≤ c} :=
  isClosed_le
    (((continuous_fst_niemytzkyPlane.sub continuous_const).pow 2).add
      ((continuous_snd_niemytzkyPlane.sub continuous_const).pow 2))
    continuous_const

/-- For every $x \in \mathbb{R}$ and $0 < r$, the closure of `niemytzkyTangentDisc x (r / 2)` is
contained in `niemytzkyTangentDisc x r`. -/
theorem closure_niemytzkyTangentDisc_half_subset {x r : ℝ} (hr : 0 < r) :
    closure (niemytzkyTangentDisc x (r / 2)) ⊆ niemytzkyTangentDisc x r := by
  have hsub : niemytzkyTangentDisc x (r / 2) ⊆
      {w : NiemytzkyPlane | (w.val.1 - x) ^ 2 + (w.val.2 - r / 2) ^ 2 ≤ (r / 2) ^ 2} := by
    rintro w (rfl | ⟨_, hlt⟩)
    · simp
    · change (w.val.1 - x) ^ 2 + (w.val.2 - r / 2) ^ 2 ≤ (r / 2) ^ 2
      nlinarith
  intro q hq
  have hq_le : (q.val.1 - x) ^ 2 + (q.val.2 - r / 2) ^ 2 ≤ (r / 2) ^ 2 :=
    closure_minimal hsub (isClosed_euclid_le x (r / 2) ((r / 2) ^ 2)) hq
  rcases q.snd_eq_zero_or_pos with hq0 | hq_pos
  · have hqx : q.val.1 = x := by
      rw [hq0] at hq_le
      nlinarith [sq_nonneg (q.val.1 - x)]
    exact Or.inl (eq_niemytzkyBoundaryPt_iff.mpr ⟨hqx, hq0⟩)
  · refine Or.inr ⟨hq_pos, ?_⟩
    nlinarith [mul_pos hr hq_pos]

/-- For every `p : NiemytzkyPlane` and $0 < r$, the closure of `niemytzkyBasicSet p (r / 2)` is
contained in `niemytzkyBasicSet p r`. -/
theorem closure_niemytzkyBasicSet_half_subset {p : NiemytzkyPlane} {r : ℝ} (hr : 0 < r) :
    closure (niemytzkyBasicSet p (r / 2)) ⊆ niemytzkyBasicSet p r := by
  rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
  · rw [niemytzkyBasicSet_of_snd_zero hp0, niemytzkyBasicSet_of_snd_zero hp0]
    exact closure_niemytzkyTangentDisc_half_subset hr
  · rw [niemytzkyBasicSet_of_snd_pos hp_pos, niemytzkyBasicSet_of_snd_pos hp_pos]
    have hsub : {q : NiemytzkyPlane | (q.val.1 - p.val.1) ^ 2 +
        (q.val.2 - p.val.2) ^ 2 < (r / 2) ^ 2} ⊆
        {w : NiemytzkyPlane | (w.val.1 - p.val.1) ^ 2 + (w.val.2 - p.val.2) ^ 2 ≤ (r / 2) ^ 2} :=
      fun _ (h : (_ - _) ^ 2 + (_ - _) ^ 2 < _) ↦ le_of_lt h
    intro q hq
    have hq_le : (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 ≤ (r / 2) ^ 2 :=
      closure_minimal hsub (isClosed_euclid_le p.val.1 p.val.2 ((r / 2) ^ 2)) hq
    change (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 < r ^ 2
    nlinarith

/-- `NiemytzkyPlane` is first-countable: every point admits a countable neighborhood basis indexed
by reciprocal natural radii $(n + 1)^{-1}$. -/
instance instFirstCountableTopologyNiemytzkyPlane : FirstCountableTopology NiemytzkyPlane where
  nhds_generated_countable p := by
    rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
    · have hp_eq : p = niemytzkyBoundaryPt p.val.1 :=
        eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp0⟩
      rw [hp_eq]
      have hbasis : (𝓝 (niemytzkyBoundaryPt p.val.1)).HasBasis (fun _ : ℕ ↦ True)
          (fun n : ℕ ↦ niemytzkyTangentDisc p.val.1 (((n : ℝ) + 1)⁻¹)) := by
        rw [Filter.hasBasis_iff]
        intro S
        rw [(hasBasis_nhds_niemytzkyBoundaryPt p.val.1).mem_iff]
        refine ⟨fun ⟨r, hr, hsub⟩ ↦ ?_, fun ⟨n, _, hsub⟩ ↦
          ⟨((n : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), hsub⟩⟩
        rcases exists_nat_one_div_lt hr with ⟨n, hn⟩
        rw [one_div] at hn
        exact ⟨n, trivial, (niemytzkyTangentDisc_mono p.val.1 hn.le).trans hsub⟩
      exact hbasis.isCountablyGenerated
    · have hbasis : (𝓝 p).HasBasis (fun _ : ℕ ↦ True)
          (fun n : ℕ ↦ {q : NiemytzkyPlane | dist q.val p.val < ((n : ℝ) + 1)⁻¹}) := by
        rw [Filter.hasBasis_iff]
        intro S
        rw [(hasBasis_nhds_of_snd_pos hp_pos).mem_iff]
        refine ⟨fun ⟨ε, hε, hsub⟩ ↦ ?_, fun ⟨n, _, hsub⟩ ↦
          ⟨((n : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), hsub⟩⟩
        rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
        rw [one_div] at hn
        exact ⟨n, trivial, fun q (hq : dist q.val p.val < _) ↦ hsub (hq.trans hn)⟩
      exact hbasis.isCountablyGenerated

/-- `NiemytzkyPlane` is submetrizable via its continuous coordinate injection into
$\mathbb{R} \times \mathbb{R}$. -/
theorem isSubmetrizableSpace_niemytzkyPlane : IsSubmetrizableSpace NiemytzkyPlane :=
  isSubmetrizableSpace_of_continuous_injective continuous_val_niemytzkyPlane
    NiemytzkyPlane.val_injective

/-- The boundary map `niemytzkyBoundaryPt : ℝ → NiemytzkyPlane` is not continuous. -/
theorem not_continuous_niemytzkyBoundaryPt : ¬ Continuous niemytzkyBoundaryPt := by
  intro hcont
  have hpre : IsOpen (niemytzkyBoundaryPt ⁻¹' niemytzkyTangentDisc 0 1) :=
    (isOpen_niemytzkyTangentDisc 0 zero_lt_one).preimage hcont
  have heq : niemytzkyBoundaryPt ⁻¹' niemytzkyTangentDisc 0 1 = ({0} : Set ℝ) := by
    ext x
    simp
  rw [heq] at hpre
  rcases Metric.isOpen_iff.mp hpre 0 rfl with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h0 : ε / 2 = 0 := hball hmem
  linarith

/-- The coordinate inclusion `Subtype.val` on `NiemytzkyPlane` is not a topological inducing
map, showing that the Niemytzky topology is strictly finer than the Euclidean subspace topology on
the closed upper half-plane. -/
theorem not_isInducing_val_niemytzkyPlane :
    ¬ Topology.IsInducing (X := NiemytzkyPlane) Subtype.val := by
  intro hind
  apply not_continuous_niemytzkyBoundaryPt
  rw [hind.continuous_iff]
  exact continuous_id.prodMk continuous_const

/-! ### Complete regularity and Tychonoff separation (``) -/

private noncomputable def niemytzkyTangentUrysohn (x r : ℝ) (q : NiemytzkyPlane) : ℝ :=
  if q.val.2 = 0 then
    if q.val.1 = x then 0 else 1
  else
    min 1 (((q.val.1 - x) ^ 2 + q.val.2 ^ 2) / (2 * r * q.val.2))

private lemma niemytzkyTangentUrysohn_mem_Icc (x : ℝ) {r : ℝ} (hr : 0 < r) (q : NiemytzkyPlane) :
    niemytzkyTangentUrysohn x r q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold niemytzkyTangentUrysohn
  split_ifs with h0 hx
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hq_pos : 0 < q.val.2 := lt_of_le_of_ne q.property (Ne.symm h0)
    refine ⟨le_min zero_le_one (div_nonneg (by positivity) (by positivity)), min_le_left _ _⟩

private lemma niemytzkyTangentUrysohn_boundaryPt_self (x r : ℝ) :
    niemytzkyTangentUrysohn x r (niemytzkyBoundaryPt x) = 0 := by
  simp [niemytzkyTangentUrysohn]

private lemma niemytzkyTangentUrysohn_eq_one_of_notMem {x r : ℝ} (hr : 0 < r) {q : NiemytzkyPlane}
    (hq : q ∉ niemytzkyTangentDisc x r) : niemytzkyTangentUrysohn x r q = 1 := by
  unfold niemytzkyTangentUrysohn
  split_ifs with h0 hx
  · exfalso
    exact hq (Or.inl (eq_niemytzkyBoundaryPt_iff.mpr ⟨hx, h0⟩))
  · rfl
  · have hq_pos : 0 < q.val.2 := lt_of_le_of_ne q.property (Ne.symm h0)
    have hge : 2 * r * q.val.2 ≤ (q.val.1 - x) ^ 2 + q.val.2 ^ 2 := by
      by_contra hlt
      push Not at hlt
      exact hq (Or.inr ⟨hq_pos, hlt⟩)
    exact min_eq_left ((one_le_div (by positivity)).mpr hge)

private lemma continuous_niemytzkyTangentUrysohn (x : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (niemytzkyTangentUrysohn x r) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  rcases q₀.snd_eq_zero_or_pos with hq₀0 | hq₀_pos
  · by_cases hqx : q₀.val.1 = x
    · have hq₀_eq : q₀ = niemytzkyBoundaryPt x := eq_niemytzkyBoundaryPt_iff.mpr ⟨hqx, hq₀0⟩
      rw [hq₀_eq, ContinuousAt, niemytzkyTangentUrysohn_boundaryPt_self, Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := min ε 1
      have hδ_pos : 0 < δ := lt_min hε zero_lt_one
      have hδ_le_ε : δ ≤ ε := min_le_left _ _
      filter_upwards [(isOpen_niemytzkyTangentDisc x (mul_pos hδ_pos hr)).mem_nhds
        (niemytzkyBoundaryPt_mem_niemytzkyTangentDisc x (δ * r))] with q hq
      have hnonneg : 0 ≤ niemytzkyTangentUrysohn x r q :=
        (niemytzkyTangentUrysohn_mem_Icc x hr q).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      rcases hq with rfl | ⟨hq_pos, hlt⟩
      · simpa [niemytzkyTangentUrysohn_boundaryPt_self] using hε
      · have h0 : q.val.2 ≠ 0 := hq_pos.ne'
        have hdiv : ((q.val.1 - x) ^ 2 + q.val.2 ^ 2) / (2 * r * q.val.2) < δ :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        have hval : niemytzkyTangentUrysohn x r q ≤
            ((q.val.1 - x) ^ 2 + q.val.2 ^ 2) / (2 * r * q.val.2) := by
          simp only [niemytzkyTangentUrysohn, h0, ↓reduceIte]
          exact min_le_right _ _
        exact (hval.trans_lt hdiv).trans_le hδ_le_ε
    · let y : ℝ := q₀.val.1
      have hq₀_eq : q₀ = niemytzkyBoundaryPt y := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hq₀0⟩
      have hxy : x ≠ y := Ne.symm hqx
      let s : ℝ := min (|y - x| / 4) (|y - x| ^ 2 / (16 * r))
      have hs : 0 < s :=
        lt_min (div_pos (abs_pos.mpr (sub_ne_zero.mpr hqx)) (by norm_num))
          (div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hqx)) 2) (by positivity))
      have hdisj := disjoint_niemytzkyTangentDisc_of_ne hxy hr
      rw [hq₀_eq]
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [(isOpen_niemytzkyTangentDisc y hs).mem_nhds
        (niemytzkyBoundaryPt_mem_niemytzkyTangentDisc y s)] with q hq
      exact (niemytzkyTangentUrysohn_eq_one_of_notMem hr
        (Set.disjoint_left.mp hdisj hq)).symm
  · let ψ : NiemytzkyPlane → ℝ :=
      fun q ↦ min 1 (((q.val.1 - x) ^ 2 + q.val.2 ^ 2) / (2 * r * q.val.2))
    have hnum : ContinuousAt (fun q : NiemytzkyPlane ↦ (q.val.1 - x) ^ 2 + q.val.2 ^ 2) q₀ :=
      (((continuous_fst_niemytzkyPlane.sub continuous_const).pow 2).add
        (continuous_snd_niemytzkyPlane.pow 2)).continuousAt
    have hden : ContinuousAt (fun q : NiemytzkyPlane ↦ 2 * r * q.val.2) q₀ :=
      (continuous_const.mul continuous_snd_niemytzkyPlane).continuousAt
    have hden_ne : 2 * r * q₀.val.2 ≠ 0 := by positivity
    have hψ : ContinuousAt ψ q₀ := continuousAt_const.min (hnum.div hden hden_ne)
    refine hψ.congr ?_
    filter_upwards [isOpen_niemytzkyUpperHalfPlane.mem_nhds hq₀_pos] with q hq
    have hne : q.val.2 ≠ 0 := (mem_niemytzkyUpperHalfPlane.mp hq).ne'
    simp [niemytzkyTangentUrysohn, ψ, hne]

/-- `NiemytzkyPlane` is completely regular: points can be separated from closed sets by continuous
functions into the unit interval $[0, 1]$. -/
instance instCompletelyRegularSpaceNiemytzkyPlane : CompletelyRegularSpace NiemytzkyPlane := by
  rw [completelyRegularSpace_iff_isOpen]
  intro p W hW hpW
  rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
  · have hp_eq : p = niemytzkyBoundaryPt p.val.1 := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp0⟩
    rw [hp_eq] at hpW ⊢
    rcases (isOpen_niemytzkyPlane_iff.mp hW).2 p.val.1 hpW with ⟨r, hr, hrW⟩
    refine ⟨fun q ↦ ⟨niemytzkyTangentUrysohn p.val.1 r q, niemytzkyTangentUrysohn_mem_Icc p.val.1
        hr q⟩,
      (continuous_niemytzkyTangentUrysohn p.val.1 hr).subtype_mk _,
      Subtype.ext (niemytzkyTangentUrysohn_boundaryPt_self p.val.1 r), fun q hq ↦ Subtype.ext ?_⟩
    exact niemytzkyTangentUrysohn_eq_one_of_notMem hr fun hqD ↦ hq (hrW hqD)
  · rcases (isOpen_niemytzkyPlane_iff.mp hW).1 p hpW hp_pos with ⟨ε, hε, hεW⟩
    let φ : NiemytzkyPlane → ℝ := fun q ↦ min 1 (dist q.val p.val / ε)
    have hφ_cont : Continuous φ :=
      continuous_const.min
        ((continuous_val_niemytzkyPlane.dist continuous_const).div_const ε)
    have hφ_mem : ∀ q, φ q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦
      ⟨le_min zero_le_one (div_nonneg dist_nonneg hε.le), min_le_left _ _⟩
    refine ⟨fun q ↦ ⟨φ q, hφ_mem q⟩, hφ_cont.subtype_mk hφ_mem,
      Subtype.ext (by simp [φ]), fun q hq ↦ Subtype.ext ?_⟩
    have hge : ε ≤ dist q.val p.val := not_lt.mp fun hlt ↦ hq (hεW hlt)
    exact min_eq_left ((one_le_div hε).mpr hge)

/-- `NiemytzkyPlane` is a $T_0$-space. -/
instance instT0SpaceNiemytzkyPlane : T0Space NiemytzkyPlane :=
  t0Space_of_injective_of_continuous NiemytzkyPlane.val_injective continuous_val_niemytzkyPlane

/-- `NiemytzkyPlane` is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
instance instT35SpaceNiemytzkyPlane : T35Space NiemytzkyPlane :=
  ⟨⟩

/-- `NiemytzkyPlane` is a Hausdorff ($T_2$) topological space. -/
instance instT2SpaceNiemytzkyPlane : T2Space NiemytzkyPlane :=
  inferInstance

/-- `NiemytzkyPlane` is a regular topological space. -/
instance instRegularSpaceNiemytzkyPlane : RegularSpace NiemytzkyPlane :=
  inferInstance

/-- `NiemytzkyPlane` is a $T_3$ (regular Hausdorff) topological space. -/
instance instT3SpaceNiemytzkyPlane : T3Space NiemytzkyPlane :=
  inferInstance

/-- `NiemytzkyPlane` is functionally Hausdorff. -/
theorem isFunctionallyHausdorff_niemytzkyPlane : IsFunctionallyHausdorff NiemytzkyPlane :=
  isFunctionallyHausdorff_of_t35Space NiemytzkyPlane

/-! ### Separability, closed discrete continuum axis, and non-normality
(``) -/

private def niemytzkyRatUpperPt (q : ℚ × {r : ℚ // 0 < r}) : NiemytzkyPlane :=
  ⟨((q.1 : ℝ), (q.2.val : ℝ)), le_of_lt (Rat.cast_pos.mpr q.2.property)⟩

/-- `NiemytzkyPlane` is separable: rational points in the open upper half-plane form a countable
dense subset. -/
instance instSeparableSpaceNiemytzkyPlane : SeparableSpace NiemytzkyPlane := by
  refine ⟨⟨Set.range niemytzkyRatUpperPt, Set.countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro W hW ⟨p, hpW⟩
  have hex_pos : ∃ p' ∈ W, 0 < p'.val.2 := by
    rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
    · have hp_eq : p = niemytzkyBoundaryPt p.val.1 := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp0⟩
      rw [hp_eq] at hpW
      rcases (isOpen_niemytzkyPlane_iff.mp hW).2 p.val.1 hpW with ⟨r, hr, hrW⟩
      refine ⟨⟨(p.val.1, r), hr.le⟩, hrW (Or.inr ⟨hr, ?_⟩), hr⟩
      dsimp only [NiemytzkyPlane.val]
      nlinarith
    · exact ⟨p, hpW, hp_pos⟩
  rcases hex_pos with ⟨p', hp'W, hp'_pos⟩
  rcases (isOpen_niemytzkyPlane_iff.mp hW).1 p' hp'W hp'_pos with ⟨ε, hε, hball⟩
  rcases exists_rat_btwn (lt_add_of_pos_right p'.val.1 hε) with ⟨q₁, hq₁_lo, hq₁_hi⟩
  rcases exists_rat_btwn (lt_add_of_pos_right p'.val.2 hε) with ⟨q₂, hq₂_lo, hq₂_hi⟩
  have hq₂_pos : 0 < q₂ := Rat.cast_pos.mp (hp'_pos.trans hq₂_lo)
  let z : NiemytzkyPlane := niemytzkyRatUpperPt (q₁, ⟨q₂, hq₂_pos⟩)
  refine ⟨z, hball ?_, ⟨(q₁, ⟨q₂, hq₂_pos⟩), rfl⟩⟩
  change dist ((q₁ : ℝ), (q₂ : ℝ)) p'.val < ε
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- The horizontal boundary axis `niemytzkyAxis` is closed in `NiemytzkyPlane`. -/
theorem isClosed_niemytzkyAxis : IsClosed niemytzkyAxis :=
  isClosed_singleton.preimage continuous_snd_niemytzkyPlane

/-- The horizontal boundary axis `niemytzkyAxis` carries the discrete subspace topology. -/
instance instDiscreteTopologyNiemytzkyAxis : DiscreteTopology niemytzkyAxis := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  have ha_eq : a.val = niemytzkyBoundaryPt a.val.val.1 :=
    eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, a.property⟩
  have hpre : ({a} : Set niemytzkyAxis) =
      (Subtype.val : niemytzkyAxis → NiemytzkyPlane) ⁻¹' niemytzkyTangentDisc a.val.val.1 1 := by
    ext b
    have hb_eq : b.val = niemytzkyBoundaryPt b.val.val.1 :=
      eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, b.property⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    rw [hb_eq, niemytzkyBoundaryPt_mem_niemytzkyTangentDisc_iff]
    refine ⟨fun h ↦ by rw [h], fun h ↦ Subtype.ext ?_⟩
    rw [hb_eq, ha_eq, h]
  rw [hpre]
  exact (isOpen_niemytzkyTangentDisc a.val.val.1 zero_lt_one).preimage continuous_subtypeVal

/-- Every subset of the boundary horizontal axis `niemytzkyAxis` is closed in
`NiemytzkyPlane`. -/
theorem isClosed_of_subset_niemytzkyAxis {A : Set NiemytzkyPlane} (hA : A ⊆ niemytzkyAxis) :
    IsClosed A := by
  have heq : (Subtype.val '' ((Subtype.val : niemytzkyAxis → NiemytzkyPlane) ⁻¹' A)) = A := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact hA
  rw [← heq]
  exact isClosed_niemytzkyAxis.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
    (isClosed_discrete _)

/-- Canonical bijection between the boundary axis `niemytzkyAxis` and $\mathbb{R}$. -/
@[expose]
def niemytzkyAxisEquivReal : niemytzkyAxis ≃ ℝ where
  toFun a := a.val.val.1
  invFun x := ⟨niemytzkyBoundaryPt x, rfl⟩
  left_inv a := Subtype.ext (eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, a.property⟩).symm
  right_inv _ := rfl

@[simp, grind =]
lemma niemytzkyAxisEquivReal_apply (a : niemytzkyAxis) :
    niemytzkyAxisEquivReal a = a.val.val.1 := rfl

@[simp, grind =]
lemma niemytzkyAxisEquivReal_symm_apply (x : ℝ) :
    niemytzkyAxisEquivReal.symm x = ⟨niemytzkyBoundaryPt x, rfl⟩ := rfl

/-- The boundary axis `niemytzkyAxis` has cardinality equal to the continuum $\mathfrak{c}$. -/
theorem mk_niemytzkyAxis : #niemytzkyAxis = Cardinal.continuum :=
  (Cardinal.mk_congr niemytzkyAxisEquivReal).trans Cardinal.mk_real

/-- The boundary axis `niemytzkyAxis` is uncountable. -/
instance instUncountableNiemytzkyAxis : Uncountable niemytzkyAxis :=
  Uncountable.of_equiv ℝ niemytzkyAxisEquivReal.symm

/-- The boundary axis `niemytzkyAxis` is not separable, witnessing that a closed subspace of a
first-countable separable Tychonoff space need not be separable. -/
theorem not_separableSpace_niemytzkyAxis : ¬ SeparableSpace niemytzkyAxis := by
  intro hsep
  rcases exists_countable_dense niemytzkyAxis with ⟨d, hd_count, hd_dense⟩
  have hd_univ : d = Set.univ := by
    rw [← (isClosed_discrete d).closure_eq, hd_dense.closure_eq]
  have hcnt : Countable niemytzkyAxis := Set.countable_univ_iff.mp (hd_univ ▸ hd_count)
  exact not_countable_iff.mpr (inferInstance : Uncountable niemytzkyAxis) hcnt

/-- `NiemytzkyPlane` is not normal: it is separable while containing the closed discrete subspace
`niemytzkyAxis` of cardinality $\mathfrak{c}$. -/
theorem not_normalSpace_niemytzkyPlane : ¬ NormalSpace NiemytzkyPlane :=
  isClosed_niemytzkyAxis.not_normal_of_continuum_le_mk mk_niemytzkyAxis.ge

/-- `NiemytzkyPlane` is not a $T_4$-space. -/
theorem not_t4Space_niemytzkyPlane : ¬ T4Space NiemytzkyPlane :=
  fun h ↦ not_normalSpace_niemytzkyPlane h.toNormalSpace

/-- `NiemytzkyPlane` is not second-countable, since its subspace `niemytzkyAxis` is not
separable. -/
theorem not_secondCountableTopology_niemytzkyPlane : ¬ SecondCountableTopology NiemytzkyPlane :=
  fun _ ↦ not_separableSpace_niemytzkyAxis inferInstance

/-- `NiemytzkyPlane` is not metrizable, since every metrizable space is normal. -/
theorem not_metrizableSpace_niemytzkyPlane : ¬ MetrizableSpace NiemytzkyPlane := by
  intro _
  let _ : MetricSpace NiemytzkyPlane := TopologicalSpace.metrizableSpaceMetric NiemytzkyPlane
  exact not_normalSpace_niemytzkyPlane inferInstance

end TopologicalSpace
