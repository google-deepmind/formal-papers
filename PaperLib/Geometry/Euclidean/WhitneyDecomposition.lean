module

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Data.Int.Interval

/-!
# Whitney Decompositions of Open Subsets of Euclidean Space

This module develops the Euclidean and metric-space theory of Whitney decompositions of nonempty
open proper subsets $\Omega \subsetneq \mathbb{R}^n$ ($n \ge 1$) into closed dyadic cubes with
pairwise disjoint interiors and boundary-proportional side lengths, following Grafakos,
*Classical Fourier Analysis* (3rd ed.), Appendix J:

- **Auxiliary set-distance and open-set boundary-distance lemmas**
  (`EuclideanGeometry.setDist_eq_sInf_infDist`, `EuclideanGeometry.infDist_le_setDist_add_diam`,
  `EuclideanGeometry.disjoint_of_setDist_pos`,
  `EuclideanGeometry.setDist_frontier_eq_setDist_compl`), extending `PaperLib.Metric.setDist`
  from `PaperLib.Geometry.Metric.FermatSteiner.Basic` and identifying set distance to
  $\partial\Omega$ with set distance to $\Omega^{\mathsf{c}}$ via
  `EuclideanGeometry.infDist_frontier_eq_infDist_compl`.
- **Closed dyadic cubes in `EuclideanSpace ℝ (Fin n)`** (`EuclideanGeometry.WhitneyCube`,
  `EuclideanGeometry.cubeOfPoint`), with side length $2^k$, closed cube carrier `toSet`, midpoint
  `center`, dyadic `parent`, touching relation `AreNeighbors`, interior and closure formulas,
  Euclidean diameter bounds, dyadic nesting, and fine-scale subcube decomposition.
- **Bundled Whitney decompositions and quantitative overlap/separation bounds**
  (`EuclideanGeometry.WhitneyDecomposition`), including neighbor side-length ratios in $[1/4, 4]$,
  pointwise frontier distance bounds $\sqrt{n}\,\ell(Q) \le \mathrm{dist}(x, \partial\Omega) \le
  5\sqrt{n}\,\ell(Q)$, non-neighbor separation $\max(\ell(Q)/4, \ell(Q')/4) \le \mathrm{dist}(x, y)$
  and $(\ell(Q) + \ell(Q')) / 8 \le \mathrm{dist}(x, y)$, and pointwise $12^n$ multiplicity bounds
  for both open and closed $(\ell(Q)/4)$-thickenings.
- **Existence via maximal dyadic cubes and planar upper half-plane model**
  (`EuclideanGeometry.whitneyCubes`, `EuclideanGeometry.canonicalWhitneyDecomposition`,
  `EuclideanGeometry.exists_whitneyDecomposition`, `EuclideanGeometry.planarUpperHalfPlane`,
  `EuclideanGeometry.planarSampleCube_mem_whitneyCubes_planarUpperHalfPlane`).

## Main declarations

- `EuclideanGeometry.setDist_eq_sInf_infDist`, `EuclideanGeometry.infDist_le_setDist_add_diam`,
  `EuclideanGeometry.disjoint_of_setDist_pos`: supplementary bounds on `PaperLib.Metric.setDist`.
- `EuclideanGeometry.frontier_nonempty_of_nonempty_of_compl_nonempty`,
  `EuclideanGeometry.setDist_frontier_eq_setDist_compl`: nonemptiness of `frontier Ω` and equality
  of `PaperLib.Metric.setDist` to `frontier Ω` and `Ωᶜ` for nonempty subsets of `Ω`.
- `EuclideanGeometry.WhitneyCube`: closed dyadic cube descriptor `(scale, coord)` in $\mathbb{R}^n$
  with `sideLength`, `toSet`, `center`, `parent`, and `AreNeighbors`.
- `EuclideanGeometry.WhitneyDecomposition`: bundled Whitney decomposition of
  `Ω : Set (EuclideanSpace ℝ (Fin n))` together with its derived metric and multiplicity API.
- `EuclideanGeometry.canonicalWhitneyDecomposition`,
  `EuclideanGeometry.exists_whitneyDecomposition`: maximal dyadic cube construction of a Whitney
  decomposition for any nonempty open proper subset $\Omega \subsetneq \mathbb{R}^n$ (`[NeZero n]`).
- `EuclideanGeometry.planarUpperHalfPlane`, `EuclideanGeometry.planarSampleCube`: concrete planar
  upper half-plane domain and explicit maximal Whitney square $[0, 1] \times [2, 3]$.

## References

* David Bate, Ana Lucía García Pulido, *Bi-Lipschitz embeddings of the space of unordered
  $m$-tuples with a partial transportation metric*, arXiv:2212.01280 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace EuclideanGeometry

/-! ### Supplementary lemmas for `PaperLib.Metric.setDist` -/

section SetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Representation of `PaperLib.Metric.setDist A B` as the infimum of `Metric.infDist a B` over
`a ∈ A` when `A` and `B` are nonempty. -/
theorem setDist_eq_sInf_infDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    PaperLib.Metric.setDist A B = sInf ((fun a ↦ Metric.infDist a B) '' A) := by
  have hbdd : BddBelow ((fun a ↦ Metric.infDist a B) '' A) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact Metric.infDist_nonneg⟩
  refine le_antisymm ((le_csInf_iff hbdd (hA.image _)).mpr ?_)
    ((PaperLib.Metric.le_setDist_iff hA hB).mpr fun a ha _ hb ↦
      (csInf_le hbdd ⟨a, ha, rfl⟩).trans (Metric.infDist_le_dist_of_mem hb))
  rintro _ ⟨_, ha, rfl⟩; exact PaperLib.Metric.setDist_le_infDist_of_mem ha

/-- Triangle-diameter upper bound `Metric.infDist a B ≤ PaperLib.Metric.setDist A B + Metric.diam A`
for any point `a` of a metrically bounded set `A`. -/
theorem infDist_le_setDist_add_diam {A B : Set X} {a : X} (hA_bdd : Bornology.IsBounded A)
    (ha : a ∈ A) :
    Metric.infDist a B ≤ PaperLib.Metric.setDist A B + Metric.diam A := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [Metric.diam_nonneg]
  · suffices h : Metric.infDist a B - Metric.diam A ≤ PaperLib.Metric.setDist A B by linarith
    refine (PaperLib.Metric.le_setDist_iff ⟨a, ha⟩ hB).mpr fun a' ha' b hb ↦ ?_
    linarith [Metric.infDist_le_dist_of_mem (x := a) hb, dist_triangle a a' b,
      Metric.dist_le_diam_of_mem hA_bdd ha ha']

/-- Positive set distance `0 < PaperLib.Metric.setDist A B` forces `Disjoint A B`. -/
theorem disjoint_of_setDist_pos {A B : Set X}
    (h : 0 < PaperLib.Metric.setDist A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun z hzA hzB ↦
    h.not_ge ((PaperLib.Metric.setDist_le_dist_of_mem hzA hzB).trans_eq (dist_self z))

end SetDist

section FrontierSetDist

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any nonempty proper subset of a real seminormed space has nonempty topological frontier. -/
theorem frontier_nonempty_of_nonempty_of_compl_nonempty {Ω : Set E} (hΩ : Ω.Nonempty)
    (hΩ_compl : Ωᶜ.Nonempty) :
    (frontier Ω).Nonempty :=
  nonempty_frontier_iff.mpr ⟨hΩ, fun h ↦ by simp [h] at hΩ_compl⟩

/-- For any nonempty subset `Q ⊆ Ω` of a subset `Ω` with `Ωᶜ.Nonempty` in a real seminormed
space, `PaperLib.Metric.setDist Q (frontier Ω) = PaperLib.Metric.setDist Q Ωᶜ`. -/
theorem setDist_frontier_eq_setDist_compl {Q Ω : Set E} (hQ_ne : Q.Nonempty) (hQ_sub : Q ⊆ Ω)
    (hΩ_compl : Ωᶜ.Nonempty) :
    PaperLib.Metric.setDist Q (frontier Ω) = PaperLib.Metric.setDist Q Ωᶜ := by
  have hfr_ne := frontier_nonempty_of_nonempty_of_compl_nonempty (hQ_ne.mono hQ_sub) hΩ_compl
  rw [setDist_eq_sInf_infDist hQ_ne hfr_ne, setDist_eq_sInf_infDist hQ_ne hΩ_compl]
  exact congrArg sInf (Set.image_congr fun _ hx ↦
    EuclideanGeometry.infDist_frontier_eq_infDist_compl (hQ_sub hx))

end FrontierSetDist

/-! ### Closed dyadic cubes in `EuclideanSpace ℝ (Fin n)` -/

/-- A closed dyadic cube $\prod_{i=0}^{n-1} [m_i 2^k, (m_i + 1) 2^k]$ in
`EuclideanSpace ℝ (Fin n)`, parameterized by its integer scale `scale = k : ℤ` and integer lattice
coordinates `coord = m : Fin n → ℤ`. -/
@[ext]
structure WhitneyCube (n : ℕ) where
  /-- Integer scale exponent $k \in \mathbb{Z}$, giving side length $2^k$. -/
  scale : ℤ
  /-- Integer lattice coordinates $m \in \mathbb{Z}^n$ of the lower corner $m \cdot 2^k$. -/
  coord : Fin n → ℤ
  deriving DecidableEq

/-- The type `WhitneyCube n` of closed dyadic cube descriptors in dimension `n` is countable. -/
instance instCountableWhitneyCube (n : ℕ) : Countable (WhitneyCube n) :=
  Function.Injective.countable (f := fun Q : WhitneyCube n ↦ (Q.scale, Q.coord))
    fun _ _ h ↦ WhitneyCube.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

namespace WhitneyCube

variable {n : ℕ}

/-- Side length $\ell(Q) = 2^{\mathrm{scale}}$ of a closed dyadic cube `Q`. -/
noncomputable def sideLength (Q : WhitneyCube n) : ℝ :=
  (2 : ℝ) ^ Q.scale

/-- Definitional unfolding of `WhitneyCube.sideLength`. -/
theorem sideLength_def (Q : WhitneyCube n) : Q.sideLength = (2 : ℝ) ^ Q.scale := rfl

/-- The side length of every dyadic cube is strictly positive. -/
theorem sideLength_pos (Q : WhitneyCube n) : 0 < Q.sideLength :=
  zpow_pos two_pos Q.scale

/-- The side length of every dyadic cube is nonnegative. -/
theorem sideLength_nonneg (Q : WhitneyCube n) : 0 ≤ Q.sideLength :=
  Q.sideLength_pos.le

private lemma sideLength_eq_four_mul_sub_two (Q : WhitneyCube n) :
    Q.sideLength = 4 * (2 : ℝ) ^ (Q.scale - 2) := by
  rw [sideLength_def, show Q.scale = (Q.scale - 2) + 2 by omega, zpow_add₀ two_ne_zero]
  norm_num
  ring

/-- Underlying closed subset $\prod_i [m_i \ell(Q), (m_i + 1)\ell(Q)]$ of
`EuclideanSpace ℝ (Fin n)` represented by `Q`. -/
noncomputable def toSet (Q : WhitneyCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (Q.coord i : ℝ) * Q.sideLength ≤ x i ∧
    x i ≤ ((Q.coord i : ℝ) + 1) * Q.sideLength}

/-- Definitional unfolding of `WhitneyCube.toSet`. -/
theorem toSet_def (Q : WhitneyCube n) :
    Q.toSet = {x | ∀ i : Fin n, (Q.coord i : ℝ) * Q.sideLength ≤ x i ∧
      x i ≤ ((Q.coord i : ℝ) + 1) * Q.sideLength} := rfl

/-- Pointwise membership characterization for a closed dyadic cube `Q.toSet`. -/
theorem mem_toSet_iff {Q : WhitneyCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.toSet ↔ ∀ i : Fin n, (Q.coord i : ℝ) * Q.sideLength ≤ x i ∧
      x i ≤ ((Q.coord i : ℝ) + 1) * Q.sideLength := Iff.rfl

/-- Geometric center $c(Q)_i = (m_i + 1 / 2)\ell(Q)$ of a closed dyadic cube `Q`. -/
noncomputable def center (Q : WhitneyCube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ((Q.coord i : ℝ) + 1 / 2) * Q.sideLength

/-- Definitional unfolding of `WhitneyCube.center`. -/
theorem center_def (Q : WhitneyCube n) :
    Q.center = WithLp.toLp 2 (fun i : Fin n ↦ ((Q.coord i : ℝ) + 1 / 2) * Q.sideLength) := rfl

@[simp, grind =]
theorem center_apply (Q : WhitneyCube n) (i : Fin n) :
    Q.center.ofLp i = ((Q.coord i : ℝ) + 1 / 2) * Q.sideLength := rfl

/-- Dyadic parent cube `(scale + 1, fun i ↦ coord i / 2)` of twice the side length. -/
def parent (Q : WhitneyCube n) : WhitneyCube n :=
  ⟨Q.scale + 1, fun i ↦ Q.coord i / 2⟩

/-- Definitional unfolding of `WhitneyCube.parent`. -/
theorem parent_def (Q : WhitneyCube n) : Q.parent = ⟨Q.scale + 1, fun i ↦ Q.coord i / 2⟩ := rfl

@[simp, grind =]
theorem parent_scale (Q : WhitneyCube n) : Q.parent.scale = Q.scale + 1 := rfl

@[simp, grind =]
theorem parent_coord (Q : WhitneyCube n) (i : Fin n) : Q.parent.coord i = Q.coord i / 2 := rfl

/-- The side length of `Q.parent` is `2 * Q.sideLength`. -/
@[simp, grind =]
theorem parent_sideLength (Q : WhitneyCube n) : Q.parent.sideLength = 2 * Q.sideLength := by
  rw [sideLength_def, sideLength_def, parent_scale, zpow_add_one₀ two_ne_zero, mul_comm]

private lemma toSet_eq_preimage_pi (Q : WhitneyCube n) :
    Q.toSet = (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
      (Set.univ.pi fun i : Fin n ↦
        Set.Icc ((Q.coord i : ℝ) * Q.sideLength) (((Q.coord i : ℝ) + 1) * Q.sideLength)) := by
  ext x
  simp only [mem_toSet_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  rfl

/-- Every dyadic cube `Q.toSet` is a closed subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_toSet (Q : WhitneyCube n) : IsClosed Q.toSet := by
  rw [Q.toSet_eq_preimage_pi]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Every dyadic cube `Q.toSet` is a compact subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_toSet (Q : WhitneyCube n) : IsCompact Q.toSet := by
  rw [Q.toSet_eq_preimage_pi]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The topological interior of `Q.toSet` is the open coordinate box
$\prod_i (m_i \ell(Q), (m_i + 1)\ell(Q))$. -/
theorem interior_toSet_eq (Q : WhitneyCube n) :
    interior Q.toSet = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n,
      (Q.coord i : ℝ) * Q.sideLength < x i ∧ x i < ((Q.coord i : ℝ) + 1) * Q.sideLength} := by
  rw [Q.toSet_eq_preimage_pi, ← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x
  simp only [Set.mem_preimage, Set.mem_univ_pi, interior_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  rfl

/-- Pointwise membership characterization for the open interior `interior Q.toSet`. -/
theorem mem_interior_toSet_iff {Q : WhitneyCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior Q.toSet ↔ ∀ i : Fin n,
      (Q.coord i : ℝ) * Q.sideLength < x i ∧ x i < ((Q.coord i : ℝ) + 1) * Q.sideLength := by
  rw [Q.interior_toSet_eq]; rfl

/-- The center `Q.center` lies in `interior Q.toSet`. -/
theorem center_mem_interior_toSet (Q : WhitneyCube n) : Q.center ∈ interior Q.toSet := by
  rw [mem_interior_toSet_iff]
  intro i
  have hl : 0 < Q.sideLength := Q.sideLength_pos
  simp only [center_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The center `Q.center` lies in `Q.toSet`. -/
theorem center_mem_toSet (Q : WhitneyCube n) : Q.center ∈ Q.toSet :=
  interior_subset Q.center_mem_interior_toSet

/-- The interior `interior Q.toSet` is nonempty. -/
theorem nonempty_interior_toSet (Q : WhitneyCube n) : (interior Q.toSet).Nonempty :=
  ⟨Q.center, Q.center_mem_interior_toSet⟩

/-- Every dyadic cube `Q.toSet` is nonempty. -/
theorem nonempty_toSet (Q : WhitneyCube n) : Q.toSet.Nonempty :=
  ⟨Q.center, Q.center_mem_toSet⟩

/-- Every closed dyadic cube equals the closure of its interior. -/
theorem closure_interior_toSet (Q : WhitneyCube n) : closure (interior Q.toSet) = Q.toSet := by
  have hl : 0 < Q.sideLength := Q.sideLength_pos
  rw [Q.toSet_eq_preimage_pi, ← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_interior,
    ← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_closure,
    interior_pi_set Set.finite_univ, closure_pi_set]
  congr 1
  refine Set.pi_congr rfl fun i _ ↦ ?_
  rw [interior_Icc, closure_Ioo (by nlinarith)]

/-- Inclusion of a dyadic cube into its parent cube: `Q.toSet ⊆ Q.parent.toSet`. -/
theorem subset_parent (Q : WhitneyCube n) : Q.toSet ⊆ Q.parent.toSet := by
  intro x hx i
  have hl : 0 < Q.sideLength := Q.sideLength_pos
  have hm₁ : (2 : ℝ) * (Q.coord i / 2 : ℤ) ≤ (Q.coord i : ℝ) := by exact_mod_cast (by omega)
  have hm₂ : (Q.coord i : ℝ) + 1 ≤ (2 : ℝ) * ((Q.coord i / 2 : ℤ) + 1) := by
    exact_mod_cast (by omega)
  rw [parent_coord, parent_sideLength]
  exact ⟨by nlinarith [(hx i).1], by nlinarith [(hx i).2]⟩

/-- Inclusion of interiors `interior Q.toSet ⊆ interior Q.parent.toSet`. -/
theorem interior_subset_interior_parent (Q : WhitneyCube n) :
    interior Q.toSet ⊆ interior Q.parent.toSet :=
  interior_mono Q.subset_parent

private lemma dist_le_sqrt_mul_of_coord_le {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (hcoord : ∀ i : Fin n, |x.ofLp i - y.ofLp i| ≤ r) :
    dist x y ≤ Real.sqrt n * r := by
  rw [PiLp.dist_eq_of_L2]
  have hsum : ∑ i : Fin n, dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ (n : ℝ) * r ^ 2 :=
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ r ^ 2) fun i _ ↦ by
      rw [Real.dist_eq, sq_abs, sq_le_sq, abs_of_nonneg hr]; exact hcoord i).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr])

/-- Euclidean diameter bound: any two points of `Q.toSet` have distance at most
`√n * Q.sideLength`. -/
theorem dist_le_sqrt_mul_sideLength {Q : WhitneyCube n} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.toSet) (hy : y ∈ Q.toSet) :
    dist x y ≤ Real.sqrt n * Q.sideLength :=
  dist_le_sqrt_mul_of_coord_le Q.sideLength_nonneg fun i ↦
    abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩

/-- Metric diameter bound `Metric.diam Q.toSet ≤ √n * Q.sideLength`. -/
theorem diam_toSet_le (Q : WhitneyCube n) :
    Metric.diam Q.toSet ≤ Real.sqrt n * Q.sideLength :=
  Metric.diam_le_of_forall_dist_le (by positivity [Q.sideLength_nonneg])
    fun _ hx _ hy ↦ Q.dist_le_sqrt_mul_sideLength hx hy

/-- Distance from any point of `Q.toSet` to `Q.center` is at most `√n * Q.sideLength / 2`. -/
theorem dist_center_le {Q : WhitneyCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) :
    dist x Q.center ≤ Real.sqrt n * Q.sideLength / 2 := by
  rw [mul_div_assoc]
  exact dist_le_sqrt_mul_of_coord_le (by positivity [Q.sideLength_nonneg]) fun i ↦ by
    rw [center_apply]; exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Two closed dyadic cubes `Q` and `Q'` are neighbors if their closed cube sets intersect. -/
def AreNeighbors (Q Q' : WhitneyCube n) : Prop :=
  (Q.toSet ∩ Q'.toSet).Nonempty

/-- Definitional unfolding of `WhitneyCube.AreNeighbors`. -/
theorem areNeighbors_def (Q Q' : WhitneyCube n) :
    Q.AreNeighbors Q' = (Q.toSet ∩ Q'.toSet).Nonempty := rfl

@[simp, grind =]
theorem areNeighbors_iff {Q Q' : WhitneyCube n} :
    Q.AreNeighbors Q' ↔ (Q.toSet ∩ Q'.toSet).Nonempty := Iff.rfl

/-- Every dyadic cube is a neighbor of itself. -/
theorem AreNeighbors.refl (Q : WhitneyCube n) : Q.AreNeighbors Q :=
  ⟨Q.center, Q.center_mem_toSet, Q.center_mem_toSet⟩

/-- Symmetry of `WhitneyCube.AreNeighbors`. -/
theorem AreNeighbors.symm {Q Q' : WhitneyCube n} (h : Q.AreNeighbors Q') :
    Q'.AreNeighbors Q :=
  let ⟨z, hzQ, hzQ'⟩ := h
  ⟨z, hzQ', hzQ⟩

/-- Dyadic nesting: if `Q.scale ≤ Q'.scale` and the interiors of `Q` and `Q'` overlap, then
`Q.toSet ⊆ Q'.toSet`. -/
theorem toSet_subset_of_scale_le {Q Q' : WhitneyCube n} (hscale : Q.scale ≤ Q'.scale)
    (hinter : (interior Q.toSet ∩ interior Q'.toSet).Nonempty) :
    Q.toSet ⊆ Q'.toSet := by
  obtain ⟨z, hzQ, hzQ'⟩ := hinter
  rw [mem_interior_toSet_iff] at hzQ hzQ'
  set d : ℕ := (Q'.scale - Q.scale).toNat
  have hd_eq : Q'.scale = Q.scale + (d : ℤ) := by omega
  have hl' : Q'.sideLength = (2 ^ d : ℝ) * Q.sideLength := by
    rw [sideLength_def, sideLength_def, hd_eq, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
  have hl_pos : 0 < Q.sideLength := Q.sideLength_pos
  intro x hx i
  have hzQi := hzQ i
  have hzQ'i := hzQ' i
  rw [hl'] at hzQ'i ⊢
  have h1 : ((Q'.coord i * (2 ^ d : ℤ) : ℤ) : ℝ) * Q.sideLength <
      ((Q.coord i + 1 : ℤ) : ℝ) * Q.sideLength := by
    push_cast; nlinarith [hzQ'i.1, hzQi.2]
  have h1_int : Q'.coord i * (2 ^ d : ℤ) < Q.coord i + 1 :=
    Int.cast_lt.mp (lt_of_mul_lt_mul_right h1 hl_pos.le)
  have h2 : (Q.coord i : ℝ) * Q.sideLength <
      (((Q'.coord i + 1) * (2 ^ d : ℤ) : ℤ) : ℝ) * Q.sideLength := by
    push_cast; nlinarith [hzQi.1, hzQ'i.2]
  have h2_int : Q.coord i < (Q'.coord i + 1) * (2 ^ d : ℤ) :=
    Int.cast_lt.mp (lt_of_mul_lt_mul_right h2 hl_pos.le)
  have hle_left : (Q'.coord i : ℝ) * (2 ^ d : ℝ) ≤ (Q.coord i : ℝ) := by
    exact_mod_cast (by omega : Q'.coord i * (2 ^ d : ℤ) ≤ Q.coord i)
  have hle_right : (Q.coord i : ℝ) + 1 ≤ ((Q'.coord i : ℝ) + 1) * (2 ^ d : ℝ) := by
    exact_mod_cast (by omega : Q.coord i + 1 ≤ (Q'.coord i + 1) * (2 ^ d : ℤ))
  exact ⟨by nlinarith [(hx i).1], by nlinarith [(hx i).2]⟩

/-- Two dyadic cubes of the same scale whose interiors intersect are equal. -/
theorem eq_of_scale_eq_of_inter_interior_nonempty {Q Q' : WhitneyCube n}
    (hscale : Q.scale = Q'.scale)
    (hinter : (interior Q.toSet ∩ interior Q'.toSet).Nonempty) :
    Q = Q' := by
  have hsub₁ := toSet_subset_of_scale_le hscale.le hinter
  have hsub₂ := toSet_subset_of_scale_le hscale.symm.le (Set.inter_comm _ _ ▸ hinter)
  ext i
  · exact hscale
  · have hl_pos : 0 < Q.sideLength := Q.sideLength_pos
    have hl_eq : Q'.sideLength = Q.sideLength := by rw [sideLength_def, sideLength_def, hscale]
    have hc₁ := hsub₁ Q.center_mem_toSet i
    have hc₂ := hsub₂ Q'.center_mem_toSet i
    rw [center_apply, hl_eq] at hc₁ hc₂
    have hi₁ : Q'.coord i < Q.coord i + 1 := by
      exact_mod_cast (by nlinarith [hc₁.1] : (Q'.coord i : ℝ) < (Q.coord i : ℝ) + 1)
    have hi₂ : Q.coord i < Q'.coord i + 1 := by
      exact_mod_cast (by nlinarith [hc₂.1] : (Q.coord i : ℝ) < (Q'.coord i : ℝ) + 1)
    omega

/-- Strict-scale dyadic nesting: if `Q.scale < Q'.scale` and `(interior Q.toSet ∩ interior
Q'.toSet).Nonempty`, then `Q.parent.toSet ⊆ Q'.toSet`. -/
theorem parent_subset_of_scale_lt {Q Q' : WhitneyCube n} (hscale : Q.scale < Q'.scale)
    (hinter : (interior Q.toSet ∩ interior Q'.toSet).Nonempty) :
    Q.parent.toSet ⊆ Q'.toSet := by
  have hsub := toSet_subset_of_scale_le hscale.le hinter
  exact toSet_subset_of_scale_le (by rw [parent_scale]; omega)
    ⟨Q.center, Q.interior_subset_interior_parent Q.center_mem_interior_toSet,
      interior_mono hsub Q.center_mem_interior_toSet⟩

/-- Fine-scale subcube decomposition: for any scale `k₀ ≤ Q.scale` and any point `z ∈ Q.toSet`,
there exists a dyadic cube `R` of scale `k₀` with `R.toSet ⊆ Q.toSet` and `z ∈ R.toSet`. -/
theorem exists_subcube_of_le_scale {Q : WhitneyCube n} {k₀ : ℤ} (hk₀ : k₀ ≤ Q.scale)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Q.toSet) :
    ∃ R : WhitneyCube n, R.scale = k₀ ∧ R.toSet ⊆ Q.toSet ∧ z ∈ R.toSet := by
  classical
  set d : ℕ := (Q.scale - k₀).toNat
  have hd_eq : Q.scale = k₀ + (d : ℤ) := by omega
  let l₀ : ℝ := (2 : ℝ) ^ k₀
  have hl₀_pos : 0 < l₀ := zpow_pos two_pos k₀
  have hlQ : Q.sideLength = (2 ^ d : ℝ) * l₀ := by
    dsimp only [l₀]; rw [sideLength_def, hd_eq, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
  have h2d_pos : (1 : ℤ) ≤ (2 : ℤ) ^ d := one_le_pow₀ (by norm_num)
  let r : Fin n → ℤ := fun i ↦
    if z.ofLp i < ((Q.coord i : ℝ) + 1) * Q.sideLength then ⌊z.ofLp i / l₀⌋
    else (Q.coord i + 1) * (2 : ℤ) ^ d - 1
  refine ⟨⟨k₀, r⟩, rfl, fun x hx i ↦ ?_, fun i ↦ ?_⟩
  · have hxi := hx i
    change (r i : ℝ) * l₀ ≤ x.ofLp i ∧ x.ofLp i ≤ ((r i : ℝ) + 1) * l₀ at hxi
    have hzi := hz i
    dsimp only [r] at hxi
    split_ifs at hxi with hlt
    · rw [hlQ] at hzi hlt ⊢
      have hle₁ : Q.coord i * (2 : ℤ) ^ d ≤ ⌊z.ofLp i / l₀⌋ :=
        Int.le_floor.mpr ((le_div_iff₀ hl₀_pos).mpr (by push_cast; nlinarith [hzi.1]))
      have hlt₂ : ⌊z.ofLp i / l₀⌋ < (Q.coord i + 1) * (2 : ℤ) ^ d :=
        Int.floor_lt.mpr ((div_lt_iff₀ hl₀_pos).mpr (by push_cast; nlinarith [hlt]))
      have hle₁' : (Q.coord i : ℝ) * (2 ^ d : ℝ) ≤ (⌊z.ofLp i / l₀⌋ : ℝ) := by exact_mod_cast hle₁
      have hle₂' : (⌊z.ofLp i / l₀⌋ : ℝ) + 1 ≤ ((Q.coord i : ℝ) + 1) * (2 ^ d : ℝ) := by
        exact_mod_cast (by omega : ⌊z.ofLp i / l₀⌋ + 1 ≤ (Q.coord i + 1) * (2 : ℤ) ^ d)
      exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
    · rw [hlQ]
      have hle₁ : Q.coord i * (2 : ℤ) ^ d ≤ (Q.coord i + 1) * (2 : ℤ) ^ d - 1 := by
        nlinarith [h2d_pos]
      have hle₁' : (Q.coord i : ℝ) * (2 ^ d : ℝ) ≤
          (((Q.coord i + 1) * (2 : ℤ) ^ d - 1 : ℤ) : ℝ) := by exact_mod_cast hle₁
      have heq₂' : (((Q.coord i + 1) * (2 : ℤ) ^ d - 1 : ℤ) : ℝ) + 1 =
          ((Q.coord i : ℝ) + 1) * (2 ^ d : ℝ) := by push_cast; ring
      exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
  · change (r i : ℝ) * l₀ ≤ z.ofLp i ∧ z.ofLp i ≤ ((r i : ℝ) + 1) * l₀
    dsimp only [r]
    split_ifs with hlt
    · exact ⟨(le_div_iff₀ hl₀_pos).mp (Int.floor_le _),
        ((div_lt_iff₀ hl₀_pos).mp (Int.lt_floor_add_one _)).le⟩
    · have hz_eq : z.ofLp i = ((Q.coord i : ℝ) + 1) * Q.sideLength :=
        le_antisymm (hz i).2 (not_lt.mp hlt)
      have heq : ((((Q.coord i + 1) * (2 : ℤ) ^ d - 1 : ℤ) : ℝ) + 1) * l₀ =
          ((Q.coord i : ℝ) + 1) * Q.sideLength := by rw [hlQ]; push_cast; ring
      exact ⟨by linarith [hl₀_pos], by linarith⟩

end WhitneyCube

/-- Canonical scale-`k` closed dyadic cube `⟨k, fun i ↦ ⌊x i / 2 ^ k⌋⟩` containing a point
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cubeOfPoint {n : ℕ} (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) : WhitneyCube n :=
  ⟨k, fun i ↦ ⌊x i / (2 : ℝ) ^ k⌋⟩

/-- Definitional unfolding of `EuclideanGeometry.cubeOfPoint`. -/
theorem cubeOfPoint_def {n : ℕ} (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    cubeOfPoint k x = ⟨k, fun i ↦ ⌊x i / (2 : ℝ) ^ k⌋⟩ := rfl

@[simp, grind =]
theorem cubeOfPoint_scale {n : ℕ} (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (cubeOfPoint k x).scale = k := rfl

@[simp, grind =]
theorem cubeOfPoint_coord {n : ℕ} (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (cubeOfPoint k x).coord i = ⌊x i / (2 : ℝ) ^ k⌋ := rfl

/-- Every point `x` belongs to `(cubeOfPoint k x).toSet` at every scale `k : ℤ`. -/
theorem mem_cubeOfPoint {n : ℕ} (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (cubeOfPoint k x).toSet := fun i ↦ by
  have h2 : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  simp only [cubeOfPoint_coord, WhitneyCube.sideLength_def, cubeOfPoint_scale]
  exact ⟨(le_div_iff₀ h2).mp (Int.floor_le _),
    ((div_lt_iff₀ h2).mp (Int.lt_floor_add_one _)).le⟩

/-- The dyadic parent of `cubeOfPoint k x` is `cubeOfPoint (k + 1) x`. -/
@[simp, grind =]
theorem parent_cubeOfPoint {n : ℕ} (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (cubeOfPoint k x).parent = cubeOfPoint (k + 1) x := by
  ext i
  · rfl
  · simp only [WhitneyCube.parent_coord, cubeOfPoint_coord]
    rw [zpow_add_one₀ two_ne_zero, ← div_div]
    exact (Int.floor_div_natCast (x i / (2 : ℝ) ^ k) 2).symm

/-- Monotonicity of `cubeOfPoint k x` in the scale parameter `k : ℤ`. -/
theorem cubeOfPoint_subset_of_le {n : ℕ} {j k : ℤ} (hjk : j ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) :
    (cubeOfPoint j x).toSet ⊆ (cubeOfPoint k x).toSet := by
  induction k, hjk using Int.leInduction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans (parent_cubeOfPoint m x ▸ (cubeOfPoint m x).subset_parent)

/-- Evaluating `cubeOfPoint Q.scale Q.center` recovers `Q` itself. -/
@[simp, grind =]
theorem cubeOfPoint_center {n : ℕ} (Q : WhitneyCube n) :
    cubeOfPoint Q.scale Q.center = Q := by
  ext i
  · rfl
  · simp only [cubeOfPoint_coord]
    have hdiv : Q.center i / (2 : ℝ) ^ Q.scale = (Q.coord i : ℝ) + 1 / 2 :=
      mul_div_cancel_right₀ _ (zpow_ne_zero Q.scale two_ne_zero)
    rw [hdiv]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma finite_and_ncard_le_of_subcube {n : ℕ} {F S : Set (WhitneyCube n)}
    (hS_sub : S ⊆ F)
    (hdisj : F.Pairwise fun Q Q' ↦ Disjoint (interior Q.toSet) (interior Q'.toSet))
    (k_sub : ℤ) (a b : Fin n → ℤ) (c : ℕ)
    (hcard : ∀ i : Fin n, (Finset.Icc (a i) (b i)).card ≤ c)
    (hsub : ∀ Q, Q ∈ S → ∃ R : WhitneyCube n, R.scale = k_sub ∧ R.toSet ⊆ Q.toSet ∧
      ∀ i : Fin n, R.coord i ∈ Finset.Icc (a i) (b i)) :
    S.Finite ∧ S.ncard ≤ c ^ n := by
  classical
  let f : WhitneyCube n → Fin n → ℤ := fun Q ↦ if h : Q ∈ S then (hsub Q h).choose.coord else 0
  have hf_inj : Set.InjOn f S := by
    intro Q₁ hQ₁ Q₂ hQ₂ hfeq
    simp only [f, hQ₁, hQ₂, ↓reduceDIte] at hfeq
    obtain ⟨hR₁_sc, hR₁_sub, -⟩ := (hsub Q₁ hQ₁).choose_spec
    obtain ⟨hR₂_sc, hR₂_sub, -⟩ := (hsub Q₂ hQ₂).choose_spec
    have hR_eq : (hsub Q₁ hQ₁).choose = (hsub Q₂ hQ₂).choose :=
      WhitneyCube.ext (hR₁_sc.trans hR₂_sc.symm) hfeq
    have hc₁ := interior_mono hR₁_sub (hsub Q₁ hQ₁).choose.center_mem_interior_toSet
    have hc₂ : (hsub Q₁ hQ₁).choose.center ∈ interior Q₂.toSet := by
      rw [hR_eq]; exact interior_mono hR₂_sub (hsub Q₂ hQ₂).choose.center_mem_interior_toSet
    by_contra hne
    exact (hdisj (hS_sub hQ₁) (hS_sub hQ₂) hne).le_bot ⟨hc₁, hc₂⟩
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun i : Fin n ↦ Finset.Icc (a i) (b i)
  have himg : f '' S ⊆ (B : Set (Fin n → ℤ)) := by
    rintro _ ⟨Q, hQ, rfl⟩
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ ?_)
    simp only [f, hQ, ↓reduceDIte]; exact (hsub Q hQ).choose_spec.2.2 i
  have hcard_B : B.card ≤ c ^ n := by
    dsimp only [B]; rw [Fintype.card_piFinset]
    exact (Finset.prod_le_prod fun i _ ↦ hcard i).trans_eq (by simp)
  exact ⟨(B.finite_toSet.subset himg).of_finite_image hf_inj, hf_inj.ncard_image.symm.trans_le
    ((Set.ncard_le_ncard himg B.finite_toSet).trans ((Set.ncard_coe_finset B).trans_le hcard_B))⟩

/-! ### Bundled Whitney decompositions and derived metric/overlap estimates -/

/-- A Whitney decomposition of `Ω : Set (EuclideanSpace ℝ (Fin n))` into a nonempty family of
closed dyadic cubes with pairwise disjoint interiors, boundary-comparable side lengths, bounded
neighbor ratios and multiplicity `≤ 12 ^ n`, and controlled open and closed
`(sideLength / 4)`-thickenings. -/
@[ext]
structure WhitneyDecomposition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Family of closed dyadic cubes forming the decomposition of `Ω`. -/
  cubes : Set (WhitneyCube n)
  /-- The decomposing cube family is nonempty. -/
  cubes_nonempty : cubes.Nonempty
  /-- The union of the closed cubes in `cubes` equals `Ω`. -/
  iUnion_eq : (⋃ Q ∈ cubes, Q.toSet) = Ω
  /-- Distinct cubes in `cubes` have disjoint topological interiors. -/
  pairwise_disjoint_interior :
    cubes.Pairwise fun Q Q' ↦ Disjoint (interior Q.toSet) (interior Q'.toSet)
  /-- Lower boundary-distance bound $\sqrt{n}\,\ell(Q) \le \mathrm{dist}(Q, \partial\Omega)$. -/
  sqrt_mul_sideLength_le_setDist :
    ∀ Q ∈ cubes, Real.sqrt n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet (frontier Ω)
  /-- Upper boundary-distance bound $\mathrm{dist}(Q, \partial\Omega) \le 4\sqrt{n}\,\ell(Q)$. -/
  setDist_le_four_sqrt_mul_sideLength :
    ∀ Q ∈ cubes, PaperLib.Metric.setDist Q.toSet (frontier Ω) ≤ 4 * Real.sqrt n * Q.sideLength
  /-- Touching cubes in `cubes` have side lengths within a factor of `4`. -/
  neighbor_sideLength_le :
    ∀ Q ∈ cubes, ∀ Q' ∈ cubes, Q.AreNeighbors Q' → Q.sideLength ≤ 4 * Q'.sideLength
  /-- Every cube in `cubes` has only finitely many neighbors in `cubes`. -/
  neighbors_finite : ∀ Q ∈ cubes, {Q' ∈ cubes | Q.AreNeighbors Q'}.Finite
  /-- Every cube in `cubes` has at most `12 ^ n` neighbors in `cubes`. -/
  ncard_neighbors_le : ∀ Q ∈ cubes, {Q' ∈ cubes | Q.AreNeighbors Q'}.ncard ≤ 12 ^ n
  /-- The closed `(sideLength / 4)`-thickening of `Q` is covered by the neighbors of `Q` in
  `cubes`. -/
  cthickening_subset_union_neighbors :
    ∀ Q ∈ cubes, Metric.cthickening (Q.sideLength / 4) Q.toSet ⊆
      ⋃ Q' ∈ {Q' ∈ cubes | Q.AreNeighbors Q'}, Q'.toSet
  /-- Any cube `Q' ∈ cubes` meeting the open `(sideLength / 4)`-thickening of `Q ∈ cubes` is a
  neighbor of `Q`. -/
  areNeighbors_of_mem_thickening :
    ∀ Q ∈ cubes, ∀ Q' ∈ cubes, ∀ x ∈ Q'.toSet,
      x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet → Q.AreNeighbors Q'

namespace WhitneyDecomposition

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω)

/-- The cube family `W.cubes` of any Whitney decomposition is countable. -/
theorem cubes_countable : W.cubes.Countable :=
  Set.to_countable W.cubes

/-- Every cube in `W.cubes` is contained in the decomposed domain `Ω`. -/
theorem subset_domain {Q : WhitneyCube n} (hQ : Q ∈ W.cubes) : Q.toSet ⊆ Ω :=
  W.iUnion_eq ▸ Set.subset_biUnion_of_mem hQ

/-- Any domain admitting a `WhitneyDecomposition` is nonempty. -/
theorem domain_nonempty (W : WhitneyDecomposition Ω) : Ω.Nonempty :=
  let ⟨Q, hQ⟩ := W.cubes_nonempty
  Q.nonempty_toSet.mono (W.subset_domain hQ)

/-- Every point `x ∈ Ω` belongs to `Q.toSet` for at least one `Q ∈ W.cubes`. -/
theorem exists_mem_cubes {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ Q ∈ W.cubes, x ∈ Q.toSet := by
  rw [← W.iUnion_eq] at hx
  obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨Q, hQ, hxQ⟩

/-- The closed `(Q.sideLength / 4)`-thickening of every `Q ∈ W.cubes` lies inside `Ω`. -/
theorem cthickening_subset_domain {Q : WhitneyCube n} (hQ : Q ∈ W.cubes) :
    Metric.cthickening (Q.sideLength / 4) Q.toSet ⊆ Ω :=
  (W.cthickening_subset_union_neighbors Q hQ).trans
    (Set.iUnion₂_subset fun _ hQ' ↦ W.subset_domain hQ'.1)

/-- Two-sided side-length ratio bounds `1 / 4 ≤ Q.sideLength / Q'.sideLength ≤ 4` for neighboring
cubes `Q, Q' ∈ W.cubes`. -/
theorem neighbor_sideLength_ratio {Q Q' : WhitneyCube n} (hQ : Q ∈ W.cubes) (hQ' : Q' ∈ W.cubes)
    (h : Q.AreNeighbors Q') :
    1 / 4 ≤ Q.sideLength / Q'.sideLength ∧ Q.sideLength / Q'.sideLength ≤ 4 := by
  have hlQ' : 0 < Q'.sideLength := Q'.sideLength_pos
  have h1 := W.neighbor_sideLength_le Q hQ Q' hQ' h
  have h2 := W.neighbor_sideLength_le Q' hQ' Q hQ h.symm
  exact ⟨(le_div_iff₀ hlQ').mpr (by linarith), (div_le_iff₀ hlQ').mpr h1⟩

/-- Pointwise frontier distance bounds $\sqrt{n}\,\ell(Q) \le \mathrm{dist}(x, \partial\Omega) \le
5\sqrt{n}\,\ell(Q)$ for every `Q ∈ W.cubes` and `x ∈ Q.toSet`. -/
theorem infDist_frontier_bounds {Q : WhitneyCube n} (hQ : Q ∈ W.cubes)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) :
    Real.sqrt n * Q.sideLength ≤ Metric.infDist x (frontier Ω) ∧
      Metric.infDist x (frontier Ω) ≤ 5 * Real.sqrt n * Q.sideLength :=
  ⟨(W.sqrt_mul_sideLength_le_setDist Q hQ).trans (PaperLib.Metric.setDist_le_infDist_of_mem hx),
    by linarith [infDist_le_setDist_add_diam (B := frontier Ω) Q.isCompact_toSet.isBounded hx,
      W.setDist_le_four_sqrt_mul_sideLength Q hQ, Q.diam_toSet_le]⟩

/-- For neighboring cubes `Q, Q' ∈ W.cubes` and points `x ∈ Q.toSet`, `y ∈ Q'.toSet`,
`dist x y ≤ Metric.infDist x (frontier Ω) + Metric.infDist y (frontier Ω)`. -/
theorem dist_le_add_infDist_frontier_of_areNeighbors {Q Q' : WhitneyCube n}
    (hQ : Q ∈ W.cubes) (hQ' : Q' ∈ W.cubes) (h : Q.AreNeighbors Q')
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) (hy : y ∈ Q'.toSet) :
    dist x y ≤ Metric.infDist x (frontier Ω) + Metric.infDist y (frontier Ω) := by
  obtain ⟨z, hzQ, hzQ'⟩ := h
  exact (dist_triangle x z y).trans
    ((add_le_add (Q.dist_le_sqrt_mul_sideLength hx hzQ)
      (Q'.dist_le_sqrt_mul_sideLength hzQ' hy)).trans
      (add_le_add (W.infDist_frontier_bounds hQ hx).1 (W.infDist_frontier_bounds hQ' hy).1))

/-- Non-neighboring cubes `Q, Q' ∈ W.cubes` are separated by at least
`max (Q.sideLength / 4) (Q'.sideLength / 4)`. -/
theorem max_div_four_le_dist_of_not_neighbors {Q Q' : WhitneyCube n}
    (hQ : Q ∈ W.cubes) (hQ' : Q' ∈ W.cubes) (hnot : ¬ Q.AreNeighbors Q')
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) (hy : y ∈ Q'.toSet) :
    max (Q.sideLength / 4) (Q'.sideLength / 4) ≤ dist x y := by
  refine max_le ?_ ?_ <;> by_contra! hlt
  · exact hnot (W.areNeighbors_of_mem_thickening Q hQ Q' hQ' y hy
      (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩))
  · exact hnot (W.areNeighbors_of_mem_thickening Q' hQ' Q hQ x hx
      (Metric.mem_thickening_iff.mpr ⟨y, hy, hlt⟩)).symm

/-- Non-neighbor separation bounds: if `Q, Q' ∈ W.cubes` are not neighbors, `x ∈ Q.toSet`, and
`y ∈ Q'.toSet`, then `max (Q.sideLength / 4) (Q'.sideLength / 4) ≤ dist x y` and
`(Q.sideLength + Q'.sideLength) / 8 ≤ dist x y`. -/
theorem dist_ge_of_not_neighbors {Q Q' : WhitneyCube n}
    (hQ : Q ∈ W.cubes) (hQ' : Q' ∈ W.cubes) (hnot : ¬ Q.AreNeighbors Q')
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) (hy : y ∈ Q'.toSet) :
    max (Q.sideLength / 4) (Q'.sideLength / 4) ≤ dist x y ∧
      (Q.sideLength + Q'.sideLength) / 8 ≤ dist x y := by
  have hmax := W.max_div_four_le_dist_of_not_neighbors hQ hQ' hnot hx hy
  have havg : (Q.sideLength + Q'.sideLength) / 8 ≤ dist x y := by
    linarith [le_max_left (Q.sideLength / 4) (Q'.sideLength / 4),
      le_max_right (Q.sideLength / 4) (Q'.sideLength / 4)]
  exact ⟨hmax, havg⟩

/-- For every point `x : EuclideanSpace ℝ (Fin n)`, only finitely many `Q ∈ W.cubes` contain `x` in
their open `(Q.sideLength / 4)`-thickening. -/
theorem finite_mem_thickening (x : EuclideanSpace ℝ (Fin n)) :
    {Q ∈ W.cubes | x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet}.Finite := by
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨Q₀, hQ₀, hxQ₀⟩ := W.exists_mem_cubes hxΩ
    exact (W.neighbors_finite Q₀ hQ₀).subset fun Q hQ ↦
      ⟨hQ.1, (W.areNeighbors_of_mem_thickening Q hQ.1 Q₀ hQ₀ x hxQ₀ hQ.2).symm⟩
  · have hemp : {Q ∈ W.cubes | x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Q hQ ↦
        hxΩ (W.cthickening_subset_domain hQ.1 (Metric.thickening_subset_cthickening _ _ hQ.2))
    rw [hemp]
    exact Set.finite_empty

/-- For every point `x : EuclideanSpace ℝ (Fin n)`, at most `12 ^ n` cubes `Q ∈ W.cubes` contain
`x` in their open `(Q.sideLength / 4)`-thickening. -/
theorem ncard_mem_thickening_le (x : EuclideanSpace ℝ (Fin n)) :
    {Q ∈ W.cubes | x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet}.ncard ≤ 12 ^ n := by
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨Q₀, hQ₀, hxQ₀⟩ := W.exists_mem_cubes hxΩ
    have hsub : {Q ∈ W.cubes | x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet} ⊆
        {Q ∈ W.cubes | Q₀.AreNeighbors Q} := fun Q hQ ↦
      ⟨hQ.1, (W.areNeighbors_of_mem_thickening Q hQ.1 Q₀ hQ₀ x hxQ₀ hQ.2).symm⟩
    exact (Set.ncard_le_ncard hsub (W.neighbors_finite Q₀ hQ₀)).trans
      (W.ncard_neighbors_le Q₀ hQ₀)
  · have hemp : {Q ∈ W.cubes | x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Q hQ ↦
        hxΩ (W.cthickening_subset_domain hQ.1 (Metric.thickening_subset_cthickening _ _ hQ.2))
    simp [hemp]

/-- In positive dimension `[NeZero n]`, for every `x : EuclideanSpace ℝ (Fin n)`, only finitely
many `Q ∈ W.cubes` contain `x` in their closed `(Q.sideLength / 4)`-thickening, and the number of
such cubes is at most `12 ^ n`. -/
theorem ncard_cthickening_le [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    {Q ∈ W.cubes | x ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet}.Finite ∧
      {Q ∈ W.cubes | x ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet}.ncard ≤ 12 ^ n := by
  classical
  set S : Set (WhitneyCube n) :=
    {Q ∈ W.cubes | x ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet}
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨Q₀, hQ₀, hxQ₀⟩ := W.exists_mem_cubes hxΩ
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
    have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_ge_one
    let k₀ : ℤ := Q₀.scale
    let l₀ : ℝ := (2 : ℝ) ^ (k₀ - 2)
    have hl₀_pos : 0 < l₀ := zpow_pos two_pos (k₀ - 2)
    let a : Fin n → ℤ := fun i ↦ ⌊x i / l₀⌋
    have hsubcube : ∀ Q, Q ∈ S → ∃ R : WhitneyCube n, R.scale = k₀ - 2 ∧ R.toSet ⊆ Q.toSet ∧
        ∀ i : Fin n, R.coord i ∈ Finset.Icc (a i - 5) (a i + 4) := by
      rintro Q ⟨hQW, hx_cth⟩
      rw [Q.isCompact_toSet.cthickening_eq_biUnion_closedBall
        (by positivity [Q.sideLength_nonneg] : 0 ≤ Q.sideLength / 4), Set.mem_iUnion₂] at hx_cth
      obtain ⟨y, hyQ, hxy⟩ := hx_cth
      rw [Metric.mem_closedBall] at hxy
      have hbx := W.infDist_frontier_bounds hQ₀ hxQ₀
      have hby := W.infDist_frontier_bounds hQW hyQ
      have hxy_le_sqrt : dist x y ≤ Real.sqrt n * Q.sideLength / 4 := by
        linarith [mul_le_mul_of_nonneg_right hsqrt_ge_one Q.sideLength_nonneg]
      have hscale_lo : k₀ - 2 ≤ Q.scale := by
        have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier Ω)
        have hposQ : 0 < Real.sqrt n * Q.sideLength := mul_pos hsqrt_pos Q.sideLength_pos
        have h1 : Q₀.sideLength < 8 * Q.sideLength :=
          lt_of_mul_lt_mul_left (by linarith [hbx.1, hby.2]) hsqrt_pos.le
        rw [WhitneyCube.sideLength_def, WhitneyCube.sideLength_def] at h1
        have h2 : (2 : ℝ) ^ k₀ < (2 : ℝ) ^ (Q.scale + 3) :=
          h1.trans_eq (by rw [zpow_add₀ two_ne_zero]; norm_num; ring)
        have hk := (zpow_lt_zpow_iff_right₀ one_lt_two).mp h2
        omega
      have hscale_hi : Q.scale ≤ k₀ + 2 := by
        have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := frontier Ω)
        rw [dist_comm y x] at htri
        have hposQ₀ : 0 < Real.sqrt n * Q₀.sideLength := mul_pos hsqrt_pos Q₀.sideLength_pos
        have h1 : Q.sideLength < 8 * Q₀.sideLength :=
          lt_of_mul_lt_mul_left (by linarith [hby.1, hbx.2]) hsqrt_pos.le
        rw [WhitneyCube.sideLength_def, WhitneyCube.sideLength_def] at h1
        have h2 : (2 : ℝ) ^ Q.scale < (2 : ℝ) ^ (k₀ + 3) :=
          h1.trans_eq (by rw [zpow_add₀ two_ne_zero]; norm_num; ring)
        have hk := (zpow_lt_zpow_iff_right₀ one_lt_two).mp h2
        omega
      have hlQ_div4 : Q.sideLength / 4 ≤ 4 * l₀ := by
        have hpow := zpow_le_zpow_right₀ (a := (2 : ℝ)) one_lt_two.le hscale_hi
        have heq : (2 : ℝ) ^ (k₀ + 2) / 4 = 4 * l₀ := by
          dsimp only [l₀]
          rw [show k₀ + 2 = (k₀ - 2) + 4 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
        rw [WhitneyCube.sideLength_def]; linarith
      obtain ⟨R, hR_scale, hR_sub, hyR⟩ := Q.exists_subcube_of_le_scale hscale_lo hyQ
      refine ⟨R, hR_scale, hR_sub, fun i ↦ ?_⟩
      have hcoord_diff : |x.ofLp i - y.ofLp i| ≤ 4 * l₀ := by
        have hle_norm : ‖(x - y).ofLp i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
        rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle_norm
        linarith [hxy, hlQ_div4]
      have hx_lo := (le_div_iff₀ hl₀_pos).mp (Int.floor_le (x i / l₀))
      have hx_hi := (div_lt_iff₀ hl₀_pos).mp (Int.lt_floor_add_one (x i / l₀))
      have hyR_i := hyR i
      rw [WhitneyCube.sideLength_def, hR_scale] at hyR_i
      change (R.coord i : ℝ) * l₀ ≤ y.ofLp i ∧ y.ofLp i ≤ ((R.coord i : ℝ) + 1) * l₀ at hyR_i
      have h_abs := abs_le.mp hcoord_diff
      have h_upper : R.coord i < a i + 5 := Int.cast_lt.mp (lt_of_mul_lt_mul_right
        (a := l₀) (by push_cast; linarith [hyR_i.1, hx_hi, h_abs.1]) hl₀_pos.le)
      have h_lower : a i - 4 ≤ R.coord i + 1 := Int.cast_le.mp (le_of_mul_le_mul_right
        (a := l₀) (by push_cast; linarith [hyR_i.2, hx_lo, h_abs.2]) hl₀_pos)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact finite_and_ncard_le_of_subcube (Set.sep_subset _ _) W.pairwise_disjoint_interior
      (k₀ - 2) (fun i ↦ a i - 5) (fun i ↦ a i + 4) 12
      (fun i ↦ by rw [Int.card_Icc]; omega) hsubcube
  · have hemp : S = ∅ := Set.eq_empty_of_forall_notMem fun Q hQ ↦
      hxΩ (W.cthickening_subset_domain hQ.1 hQ.2)
    simp [hemp]

/-- In positive dimension `[NeZero n]`, `{Q ∈ W.cubes | x ∈ Metric.cthickening (Q.sideLength / 4)
Q.toSet}` is finite for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem finite_mem_cthickening [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    {Q ∈ W.cubes | x ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet}.Finite :=
  (W.ncard_cthickening_le x).1

end WhitneyDecomposition

/-! ### Existence of Whitney decompositions via maximal dyadic cubes -/

/-- Canonical maximal dyadic cube family decomposing an open proper subset `Ω` of
`EuclideanSpace ℝ (Fin n)`: the dyadic cubes `Q` satisfying
`√n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet Ωᶜ` whose dyadic parent violates that
inequality. -/
def whitneyCubes {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (WhitneyCube n) :=
  {Q : WhitneyCube n | Real.sqrt n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet Ωᶜ ∧
    PaperLib.Metric.setDist Q.parent.toSet Ωᶜ < Real.sqrt n * Q.parent.sideLength}

/-- Definitional unfolding of `EuclideanGeometry.whitneyCubes`. -/
theorem whitneyCubes_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    whitneyCubes Ω =
      {Q : WhitneyCube n | Real.sqrt n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet Ωᶜ ∧
        PaperLib.Metric.setDist Q.parent.toSet Ωᶜ < Real.sqrt n * Q.parent.sideLength} := rfl

@[simp, grind =]
theorem mem_whitneyCubes_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {Q : WhitneyCube n} :
    Q ∈ whitneyCubes Ω ↔ Real.sqrt n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet Ωᶜ ∧
      PaperLib.Metric.setDist Q.parent.toSet Ωᶜ < Real.sqrt n * Q.parent.sideLength := Iff.rfl

section DisjointInteriors

private lemma whitneyCubes_pairwise_disjoint_interior {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_proper : Ω ≠ Set.univ) :
    (whitneyCubes Ω).Pairwise fun Q Q' ↦ Disjoint (interior Q.toSet) (interior Q'.toSet) := by
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_proper
  have haux : ∀ Q ∈ whitneyCubes Ω, ∀ Q' ∈ whitneyCubes Ω, Q.scale ≤ Q'.scale → Q ≠ Q' →
      Disjoint (interior Q.toSet) (interior Q'.toSet) := by
    intro Q hQ Q' hQ' hle hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_emp
    have hinter := Set.ne_empty_iff_nonempty.mp hne_emp
    rcases hle.eq_or_lt with heq | hlt
    · exact hne (WhitneyCube.eq_of_scale_eq_of_inter_interior_nonempty heq hinter)
    · have hsub := Q.parent_subset_of_scale_lt hlt hinter
      have hside : Q.parent.sideLength ≤ Q'.sideLength := by
        rw [WhitneyCube.sideLength_def, WhitneyCube.sideLength_def, WhitneyCube.parent_scale]
        exact zpow_le_zpow_right₀ one_lt_two.le (by omega)
      have h1 := mul_le_mul_of_nonneg_left hside (Real.sqrt_nonneg n)
      have h2 := PaperLib.Metric.setDist_mono Q.parent.nonempty_toSet hΩc_ne hsub Subset.rfl
      linarith [hQ.2, hQ'.1]
  intro Q hQ Q' hQ' hne
  rcases le_total Q.scale Q'.scale with h | h
  · exact haux Q hQ Q' hQ' h hne
  · exact (haux Q' hQ' Q hQ h hne.symm).symm

end DisjointInteriors

section Construction

variable {n : ℕ} [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma sqrt_dim_pos : (0 : ℝ) < Real.sqrt n :=
  Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)

private lemma subset_domain_of_admissible {Q : WhitneyCube n}
    (hQ : Real.sqrt n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet Ωᶜ) :
    Q.toSet ⊆ Ω :=
  Set.disjoint_compl_right_iff_subset.mp
    (disjoint_of_setDist_pos ((mul_pos sqrt_dim_pos Q.sideLength_pos).trans_le hQ))

private lemma exists_maximal_cubeOfPoint (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ k : ℤ, cubeOfPoint k x ∈ whitneyCubes Ω ∧
      ∀ j : ℤ, Real.sqrt n * (cubeOfPoint j x).sideLength ≤
        PaperLib.Metric.setDist (cubeOfPoint j x).toSet Ωᶜ → j ≤ k := by
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_proper
  have hsqrt_pos : 0 < Real.sqrt n := sqrt_dim_pos
  have hd₀_pos : 0 < Metric.infDist x Ωᶜ :=
    (hΩ_open.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp (fun h ↦ h hx)
  obtain ⟨y₀, hy₀⟩ := hΩc_ne
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (dist x y₀ / Real.sqrt n) one_lt_two
  have hbdd : ∃ B : ℤ, ∀ j : ℤ,
      Real.sqrt n * (cubeOfPoint j x).sideLength ≤
        PaperLib.Metric.setDist (cubeOfPoint j x).toSet Ωᶜ → j ≤ B := by
    refine ⟨(M : ℤ), fun j hj ↦ ?_⟩
    have hle : Real.sqrt n * (2 : ℝ) ^ j ≤ dist x y₀ := by
      simpa [WhitneyCube.sideLength_def] using
        hj.trans (PaperLib.Metric.setDist_le_dist_of_mem (mem_cubeOfPoint j x) hy₀)
    have hlt_pow : (2 : ℝ) ^ j < (2 : ℝ) ^ (M : ℤ) := by
      rw [zpow_natCast]
      exact ((le_div_iff₀' hsqrt_pos).mpr hle).trans_lt hM
    exact ((zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt_pow).le
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * Real.sqrt n / Metric.infDist x Ωᶜ) one_lt_two
  have hexists : ∃ j : ℤ, Real.sqrt n * (cubeOfPoint j x).sideLength ≤
      PaperLib.Metric.setDist (cubeOfPoint j x).toSet Ωᶜ := by
    refine ⟨-(N : ℤ), ?_⟩
    have hpow_lt : 2 * Real.sqrt n * (2 : ℝ) ^ (-(N : ℤ)) < Metric.infDist x Ωᶜ := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
      exact (div_lt_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mpr
        ((div_lt_iff₀ hd₀_pos).mp hN)
    rw [WhitneyCube.sideLength_def, cubeOfPoint_scale]
    refine (PaperLib.Metric.le_setDist_iff (cubeOfPoint (-(N : ℤ)) x).nonempty_toSet ⟨y₀, hy₀⟩).mpr
      fun a ha b hb ↦ ?_
    have hdist_xa : dist x a ≤ Real.sqrt n * (2 : ℝ) ^ (-(N : ℤ)) := by
      simpa [WhitneyCube.sideLength_def] using
        (cubeOfPoint (-(N : ℤ)) x).dist_le_sqrt_mul_sideLength (mem_cubeOfPoint _ x) ha
    linarith [Metric.infDist_le_dist_of_mem (x := x) hb, dist_triangle x a b]
  obtain ⟨k, hk_good, hk_max⟩ := Int.exists_greatest_of_bdd hbdd hexists
  refine ⟨k, ⟨hk_good, ?_⟩, hk_max⟩
  rw [parent_cubeOfPoint]
  by_contra! hparent
  have hle := hk_max (k + 1) hparent
  omega

private lemma whitneyCubes_setDist_le_four (hΩ_proper : Ω ≠ Set.univ)
    {Q : WhitneyCube n} (hQ : Q ∈ whitneyCubes Ω) :
    PaperLib.Metric.setDist Q.toSet (frontier Ω) ≤ 4 * Real.sqrt n * Q.sideLength := by
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_proper
  rw [setDist_frontier_eq_setDist_compl Q.nonempty_toSet
    (subset_domain_of_admissible hQ.1) hΩc_ne]
  have hc_parent : Q.center ∈ Q.parent.toSet := Q.subset_parent Q.center_mem_toSet
  have hdiff : PaperLib.Metric.setDist Q.toSet Ωᶜ - 2 * Real.sqrt n * Q.sideLength ≤
      PaperLib.Metric.setDist Q.parent.toSet Ωᶜ := by
    refine (PaperLib.Metric.le_setDist_iff Q.parent.nonempty_toSet hΩc_ne).mpr
      fun p hp y hy ↦ ?_
    have hd := Q.parent.dist_le_sqrt_mul_sideLength hc_parent hp
    rw [Q.parent_sideLength] at hd
    linarith [PaperLib.Metric.setDist_le_dist_of_mem Q.center_mem_toSet hy,
      dist_triangle Q.center p y]
  have hpar := hQ.2
  rw [Q.parent_sideLength] at hpar
  linarith

private lemma whitneyCubes_neighbor_sideLength_le (hΩ_proper : Ω ≠ Set.univ)
    {Q Q' : WhitneyCube n} (hQ : Q ∈ whitneyCubes Ω) (hQ' : Q' ∈ whitneyCubes Ω)
    (hnb : Q.AreNeighbors Q') :
    Q.sideLength ≤ 4 * Q'.sideLength := by
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_proper
  obtain ⟨z, hzQ, hzQ'⟩ := hnb
  have hlo : Real.sqrt n * Q.sideLength ≤ Metric.infDist z Ωᶜ :=
    hQ.1.trans (PaperLib.Metric.setDist_le_infDist_of_mem hzQ)
  have hhi_setDist : PaperLib.Metric.setDist Q'.toSet Ωᶜ ≤ 4 * Real.sqrt n * Q'.sideLength := by
    rw [← setDist_frontier_eq_setDist_compl Q'.nonempty_toSet
      (subset_domain_of_admissible hQ'.1) hΩc_ne]
    exact whitneyCubes_setDist_le_four hΩ_proper hQ'
  have h5 : Q.sideLength ≤ 5 * Q'.sideLength := by
    refine le_of_mul_le_mul_left ?_ (sqrt_dim_pos (n := n))
    linarith [infDist_le_setDist_add_diam (B := Ωᶜ) Q'.isCompact_toSet.isBounded hzQ',
      Q'.diam_toSet_le]
  have hl' : 0 < (2 : ℝ) ^ Q'.scale := Q'.sideLength_pos
  rw [WhitneyCube.sideLength_def, WhitneyCube.sideLength_def] at h5 ⊢
  have hlt8 : (2 : ℝ) ^ Q.scale < (2 : ℝ) ^ (Q'.scale + 3) :=
    (h5.trans_lt (by linarith : 5 * (2 : ℝ) ^ Q'.scale < 8 * (2 : ℝ) ^ Q'.scale)).trans_eq
      (by rw [zpow_add₀ two_ne_zero]; norm_num; ring)
  have hk := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt8
  exact (zpow_le_zpow_right₀ one_lt_two.le (by omega : Q.scale ≤ Q'.scale + 2)).trans_eq
    (by rw [zpow_add₀ two_ne_zero]; norm_num; ring)

private lemma exists_neighbor_superset_of_mem_grid (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {Q : WhitneyCube n} (hQ : Q ∈ whitneyCubes Ω) {R : WhitneyCube n}
    (hR_scale : R.scale = Q.scale - 2)
    (hR_coord : ∀ i : Fin n, 4 * Q.coord i - 1 ≤ R.coord i ∧ R.coord i ≤ 4 * Q.coord i + 4) :
    ∃ Q' ∈ whitneyCubes Ω, Q.AreNeighbors Q' ∧ R.toSet ⊆ Q'.toSet := by
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_proper
  let l₀ : ℝ := (2 : ℝ) ^ (Q.scale - 2)
  have hl₀_pos : 0 < l₀ := zpow_pos two_pos (Q.scale - 2)
  have hlR : R.sideLength = l₀ := by rw [WhitneyCube.sideLength_def, hR_scale]
  have hlQ : Q.sideLength = 4 * l₀ := Q.sideLength_eq_four_mul_sub_two
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ (max (R.coord i : ℝ) (4 * (Q.coord i : ℝ))) * l₀
  have hzR : z ∈ R.toSet := fun i ↦ by
    have hci := (hR_coord i).1
    have h1 : (R.coord i : ℝ) ≤ max (R.coord i : ℝ) (4 * (Q.coord i : ℝ)) := le_max_left _ _
    have h2 : max (R.coord i : ℝ) (4 * (Q.coord i : ℝ)) ≤ (R.coord i : ℝ) + 1 :=
      max_le (by linarith) (by exact_mod_cast (by omega : 4 * Q.coord i ≤ R.coord i + 1))
    change (R.coord i : ℝ) * R.sideLength ≤ (max (R.coord i : ℝ) (4 * (Q.coord i : ℝ))) * l₀ ∧
      (max (R.coord i : ℝ) (4 * (Q.coord i : ℝ))) * l₀ ≤ ((R.coord i : ℝ) + 1) * R.sideLength
    rw [hlR]; exact ⟨by nlinarith, by nlinarith⟩
  have hzQ : z ∈ Q.toSet := fun i ↦ by
    have h1 : 4 * (Q.coord i : ℝ) ≤ max (R.coord i : ℝ) (4 * (Q.coord i : ℝ)) := le_max_right _ _
    have h2 : max (R.coord i : ℝ) (4 * (Q.coord i : ℝ)) ≤ 4 * (Q.coord i : ℝ) + 4 :=
      max_le (by exact_mod_cast (hR_coord i).2) (by linarith)
    change (Q.coord i : ℝ) * Q.sideLength ≤ (max (R.coord i : ℝ) (4 * (Q.coord i : ℝ))) * l₀ ∧
      (max (R.coord i : ℝ) (4 * (Q.coord i : ℝ))) * l₀ ≤ ((Q.coord i : ℝ) + 1) * Q.sideLength
    rw [hlQ]; exact ⟨by nlinarith, by nlinarith⟩
  have hR_good : Real.sqrt n * R.sideLength ≤ PaperLib.Metric.setDist R.toSet Ωᶜ := by
    refine (PaperLib.Metric.le_setDist_iff R.nonempty_toSet hΩc_ne).mpr fun p hp w hw ↦ ?_
    have h1 : Real.sqrt n * Q.sideLength ≤ dist z w :=
      hQ.1.trans (PaperLib.Metric.setDist_le_dist_of_mem hzQ hw)
    have h3 : dist z p ≤ Real.sqrt n * R.sideLength := R.dist_le_sqrt_mul_sideLength hzR hp
    rw [hlQ] at h1
    rw [hlR] at h3 ⊢
    have hpos : 0 ≤ Real.sqrt n * l₀ := mul_nonneg (Real.sqrt_nonneg n) hl₀_pos.le
    linarith [dist_triangle z p w]
  have hc_memΩ : R.center ∈ Ω := subset_domain_of_admissible hR_good R.center_mem_toSet
  obtain ⟨k, hk_mem, hk_max⟩ := exists_maximal_cubeOfPoint hΩ_open hΩ_proper hc_memΩ
  have hR_eq : cubeOfPoint (Q.scale - 2) R.center = R := hR_scale ▸ cubeOfPoint_center R
  have hk_ge : Q.scale - 2 ≤ k := hk_max (Q.scale - 2) (by rwa [hR_eq])
  have hR_sub : R.toSet ⊆ (cubeOfPoint k R.center).toSet :=
    (congrArg WhitneyCube.toSet hR_eq.symm).trans_subset (cubeOfPoint_subset_of_le hk_ge R.center)
  exact ⟨cubeOfPoint k R.center, hk_mem, ⟨z, hzQ, hR_sub hzR⟩, hR_sub⟩

private lemma whitneyCubes_neighbors_finite_and_ncard_le
    (hΩ_proper : Ω ≠ Set.univ) {Q : WhitneyCube n} (hQ : Q ∈ whitneyCubes Ω) :
    {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}.Finite ∧
      {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}.ncard ≤ 12 ^ n := by
  classical
  set S : Set (WhitneyCube n) := {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}
  let l₀ : ℝ := (2 : ℝ) ^ (Q.scale - 2)
  have hl₀_pos : 0 < l₀ := zpow_pos two_pos (Q.scale - 2)
  have hlQ : Q.sideLength = 4 * l₀ := Q.sideLength_eq_four_mul_sub_two
  have hsubcube : ∀ Q', Q' ∈ S → ∃ R : WhitneyCube n, R.scale = Q.scale - 2 ∧
      R.toSet ⊆ Q'.toSet ∧
      ∀ i : Fin n, R.coord i ∈ Finset.Icc (4 * Q.coord i - 1) (4 * Q.coord i + 4) := by
    rintro Q' ⟨hQ'W, hnb⟩
    have hratio := whitneyCubes_neighbor_sideLength_le hΩ_proper hQ hQ'W hnb
    have hscale_lo : Q.scale - 2 ≤ Q'.scale := by
      rw [hlQ, WhitneyCube.sideLength_def] at hratio
      exact (zpow_le_zpow_iff_right₀ (a := (2 : ℝ)) one_lt_two).mp (by linarith)
    obtain ⟨z, hzQ, hzQ'⟩ := hnb
    obtain ⟨R, hR_scale, hR_sub, hzR⟩ := Q'.exists_subcube_of_le_scale hscale_lo hzQ'
    refine ⟨R, hR_scale, hR_sub, fun i ↦ ?_⟩
    have hzQi := hzQ i
    have hzRi := hzR i
    rw [hlQ] at hzQi
    rw [WhitneyCube.sideLength_def, hR_scale] at hzRi
    change (R.coord i : ℝ) * l₀ ≤ z.ofLp i ∧ z.ofLp i ≤ ((R.coord i : ℝ) + 1) * l₀ at hzRi
    have h_upper : R.coord i ≤ 4 * Q.coord i + 4 := Int.cast_le.mp (le_of_mul_le_mul_right
      (a := l₀) (by push_cast; linarith [hzRi.1, hzQi.2]) hl₀_pos)
    have h_lower : 4 * Q.coord i ≤ R.coord i + 1 := Int.cast_le.mp (le_of_mul_le_mul_right
      (a := l₀) (by push_cast; linarith [hzQi.1, hzRi.2]) hl₀_pos)
    exact Finset.mem_Icc.mpr ⟨by omega, h_upper⟩
  exact finite_and_ncard_le_of_subcube (Set.sep_subset _ _)
    (whitneyCubes_pairwise_disjoint_interior hΩ_proper)
    (Q.scale - 2) (fun i ↦ 4 * Q.coord i - 1) (fun i ↦ 4 * Q.coord i + 4) 12
    (fun i ↦ by rw [Int.card_Icc]; omega) hsubcube

private lemma whitneyCubes_cthickening_subset_neighbors (hΩ_open : IsOpen Ω)
    (hΩ_proper : Ω ≠ Set.univ) {Q : WhitneyCube n} (hQ : Q ∈ whitneyCubes Ω) :
    Metric.cthickening (Q.sideLength / 4) Q.toSet ⊆
      ⋃ Q' ∈ {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}, Q'.toSet := by
  intro x hx
  let l₀ : ℝ := (2 : ℝ) ^ (Q.scale - 2)
  have hl₀_pos : 0 < l₀ := zpow_pos two_pos (Q.scale - 2)
  have hlQ : Q.sideLength = 4 * l₀ := Q.sideLength_eq_four_mul_sub_two
  rw [Q.isCompact_toSet.cthickening_eq_biUnion_closedBall
    (by positivity [Q.sideLength_nonneg] : 0 ≤ Q.sideLength / 4), Set.mem_iUnion₂] at hx
  obtain ⟨y, hyQ, hxy⟩ := hx
  rw [Metric.mem_closedBall, hlQ] at hxy
  have hxy' : dist x y ≤ l₀ := by linarith
  let r : Fin n → ℤ := fun i ↦ min ⌊x i / l₀⌋ (4 * Q.coord i + 4)
  let R : WhitneyCube n := ⟨Q.scale - 2, r⟩
  have hcoord : ∀ i : Fin n, ((4 * Q.coord i - 1 : ℤ) : ℝ) * l₀ ≤ x.ofLp i ∧
      x.ofLp i ≤ ((4 * Q.coord i + 5 : ℤ) : ℝ) * l₀ := fun i ↦ by
    have hle_norm : ‖(x - y).ofLp i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle_norm
    have habs := abs_le.mp (hle_norm.trans hxy')
    have hyQi := hyQ i
    rw [hlQ] at hyQi
    push_cast
    exact ⟨by linarith [hyQi.1, habs.1], by linarith [hyQi.2, habs.2]⟩
  have hR_grid : ∀ i : Fin n, 4 * Q.coord i - 1 ≤ R.coord i ∧ R.coord i ≤ 4 * Q.coord i + 4 :=
    fun i ↦ ⟨le_min (Int.le_floor.mpr ((le_div_iff₀ hl₀_pos).mpr (hcoord i).1)) (by omega),
      min_le_right _ _⟩
  have hxR : x ∈ R.toSet := fun i ↦ by
    change (r i : ℝ) * R.sideLength ≤ x.ofLp i ∧ x.ofLp i ≤ ((r i : ℝ) + 1) * R.sideLength
    rw [show R.sideLength = l₀ from rfl]
    by_cases hle : ⌊x i / l₀⌋ ≤ 4 * Q.coord i + 4
    · rw [show r i = ⌊x i / l₀⌋ from min_eq_left hle]
      exact ⟨(le_div_iff₀ hl₀_pos).mp (Int.floor_le _),
        ((div_lt_iff₀ hl₀_pos).mp (Int.lt_floor_add_one _)).le⟩
    · rw [show r i = 4 * Q.coord i + 4 from min_eq_right (le_of_not_ge hle)]
      have hge5 : 4 * Q.coord i + 5 ≤ ⌊x i / l₀⌋ := by omega
      have hx_ge : ((4 * Q.coord i + 5 : ℤ) : ℝ) * l₀ ≤ x.ofLp i :=
        (le_div_iff₀ hl₀_pos).mp ((Int.cast_le.mpr hge5).trans (Int.floor_le _))
      have hx_le : x.ofLp i ≤ ((4 * Q.coord i + 5 : ℤ) : ℝ) * l₀ := (hcoord i).2
      push_cast at hx_ge hx_le ⊢
      exact ⟨by linarith, by linarith⟩
  obtain ⟨Q', hQ'W, hnb, hR_sub⟩ :=
    exists_neighbor_superset_of_mem_grid hΩ_open hΩ_proper hQ rfl hR_grid
  exact Set.mem_iUnion₂.mpr ⟨Q', ⟨hQ'W, hnb⟩, hR_sub hxR⟩

private lemma whitneyCubes_areNeighbors_of_mem_thickening (hΩ_open : IsOpen Ω)
    (hΩ_proper : Ω ≠ Set.univ) {Q Q' : WhitneyCube n}
    (hQ : Q ∈ whitneyCubes Ω) (hQ' : Q' ∈ whitneyCubes Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hxQ' : x ∈ Q'.toSet)
    (hx_th : x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet) :
    Q.AreNeighbors Q' := by
  classical
  let l₀ : ℝ := (2 : ℝ) ^ (Q.scale - 2)
  have hl₀_pos : 0 < l₀ := zpow_pos two_pos (Q.scale - 2)
  have hlQ : Q.sideLength = 4 * l₀ := Q.sideLength_eq_four_mul_sub_two
  obtain ⟨w, hw_th, hw_int⟩ :=
    mem_closure_iff.mp (Q'.closure_interior_toSet.symm ▸ hxQ') _ Metric.isOpen_thickening hx_th
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    interior Q'.toSet ∩ Metric.thickening (Q.sideLength / 4) Q.toSet
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.inter Metric.isOpen_thickening) w ⟨hw_int, hw_th⟩
  let δ : ℝ := min (ε / (2 * ((n : ℝ) + 1))) (l₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ l₀ / 2 := min_le_right _ _
  let w' : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if w.ofLp i = (⌊w.ofLp i / l₀⌋ : ℝ) * l₀ then w.ofLp i + δ
      else w.ofLp i
  have hw'_V : w' ∈ V := by
    refine hball (Metric.mem_ball.mpr ?_)
    have hdist_le : dist w' w ≤ Real.sqrt n * δ :=
      WhitneyCube.dist_le_sqrt_mul_of_coord_le hδ_pos.le fun i ↦ by
        dsimp only [w']
        split_ifs
        · rw [add_sub_cancel_left, abs_of_pos hδ_pos]
        · simp [hδ_pos.le]
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) + 1 := by
      have hsq : (Real.sqrt n) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Real.sqrt_nonneg n, Nat.cast_nonneg (α := ℝ) n]
    calc
      dist w' w ≤ Real.sqrt n * δ := hdist_le
      _ ≤ ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) :=
          mul_le_mul hsqrt_le (min_le_left _ _) hδ_pos.le (by positivity)
      _ = ε / 2 := by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      _ < ε := half_lt_self hε_pos
  let R : WhitneyCube n := cubeOfPoint (Q.scale - 2) w'
  have hw'_intR : w' ∈ interior R.toSet := by
    rw [WhitneyCube.mem_interior_toSet_iff]
    intro i
    rw [show R.sideLength = l₀ by rw [WhitneyCube.sideLength_def, cubeOfPoint_scale],
      cubeOfPoint_coord]
    refine ⟨?_, (div_lt_iff₀ hl₀_pos).mp (Int.lt_floor_add_one _)⟩
    change (⌊w'.ofLp i / l₀⌋ : ℝ) * l₀ < w'.ofLp i
    dsimp only [w']
    set m : ℤ := ⌊w.ofLp i / l₀⌋
    split_ifs with heq
    · have hfl : ⌊(w.ofLp i + δ) / l₀⌋ = m := by
        rw [heq, add_div, mul_div_cancel_right₀ _ hl₀_pos.ne']
        have hlt1 : δ / l₀ < 1 := (div_lt_one hl₀_pos).mpr (by linarith)
        have hnn : 0 ≤ δ / l₀ := div_nonneg hδ_pos.le hl₀_pos.le
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hfl, heq]
      linarith
    · exact lt_of_le_of_ne ((le_div_iff₀ hl₀_pos).mp (Int.floor_le _)) (Ne.symm heq)
  have hR_grid : ∀ i : Fin n, 4 * Q.coord i - 1 ≤ R.coord i ∧ R.coord i ≤ 4 * Q.coord i + 4 :=
    fun i ↦ by
      obtain ⟨y, hyQ, hw'y⟩ := Metric.mem_thickening_iff.mp hw'_V.2
      rw [hlQ] at hw'y
      have hle_norm : ‖(w' - y).ofLp i‖ ≤ ‖w' - y‖ := PiLp.norm_apply_le (w' - y) i
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle_norm
      have habs := abs_lt.mp (hle_norm.trans_lt (by linarith : dist w' y < l₀))
      have hyQi := hyQ i
      rw [hlQ] at hyQi
      have hlo : ((4 * Q.coord i - 1 : ℤ) : ℝ) < w' i / l₀ :=
        (lt_div_iff₀ hl₀_pos).mpr (by push_cast; linarith [hyQi.1, habs.1])
      have hhi : w' i / l₀ < ((4 * Q.coord i + 5 : ℤ) : ℝ) :=
        (div_lt_iff₀ hl₀_pos).mpr (by push_cast; linarith [hyQi.2, habs.2])
      have h1 : 4 * Q.coord i - 1 ≤ R.coord i := Int.le_floor.mpr hlo.le
      have h2 : R.coord i < 4 * Q.coord i + 5 := Int.floor_lt.mpr hhi
      exact ⟨h1, by omega⟩
  obtain ⟨Q'', hQ''W, hnb, hR_sub⟩ :=
    exists_neighbor_superset_of_mem_grid hΩ_open hΩ_proper hQ rfl hR_grid
  have heq_cubes : Q' = Q'' := by
    by_contra hne
    exact (whitneyCubes_pairwise_disjoint_interior hΩ_proper hQ' hQ''W hne).le_bot
      ⟨hw'_V.1, interior_mono hR_sub hw'_intR⟩
  exact heq_cubes ▸ hnb

/-- Verification that the maximal dyadic cube family `whitneyCubes Ω` satisfies all defining
properties of a Whitney decomposition whenever `Ω` is nonempty, open, and proper (`[NeZero n]`). -/
theorem whitneyCubes_isWhitney (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_proper : Ω ≠ Set.univ) :
    (whitneyCubes Ω).Nonempty ∧
      ((⋃ Q ∈ whitneyCubes Ω, Q.toSet) = Ω) ∧
      ((whitneyCubes Ω).Pairwise fun Q Q' ↦ Disjoint (interior Q.toSet) (interior Q'.toSet)) ∧
      (∀ Q ∈ whitneyCubes Ω,
        Real.sqrt n * Q.sideLength ≤ PaperLib.Metric.setDist Q.toSet (frontier Ω)) ∧
      (∀ Q ∈ whitneyCubes Ω,
        PaperLib.Metric.setDist Q.toSet (frontier Ω) ≤ 4 * Real.sqrt n * Q.sideLength) ∧
      (∀ Q ∈ whitneyCubes Ω, ∀ Q' ∈ whitneyCubes Ω, Q.AreNeighbors Q' →
        Q.sideLength ≤ 4 * Q'.sideLength) ∧
      (∀ Q ∈ whitneyCubes Ω, {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}.Finite) ∧
      (∀ Q ∈ whitneyCubes Ω, {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}.ncard ≤ 12 ^ n) ∧
      (∀ Q ∈ whitneyCubes Ω, Metric.cthickening (Q.sideLength / 4) Q.toSet ⊆
        ⋃ Q' ∈ {Q' ∈ whitneyCubes Ω | Q.AreNeighbors Q'}, Q'.toSet) ∧
      (∀ Q ∈ whitneyCubes Ω, ∀ Q' ∈ whitneyCubes Ω, ∀ x ∈ Q'.toSet,
        x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet → Q.AreNeighbors Q') := by
  refine ⟨?_, ?_, whitneyCubes_pairwise_disjoint_interior hΩ_proper, ?_,
    fun _ hQ ↦ whitneyCubes_setDist_le_four hΩ_proper hQ,
    fun _ hQ _ hQ' hnb ↦ whitneyCubes_neighbor_sideLength_le hΩ_proper hQ hQ' hnb,
    fun _ hQ ↦ (whitneyCubes_neighbors_finite_and_ncard_le hΩ_proper hQ).1,
    fun _ hQ ↦ (whitneyCubes_neighbors_finite_and_ncard_le hΩ_proper hQ).2,
    fun _ hQ ↦ whitneyCubes_cthickening_subset_neighbors hΩ_open hΩ_proper hQ,
    fun _ hQ _ hQ' _ hxQ' hx_th ↦
      whitneyCubes_areNeighbors_of_mem_thickening hΩ_open hΩ_proper hQ hQ' hxQ' hx_th⟩
  · obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨k, hk_mem, -⟩ := exists_maximal_cubeOfPoint hΩ_open hΩ_proper hx₀
    exact ⟨cubeOfPoint k x₀, hk_mem⟩
  · refine Subset.antisymm (Set.iUnion₂_subset fun _ hQ ↦ subset_domain_of_admissible hQ.1) ?_
    intro x hx
    obtain ⟨k, hk_mem, -⟩ := exists_maximal_cubeOfPoint hΩ_open hΩ_proper hx
    exact Set.mem_iUnion₂.mpr ⟨cubeOfPoint k x, hk_mem, mem_cubeOfPoint k x⟩
  · intro Q hQ
    rw [setDist_frontier_eq_setDist_compl Q.nonempty_toSet
      (subset_domain_of_admissible hQ.1) (Set.nonempty_compl.mpr hΩ_proper)]
    exact hQ.1

/-- Canonical maximal-cube Whitney decomposition of a nonempty open proper subset `Ω` of
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`). -/
noncomputable def canonicalWhitneyDecomposition (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_proper : Ω ≠ Set.univ) : WhitneyDecomposition Ω :=
  let h := whitneyCubes_isWhitney hΩ_ne hΩ_open hΩ_proper
  ⟨whitneyCubes Ω, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

@[simp, grind =]
theorem canonicalWhitneyDecomposition_cubes (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_proper : Ω ≠ Set.univ) :
    (canonicalWhitneyDecomposition hΩ_ne hΩ_open hΩ_proper).cubes = whitneyCubes Ω := rfl

/-- Every nonempty open proper subset `Ω` of `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) admits a
Whitney decomposition into closed dyadic cubes. -/
theorem exists_whitneyDecomposition (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hΩ_proper : Ω ≠ Set.univ) :
    Nonempty (WhitneyDecomposition Ω) :=
  ⟨canonicalWhitneyDecomposition hΩ_ne hΩ_open hΩ_proper⟩

/-- Characterization of open subsets of `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) admitting a
Whitney decomposition: an open set `Ω` admits a `WhitneyDecomposition` if and only if `Ω` is
nonempty and proper (`Ω ≠ Set.univ`). -/
theorem nonempty_whitneyDecomposition_iff (hΩ_open : IsOpen Ω) :
    Nonempty (WhitneyDecomposition Ω) ↔ Ω.Nonempty ∧ Ω ≠ Set.univ := by
  refine ⟨fun ⟨W⟩ ↦ ⟨W.domain_nonempty, fun huniv ↦ ?_⟩,
    fun ⟨hne, hprop⟩ ↦ exists_whitneyDecomposition hne hΩ_open hprop⟩
  obtain ⟨Q, hQ⟩ := W.cubes_nonempty
  have hle := W.sqrt_mul_sideLength_le_setDist Q hQ
  rw [huniv, frontier_univ, PaperLib.Metric.setDist_empty_right] at hle
  exact (mul_pos sqrt_dim_pos Q.sideLength_pos).not_ge hle

end Construction

/-! ### Planar upper half-plane model and explicit Whitney cube witness -/

section PlanarModel

/-- Open upper half-plane $\{x \in \mathbb{R}^2 \mid 0 < x_1\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUpperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 1}

/-- Definitional unfolding of `EuclideanGeometry.planarUpperHalfPlane`. -/
theorem planarUpperHalfPlane_def :
    planarUpperHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := rfl

@[simp, grind =]
theorem mem_planarUpperHalfPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarUpperHalfPlane ↔ 0 < x.ofLp 1 := Iff.rfl

/-- `planarUpperHalfPlane` is nonempty. -/
theorem nonempty_planarUpperHalfPlane : planarUpperHalfPlane.Nonempty :=
  ⟨EuclideanSpace.single 1 1, by simp [planarUpperHalfPlane_def]⟩

/-- `planarUpperHalfPlane` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_planarUpperHalfPlane : IsOpen planarUpperHalfPlane :=
  isOpen_lt continuous_const
    ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)

/-- `planarUpperHalfPlane` is a proper subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarUpperHalfPlane_ne_univ : planarUpperHalfPlane ≠ Set.univ := fun h ↦ by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarUpperHalfPlane := h ▸ Set.mem_univ 0
  simp at h0

/-- Concrete non-vacuity witness: `planarUpperHalfPlane` admits a `WhitneyDecomposition`. -/
theorem nonempty_whitneyDecomposition_planarUpperHalfPlane :
    Nonempty (WhitneyDecomposition planarUpperHalfPlane) :=
  exists_whitneyDecomposition nonempty_planarUpperHalfPlane isOpen_planarUpperHalfPlane
    planarUpperHalfPlane_ne_univ

/-- Explicit unit dyadic square $[0, 1] \times [2, 3]$ in `EuclideanSpace ℝ (Fin 2)`. -/
def planarSampleCube : WhitneyCube 2 :=
  ⟨0, ![0, 2]⟩

/-- Definitional unfolding of `EuclideanGeometry.planarSampleCube`. -/
theorem planarSampleCube_def : planarSampleCube = ⟨0, ![0, 2]⟩ := rfl

/-- The unit square $[0, 1] \times [2, 3]$ (`planarSampleCube`) is an explicit member of the
canonical maximal Whitney cube family `whitneyCubes planarUpperHalfPlane`. -/
theorem planarSampleCube_mem_whitneyCubes_planarUpperHalfPlane :
    planarSampleCube ∈ whitneyCubes planarUpperHalfPlane := by
  rw [mem_whitneyCubes_iff]
  have hcompl_ne : planarUpperHalfPlaneᶜ.Nonempty := ⟨0, by simp⟩
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  refine ⟨?_, ?_⟩
  · have hl : planarSampleCube.sideLength = 1 := by
      simp [planarSampleCube_def, WhitneyCube.sideLength_def]
    rw [hl, mul_one]; norm_num
    refine hsqrt2_lt.le.trans
      ((PaperLib.Metric.le_setDist_iff planarSampleCube.nonempty_toSet hcompl_ne).mpr ?_)
    intro x hx y hy
    have hx1 : (2 : ℝ) ≤ x.ofLp 1 := by
      simpa [planarSampleCube_def, WhitneyCube.sideLength_def] using (hx 1).1
    have hy1 : y.ofLp 1 ≤ 0 := not_lt.mp hy
    have hle_norm : ‖(x - y).ofLp 1‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 1
    rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle_norm
    linarith [le_abs_self (x.ofLp 1 - y.ofLp 1)]
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    have hp_mem : p ∈ planarSampleCube.parent.toSet := fun i ↦ by
      fin_cases i <;>
        simp [p, planarSampleCube_def, WhitneyCube.parent_def, WhitneyCube.sideLength_def]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarUpperHalfPlaneᶜ := by simp
    have hdist_p0 : dist p 0 = 2 := by
      rw [dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [p]
    have hle2 :
        PaperLib.Metric.setDist planarSampleCube.parent.toSet planarUpperHalfPlaneᶜ ≤ 2 :=
      (PaperLib.Metric.setDist_le_dist_of_mem hp_mem h0_mem).trans_eq hdist_p0
    have hl_par : planarSampleCube.parent.sideLength = 2 := by
      simp [planarSampleCube_def, WhitneyCube.sideLength_def]
    have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    rw [hl_par]; norm_num
    linarith

end PlanarModel

end EuclideanGeometry
