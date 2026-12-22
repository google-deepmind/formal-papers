module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.PiLex
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Polyhedral Frames and Free-Disposability Hulls

This module develops the algebraic and topological geometry of free-disposability (downward-closed
convex) hulls $\mathrm{vrs}(S) = \{z \mid \exists y \in \mathrm{conv}_K(S),\; z \le y\}$ in
coordinate spaces $m \to K$ over an ordered ring or linearly ordered field $K$, proved under
standard Lean axioms:

1. **Free-disposability hulls and Minkowski decomposition**:
   `PaperLib.Convex.freeDisposabilityHull`, `PaperLib.Convex.mem_freeDisposabilityHull_iff`,
   convexity (`PaperLib.Convex.convex_freeDisposabilityHull`), Minkowski sum decomposition
   `convexHull K S + {v | v ≤ 0}`
   (`PaperLib.Convex.freeDisposabilityHull_eq_convexHull_add_nonpos`), monotonicity, and idempotency
   (`PaperLib.Convex.freeDisposabilityHull_idempotent`).
2. **Closedness and recession cones**: for finite $S \subseteq (m \to \mathbb{R})$,
   `PaperLib.Convex.isClosed_freeDisposabilityHull` and
   `PaperLib.Convex.recessionCone_freeDisposabilityHull` show that $\mathrm{vrs}(S)$ is closed with
   recession cone $\{v \mid v \le 0\}$.
3. **Extreme-point characterization and minimal frame theorem**: over any linearly ordered field
   $K$, `PaperLib.Convex.extremePoints_freeDisposabilityHull_subset` and
   `PaperLib.Convex.mem_extremePoints_freeDisposabilityHull_iff` characterize the frame
   $\mathrm{ext}(\mathrm{vrs}(S))$ as those $x \in S$ with
   $x \notin \mathrm{vrs}(S \setminus \{x\})$; for finite $S$,
   `PaperLib.Convex.freeDisposabilityHull_extremePoints` proves
   $\mathrm{vrs}(\mathrm{ext}(\mathrm{vrs}(S))) = \mathrm{vrs}(S)$, and
   `PaperLib.Convex.extremePoints_subset_of_freeDisposabilityHull_eq` shows
   $\mathrm{ext}(\mathrm{vrs}(S))$ is the unique minimal generating subset. Over $\mathbb{R}$ with
   nonempty $m$, `PaperLib.Convex.extremePoints_freeDisposabilityHull_subset_frontier` places
   every extreme point on the topological frontier.
4. **Lexicographic extreme-point preservation**:
   `PaperLib.Convex.lexMax_mem_extremePoints_freeDisposabilityHull` and
   `PaperLib.Convex.coordLexMax_mem_extremePoints_freeDisposabilityHull` show that maximizing a
   nonnegative linear functional (or a single coordinate) with lexicographic tie-breaking always
   selects a frame element.

## Main definitions

- `PaperLib.Convex.freeDisposabilityHull`: the downward-closed convex hull
  `{z | ∃ y ∈ convexHull K S, z ≤ y}`.
- `PaperLib.Convex.planarFrameExample`: a non-degenerate 4-point planar benchmark set separating
  extreme, weakly efficient boundary, and interior points.

## Main results

- `PaperLib.Convex.freeDisposabilityHull_def`, `PaperLib.Convex.mem_freeDisposabilityHull_iff`,
  `PaperLib.Convex.subset_freeDisposabilityHull`, `PaperLib.Convex.convex_freeDisposabilityHull`,
  `PaperLib.Convex.freeDisposabilityHull_mono`, `PaperLib.Convex.freeDisposabilityHull_empty`,
  `PaperLib.Convex.freeDisposabilityHull_nonempty_iff`,
  `PaperLib.Convex.freeDisposabilityHull_singleton`,
  `PaperLib.Convex.freeDisposabilityHull_eq_convexHull_add_nonpos`,
  `PaperLib.Convex.freeDisposabilityHull_idempotent`,
  `PaperLib.Convex.freeDisposabilityHull_subset_iff`.
- `PaperLib.Convex.isClosed_freeDisposabilityHull`,
  `PaperLib.Convex.recessionCone_freeDisposabilityHull`.
- `PaperLib.Convex.extremePoints_freeDisposabilityHull_subset`,
  `PaperLib.Convex.mem_extremePoints_freeDisposabilityHull_iff`,
  `PaperLib.Convex.freeDisposabilityHull_sdiff_singleton_eq`,
  `PaperLib.Convex.freeDisposabilityHull_extremePoints`,
  `PaperLib.Convex.extremePoints_subset_of_freeDisposabilityHull_eq`,
  `PaperLib.Convex.extremePoints_freeDisposabilityHull_subset_of_subset`,
  `PaperLib.Convex.extremePoints_freeDisposabilityHull_subset_frontier`.
- `PaperLib.Convex.lexMax_mem_extremePoints_freeDisposabilityHull`,
  `PaperLib.Convex.coordLexMax_mem_extremePoints_freeDisposabilityHull`.
- `PaperLib.Convex.mem_extremePoints_planarFrameExample`,
  `PaperLib.Convex.dominated_mem_frontier_notMem_extremePoints_planarFrameExample`,
  `PaperLib.Convex.strictDominated_mem_interior_planarFrameExample`.

## References

- J. H. Dulá and R. V. Helgason, *A new procedure for identifying the frame of the convex hull of a
  finite collection of points in multidimensional space*, European Journal of Operational Research
  (1996), DOI `10.1016/0377-2217(94)00366-1`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003).
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970), ISBN `0-691-08069-0`,
  DOI `10.1515/9781400873173`.
- G. M. Ziegler, *Lectures on Polytopes*, Springer (1995), DOI `10.1007/978-1-4613-8431-1`.
* Gregory Koronakos, José H. Dulá, Dimitris K. Despotis, *Competing DEA procedures: analysis,
  testing, and comparisons*, arXiv:2407.15585 (2024) (source licensed under CC BY 4.0).

## Tags

free-disposability hull, polyhedral frame, extreme points, recession cone, lexicographic maximum
-/

public section

open Set
open scoped Matrix Pointwise

namespace PaperLib.Convex

/-! ### 1. Free-Disposability Hulls and Algebraic API -/

section OrderedSemiring

variable (K : Type*) {m : Type*} [Semiring K] [PartialOrder K]

/-- The free-disposability (downward-closed convex) hull `{z | ∃ y ∈ convexHull K S, z ≤ y}`
generated by a subset `S` of coordinate vectors `m → K`. -/
@[expose]
def freeDisposabilityHull (S : Set (m → K)) : Set (m → K) :=
  {z | ∃ y ∈ convexHull K S, z ≤ y}

lemma freeDisposabilityHull_def (S : Set (m → K)) :
    freeDisposabilityHull K S = {z | ∃ y ∈ convexHull K S, z ≤ y} :=
  rfl

lemma subset_freeDisposabilityHull (S : Set (m → K)) : S ⊆ freeDisposabilityHull K S :=
  fun x hx ↦ ⟨x, subset_convexHull K S hx, le_rfl⟩

variable {K}

@[grind =]
lemma mem_freeDisposabilityHull_iff {S : Set (m → K)} {z : m → K} :
    z ∈ freeDisposabilityHull K S ↔ ∃ y ∈ convexHull K S, z ≤ y :=
  Iff.rfl

lemma mem_freeDisposabilityHull_of_mem {S : Set (m → K)} {x : m → K} (hx : x ∈ S) :
    x ∈ freeDisposabilityHull K S :=
  subset_freeDisposabilityHull K S hx

lemma mem_freeDisposabilityHull_of_le {S : Set (m → K)} {y z : m → K}
    (hy : y ∈ freeDisposabilityHull K S) (hzy : z ≤ y) :
    z ∈ freeDisposabilityHull K S := by
  obtain ⟨u, hu, hyu⟩ := mem_freeDisposabilityHull_iff.mp hy
  exact ⟨u, hu, hzy.trans hyu⟩

@[mono, gcongr]
lemma freeDisposabilityHull_mono {S T : Set (m → K)} (hST : S ⊆ T) :
    freeDisposabilityHull K S ⊆ freeDisposabilityHull K T := by
  rintro z ⟨y, hy, hzy⟩
  exact ⟨y, convexHull_mono hST hy, hzy⟩

@[simp]
lemma freeDisposabilityHull_empty :
    freeDisposabilityHull K (∅ : Set (m → K)) = ∅ := by
  ext z
  simp [mem_freeDisposabilityHull_iff]

@[simp]
lemma freeDisposabilityHull_nonempty_iff {S : Set (m → K)} :
    (freeDisposabilityHull K S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨_, _, hy, _⟩ ↦ convexHull_nonempty_iff.mp ⟨_, hy⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  exact ⟨x, mem_freeDisposabilityHull_of_mem hx⟩

lemma freeDisposabilityHull_singleton (x : m → K) :
    freeDisposabilityHull K {x} = {z | z ≤ x} := by
  ext z
  simp [mem_freeDisposabilityHull_iff, convexHull_singleton]

variable [IsOrderedRing K]

/-- The free-disposability hull of any set is convex. -/
theorem convex_freeDisposabilityHull (S : Set (m → K)) :
    Convex K (freeDisposabilityHull K S) := by
  rintro x ⟨ux, hux, hle_x⟩ y ⟨uy, huy, hle_y⟩ a b ha hb hab
  refine ⟨a • ux + b • uy, (convex_convexHull K S) hux huy ha hb hab, ?_⟩
  intro k
  calc
    (a • x + b • y) k = a * x k + b * y k := rfl
    _ ≤ a * ux k + b * uy k :=
      add_le_add (mul_le_mul_of_nonneg_left (hle_x k) ha)
        (mul_le_mul_of_nonneg_left (hle_y k) hb)
    _ = (a • ux + b • uy) k := rfl

lemma convexHull_subset_freeDisposabilityHull (S : Set (m → K)) :
    convexHull K S ⊆ freeDisposabilityHull K S :=
  convexHull_min (subset_freeDisposabilityHull K S) (convex_freeDisposabilityHull S)

lemma freeDisposabilityHull_subset_iff {S T : Set (m → K)} :
    freeDisposabilityHull K S ⊆ freeDisposabilityHull K T ↔ S ⊆ freeDisposabilityHull K T := by
  refine ⟨fun h ↦ (subset_freeDisposabilityHull K S).trans h, fun h z hz ↦ ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_freeDisposabilityHull_iff.mp hz
  have hyT : y ∈ freeDisposabilityHull K T :=
    convexHull_min h (convex_freeDisposabilityHull T) hy
  exact mem_freeDisposabilityHull_of_le hyT hzy

@[simp]
lemma freeDisposabilityHull_idempotent (S : Set (m → K)) :
    freeDisposabilityHull K (freeDisposabilityHull K S) = freeDisposabilityHull K S :=
  Subset.antisymm (freeDisposabilityHull_subset_iff.mpr Subset.rfl)
    (subset_freeDisposabilityHull K _)

end OrderedSemiring

section OrderedRing

variable {K m : Type*} [Ring K] [PartialOrder K] [IsOrderedRing K]

/-- Minkowski-sum representation `freeDisposabilityHull K S = convexHull K S + {v | v ≤ 0}`. -/
theorem freeDisposabilityHull_eq_convexHull_add_nonpos (S : Set (m → K)) :
    freeDisposabilityHull K S = convexHull K S + {v : m → K | v ≤ 0} := by
  ext z
  simp only [mem_freeDisposabilityHull_iff, mem_add, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hzy⟩
    exact ⟨y, hy, z - y, sub_nonpos.mpr hzy, by simp⟩
  · rintro ⟨y, hy, v, hv, rfl⟩
    exact ⟨y, hy, add_le_of_nonpos_right hv⟩

end OrderedRing

/-! ### 2. Closedness and Recession Cone in `m → ℝ` -/

section RealTopology

/-- For a finite set `S ⊆ (m → ℝ)`, `freeDisposabilityHull ℝ S` is closed in the product
topology. -/
theorem isClosed_freeDisposabilityHull {m : Type*} {S : Set (m → ℝ)}
    (hS : S.Finite) : IsClosed (freeDisposabilityHull ℝ S) := by
  rw [freeDisposabilityHull_eq_convexHull_add_nonpos]
  have hcomp : IsCompact (convexHull ℝ S) := hS.isCompact_convexHull ℝ
  have hcone : IsClosed {v : m → ℝ | v ≤ 0} := by
    have heq : {v : m → ℝ | v ≤ 0} = ⋂ k : m, {v : m → ℝ | v k ≤ 0} := by
      ext v; simp [Pi.le_def]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_le (continuous_apply k) continuous_const
  simpa only [vadd_eq_add] using hcone.vadd_left_of_isCompact hcomp

/-- For a nonempty finite set `S ⊆ (m → ℝ)`, the recession cone of `freeDisposabilityHull ℝ S`
is precisely the nonpositive orthant `{v | v ≤ 0}`. -/
theorem recessionCone_freeDisposabilityHull {m : Type*} {S : Set (m → ℝ)}
    (hS : S.Finite) (hne : S.Nonempty) :
    (Set.recessionCone ℝ (freeDisposabilityHull ℝ S) : Set (m → ℝ)) =
      {v : m → ℝ | v ≤ 0} := by
  classical
  ext v
  simp only [SetLike.mem_coe, Set.mem_recessionCone, mem_ofPred_eq]
  constructor
  · intro hv k
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_mem : x₀ ∈ freeDisposabilityHull ℝ S :=
      mem_freeDisposabilityHull_of_mem hx₀
    let Sfin := hS.toFinset
    have hSfin_ne : Sfin.Nonempty := hS.toFinset_nonempty.mpr ⟨x₀, hx₀⟩
    let M : ℝ := Sfin.sup' hSfin_ne (fun s ↦ s k)
    have hbound : ∀ z ∈ freeDisposabilityHull ℝ S, z k ≤ M := by
      rintro z ⟨y, hy, hzy⟩
      have hconv : convexHull ℝ S ⊆ {u : m → ℝ | u k ≤ M} :=
        convexHull_min (fun s hs ↦ Finset.le_sup' (fun s ↦ s k) (hS.mem_toFinset.mpr hs))
          ((convex_Iic M).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) k))
      exact (hzy k).trans (hconv hy)
    by_contra hvk
    push Not at hvk
    have hpos : 0 < v k := hvk
    let t : ℝ := max 0 ((M - x₀ k + 1) / v k)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hle := hbound (x₀ + t • v) (hv x₀ hx₀_mem t ht0)
    have ht1 : (M - x₀ k + 1) / v k ≤ t := le_max_right _ _
    have hmul : M - x₀ k + 1 ≤ t * v k := (div_le_iff₀ hpos).mp ht1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    linarith
  · intro hv x hx t ht
    refine mem_freeDisposabilityHull_of_le hx fun k ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (hv k)]

end RealTopology

/-! ### 3. Extreme-Point Characterization and Minimal Frame Theorem -/

section LinearOrderedFieldFrame

variable {K m : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma mem_convexHull_of_mem_extremePoints_freeDisposabilityHull {S : Set (m → K)}
    {x : m → K} (hx : x ∈ extremePoints K (freeDisposabilityHull K S)) :
    x ∈ convexHull K S := by
  obtain ⟨y, hy, hxy⟩ := mem_freeDisposabilityHull_iff.mp hx.1
  by_cases heq : x = y
  · rwa [heq]
  have hy_hull : y ∈ freeDisposabilityHull K S := ⟨y, hy, le_rfl⟩
  have hsub_hull : (2 : K) • x - y ∈ freeDisposabilityHull K S := by
    refine ⟨y, hy, fun k ↦ ?_⟩
    have hxk : x k ≤ y k := hxy k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hseg : x ∈ openSegment K y ((2 : K) • x - y) := by
    refine ⟨(2 : K)⁻¹, (2 : K)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hxy_eq := hx.2 hy_hull hsub_hull hseg
  exact (heq hxy_eq.symm).elim

/-- Every extreme point of `freeDisposabilityHull K S` belongs to the generating set `S`. -/
theorem extremePoints_freeDisposabilityHull_subset (S : Set (m → K)) :
    extremePoints K (freeDisposabilityHull K S) ⊆ S := by
  intro x hx
  have hx_conv : x ∈ convexHull K S :=
    mem_convexHull_of_mem_extremePoints_freeDisposabilityHull hx
  have hx_ext_conv : x ∈ extremePoints K (convexHull K S) :=
    ⟨hx_conv, fun x₁ hx₁ x₂ hx₂ hseg ↦
      hx.2 (convexHull_subset_freeDisposabilityHull S hx₁)
        (convexHull_subset_freeDisposabilityHull S hx₂) hseg⟩
  exact extremePoints_convexHull_subset hx_ext_conv

/-- **Extreme-Point Frame Characterization**: `x` is an extreme point of
`freeDisposabilityHull K S` if and only if `x ∈ S` and `x ∉ freeDisposabilityHull K (S \ {x})`. -/
theorem mem_extremePoints_freeDisposabilityHull_iff {S : Set (m → K)} {x : m → K} :
    x ∈ extremePoints K (freeDisposabilityHull K S) ↔
      x ∈ S ∧ x ∉ freeDisposabilityHull K (S \ {x}) := by
  constructor
  · intro hx
    refine ⟨extremePoints_freeDisposabilityHull_subset S hx, fun hdom ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_freeDisposabilityHull_iff.mp hdom
    by_cases hxeq : x = y
    · subst hxeq
      have hx_ext : x ∈ extremePoints K (convexHull K S) :=
        ⟨convexHull_mono sdiff_subset hy, fun x₁ hx₁ x₂ hx₂ hseg ↦
          hx.2 (convexHull_subset_freeDisposabilityHull S hx₁)
            (convexHull_subset_freeDisposabilityHull S hx₂) hseg⟩
      have hx_in : x ∈ S \ {x} := extremePoints_convexHull_subset
        ⟨hy, fun x₁ hx₁ x₂ hx₂ hseg ↦
          hx_ext.2 (convexHull_mono sdiff_subset hx₁) (convexHull_mono sdiff_subset hx₂) hseg⟩
      exact hx_in.2 rfl
    · have hy_hull : y ∈ freeDisposabilityHull K S :=
        convexHull_subset_freeDisposabilityHull S (convexHull_mono sdiff_subset hy)
      have hsub_hull : (2 : K) • x - y ∈ freeDisposabilityHull K S := by
        refine ⟨y, convexHull_mono sdiff_subset hy, fun k ↦ ?_⟩
        have hxk : x k ≤ y k := hxy k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hseg : x ∈ openSegment K y ((2 : K) • x - y) := by
        refine ⟨(2 : K)⁻¹, (2 : K)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      exact hxeq (hx.2 hy_hull hsub_hull hseg).symm
  · rintro ⟨hxS, hxnot⟩
    refine mem_extremePoints_iff_left.mpr ⟨mem_freeDisposabilityHull_of_mem hxS, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩
    classical
    obtain ⟨y₁, hy₁, hx₁y₁⟩ := mem_freeDisposabilityHull_iff.mp hx₁
    obtain ⟨y₂, hy₂, hx₂y₂⟩ := mem_freeDisposabilityHull_iff.mp hx₂
    rw [_root_.convexHull_eq] at hy₁ hy₂
    obtain ⟨ι₁, t₁, w₁, z₁, hw₁_nn, hw₁_sum, hz₁, hy₁_eq⟩ := hy₁
    obtain ⟨ι₂, t₂, w₂, z₂, hw₂_nn, hw₂_sum, hz₂, hy₂_eq⟩ := hy₂
    let c₁ : K := ∑ i ∈ t₁ with z₁ i = x, w₁ i
    let c₂ : K := ∑ j ∈ t₂ with z₂ j = x, w₂ j
    have hc₁_nn : 0 ≤ c₁ := Finset.sum_nonneg fun i _ ↦ hw₁_nn i (Finset.mem_filter.mp ‹_›).1
    have hc₂_nn : 0 ≤ c₂ := Finset.sum_nonneg fun j _ ↦ hw₂_nn j (Finset.mem_filter.mp ‹_›).1
    have hc₁_le : c₁ ≤ 1 := by
      calc
        c₁ ≤ ∑ i ∈ t₁, w₁ i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hw₁_nn i hi
        _ = 1 := hw₁_sum
    have hc₂_le : c₂ ≤ 1 := by
      calc
        c₂ ≤ ∑ j ∈ t₂, w₂ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦ hw₂_nn j hj
        _ = 1 := hw₂_sum
    let d : K := a * c₁ + b * c₂
    have hd_le : d ≤ 1 := by nlinarith
    have hy₁_split : y₁ = c₁ • x + ∑ i ∈ t₁ with z₁ i ≠ x, w₁ i • z₁ i := by
      rw [← hy₁_eq, t₁.centerMass_eq_of_sum_1 z₁ hw₁_sum]
      have hsplit :=
        Finset.sum_filter_add_sum_filter_not t₁ (fun i ↦ z₁ i = x) (fun i ↦ w₁ i • z₁ i)
      rw [← hsplit]
      congr 1
      calc
        ∑ i ∈ t₁ with z₁ i = x, w₁ i • z₁ i = ∑ i ∈ t₁ with z₁ i = x, w₁ i • x :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        _ = c₁ • x := Finset.sum_smul.symm
    have hy₂_split : y₂ = c₂ • x + ∑ j ∈ t₂ with z₂ j ≠ x, w₂ j • z₂ j := by
      rw [← hy₂_eq, t₂.centerMass_eq_of_sum_1 z₂ hw₂_sum]
      have hsplit :=
        Finset.sum_filter_add_sum_filter_not t₂ (fun j ↦ z₂ j = x) (fun j ↦ w₂ j • z₂ j)
      rw [← hsplit]
      congr 1
      calc
        ∑ j ∈ t₂ with z₂ j = x, w₂ j • z₂ j = ∑ j ∈ t₂ with z₂ j = x, w₂ j • x :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        _ = c₂ • x := Finset.sum_smul.symm
    have hd_eq : d = 1 := by
      by_contra hd_ne
      have hd_lt : d < 1 := lt_of_le_of_ne hd_le hd_ne
      have hrem_pos : 0 < 1 - d := sub_pos.mpr hd_lt
      let u₁ := t₁.filter (fun i ↦ z₁ i ≠ x)
      let u₂ := t₂.filter (fun j ↦ z₂ j ≠ x)
      let w : ι₁ ⊕ ι₂ → K := Sum.elim (fun i ↦ (a / (1 - d)) * w₁ i) (fun j ↦ (b / (1 - d)) * w₂ j)
      let z : ι₁ ⊕ ι₂ → (m → K) := Sum.elim z₁ z₂
      have hw_nn : ∀ p ∈ u₁.disjSum u₂, 0 ≤ w p := by
        intro p hp
        rcases Finset.mem_disjSum.mp hp with ⟨i, hi_u, rfl⟩ | ⟨j, hj_u, rfl⟩
        · exact mul_nonneg (div_nonneg ha.le hrem_pos.le) (hw₁_nn i (Finset.mem_filter.mp hi_u).1)
        · exact mul_nonneg (div_nonneg hb.le hrem_pos.le) (hw₂_nn j (Finset.mem_filter.mp hj_u).1)
      have hw_sum1 : ∑ i ∈ u₁, w₁ i = 1 - c₁ := by
        have h := Finset.sum_filter_add_sum_filter_not t₁ (fun i ↦ z₁ i = x) w₁
        rw [hw₁_sum] at h
        linarith
      have hw_sum2 : ∑ j ∈ u₂, w₂ j = 1 - c₂ := by
        have h := Finset.sum_filter_add_sum_filter_not t₂ (fun j ↦ z₂ j = x) w₂
        rw [hw₂_sum] at h
        linarith
      have hw_sum : ∑ p ∈ u₁.disjSum u₂, w p = 1 := by
        rw [Finset.sum_disjSum]
        simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hw_sum1, hw_sum2]
        have hcalc : (a / (1 - d)) * (1 - c₁) + (b / (1 - d)) * (1 - c₂) =
            (a * (1 - c₁) + b * (1 - c₂)) / (1 - d) := by ring
        rw [hcalc]
        have hnum : a * (1 - c₁) + b * (1 - c₂) = 1 - d := by
          dsimp [d]; linear_combination hab
        rw [hnum, div_self hrem_pos.ne']
      have hz_mem : ∀ p ∈ u₁.disjSum u₂, z p ∈ S \ {x} := by
        intro p hp
        rcases Finset.mem_disjSum.mp hp with ⟨i, hi_u, rfl⟩ | ⟨j, hj_u, rfl⟩
        · obtain ⟨hi_t, hi_ne⟩ := Finset.mem_filter.mp hi_u
          exact ⟨hz₁ i hi_t, hi_ne⟩
        · obtain ⟨hj_t, hj_ne⟩ := Finset.mem_filter.mp hj_u
          exact ⟨hz₂ j hj_t, hj_ne⟩
      have hcm_mem : (u₁.disjSum u₂).centerMass w z ∈ convexHull K (S \ {x}) :=
        Finset.centerMass_mem_convexHull _ hw_nn (by rw [hw_sum]; exact zero_lt_one) hz_mem
      have hx_le_cm : x ≤ (u₁.disjSum u₂).centerMass w z := by
        rw [(u₁.disjSum u₂).centerMass_eq_of_sum_1 z hw_sum, Finset.sum_disjSum]
        intro k
        have hmix_k : a * x₁ k + b * x₂ k = x k := congrFun hmix k
        have hle_k : x k ≤ a * y₁ k + b * y₂ k := by
          calc
            x k = a * x₁ k + b * x₂ k := hmix_k.symm
            _ ≤ a * y₁ k + b * y₂ k :=
              add_le_add (mul_le_mul_of_nonneg_left (hx₁y₁ k) ha.le)
                (mul_le_mul_of_nonneg_left (hx₂y₂ k) hb.le)
        have hy₁_k : y₁ k = c₁ * x k + ∑ i ∈ u₁, w₁ i * z₁ i k := by
          have := congrFun hy₁_split k
          simpa [u₁, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
        have hy₂_k : y₂ k = c₂ * x k + ∑ j ∈ u₂, w₂ j * z₂ j k := by
          have := congrFun hy₂_split k
          simpa [u₂, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
        rw [hy₁_k, hy₂_k] at hle_k
        have hmul_le : (1 - d) * x k ≤
            a * (∑ i ∈ u₁, w₁ i * z₁ i k) + b * (∑ j ∈ u₂, w₂ j * z₂ j k) := by
          dsimp [d] at *; linarith
        have hdiv : x k ≤
            (a * (∑ i ∈ u₁, w₁ i * z₁ i k) + b * (∑ j ∈ u₂, w₂ j * z₂ j k)) / (1 - d) :=
          (le_div_iff₀' hrem_pos).mpr hmul_le
        refine hdiv.trans_eq ?_
        simp only [w, z, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl,
          Sum.elim_inr]
        have hs1 : ∑ i ∈ u₁, (a / (1 - d) * w₁ i) * z₁ i k =
            (a / (1 - d)) * ∑ i ∈ u₁, w₁ i * z₁ i k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hs2 : ∑ j ∈ u₂, (b / (1 - d) * w₂ j) * z₂ j k =
            (b / (1 - d)) * ∑ j ∈ u₂, w₂ j * z₂ j k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hs1, hs2]
        ring
      exact hxnot ⟨_, hcm_mem, hx_le_cm⟩
    have hc₁_eq : c₁ = 1 := by nlinarith
    have hc₂_eq : c₂ = 1 := by nlinarith
    have hrem₁ : ∀ i ∈ t₁, z₁ i ≠ x → w₁ i = 0 := by
      intro i hi hne
      have hsum_zero : ∑ i' ∈ t₁ with z₁ i' ≠ x, w₁ i' = 0 := by
        have h := Finset.sum_filter_add_sum_filter_not t₁ (fun i ↦ z₁ i = x) w₁
        change c₁ + ∑ i' ∈ t₁ with z₁ i' ≠ x, w₁ i' = ∑ i' ∈ t₁, w₁ i' at h
        rw [hc₁_eq, hw₁_sum] at h
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ hw₁_nn j (Finset.mem_filter.mp hj).1)).mp
        hsum_zero i (Finset.mem_filter.mpr ⟨hi, hne⟩)
    have hy₁_x : y₁ = x := by
      rw [hy₁_split, hc₁_eq, one_smul]
      have hz0 : ∑ i ∈ t₁ with z₁ i ≠ x, w₁ i • z₁ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hrem₁ i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2, zero_smul]
      rw [hz0, add_zero]
    have hrem₂ : ∀ j ∈ t₂, z₂ j ≠ x → w₂ j = 0 := by
      intro j hj hne
      have hsum_zero : ∑ j' ∈ t₂ with z₂ j' ≠ x, w₂ j' = 0 := by
        have h := Finset.sum_filter_add_sum_filter_not t₂ (fun j ↦ z₂ j = x) w₂
        change c₂ + ∑ j' ∈ t₂ with z₂ j' ≠ x, w₂ j' = ∑ j' ∈ t₂, w₂ j' at h
        rw [hc₂_eq, hw₂_sum] at h
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦
          hw₂_nn j' (Finset.mem_filter.mp hj').1).mp
        hsum_zero j (Finset.mem_filter.mpr ⟨hj, hne⟩)
    have hy₂_x : y₂ = x := by
      rw [hy₂_split, hc₂_eq, one_smul]
      have hz0 : ∑ j ∈ t₂ with z₂ j ≠ x, w₂ j • z₂ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hrem₂ j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2, zero_smul]
      rw [hz0, add_zero]
    rw [hy₁_x] at hx₁y₁
    rw [hy₂_x] at hx₂y₂
    ext k
    have h1k : x₁ k ≤ x k := hx₁y₁ k
    have h2k : x₂ k ≤ x k := hx₂y₂ k
    have hmix_k : a * x₁ k + b * x₂ k = x k := congrFun hmix k
    have hdiff : a * (x k - x₁ k) + b * (x k - x₂ k) = 0 := by
      linear_combination -hmix_k + x k * hab
    have h1_nn : 0 ≤ a * (x k - x₁ k) := mul_nonneg ha.le (sub_nonneg.mpr h1k)
    have h2_nn : 0 ≤ b * (x k - x₂ k) := mul_nonneg hb.le (sub_nonneg.mpr h2k)
    have h1_zero : a * (x k - x₁ k) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1_zero).resolve_left ha.ne')).symm

/-- Removing a point dominated by the remaining hull preserves `freeDisposabilityHull`. -/
theorem freeDisposabilityHull_sdiff_singleton_eq {S : Set (m → K)} {x : m → K}
    (hx : x ∈ freeDisposabilityHull K (S \ {x})) :
    freeDisposabilityHull K (S \ {x}) = freeDisposabilityHull K S := by
  refine Subset.antisymm (freeDisposabilityHull_mono sdiff_subset) ?_
  rw [freeDisposabilityHull_subset_iff]
  intro y hy
  by_cases hyx : y = x
  · subst hyx; exact hx
  · exact mem_freeDisposabilityHull_of_mem ⟨hy, hyx⟩

/-- **Minkowski–Weyl Frame Theorem for Free-Disposability Hulls**: every finite set
`S ⊆ (m → K)` has the same free-disposability hull as its extreme points (frame). -/
theorem freeDisposabilityHull_extremePoints {S : Set (m → K)} (hS : S.Finite) :
    freeDisposabilityHull K (extremePoints K (freeDisposabilityHull K S)) =
      freeDisposabilityHull K S := by
  classical
  let Sfin := hS.toFinset
  have hSfin_eq : (Sfin : Set (m → K)) = S := hS.coe_toFinset
  rw [← hSfin_eq]
  suffices h : ∀ (T : Finset (m → K)),
      freeDisposabilityHull K
          (extremePoints K (freeDisposabilityHull K (T : Set (m → K)))) =
        freeDisposabilityHull K (T : Set (m → K)) from h Sfin
  intro T
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hall : ∀ x ∈ (T : Set (m → K)),
        x ∉ freeDisposabilityHull K ((T : Set (m → K)) \ {x})
    · have heq : extremePoints K (freeDisposabilityHull K (T : Set (m → K))) =
          (T : Set (m → K)) := by
        ext x
        rw [mem_extremePoints_freeDisposabilityHull_iff]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hall x hx⟩⟩
      rw [heq]
    · push Not at hall
      obtain ⟨x, hxT, hxdom⟩ := hall
      have hTx : ((T.erase x : Finset (m → K)) : Set (m → K)) = (T : Set (m → K)) \ {x} := by
        ext y; simp [and_comm]
      have hhull : freeDisposabilityHull K ((T.erase x : Finset (m → K)) : Set (m → K)) =
          freeDisposabilityHull K (T : Set (m → K)) := by
        rw [hTx]
        exact freeDisposabilityHull_sdiff_singleton_eq hxdom
      have hlt : (T.erase x).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hxT
      have hrec := ih (T.erase x).card hlt (T.erase x) rfl
      rw [hhull] at hrec
      exact hrec

/-- **Minimality of the Frame**: any generating set `T` with
`freeDisposabilityHull K T = freeDisposabilityHull K S` must contain every extreme point of
`freeDisposabilityHull K S`. -/
theorem extremePoints_subset_of_freeDisposabilityHull_eq {S T : Set (m → K)}
    (hEq : freeDisposabilityHull K T = freeDisposabilityHull K S) :
    extremePoints K (freeDisposabilityHull K S) ⊆ T := by
  rw [← hEq]
  exact extremePoints_freeDisposabilityHull_subset T

/-- Any extreme point of `freeDisposabilityHull K S` that belongs to a subset `T ⊆ S` is also
an extreme point of the partial hull `freeDisposabilityHull K T`. -/
theorem extremePoints_freeDisposabilityHull_subset_of_subset {S T : Set (m → K)}
    (hTS : T ⊆ S) {x : m → K}
    (hxT : x ∈ T) (hxS : x ∈ extremePoints K (freeDisposabilityHull K S)) :
    x ∈ extremePoints K (freeDisposabilityHull K T) := by
  rw [mem_extremePoints_freeDisposabilityHull_iff] at hxS ⊢
  refine ⟨hxT, fun hdom ↦ hxS.2 ?_⟩
  exact freeDisposabilityHull_mono (Set.sdiff_subset_sdiff_left hTS) hdom

end LinearOrderedFieldFrame

section FrameFrontier

variable {m : Type*} [Nonempty m]

/-- Over `ℝ` with nonempty coordinate space `m`, every extreme point of a finitely
generated free-disposability hull lies on the topological frontier. -/
theorem extremePoints_freeDisposabilityHull_subset_frontier
    {S : Set (m → ℝ)} (_hS : S.Finite) :
    extremePoints ℝ (freeDisposabilityHull ℝ S) ⊆
      frontier (freeDisposabilityHull ℝ S) := by
  intro x hx
  have hx_mem : x ∈ freeDisposabilityHull ℝ S := hx.1
  have hx_cl : x ∈ closure (freeDisposabilityHull ℝ S) := subset_closure hx_mem
  refine ⟨hx_cl, fun hx_int ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds] at hx_int
  let e : m → ℝ := fun _ ↦ 1
  have hlim : Filter.Tendsto (fun t : ℝ ↦ x + t • e) (nhds 0) (nhds x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.continuousAt.tendsto (x := (0 : ℝ))
  have hev : ∀ᶠ t in nhds (0 : ℝ), x + t • e ∈ freeDisposabilityHull ℝ S :=
    hlim.eventually hx_int
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hplus : x + t • e ∈ freeDisposabilityHull ℝ S := hδ ht_lt
  have hminus : x - t • e ∈ freeDisposabilityHull ℝ S :=
    mem_freeDisposabilityHull_of_le hx_mem fun k ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e, mul_one]
      linarith
  have hseg : x ∈ openSegment ℝ (x + t • e) (x - t • e) := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq : x + t • e = x := hx.2 hplus hminus hseg
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hk₀ := congrFun heq k₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one, add_eq_left] at hk₀
  exact ht_pos.ne' hk₀

end FrameFrontier

/-! ### 4. Lexicographic Extreme-Point Preservation -/

section LexicographicFrame

variable {K m : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [LinearOrder m] [WellFoundedLT m]

/-- **Lexicographic Extreme-Point Preservation**: if `x ∈ S` maximizes `w ⬝ᵥ ·` over a finite
set `S ⊆ (m → K)` for some `0 ≤ w`, and is lexicographically maximal among all maximizers of
`w ⬝ᵥ ·` in `S`, then `x` is an extreme point of `freeDisposabilityHull K S`. -/
theorem lexMax_mem_extremePoints_freeDisposabilityHull [Fintype m] {S : Set (m → K)}
    (_hS : S.Finite) {w : m → K} (hw : 0 ≤ w) {x : m → K} (hxS : x ∈ S)
    (hmax : ∀ y ∈ S, w ⬝ᵥ y ≤ w ⬝ᵥ x)
    (hlex : ∀ y ∈ S, w ⬝ᵥ y = w ⬝ᵥ x → toLex y ≤ toLex x) :
    x ∈ extremePoints K (freeDisposabilityHull K S) := by
  rw [mem_extremePoints_freeDisposabilityHull_iff]
  refine ⟨hxS, fun hdom ↦ ?_⟩
  obtain ⟨u, hu, hxu⟩ := mem_freeDisposabilityHull_iff.mp hdom
  rw [_root_.convexHull_eq] at hu
  obtain ⟨ι, t, α, z, hα_nn, hα_sum, hz, hu_eq⟩ := hu
  let M : K := w ⬝ᵥ x
  have hdot_le : M ≤ w ⬝ᵥ u := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hxu k) (hw k)
  have hdot_u : w ⬝ᵥ u = ∑ i ∈ t, α i * (w ⬝ᵥ z i) := by
    rw [← hu_eq, t.centerMass_eq_of_sum_1 z hα_sum]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hmax_each : ∀ i ∈ t, α i ≠ 0 → w ⬝ᵥ z i = M := by
    intro i hi hαi
    have hle_i : w ⬝ᵥ z i ≤ M := hmax (z i) (hz i hi).1
    by_contra hne
    have hlt_i : w ⬝ᵥ z i < M := lt_of_le_of_ne hle_i hne
    have hpos_i : 0 < α i := (hα_nn i hi).lt_of_ne' hαi
    have hstrict : α i * (w ⬝ᵥ z i) < α i * M := mul_lt_mul_of_pos_left hlt_i hpos_i
    have hsum_lt : ∑ j ∈ t, α j * (w ⬝ᵥ z j) < ∑ j ∈ t, α j * M :=
      Finset.sum_lt_sum (fun j hj ↦
          mul_le_mul_of_nonneg_left (hmax (z j) (hz j hj).1) (hα_nn j hj))
        ⟨i, hi, hstrict⟩
    rw [← Finset.sum_mul, hα_sum, one_mul] at hsum_lt
    linarith [hdot_le, hdot_u]
  have hcoord_eq : ∀ k : m, ∀ i ∈ t, α i ≠ 0 → z i k = x k := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro i hi hαi
      have hlex_all : ∀ j ∈ t, α j ≠ 0 → z j k ≤ x k := fun j hj hαj ↦ by
        have hle_lex := hlex (z j) (hz j hj).1 (hmax_each j hj hαj)
        exact Pi.apply_le_of_toLex hle_lex fun k' hk' ↦ ih k' hk' j hj hαj
      have hle_k : x k ≤ ∑ j ∈ t, α j * z j k := by
        have hxk := hxu k
        rw [← hu_eq, t.centerMass_eq_of_sum_1 z hα_sum, Finset.sum_apply] at hxk
        simpa only [Pi.smul_apply, smul_eq_mul] using hxk
      have hsum_le_k : ∑ j ∈ t, α j * z j k ≤ ∑ j ∈ t, α j * x k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        by_cases hαj : α j = 0
        · simp [hαj]
        · exact mul_le_mul_of_nonneg_left (hlex_all j hj hαj) (hα_nn j hj)
      have hsum_eq_k : ∑ j ∈ t, α j * (x k - z j k) = 0 := by
        have h1 : ∑ j ∈ t, α j * x k = x k := by rw [← Finset.sum_mul, hα_sum, one_mul]
        have hdiff : ∑ j ∈ t, α j * (x k - z j k) =
            (∑ j ∈ t, α j * x k) - ∑ j ∈ t, α j * z j k := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      have hterm0 : α i * (x k - z i k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ by
          by_cases hαj : α j = 0
          · simp [hαj]
          · exact mul_nonneg (hα_nn j hj) (sub_nonneg.mpr (hlex_all j hj hαj))).mp
            hsum_eq_k i hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hαi)).symm
  have hne_zero : ∃ i ∈ t, α i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i ∈ t, α i = 0 := Finset.sum_eq_zero hnone
    linarith [hα_sum]
  obtain ⟨i₀, hi₀, hαi₀⟩ := hne_zero
  have hzx : z i₀ = x := funext fun k ↦ hcoord_eq k i₀ hi₀ hαi₀
  exact (hz i₀ hi₀).2 hzx

/-- **Coordinatewise Lexicographic Extreme-Point Lemma**: if `x ∈ S` maximizes coordinate `k₀` over
a finite set `S ⊆ (m → K)` and is lexicographically maximal among all `k₀`-maximizers in `S`,
then `x` is an extreme point of `freeDisposabilityHull K S`. -/
theorem coordLexMax_mem_extremePoints_freeDisposabilityHull [Finite m] {S : Set (m → K)}
    (hS : S.Finite) (k₀ : m) {x : m → K} (hxS : x ∈ S)
    (hmax : ∀ y ∈ S, y k₀ ≤ x k₀)
    (hlex : ∀ y ∈ S, y k₀ = x k₀ → toLex y ≤ toLex x) :
    x ∈ extremePoints K (freeDisposabilityHull K S) := by
  classical
  let _ := Fintype.ofFinite m
  let w : m → K := Pi.single k₀ 1
  have hw : 0 ≤ w := fun k ↦ by
    by_cases hk : k = k₀ <;> simp [w, hk]
  have hdot (v : m → K) : w ⬝ᵥ v = v k₀ := by
    simp [w, dotProduct, Pi.single_apply]
  exact lexMax_mem_extremePoints_freeDisposabilityHull hS hw hxS
    (fun y hy ↦ by simpa [hdot] using hmax y hy)
    (fun y hy heq ↦ hlex y hy (by simpa [hdot] using heq))

end LexicographicFrame

/-! ### 5. Non-Degenerate Planar Benchmark Witnesses -/

section PlanarWitness

/-- Non-degenerate 4-point planar set separating extreme, weakly efficient boundary, and interior
points of `freeDisposabilityHull ℝ`. -/
@[expose]
def planarFrameExample : Set (Fin 2 → ℝ) :=
  { ![2, 1], ![1, 2], ![0.5, 2], ![1, 1] }

lemma planarFrameExample_finite : planarFrameExample.Finite :=
  ((Set.finite_singleton _).insert _).insert _ |>.insert _

/-- The point `![2, 1]` is an extreme point of `freeDisposabilityHull ℝ planarFrameExample`. -/
theorem mem_extremePoints_planarFrameExample :
    ![(2 : ℝ), 1] ∈ extremePoints ℝ (freeDisposabilityHull ℝ planarFrameExample) := by
  rw [mem_extremePoints_freeDisposabilityHull_iff]
  refine ⟨Or.inl rfl, fun h ↦ ?_⟩
  obtain ⟨y, hy, hle⟩ := mem_freeDisposabilityHull_iff.mp h
  have hconv : convexHull ℝ (planarFrameExample \ {![2, 1]}) ⊆ {u : Fin 2 → ℝ | u 0 ≤ 1} := by
    refine convexHull_min ?_
      ((convex_Iic (1 : ℝ)).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))
    rintro z ⟨rfl | rfl | rfl | rfl, hz⟩
    · exact (hz rfl).elim
    · simp [Matrix.cons_val_zero]
    · norm_num [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_zero]
  have hy0 : y 0 ≤ 1 := hconv hy
  have h20 : (2 : ℝ) ≤ y 0 := by simpa using hle 0
  linarith

/-- The dominated point `![0.5, 2]` lies on the topological frontier of
`freeDisposabilityHull ℝ planarFrameExample`, yet is not an extreme point. -/
theorem dominated_mem_frontier_notMem_extremePoints_planarFrameExample :
    ![(0.5 : ℝ), 2] ∈ frontier (freeDisposabilityHull ℝ planarFrameExample) ∧
      ![(0.5 : ℝ), 2] ∉ extremePoints ℝ (freeDisposabilityHull ℝ planarFrameExample) := by
  refine ⟨⟨subset_closure (mem_freeDisposabilityHull_of_mem (Or.inr (Or.inr (Or.inl rfl)))),
      fun hint ↦ ?_⟩, fun hext ↦ ?_⟩
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    let z : Fin 2 → ℝ := ![0.5, 2 + ε / 2]
    have hz_ball : z ∈ Metric.ball ![0.5, 2] ε := by
      rw [Metric.mem_ball]
      refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun i ↦ ?_) (half_lt_self hε)
      fin_cases i
      · rw [show z ⟨0, by decide⟩ = 0.5 from rfl,
          show (![(0.5 : ℝ), 2] : Fin 2 → ℝ) ⟨0, by decide⟩ = 0.5 from rfl, dist_self]
        exact (half_pos hε).le
      · rw [show z ⟨1, by decide⟩ = 2 + ε / 2 from rfl,
          show (![(0.5 : ℝ), 2] : Fin 2 → ℝ) ⟨1, by decide⟩ = 2 from rfl,
          Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    obtain ⟨y, hy, hle⟩ := mem_freeDisposabilityHull_iff.mp (hball hz_ball)
    have hconv : convexHull ℝ planarFrameExample ⊆ {u : Fin 2 → ℝ | u 1 ≤ 2} := by
      refine convexHull_min ?_
        ((convex_Iic (2 : ℝ)).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
      rintro w (rfl | rfl | rfl | rfl) <;> norm_num
    have hy1 : y 1 ≤ 2 := hconv hy
    have hz1 : 2 + ε / 2 ≤ y 1 := by simpa [z] using hle 1
    linarith
  · rw [mem_extremePoints_freeDisposabilityHull_iff] at hext
    apply hext.2
    refine mem_freeDisposabilityHull_of_le
      (mem_freeDisposabilityHull_of_mem ⟨Or.inr (Or.inl rfl), fun h ↦ by
        have := congrFun h 0; norm_num at this⟩) fun i ↦ ?_
    fin_cases i <;> norm_num

/-- The point `![1, 1]` lies in the topological interior of
`freeDisposabilityHull ℝ planarFrameExample`. -/
theorem strictDominated_mem_interior_planarFrameExample :
    ![(1 : ℝ), 1] ∈ interior (freeDisposabilityHull ℝ planarFrameExample) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨0.25, by norm_num, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball] at hz
  have hz0 : z 0 < 1.5 := by
    have := (dist_le_pi_dist z ![1, 1] 0).trans_lt hz
    rw [Real.dist_eq, abs_lt] at this
    simp only [Matrix.cons_val_zero] at this
    linarith
  have hz1 : z 1 < 1.5 := by
    have := (dist_le_pi_dist z ![1, 1] 1).trans_lt hz
    rw [Real.dist_eq, abs_lt] at this
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  let mid : Fin 2 → ℝ := (2 : ℝ)⁻¹ • ![2, 1] + (2 : ℝ)⁻¹ • ![1, 2]
  have hmid : mid ∈ convexHull ℝ planarFrameExample :=
    (convex_convexHull ℝ planarFrameExample)
      (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨mid, hmid, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [mid] <;> linarith

end PlanarWitness

end PaperLib.Convex
