module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Discrete Basins, Generalized-Quadrant Orderings, and Monotone Box Convergence

This module develops discrete basins of attraction, absorbing sets, generalized-quadrant (orthant)
partial orderings on finite-dimensional Euclidean coordinate spaces `Fin n → ℝ`, planar cooperative
and competitive specializations on `ℝ × ℝ`, and global monotone box convergence:

1. **Discrete basins of attraction and absorbing sets**: `PaperLib.Dynamics.discreteBasin W z`,
   iterate invariance, uniqueness of basin limits in Hausdorff spaces, and relative absorbing sets
   `PaperLib.Dynamics.IsAbsorbingSetOn W S A` with fixed-point containment and basin reduction
   equivalences.
2. **Generalized-quadrant cones, partial orders, and order intervals**: sign scalars
   `PaperLib.Dynamics.orthantSign`, closed convex orthant cones `PaperLib.Dynamics.orthantCone σ`
   and their open interiors, induced orders (`PaperLib.Dynamics.OrthantLE`,
   `PaperLib.Dynamics.OrthantLT`, `PaperLib.Dynamics.OrthantStrongLT`), compact convex order
   intervals `PaperLib.Dynamics.orthantInterval σ z₁ z₂`, the coordinatewise affine homeomorphism
   `PaperLib.Dynamics.orthantCubeHomeomorph`, and monotonicity predicates
   (`PaperLib.Dynamics.IsOrthantMonotoneOn`, `PaperLib.Dynamics.IsStrictlyOrthantMonotoneOn`,
   `PaperLib.Dynamics.IsStronglyOrthantMonotoneOn`).
3. **Planar North-East and South-East orderings**: `PaperLib.Dynamics.NorthEastLE`,
   `PaperLib.Dynamics.SouthEastLE`, `PaperLib.Dynamics.northEastInterval`,
   `PaperLib.Dynamics.southEastInterval`, `PaperLib.Dynamics.IsCooperativeOn`,
   `PaperLib.Dynamics.IsStronglyCooperativeOn`, `PaperLib.Dynamics.IsCompetitiveOn`, and the
   coordinate homeomorphism `PaperLib.Dynamics.planarVecEquiv : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ`.
4. **Monotone box global convergence and hypothesis sharpness**: global existence, uniqueness, and
   attractivity of fixed points on compact boxes under coordinatewise monotonicity and at-most-one
   fixed point (`PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`,
   `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`,
   `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box`), plus planar
   sharpness counterexamples on the unit square.

## Main definitions

- `PaperLib.Dynamics.discreteBasin`, `PaperLib.Dynamics.IsAbsorbingSetOn`: discrete basins of
  attraction and relative absorbing sets for discrete-time self-maps.
- `PaperLib.Dynamics.orthantSign`, `PaperLib.Dynamics.orthantCone`, `PaperLib.Dynamics.OrthantLE`,
  `PaperLib.Dynamics.OrthantLT`, `PaperLib.Dynamics.OrthantStrongLT`,
  `PaperLib.Dynamics.orthantInterval`: generalized-quadrant cones, partial orderings, strong
  orderings, and compact convex order intervals on `Fin n → ℝ`.
- `PaperLib.Dynamics.orthantCubeHomeomorph`: affine homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)`
  identifying `Set.Icc 0 1` and its open cube interior with `orthantInterval σ z₁ z₂` and its
  interior when `OrthantStrongLT σ z₁ z₂`.
- `PaperLib.Dynamics.IsOrthantMonotoneOn`, `PaperLib.Dynamics.IsStrictlyOrthantMonotoneOn`,
  `PaperLib.Dynamics.IsStronglyOrthantMonotoneOn`: generalized-quadrant monotonicity predicates on
  subsets of `Fin n → ℝ`.
- `PaperLib.Dynamics.NorthEastLE`, `PaperLib.Dynamics.SouthEastLE`,
  `PaperLib.Dynamics.northEastInterval`, `PaperLib.Dynamics.southEastInterval`,
  `PaperLib.Dynamics.IsCooperativeOn`, `PaperLib.Dynamics.IsStronglyCooperativeOn`,
  `PaperLib.Dynamics.IsCompetitiveOn`, `PaperLib.Dynamics.planarVecEquiv`: planar cooperative and
  competitive orders, intervals, map predicates, and coordinate equivalence with `Fin 2 → ℝ`.

## Main results

- `PaperLib.Dynamics.orthantCubeHomeomorph_image_Icc`,
  `PaperLib.Dynamics.orthantCubeHomeomorph_image_openCube`: affine identification of orthant order
  intervals and their interiors with the unit cube and open unit cube.
- `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`,
  `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`,
  `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box`: global convergence
  of iterates on compact boxes under coordinatewise monotonicity and at-most-one fixed point.
- `PaperLib.Dynamics.exists_isCooperativeOn_unitSquare_two_fixedPts_not_same_limit`,
  `PaperLib.Dynamics.exists_continuousOn_unitSquare_unique_fixedPt_not_convergent`: sharpness
  witnesses on the planar unit square.

## References

- Saber Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005.
  DOI: `10.1007/0-387-27602-5`.
- Hal L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs, vol. 41, American Mathematical
  Society, 1995 (reprinted 2008). DOI: `10.1090/surv/041`.
- E. Norman Dancer and Peter Hess, *Stability of fixed points for order-preserving discrete-time
  dynamical systems*, Journal für die reine und angewandte Mathematik 419 (1991), 125–139.
  DOI: `10.1515/crll.1991.419.125`.
* Z.S. Boxonov, *Global Dynamics of a Discrete Mosquito Model with Allee Effect*,
  arXiv:2407.01969 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Discrete Basins of Attraction and Absorbing Sets -/

section DiscreteBasin

variable {X : Type*} [TopologicalSpace X]

/-- The discrete basin of attraction of `z : X` under a self-map `W : X → X`, consisting of all
initial points `x : X` whose forward iterate sequence `k ↦ W^[k] x` converges to `z`. -/
@[expose] def discreteBasin (W : X → X) (z : X) : Set X :=
  {x : X | Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds z)}

/-- Explicit set-builder formula for `PaperLib.Dynamics.discreteBasin`. -/
theorem discreteBasin_def (W : X → X) (z : X) :
    discreteBasin W z = {x : X | Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds z)} := rfl

/-- Membership in `PaperLib.Dynamics.discreteBasin W z` is convergence of forward iterates to
`z`. -/
@[simp, grind =] theorem mem_discreteBasin_iff {W : X → X} {z x : X} :
    x ∈ discreteBasin W z ↔ Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds z) := Iff.rfl

/-- Every fixed point `z` of `W` belongs to its own discrete basin of attraction. -/
theorem mem_discreteBasin_of_isFixedPt {W : X → X} {z : X} (hz : Function.IsFixedPt W z) :
    z ∈ discreteBasin W z := by
  have heq : (fun k ↦ W^[k] z) = fun _ ↦ z := funext fun k ↦ (hz.iterate k).eq
  rw [mem_discreteBasin_iff, heq]
  exact tendsto_const_nhds

/-- For every `m : ℕ`, the `m`-th iterate `W^[m] x` lies in `discreteBasin W z` if and only if `x`
lies in `discreteBasin W z`. -/
theorem iterate_mem_discreteBasin_iff {W : X → X} {z x : X} (m : ℕ) :
    W^[m] x ∈ discreteBasin W z ↔ x ∈ discreteBasin W z := by
  simp only [mem_discreteBasin_iff, ← Function.iterate_add_apply]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun k ↦ W^[k] x) m

/-- Applying `W` once preserves and reflects membership in `discreteBasin W z`. -/
theorem apply_mem_discreteBasin_iff {W : X → X} {z x : X} :
    W x ∈ discreteBasin W z ↔ x ∈ discreteBasin W z := by
  simpa using iterate_mem_discreteBasin_iff (W := W) (z := z) (x := x) 1

/-- The discrete basin of attraction `discreteBasin W z` is forward invariant under `W`. -/
theorem mapsTo_discreteBasin (W : X → X) (z : X) :
    Set.MapsTo W (discreteBasin W z) (discreteBasin W z) :=
  fun x hx ↦ (apply_mem_discreteBasin_iff (x := x)).mpr hx

/-- In a Hausdorff space, discrete basins of attraction of distinct points are disjoint: if `x`
belongs to both `discreteBasin W z₁` and `discreteBasin W z₂`, then `z₁ = z₂`. -/
theorem eq_of_mem_discreteBasin [T2Space X] {W : X → X} {x z₁ z₂ : X}
    (h₁ : x ∈ discreteBasin W z₁) (h₂ : x ∈ discreteBasin W z₂) : z₁ = z₂ :=
  tendsto_nhds_unique h₁ h₂

end DiscreteBasin

section AbsorbingSet

/-- A subset `A : Set X` is an absorbing set for `W : X → X` relative to a domain `S : Set X` if
`W` maps `A` into `A` and every orbit starting in `S` enters `A` at some finite time `k₀` and
remains in `A` for all `k ≥ k₀`. -/
@[expose] def IsAbsorbingSetOn {X : Type*} (W : X → X) (S A : Set X) : Prop :=
  Set.MapsTo W A A ∧ ∀ x ∈ S, ∃ k₀ : ℕ, ∀ k ≥ k₀, W^[k] x ∈ A

/-- Explicit conjunction formula for `PaperLib.Dynamics.IsAbsorbingSetOn`. -/
theorem isAbsorbingSetOn_def {X : Type*} (W : X → X) (S A : Set X) :
    IsAbsorbingSetOn W S A = (Set.MapsTo W A A ∧ ∀ x ∈ S, ∃ k₀ : ℕ, ∀ k ≥ k₀, W^[k] x ∈ A) := rfl

/-- Characterization of `PaperLib.Dynamics.IsAbsorbingSetOn` by forward invariance and eventual
orbit entry. -/
@[grind =] theorem isAbsorbingSetOn_iff {X : Type*} {W : X → X} {S A : Set X} :
    IsAbsorbingSetOn W S A ↔ Set.MapsTo W A A ∧ ∀ x ∈ S, ∃ k₀ : ℕ, ∀ k ≥ k₀, W^[k] x ∈ A :=
  Iff.rfl

/-- An absorbing set `A` relative to `S` is forward invariant under `W`. -/
theorem IsAbsorbingSetOn.mapsTo {X : Type*} {W : X → X} {S A : Set X}
    (h : IsAbsorbingSetOn W S A) : Set.MapsTo W A A := h.1

/-- Every point `x ∈ S` eventually enters `A` along its forward orbit under `W`. -/
theorem IsAbsorbingSetOn.eventually_mem {X : Type*} {W : X → X} {S A : Set X}
    (h : IsAbsorbingSetOn W S A) {x : X} (hx : x ∈ S) :
    ∀ᶠ k in Filter.atTop, W^[k] x ∈ A :=
  Filter.eventually_atTop.mpr (h.2 x hx)

/-- Every fixed point of `W` lying in `S` must belong to any absorbing set `A` for `W` relative to
`S`. -/
theorem IsAbsorbingSetOn.mem_of_isFixedPt {X : Type*} {W : X → X} {S A : Set X}
    (h : IsAbsorbingSetOn W S A) {x : X} (hx : x ∈ S) (hfix : Function.IsFixedPt W x) :
    x ∈ A := by
  obtain ⟨k₀, hk₀⟩ := h.2 x hx
  have hmem : W^[k₀] x ∈ A := hk₀ k₀ le_rfl
  rwa [hfix.iterate k₀] at hmem

/-- If `A` is an absorbing set for `W` relative to `S` and `A` is contained in `discreteBasin W z`,
then `S` is contained in `discreteBasin W z`. -/
theorem IsAbsorbingSetOn.subset_discreteBasin_of_subset {X : Type*} [TopologicalSpace X]
    {W : X → X} {S A : Set X} {z : X} (h : IsAbsorbingSetOn W S A)
    (hA : A ⊆ discreteBasin W z) : S ⊆ discreteBasin W z := by
  intro x hx
  obtain ⟨k₀, hk₀⟩ := h.2 x hx
  exact (iterate_mem_discreteBasin_iff k₀).mp (hA (hk₀ k₀ le_rfl))

/-- If `A` is an absorbing set for `W` relative to `S`, then `S` lies in `discreteBasin W z` if and
only if the absorbed forward-orbit trace `A ∩ ⋃ k, W^[k] '' S` lies in `discreteBasin W z`. -/
theorem IsAbsorbingSetOn.subset_discreteBasin_iff {X : Type*} [TopologicalSpace X]
    {W : X → X} {S A : Set X} {z : X} (h : IsAbsorbingSetOn W S A) :
    S ⊆ discreteBasin W z ↔ A ∩ (⋃ k : ℕ, W^[k] '' S) ⊆ discreteBasin W z := by
  constructor
  · rintro hS y ⟨-, hmem⟩
    rcases Set.mem_iUnion.mp hmem with ⟨k, x, hxS, rfl⟩
    exact (iterate_mem_discreteBasin_iff k).mpr (hS hxS)
  · intro hsub x hxS
    obtain ⟨k₀, hk₀⟩ := h.2 x hxS
    refine (iterate_mem_discreteBasin_iff k₀).mp (hsub ⟨hk₀ k₀ le_rfl, ?_⟩)
    exact Set.mem_iUnion.mpr ⟨k₀, x, hxS, rfl⟩

end AbsorbingSet

/-! ### 2. Generalized-Quadrant Cones, Partial Orders, and Order Intervals on `Fin n → ℝ` -/

section OrthantOrder

/-- Real sign `+1` or `-1` associated with a Boolean coordinate orientation (`true ↦ 1`,
`false ↦ -1`). -/
@[expose] def orthantSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem orthantSign_def (b : Bool) : orthantSign b = if b then 1 else -1 := rfl

@[simp, grind =] theorem orthantSign_true : orthantSign true = 1 := rfl

@[simp, grind =] theorem orthantSign_false : orthantSign false = -1 := rfl

@[simp] theorem abs_orthantSign (b : Bool) : |orthantSign b| = 1 := by cases b <;> simp

@[simp] theorem orthantSign_mul_self (b : Bool) : orthantSign b * orthantSign b = 1 := by
  cases b <;> norm_num

@[simp] theorem orthantSign_ne_zero (b : Bool) : orthantSign b ≠ 0 := by cases b <;> norm_num

/-- The generalized-quadrant (orthant) cone in `Fin n → ℝ` determined by a sign orientation
`σ : Fin n → Bool`, consisting of vectors `z` with `0 ≤ orthantSign (σ i) * z i` for all `i`. -/
@[expose] def orthantCone {n : ℕ} (σ : Fin n → Bool) : Set (Fin n → ℝ) :=
  {z | ∀ i, 0 ≤ orthantSign (σ i) * z i}

theorem orthantCone_def {n : ℕ} (σ : Fin n → Bool) :
    orthantCone σ = {z | ∀ i, 0 ≤ orthantSign (σ i) * z i} := rfl

@[grind =] theorem mem_orthantCone_iff {n : ℕ} {σ : Fin n → Bool} {z : Fin n → ℝ} :
    z ∈ orthantCone σ ↔ ∀ i, 0 ≤ orthantSign (σ i) * z i := Iff.rfl

private lemma orthantCone_eq_pi {n : ℕ} (σ : Fin n → Bool) :
    orthantCone σ = Set.univ.pi (fun i ↦ if σ i then Set.Ici (0 : ℝ) else Set.Iic (0 : ℝ)) := by
  ext z
  simp only [mem_orthantCone_iff, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- The zero vector belongs to every orthant cone `orthantCone σ`. -/
theorem zero_mem_orthantCone {n : ℕ} (σ : Fin n → Bool) :
    (0 : Fin n → ℝ) ∈ orthantCone σ := by simp [mem_orthantCone_iff]

/-- Every orthant cone `orthantCone σ` is closed under vector addition. -/
theorem add_mem_orthantCone {n : ℕ} {σ : Fin n → Bool} {x y : Fin n → ℝ}
    (hx : x ∈ orthantCone σ) (hy : y ∈ orthantCone σ) : x + y ∈ orthantCone σ := by
  intro i
  simp only [Pi.add_apply, mul_add]
  exact add_nonneg (hx i) (hy i)

/-- Every orthant cone `orthantCone σ` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_orthantCone {n : ℕ} {σ : Fin n → Bool} {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ}
    (hx : x ∈ orthantCone σ) : c • x ∈ orthantCone σ := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_nonneg hc (hx i)

/-- Every orthant cone `orthantCone σ` is a closed subset of `Fin n → ℝ`. -/
theorem isClosed_orthantCone {n : ℕ} (σ : Fin n → Bool) : IsClosed (orthantCone σ) := by
  rw [orthantCone_eq_pi]
  refine isClosed_set_pi fun i _ ↦ ?_
  cases σ i
  · exact isClosed_Iic
  · exact isClosed_Ici

/-- Every orthant cone `orthantCone σ` is a convex subset of `Fin n → ℝ`. -/
theorem convex_orthantCone {n : ℕ} (σ : Fin n → Bool) : Convex ℝ (orthantCone σ) := by
  rw [orthantCone_eq_pi]
  refine convex_pi fun i _ ↦ ?_
  cases σ i
  · exact convex_Iic 0
  · exact convex_Ici 0

/-- The topological interior of `orthantCone σ` consists of vectors `z` whose signed coordinates
`orthantSign (σ i) * z i` are strictly positive for every `i`. -/
theorem interior_orthantCone_eq {n : ℕ} (σ : Fin n → Bool) :
    interior (orthantCone σ) = {z | ∀ i, 0 < orthantSign (σ i) * z i} := by
  rw [orthantCone_eq_pi, interior_pi_set Set.finite_univ]
  ext z
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- The partial order on `Fin n → ℝ` induced by the orthant cone `orthantCone σ`: `z₁` precedes
`z₂` when `z₂ - z₁ ∈ orthantCone σ`. -/
@[expose] def OrthantLE {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Prop :=
  z₂ - z₁ ∈ orthantCone σ

theorem orthantLE_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    OrthantLE σ z₁ z₂ = (z₂ - z₁ ∈ orthantCone σ) := rfl

/-- Coordinatewise signed-inequality characterization of `PaperLib.Dynamics.OrthantLE`. -/
@[grind =] theorem orthantLE_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantLE σ z₁ z₂ ↔ ∀ i, orthantSign (σ i) * z₁ i ≤ orthantSign (σ i) * z₂ i := by
  simp only [orthantLE_def, mem_orthantCone_iff, Pi.sub_apply, mul_sub, sub_nonneg]

/-- Coordinatewise branch-by-orientation characterization of `PaperLib.Dynamics.OrthantLE`. -/
theorem orthantLE_iff_ite {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantLE σ z₁ z₂ ↔ ∀ i, if σ i then z₁ i ≤ z₂ i else z₂ i ≤ z₁ i := by
  rw [orthantLE_iff]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- Reflexivity of the generalized-quadrant partial order `PaperLib.Dynamics.OrthantLE`. -/
@[refl] theorem orthantLE_refl {n : ℕ} (σ : Fin n → Bool) (z : Fin n → ℝ) :
    OrthantLE σ z z := by simp [orthantLE_iff]

/-- Transitivity of the generalized-quadrant partial order `PaperLib.Dynamics.OrthantLE`. -/
theorem OrthantLE.trans {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ z₃ : Fin n → ℝ}
    (h₁₂ : OrthantLE σ z₁ z₂) (h₂₃ : OrthantLE σ z₂ z₃) : OrthantLE σ z₁ z₃ := by
  rw [orthantLE_iff] at h₁₂ h₂₃ ⊢
  exact fun i ↦ (h₁₂ i).trans (h₂₃ i)

/-- Antisymmetry of the generalized-quadrant partial order `PaperLib.Dynamics.OrthantLE`. -/
theorem OrthantLE.antisymm {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h₁₂ : OrthantLE σ z₁ z₂) (h₂₁ : OrthantLE σ z₂ z₁) : z₁ = z₂ := by
  rw [orthantLE_iff] at h₁₂ h₂₁
  ext i
  exact mul_left_cancel₀ (orthantSign_ne_zero (σ i)) (le_antisymm (h₁₂ i) (h₂₁ i))

/-- For the all-`true` orientation, `PaperLib.Dynamics.OrthantLE` coincides with the standard
coordinatewise order `≤` on `Fin n → ℝ`. -/
theorem orthantLE_true_iff {n : ℕ} {z₁ z₂ : Fin n → ℝ} :
    OrthantLE (fun _ ↦ true) z₁ z₂ ↔ z₁ ≤ z₂ := by
  simp [orthantLE_iff, Pi.le_def]

/-- The strict generalized-quadrant partial order on `Fin n → ℝ`: `OrthantLE σ z₁ z₂` together with
`z₁ ≠ z₂`. -/
@[expose] def OrthantLT {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Prop :=
  OrthantLE σ z₁ z₂ ∧ z₁ ≠ z₂

theorem orthantLT_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    OrthantLT σ z₁ z₂ = (OrthantLE σ z₁ z₂ ∧ z₁ ≠ z₂) := rfl

@[simp, grind =] theorem orthantLT_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantLT σ z₁ z₂ ↔ OrthantLE σ z₁ z₂ ∧ z₁ ≠ z₂ := Iff.rfl

/-- Extract the weak orthant inequality from `PaperLib.Dynamics.OrthantLT`. -/
theorem OrthantLT.orthantLE {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantLT σ z₁ z₂) : OrthantLE σ z₁ z₂ := h.1

/-- Extract `z₁ ≠ z₂` from `PaperLib.Dynamics.OrthantLT`. -/
theorem OrthantLT.ne {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantLT σ z₁ z₂) : z₁ ≠ z₂ := h.2

/-- The strong generalized-quadrant order on `Fin n → ℝ`, requiring `z₂ - z₁` to lie in the
topological interior of `orthantCone σ`. -/
@[expose] def OrthantStrongLT {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Prop :=
  z₂ - z₁ ∈ interior (orthantCone σ)

theorem orthantStrongLT_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    OrthantStrongLT σ z₁ z₂ = (z₂ - z₁ ∈ interior (orthantCone σ)) := rfl

/-- Coordinatewise strict signed-inequality characterization of
`PaperLib.Dynamics.OrthantStrongLT`. -/
@[grind =] theorem orthantStrongLT_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantStrongLT σ z₁ z₂ ↔ ∀ i, orthantSign (σ i) * z₁ i < orthantSign (σ i) * z₂ i := by
  simp only [orthantStrongLT_def, interior_orthantCone_eq, Set.mem_ofPred_eq, Pi.sub_apply,
    mul_sub, sub_pos]

/-- Coordinatewise branch-by-orientation characterization of
`PaperLib.Dynamics.OrthantStrongLT`. -/
theorem orthantStrongLT_iff_ite {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantStrongLT σ z₁ z₂ ↔ ∀ i, if σ i then z₁ i < z₂ i else z₂ i < z₁ i := by
  rw [orthantStrongLT_iff]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- Strong orthant inequality implies weak orthant inequality. -/
theorem OrthantStrongLT.orthantLE {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : OrthantLE σ z₁ z₂ := by
  rw [orthantStrongLT_iff] at h
  exact orthantLE_iff.mpr fun i ↦ (h i).le

/-- In positive dimension `0 < n`, strong orthant inequality implies strict orthant inequality. -/
theorem OrthantStrongLT.orthantLT {n : ℕ} (hn : 0 < n) {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : OrthantLT σ z₁ z₂ := by
  refine ⟨h.orthantLE, fun heq ↦ ?_⟩
  subst heq
  exact lt_irrefl _ (orthantStrongLT_iff.mp h ⟨0, hn⟩)

/-- Every coordinate difference `z₂ i - z₁ i` is nonzero when `OrthantStrongLT σ z₁ z₂`. -/
theorem OrthantStrongLT.sub_ne_zero {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) (i : Fin n) : z₂ i - z₁ i ≠ 0 := by
  intro hsub
  have hi : 0 < orthantSign (σ i) * (z₂ i - z₁ i) := by
    simpa only [mul_sub, sub_pos] using orthantStrongLT_iff.mp h i
  rw [hsub, mul_zero] at hi
  exact lt_irrefl 0 hi

/-- The generalized-quadrant order interval between `z₁` and `z₂` with respect to `σ`, consisting
of all `z : Fin n → ℝ` satisfying `OrthantLE σ z₁ z` and `OrthantLE σ z z₂`. -/
@[expose] def orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | OrthantLE σ z₁ z ∧ OrthantLE σ z z₂}

theorem orthantInterval_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    orthantInterval σ z₁ z₂ = {z | OrthantLE σ z₁ z ∧ OrthantLE σ z z₂} := rfl

@[simp, grind =] theorem mem_orthantInterval_iff {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ z : Fin n → ℝ} :
    z ∈ orthantInterval σ z₁ z₂ ↔ OrthantLE σ z₁ z ∧ OrthantLE σ z z₂ := Iff.rfl

private lemma orthantInterval_eq_pi {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    orthantInterval σ z₁ z₂ =
      Set.univ.pi (fun i ↦ if σ i then Set.Icc (z₁ i) (z₂ i) else Set.Icc (z₂ i) (z₁ i)) := by
  ext z
  simp only [mem_orthantInterval_iff, orthantLE_iff_ite, Set.mem_univ_pi]
  rw [← forall_and]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i
  · simp [Set.mem_Icc, and_comm]
  · simp [Set.mem_Icc]

/-- For the all-`true` orientation, `orthantInterval` coincides with the coordinatewise box
`Set.Icc z₁ z₂`. -/
theorem orthantInterval_true_eq_Icc {n : ℕ} (z₁ z₂ : Fin n → ℝ) :
    orthantInterval (fun _ ↦ true) z₁ z₂ = Set.Icc z₁ z₂ := by
  ext z
  simp [orthantLE_iff, Pi.le_def]

/-- Every orthant order interval `orthantInterval σ z₁ z₂` is compact in `Fin n → ℝ`. -/
theorem isCompact_orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    IsCompact (orthantInterval σ z₁ z₂) := by
  rw [orthantInterval_eq_pi]
  refine isCompact_univ_pi fun i ↦ ?_
  cases σ i <;> exact isCompact_Icc

/-- Every orthant order interval `orthantInterval σ z₁ z₂` is closed in `Fin n → ℝ`. -/
theorem isClosed_orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    IsClosed (orthantInterval σ z₁ z₂) :=
  (isCompact_orthantInterval σ z₁ z₂).isClosed

/-- Every orthant order interval `orthantInterval σ z₁ z₂` is convex over `ℝ`. -/
theorem convex_orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    Convex ℝ (orthantInterval σ z₁ z₂) := by
  rw [orthantInterval_eq_pi]
  refine convex_pi fun i _ ↦ ?_
  cases σ i <;> exact convex_Icc _ _

/-- The topological interior of `orthantInterval σ z₁ z₂` consists of all `z` satisfying
`OrthantStrongLT σ z₁ z` and `OrthantStrongLT σ z z₂`. -/
theorem interior_orthantInterval_eq {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    interior (orthantInterval σ z₁ z₂) =
      {z | OrthantStrongLT σ z₁ z ∧ OrthantStrongLT σ z z₂} := by
  rw [orthantInterval_eq_pi, interior_pi_set Set.finite_univ]
  ext z
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, orthantStrongLT_iff_ite]
  rw [← forall_and]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i
  · simp [Set.mem_Ioo, and_comm]
  · simp [Set.mem_Ioo]

/-- The interior of `orthantInterval σ z₁ z₂` is nonempty if and only if `OrthantStrongLT σ z₁ z₂`.
-/
theorem interior_orthantInterval_nonempty_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    (interior (orthantInterval σ z₁ z₂)).Nonempty ↔ OrthantStrongLT σ z₁ z₂ := by
  rw [interior_orthantInterval_eq]
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    rw [orthantStrongLT_iff] at hz₁ hz₂ ⊢
    exact fun i ↦ (hz₁ i).trans (hz₂ i)
  · intro h
    refine ⟨fun i ↦ (z₁ i + z₂ i) / 2, ?_, ?_⟩ <;>
    · rw [orthantStrongLT_iff] at h ⊢
      intro i
      have hi := h i
      linarith

/-- Coordinatewise affine homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)` associated with endpoints
satisfying `OrthantStrongLT σ z₁ z₂`, sending `u` to `fun i ↦ z₁ i + u i * (z₂ i - z₁ i)` with
inverse `z ↦ fun i ↦ (z i - z₁ i) / (z₂ i - z₁ i)`. -/
@[expose] noncomputable def orthantCubeHomeomorph {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun u i := z₁ i + u i * (z₂ i - z₁ i)
  invFun z i := (z i - z₁ i) / (z₂ i - z₁ i)
  left_inv u := by
    ext i
    have hne : z₂ i - z₁ i ≠ 0 := h.sub_ne_zero i
    simp [mul_div_cancel_right₀ _ hne]
  right_inv z := by
    ext i
    have hne : z₂ i - z₁ i ≠ 0 := h.sub_ne_zero i
    simp [div_mul_cancel₀ _ hne]
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_const.add ((continuous_apply i).mul continuous_const)
  continuous_invFun :=
    continuous_pi fun i ↦ by
      have hsub : Continuous fun z : Fin n → ℝ ↦ z i - z₁ i :=
        (continuous_apply i).sub continuous_const
      have hmul : Continuous fun z : Fin n → ℝ ↦ (z i - z₁ i) * (z₂ i - z₁ i)⁻¹ :=
        hsub.mul continuous_const
      simpa only [div_eq_mul_inv] using hmul

@[simp, grind =] theorem orthantCubeHomeomorph_apply {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ : Fin n → ℝ} (h : OrthantStrongLT σ z₁ z₂) (u : Fin n → ℝ) (i : Fin n) :
    orthantCubeHomeomorph h u i = z₁ i + u i * (z₂ i - z₁ i) := rfl

@[simp, grind =] theorem orthantCubeHomeomorph_symm_apply {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ : Fin n → ℝ} (h : OrthantStrongLT σ z₁ z₂) (z : Fin n → ℝ) (i : Fin n) :
    (orthantCubeHomeomorph h).symm z i = (z i - z₁ i) / (z₂ i - z₁ i) := rfl

/-- `orthantCubeHomeomorph h` maps the origin `0` to the lower endpoint `z₁`. -/
@[simp] theorem orthantCubeHomeomorph_zero {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : orthantCubeHomeomorph h 0 = z₁ := by
  ext i
  simp

/-- `orthantCubeHomeomorph h` maps the all-ones vector `1` to the upper endpoint `z₂`. -/
@[simp] theorem orthantCubeHomeomorph_one {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : orthantCubeHomeomorph h 1 = z₂ := by
  ext i
  simp

/-- `orthantCubeHomeomorph h` is an order isomorphism from `(Fin n → ℝ, ≤)` onto
`(Fin n → ℝ, OrthantLE σ)`. -/
theorem orthantLE_orthantCubeHomeomorph_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) {u v : Fin n → ℝ} :
    OrthantLE σ (orthantCubeHomeomorph h u) (orthantCubeHomeomorph h v) ↔ u ≤ v := by
  rw [orthantLE_iff, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < orthantSign (σ i) * (z₂ i - z₁ i) := by
    simpa only [mul_sub, sub_pos] using orthantStrongLT_iff.mp h i
  simp only [orthantCubeHomeomorph_apply]
  constructor
  · intro hle
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) ≤
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  · intro huv
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) ≤
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) :=
      mul_le_mul_of_nonneg_right huv hpos.le
    linarith

private lemma orthantStrongLT_orthantCubeHomeomorph_iff {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ : Fin n → ℝ} (h : OrthantStrongLT σ z₁ z₂) {u v : Fin n → ℝ} :
    OrthantStrongLT σ (orthantCubeHomeomorph h u) (orthantCubeHomeomorph h v) ↔
      ∀ i, u i < v i := by
  rw [orthantStrongLT_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < orthantSign (σ i) * (z₂ i - z₁ i) := by
    simpa only [mul_sub, sub_pos] using orthantStrongLT_iff.mp h i
  simp only [orthantCubeHomeomorph_apply]
  constructor
  · intro hlt
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) <
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) := by linarith
    exact lt_of_mul_lt_mul_right hmul hpos.le
  · intro huv
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) <
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) :=
      mul_lt_mul_of_pos_right huv hpos
    linarith

/-- `orthantCubeHomeomorph h` maps the closed unit cube `Set.Icc 0 1` bijectively onto
`orthantInterval σ z₁ z₂`. -/
theorem orthantCubeHomeomorph_image_Icc {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) :
    orthantCubeHomeomorph h '' Set.Icc 0 1 = orthantInterval σ z₁ z₂ := by
  have h0 : ∀ u, OrthantLE σ z₁ (orthantCubeHomeomorph h u) ↔ 0 ≤ u := fun u ↦ by
    simpa only [orthantCubeHomeomorph_zero h] using
      orthantLE_orthantCubeHomeomorph_iff h (u := 0) (v := u)
  have h1 : ∀ u, OrthantLE σ (orthantCubeHomeomorph h u) z₂ ↔ u ≤ 1 := fun u ↦ by
    simpa only [orthantCubeHomeomorph_one h] using
      orthantLE_orthantCubeHomeomorph_iff h (u := u) (v := 1)
  ext z
  constructor
  · rintro ⟨u, ⟨hu₀, hu₁⟩, rfl⟩
    exact ⟨(h0 u).mpr hu₀, (h1 u).mpr hu₁⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨(orthantCubeHomeomorph h).symm z, ?_, (orthantCubeHomeomorph h).apply_symm_apply z⟩
    rw [Set.mem_Icc, ← h0, ← h1, (orthantCubeHomeomorph h).apply_symm_apply]
    exact ⟨hz₁, hz₂⟩

/-- `orthantCubeHomeomorph h` maps the open unit cube `{u | ∀ i, 0 < u i ∧ u i < 1}` onto the
topological interior `interior (orthantInterval σ z₁ z₂)`. -/
theorem orthantCubeHomeomorph_image_openCube {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) :
    orthantCubeHomeomorph h '' {u | ∀ i, 0 < u i ∧ u i < 1} =
      interior (orthantInterval σ z₁ z₂) := by
  have h0 : ∀ u, OrthantStrongLT σ z₁ (orthantCubeHomeomorph h u) ↔ ∀ i, 0 < u i := fun u ↦ by
    simpa only [orthantCubeHomeomorph_zero h, Pi.zero_apply] using
      orthantStrongLT_orthantCubeHomeomorph_iff h (u := 0) (v := u)
  have h1 : ∀ u, OrthantStrongLT σ (orthantCubeHomeomorph h u) z₂ ↔ ∀ i, u i < 1 := fun u ↦ by
    simpa only [orthantCubeHomeomorph_one h, Pi.one_apply] using
      orthantStrongLT_orthantCubeHomeomorph_iff h (u := u) (v := 1)
  rw [interior_orthantInterval_eq]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(h0 u).mpr fun i ↦ (hu i).1, (h1 u).mpr fun i ↦ (hu i).2⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨(orthantCubeHomeomorph h).symm z, ?_, (orthantCubeHomeomorph h).apply_symm_apply z⟩
    have hu₀ : ∀ i, 0 < (orthantCubeHomeomorph h).symm z i := by
      rw [← h0, (orthantCubeHomeomorph h).apply_symm_apply]
      exact hz₁
    have hu₁ : ∀ i, (orthantCubeHomeomorph h).symm z i < 1 := by
      rw [← h1, (orthantCubeHomeomorph h).apply_symm_apply]
      exact hz₂
    exact fun i ↦ ⟨hu₀ i, hu₁ i⟩

/-- A map `W : (Fin n → ℝ) → (Fin n → ℝ)` is `σ`-order-preserving on `s` if `OrthantLE σ z₁ z₂`
implies `OrthantLE σ (W z₁) (W z₂)` for all `z₁, z₂ ∈ s`. -/
@[expose] def IsOrthantMonotoneOn {n : ℕ} (σ : Fin n → Bool) (W : (Fin n → ℝ) → (Fin n → ℝ))
    (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLE σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂)

theorem isOrthantMonotoneOn_def {n : ℕ} (σ : Fin n → Bool) (W : (Fin n → ℝ) → (Fin n → ℝ))
    (s : Set (Fin n → ℝ)) :
    IsOrthantMonotoneOn σ W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLE σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂)) := rfl

@[grind =] theorem isOrthantMonotoneOn_iff {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLE σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂) := Iff.rfl

/-- `IsOrthantMonotoneOn σ W s` is equivalent to requiring `OrthantLE σ (W z₁) (W z₂)` only on
strictly ordered pairs `OrthantLT σ z₁ z₂` in `s`. -/
theorem isOrthantMonotoneOn_iff_orthantLT {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂) := by
  constructor
  · intro h z₁ hz₁ z₂ hz₂ hlt
    exact h hz₁ hz₂ hlt.orthantLE
  · intro h z₁ hz₁ z₂ hz₂ hle
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · exact orthantLE_refl σ (W z₁)
    · exact h hz₁ hz₂ ⟨hle, hne⟩

/-- For the all-`true` orientation, `IsOrthantMonotoneOn` coincides with `MonotoneOn`. -/
theorem isOrthantMonotoneOn_true_iff {n : ℕ} {W : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} :
    IsOrthantMonotoneOn (fun _ ↦ true) W s ↔ MonotoneOn W s := by
  simp only [isOrthantMonotoneOn_iff, MonotoneOn, orthantLE_true_iff]

/-- A map `W : (Fin n → ℝ) → (Fin n → ℝ)` is strictly `σ`-order-preserving on `s` if
`OrthantLT σ z₁ z₂` implies `OrthantLT σ (W z₁) (W z₂)` for all `z₁, z₂ ∈ s`. -/
@[expose] def IsStrictlyOrthantMonotoneOn {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLT σ (W z₁) (W z₂)

theorem isStrictlyOrthantMonotoneOn_def {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) :
    IsStrictlyOrthantMonotoneOn σ W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLT σ (W z₁) (W z₂)) := rfl

@[grind =] theorem isStrictlyOrthantMonotoneOn_iff {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsStrictlyOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLT σ (W z₁) (W z₂) := Iff.rfl

/-- Every strictly `σ`-order-preserving map on `s` is `σ`-order-preserving on `s`. -/
theorem IsStrictlyOrthantMonotoneOn.isOrthantMonotoneOn {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStrictlyOrthantMonotoneOn σ W s) : IsOrthantMonotoneOn σ W s :=
  isOrthantMonotoneOn_iff_orthantLT.mpr fun z₁ hz₁ z₂ hz₂ hlt ↦ (@h z₁ hz₁ z₂ hz₂ hlt).orthantLE

/-- A map `W : (Fin n → ℝ) → (Fin n → ℝ)` is strongly `σ`-order-preserving on `s` if
`OrthantLT σ z₁ z₂` implies `OrthantStrongLT σ (W z₁) (W z₂)` for all `z₁, z₂ ∈ s`. -/
@[expose] def IsStronglyOrthantMonotoneOn {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantStrongLT σ (W z₁) (W z₂)

theorem isStronglyOrthantMonotoneOn_def {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) :
    IsStronglyOrthantMonotoneOn σ W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantStrongLT σ (W z₁) (W z₂)) :=
  rfl

@[grind =] theorem isStronglyOrthantMonotoneOn_iff {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsStronglyOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantStrongLT σ (W z₁) (W z₂) :=
  Iff.rfl

/-- Every strongly `σ`-order-preserving map on `s` is `σ`-order-preserving on `s`. -/
theorem IsStronglyOrthantMonotoneOn.isOrthantMonotoneOn {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStronglyOrthantMonotoneOn σ W s) : IsOrthantMonotoneOn σ W s :=
  isOrthantMonotoneOn_iff_orthantLT.mpr fun z₁ hz₁ z₂ hz₂ hlt ↦ (@h z₁ hz₁ z₂ hz₂ hlt).orthantLE

/-- In positive dimension `0 < n`, every strongly `σ`-order-preserving map on `s` is strictly
`σ`-order-preserving on `s`. -/
theorem IsStronglyOrthantMonotoneOn.isStrictlyOrthantMonotoneOn {n : ℕ} (hn : 0 < n)
    {σ : Fin n → Bool} {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStronglyOrthantMonotoneOn σ W s) : IsStrictlyOrthantMonotoneOn σ W s :=
  fun z₁ hz₁ z₂ hz₂ hlt ↦ (@h z₁ hz₁ z₂ hz₂ hlt).orthantLT hn

/-- If `W` is `σ`-order-preserving on `s` and fixes ordered endpoints `z₁` and `z₂` whose order
interval `orthantInterval σ z₁ z₂` is contained in `s`, then `W` maps `orthantInterval σ z₁ z₂`
into itself. -/
theorem IsOrthantMonotoneOn.mapsTo_orthantInterval {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} (hmono : IsOrthantMonotoneOn σ W s)
    {z₁ z₂ : Fin n → ℝ} (hz : OrthantLE σ z₁ z₂) (hsub : orthantInterval σ z₁ z₂ ⊆ s)
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂) :
    Set.MapsTo W (orthantInterval σ z₁ z₂) (orthantInterval σ z₁ z₂) := by
  have hz₁_mem : z₁ ∈ s := hsub ⟨orthantLE_refl σ z₁, hz⟩
  have hz₂_mem : z₂ ∈ s := hsub ⟨hz, orthantLE_refl σ z₂⟩
  intro z hz_mem
  exact ⟨hz₁.symm ▸ hmono hz₁_mem (hsub hz_mem) hz_mem.1,
    hz₂.symm ▸ hmono (hsub hz_mem) hz₂_mem hz_mem.2⟩

end OrthantOrder

/-! ### 3. Planar North-East and South-East Specializations on `ℝ × ℝ` -/

section PlanarOrders

/-- The planar North-East partial order on `ℝ × ℝ`: `z₁.1 ≤ z₂.1` and `z₁.2 ≤ z₂.2`. -/
@[expose] def NorthEastLE (z₁ z₂ : ℝ × ℝ) : Prop :=
  z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2

theorem northEastLE_def (z₁ z₂ : ℝ × ℝ) :
    NorthEastLE z₁ z₂ = (z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2) := rfl

@[simp, grind =] theorem northEastLE_iff {z₁ z₂ : ℝ × ℝ} :
    NorthEastLE z₁ z₂ ↔ z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2 := Iff.rfl

/-- `PaperLib.Dynamics.NorthEastLE` coincides with the standard product partial order `≤` on
`ℝ × ℝ`. -/
theorem northEastLE_iff_le {z₁ z₂ : ℝ × ℝ} : NorthEastLE z₁ z₂ ↔ z₁ ≤ z₂ :=
  Prod.le_def.symm

/-- The planar South-East partial order on `ℝ × ℝ`: `z₁.1 ≤ z₂.1` and `z₂.2 ≤ z₁.2`. -/
@[expose] def SouthEastLE (z₁ z₂ : ℝ × ℝ) : Prop :=
  z₁.1 ≤ z₂.1 ∧ z₂.2 ≤ z₁.2

theorem southEastLE_def (z₁ z₂ : ℝ × ℝ) :
    SouthEastLE z₁ z₂ = (z₁.1 ≤ z₂.1 ∧ z₂.2 ≤ z₁.2) := rfl

@[simp, grind =] theorem southEastLE_iff {z₁ z₂ : ℝ × ℝ} :
    SouthEastLE z₁ z₂ ↔ z₁.1 ≤ z₂.1 ∧ z₂.2 ≤ z₁.2 := Iff.rfl

/-- The planar order interval `{z | NorthEastLE z₁ z ∧ NorthEastLE z z₂}` for the North-East
ordering. -/
@[expose] def northEastInterval (z₁ z₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | NorthEastLE z₁ z ∧ NorthEastLE z z₂}

theorem northEastInterval_def (z₁ z₂ : ℝ × ℝ) :
    northEastInterval z₁ z₂ = {z | NorthEastLE z₁ z ∧ NorthEastLE z z₂} := rfl

@[simp, grind =] theorem mem_northEastInterval_iff {z₁ z₂ z : ℝ × ℝ} :
    z ∈ northEastInterval z₁ z₂ ↔ NorthEastLE z₁ z ∧ NorthEastLE z z₂ := Iff.rfl

/-- `northEastInterval z₁ z₂` is the Cartesian product rectangle
`Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2`. -/
theorem northEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    northEastInterval z₁ z₂ = Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2 := by
  ext ⟨x, y⟩
  simp only [mem_northEastInterval_iff, northEastLE_iff, Set.mem_prod, Set.mem_Icc]
  tauto

/-- The topological interior of `northEastInterval z₁ z₂` is the open rectangle
`Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2`. -/
theorem interior_northEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    interior (northEastInterval z₁ z₂) = Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2 := by
  rw [northEastInterval_eq_prod, interior_prod_eq, interior_Icc, interior_Icc]

/-- The planar order interval `{z | SouthEastLE z₁ z ∧ SouthEastLE z z₂}` for the South-East
ordering. -/
@[expose] def southEastInterval (z₁ z₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | SouthEastLE z₁ z ∧ SouthEastLE z z₂}

theorem southEastInterval_def (z₁ z₂ : ℝ × ℝ) :
    southEastInterval z₁ z₂ = {z | SouthEastLE z₁ z ∧ SouthEastLE z z₂} := rfl

@[simp, grind =] theorem mem_southEastInterval_iff {z₁ z₂ z : ℝ × ℝ} :
    z ∈ southEastInterval z₁ z₂ ↔ SouthEastLE z₁ z ∧ SouthEastLE z z₂ := Iff.rfl

/-- `southEastInterval z₁ z₂` is the Cartesian product rectangle
`Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2`. -/
theorem southEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    southEastInterval z₁ z₂ = Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2 := by
  ext ⟨x, y⟩
  simp only [mem_southEastInterval_iff, southEastLE_iff, Set.mem_prod, Set.mem_Icc]
  tauto

/-- The topological interior of `southEastInterval z₁ z₂` is the open rectangle
`Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2`. -/
theorem interior_southEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    interior (southEastInterval z₁ z₂) = Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2 := by
  rw [southEastInterval_eq_prod, interior_prod_eq, interior_Icc, interior_Icc]

/-- A planar map `W : ℝ × ℝ → ℝ × ℝ` is cooperative on `s` if it preserves the North-East partial
order `PaperLib.Dynamics.NorthEastLE` on `s`. -/
@[expose] def IsCooperativeOn (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → NorthEastLE (W z₁) (W z₂)

theorem isCooperativeOn_def (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    IsCooperativeOn W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → NorthEastLE (W z₁) (W z₂)) := rfl

@[grind =] theorem isCooperativeOn_iff {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsCooperativeOn W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → NorthEastLE (W z₁) (W z₂) := Iff.rfl

/-- `IsCooperativeOn W s` is equivalent to `MonotoneOn W s` with respect to the product partial
order on `ℝ × ℝ`. -/
theorem isCooperativeOn_iff_monotoneOn {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsCooperativeOn W s ↔ MonotoneOn W s := by
  simp only [isCooperativeOn_iff, MonotoneOn, northEastLE_iff_le]

/-- Iterates of a cooperative map on a forward-invariant subset `s` remain cooperative on `s`. -/
theorem IsCooperativeOn.iterate {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (hcoop : IsCooperativeOn W s) (hmaps : Set.MapsTo W s s) (k : ℕ) :
    IsCooperativeOn (W^[k]) s := by
  induction k with
  | zero => intro z₁ _ z₂ _ hle; exact hle
  | succ k ih =>
    intro z₁ hz₁ z₂ hz₂ hle
    simp only [Function.iterate_succ_apply']
    exact hcoop (hmaps.iterate k hz₁) (hmaps.iterate k hz₂) (ih hz₁ hz₂ hle)

/-- A planar map `W : ℝ × ℝ → ℝ × ℝ` is strongly cooperative on `s` if whenever `z₁, z₂ ∈ s`
satisfy `NorthEastLE z₁ z₂` and `z₁ ≠ z₂`, both coordinates satisfy `(W z₁).1 < (W z₂).1` and
`(W z₁).2 < (W z₂).2`. -/
@[expose] def IsStronglyCooperativeOn (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → z₁ ≠ z₂ →
    (W z₁).1 < (W z₂).1 ∧ (W z₁).2 < (W z₂).2

theorem isStronglyCooperativeOn_def (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    IsStronglyCooperativeOn W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → z₁ ≠ z₂ →
        (W z₁).1 < (W z₂).1 ∧ (W z₁).2 < (W z₂).2) := rfl

@[grind =] theorem isStronglyCooperativeOn_iff {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsStronglyCooperativeOn W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → z₁ ≠ z₂ →
        (W z₁).1 < (W z₂).1 ∧ (W z₁).2 < (W z₂).2 := Iff.rfl

/-- Every strongly cooperative map on `s` is cooperative on `s`. -/
theorem IsStronglyCooperativeOn.isCooperativeOn {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (h : IsStronglyCooperativeOn W s) : IsCooperativeOn W s := by
  intro z₁ hz₁ z₂ hz₂ hle
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(h hz₁ hz₂ hle hne).1.le, (h hz₁ hz₂ hle hne).2.le⟩

/-- A planar map `W : ℝ × ℝ → ℝ × ℝ` is competitive on `s` if it preserves the South-East partial
order `PaperLib.Dynamics.SouthEastLE` on `s`. -/
@[expose] def IsCompetitiveOn (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → SouthEastLE z₁ z₂ → SouthEastLE (W z₁) (W z₂)

theorem isCompetitiveOn_def (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    IsCompetitiveOn W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → SouthEastLE z₁ z₂ → SouthEastLE (W z₁) (W z₂)) := rfl

@[grind =] theorem isCompetitiveOn_iff {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsCompetitiveOn W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → SouthEastLE z₁ z₂ → SouthEastLE (W z₁) (W z₂) := Iff.rfl

/-- Canonical coordinate homeomorphism `(Fin 2 → ℝ) ≃ₜ ℝ × ℝ` sending `v` to `(v 0, v 1)` with
inverse `p ↦ ![p.1, p.2]`. -/
@[expose] def planarVecEquiv : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := Prod.ext rfl rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

@[simp, grind =] theorem planarVecEquiv_apply (v : Fin 2 → ℝ) :
    planarVecEquiv v = (v 0, v 1) := rfl

@[simp, grind =] theorem planarVecEquiv_symm_apply (p : ℝ × ℝ) :
    planarVecEquiv.symm p = ![p.1, p.2] := rfl

/-- `planarVecEquiv` transports `OrthantLE (fun _ ↦ true)` on `Fin 2 → ℝ` to `NorthEastLE` on
`ℝ × ℝ`. -/
theorem orthantLE_true_iff_northEastLE {v₁ v₂ : Fin 2 → ℝ} :
    OrthantLE (fun _ ↦ true) v₁ v₂ ↔ NorthEastLE (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  simp [orthantLE_iff, Fin.forall_fin_two]

/-- `planarVecEquiv.symm` transports `NorthEastLE` on `ℝ × ℝ` to `OrthantLE (fun _ ↦ true)` on
`Fin 2 → ℝ`. -/
theorem northEastLE_iff_orthantLE_true {z₁ z₂ : ℝ × ℝ} :
    NorthEastLE z₁ z₂ ↔
      OrthantLE (fun _ ↦ true) (planarVecEquiv.symm z₁) (planarVecEquiv.symm z₂) := by
  simp [orthantLE_iff, Fin.forall_fin_two]

/-- `planarVecEquiv` transports `OrthantLE ![true, false]` on `Fin 2 → ℝ` to `SouthEastLE` on
`ℝ × ℝ`. -/
theorem orthantLE_true_false_iff_southEastLE {v₁ v₂ : Fin 2 → ℝ} :
    OrthantLE ![true, false] v₁ v₂ ↔ SouthEastLE (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  simp only [orthantLE_iff_ite, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Bool.false_eq_true, planarVecEquiv_apply, southEastLE_iff]

/-- `planarVecEquiv.symm` transports `SouthEastLE` on `ℝ × ℝ` to `OrthantLE ![true, false]` on
`Fin 2 → ℝ`. -/
theorem southEastLE_iff_orthantLE_true_false {z₁ z₂ : ℝ × ℝ} :
    SouthEastLE z₁ z₂ ↔
      OrthantLE ![true, false] (planarVecEquiv.symm z₁) (planarVecEquiv.symm z₂) := by
  rw [orthantLE_true_false_iff_southEastLE, planarVecEquiv.apply_symm_apply,
    planarVecEquiv.apply_symm_apply]

/-- `planarVecEquiv` maps `orthantInterval (fun _ ↦ true) v₁ v₂` onto
`northEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂)`. -/
theorem planarVecEquiv_image_orthantInterval_true (v₁ v₂ : Fin 2 → ℝ) :
    planarVecEquiv '' orthantInterval (fun _ ↦ true) v₁ v₂ =
      northEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  ext z
  constructor
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    exact ⟨orthantLE_true_iff_northEastLE.mp hv₁, orthantLE_true_iff_northEastLE.mp hv₂⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨planarVecEquiv.symm z, ?_, planarVecEquiv.apply_symm_apply z⟩
    rw [mem_orthantInterval_iff, orthantLE_true_iff_northEastLE, orthantLE_true_iff_northEastLE,
      planarVecEquiv.apply_symm_apply]
    exact ⟨hz₁, hz₂⟩

/-- `planarVecEquiv` maps `orthantInterval ![true, false] v₁ v₂` onto
`southEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂)`. -/
theorem planarVecEquiv_image_orthantInterval_true_false (v₁ v₂ : Fin 2 → ℝ) :
    planarVecEquiv '' orthantInterval ![true, false] v₁ v₂ =
      southEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  ext z
  constructor
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    exact ⟨orthantLE_true_false_iff_southEastLE.mp hv₁,
      orthantLE_true_false_iff_southEastLE.mp hv₂⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨planarVecEquiv.symm z, ?_, planarVecEquiv.apply_symm_apply z⟩
    rw [mem_orthantInterval_iff, orthantLE_true_false_iff_southEastLE,
      orthantLE_true_false_iff_southEastLE, planarVecEquiv.apply_symm_apply]
    exact ⟨hz₁, hz₂⟩

end PlanarOrders

/-! ### 4. Monotone Box Global Convergence and Sharpness -/

section MonotoneBoxConvergence

private lemma isFixedPt_of_tendsto_iterate_on_Icc {n : ℕ} {a b : Fin n → ℝ}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn W (Set.Icc a b)) {x p : Fin n → ℝ}
    (hmem : ∀ k, W^[k] x ∈ Set.Icc a b) (hp : p ∈ Set.Icc a b)
    (htend : Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds p)) :
    Function.IsFixedPt W p := by
  have hwithin : Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhdsWithin p (Set.Icc a b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hmem)
  have hW : Filter.Tendsto (fun k ↦ W (W^[k] x)) Filter.atTop (nhds (W p)) :=
    (hcont p hp).tendsto.comp hwithin
  have hshift : Filter.Tendsto (fun k ↦ W (W^[k] x)) Filter.atTop (nhds p) := by
    simpa only [Function.iterate_succ_apply'] using (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hW hshift

/-- Global convergence on a compact coordinate box in `Fin n → ℝ`: if `a ≤ b` and `W` is
continuous on `Set.Icc a b`, maps `Set.Icc a b` into itself, is coordinatewise monotone on
`Set.Icc a b`, and has at most one fixed point in `Set.Icc a b`, then `W` has a unique fixed point
`zStar ∈ Set.Icc a b` and every orbit starting in `Set.Icc a b` converges to `zStar`. -/
theorem existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {W : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn W (Set.Icc a b))
    (hmaps : Set.MapsTo W (Set.Icc a b) (Set.Icc a b)) (hmono : MonotoneOn W (Set.Icc a b))
    (huniq : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b, Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar) := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hmono_iter : ∀ k : ℕ, MonotoneOn (W^[k]) (Set.Icc a b) := fun k ↦ by
    induction k with
    | zero => intro x _ y _ hxy; exact hxy
    | succ k ih =>
      intro x hx y hy hxy
      simp only [Function.iterate_succ_apply']
      exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)
  have hu_mem : ∀ k, W^[k] a ∈ Set.Icc a b := fun k ↦ hmaps.iterate k ha_mem
  have hv_mem : ∀ k, W^[k] b ∈ Set.Icc a b := fun k ↦ hmaps.iterate k hb_mem
  have hu_mono : Monotone (fun k ↦ W^[k] a) :=
    monotone_nat_of_le_succ fun k ↦ by
      simpa only [Function.iterate_succ_apply] using
        hmono_iter k ha_mem (hmaps ha_mem) (hmaps ha_mem).1
  have hv_anti : Antitone (fun k ↦ W^[k] b) :=
    antitone_nat_of_succ_le fun k ↦ by
      simpa only [Function.iterate_succ_apply] using
        hmono_iter k (hmaps hb_mem) hb_mem (hmaps hb_mem).2
  let p : Fin n → ℝ := fun i ↦ ⨆ k : ℕ, W^[k] a i
  let q : Fin n → ℝ := fun i ↦ ⨅ k : ℕ, W^[k] b i
  have hu_tend : Filter.Tendsto (fun k ↦ W^[k] a) Filter.atTop (nhds p) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (fun k m hkm ↦ hu_mono hkm i)
      ⟨b i, by rintro y ⟨k, rfl⟩; exact (hu_mem k).2 i⟩
  have hv_tend : Filter.Tendsto (fun k ↦ W^[k] b) Filter.atTop (nhds q) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (fun k m hkm ↦ hv_anti hkm i)
      ⟨a i, by rintro y ⟨k, rfl⟩; exact (hv_mem k).1 i⟩
  have hp_mem : p ∈ Set.Icc a b :=
    isClosed_Icc.mem_of_tendsto hu_tend (Filter.Eventually.of_forall hu_mem)
  have hq_mem : q ∈ Set.Icc a b :=
    isClosed_Icc.mem_of_tendsto hv_tend (Filter.Eventually.of_forall hv_mem)
  have hp_fix : Function.IsFixedPt W p :=
    isFixedPt_of_tendsto_iterate_on_Icc hcont hu_mem hp_mem hu_tend
  have hq_fix : Function.IsFixedPt W q :=
    isFixedPt_of_tendsto_iterate_on_Icc hcont hv_mem hq_mem hv_tend
  have hpq : p = q := huniq p hp_mem q hq_mem hp_fix hq_fix
  refine ⟨p, ⟨hp_mem, hp_fix, fun z₀ hz₀ ↦ tendsto_pi_nhds.mpr fun i ↦ ?_⟩, ?_⟩
  · have hv_tend_p : Filter.Tendsto (fun k ↦ W^[k] b i) Filter.atTop (nhds (p i)) := by
      rw [hpq]
      exact (tendsto_pi_nhds.mp hv_tend) i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_pi_nhds.mp hu_tend) i) hv_tend_p
      (fun k ↦ hmono_iter k ha_mem hz₀ hz₀.1 i) (fun k ↦ hmono_iter k hz₀ hb_mem hz₀.2 i)
  · rintro z' ⟨hz'_mem, hz'_fix, -⟩
    exact huniq z' hz'_mem p hp_mem hz'_fix hp_fix

/-- Planar cooperative global convergence on a compact rectangle `R = Set.Icc a b ×ˢ Set.Icc c d`:
if `a ≤ b`, `c ≤ d`, and `W : ℝ × ℝ → ℝ × ℝ` is continuous on `R`, maps `R` into `R`, is
cooperative on `R`, and admits at most one fixed point in `R`, then `W` has a unique fixed point
`zStar ∈ R` and `W^[k] z₀ → zStar` for every `z₀ ∈ R`. -/
theorem existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (Set.Icc a b ×ˢ Set.Icc c d))
    (hmaps : Set.MapsTo W (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc a b ×ˢ Set.Icc c d))
    (hcoop : IsCooperativeOn W (Set.Icc a b ×ˢ Set.Icc c d))
    (huniq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ×ˢ Set.Icc c d ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar) := by
  let aVec : Fin 2 → ℝ := ![a, c]
  let bVec : Fin 2 → ℝ := ![b, d]
  let WVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := planarVecEquiv.symm ∘ W ∘ planarVecEquiv
  have hmem_box : ∀ v : Fin 2 → ℝ,
      v ∈ Set.Icc aVec bVec ↔ planarVecEquiv v ∈ Set.Icc a b ×ˢ Set.Icc c d := fun v ↦ by
    simp [aVec, bVec, Pi.le_def, Fin.forall_fin_two, and_left_comm]
  have habVec : aVec ≤ bVec := by simp [aVec, bVec, Pi.le_def, Fin.forall_fin_two, hab, hcd]
  have hmapsVec : Set.MapsTo WVec (Set.Icc aVec bVec) (Set.Icc aVec bVec) := fun v hv ↦ by
    rw [hmem_box] at hv ⊢
    simpa [WVec] using hmaps hv
  have hcontVec : ContinuousOn WVec (Set.Icc aVec bVec) :=
    planarVecEquiv.symm.continuous.comp_continuousOn <|
      hcont.comp planarVecEquiv.continuous.continuousOn fun v hv ↦ (hmem_box v).mp hv
  have hmonoVec : MonotoneOn WVec (Set.Icc aVec bVec) := fun v₁ hv₁ v₂ hv₂ hvle ↦ by
    have hz₁ : planarVecEquiv v₁ ∈ Set.Icc a b ×ˢ Set.Icc c d := (hmem_box v₁).mp hv₁
    have hz₂ : planarVecEquiv v₂ ∈ Set.Icc a b ×ˢ Set.Icc c d := (hmem_box v₂).mp hv₂
    have hne : NorthEastLE (planarVecEquiv v₁) (planarVecEquiv v₂) :=
      orthantLE_true_iff_northEastLE.mp (orthantLE_true_iff.mpr hvle)
    exact orthantLE_true_iff.mp (northEastLE_iff_orthantLE_true.mp (hcoop hz₁ hz₂ hne))
  have huniqVec : ∀ p ∈ Set.Icc aVec bVec, ∀ q ∈ Set.Icc aVec bVec,
      Function.IsFixedPt WVec p → Function.IsFixedPt WVec q → p = q :=
    fun p hp q hq hpfix hqfix ↦ by
      have hpW : Function.IsFixedPt W (planarVecEquiv p) := by
        simpa [WVec, Function.IsFixedPt] using congrArg planarVecEquiv hpfix
      have hqW : Function.IsFixedPt W (planarVecEquiv q) := by
        simpa [WVec, Function.IsFixedPt] using congrArg planarVecEquiv hqfix
      exact planarVecEquiv.injective
        (huniq (planarVecEquiv p) ((hmem_box p).mp hp) (planarVecEquiv q) ((hmem_box q).mp hq)
          hpW hqW)
  obtain ⟨vStar, ⟨hvStar_mem, hvStar_fix, hvStar_tend⟩, -⟩ :=
    existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc habVec hcontVec hmapsVec hmonoVec huniqVec
  have hsemiconj : Function.Semiconj planarVecEquiv WVec W := fun v ↦ by simp [WVec]
  have hzStar_fix : Function.IsFixedPt W (planarVecEquiv vStar) := by
    simpa [Function.IsFixedPt] using
      (hsemiconj vStar).symm.trans (congrArg planarVecEquiv hvStar_fix)
  refine ⟨planarVecEquiv vStar, ⟨(hmem_box vStar).mp hvStar_mem, hzStar_fix, ?_⟩, ?_⟩
  · intro z₀ hz₀
    have hv₀ : planarVecEquiv.symm z₀ ∈ Set.Icc aVec bVec := by
      rw [hmem_box, planarVecEquiv.apply_symm_apply]
      exact hz₀
    have hiter : ∀ k, W^[k] z₀ = planarVecEquiv (WVec^[k] (planarVecEquiv.symm z₀)) := fun k ↦ by
      simpa using (hsemiconj.iterate_right k (planarVecEquiv.symm z₀)).symm
    simp_rw [hiter]
    exact planarVecEquiv.continuous.tendsto vStar |>.comp (hvStar_tend _ hv₀)
  · rintro z' ⟨hz'_mem, hz'_fix, -⟩
    exact huniq z' hz'_mem (planarVecEquiv vStar) ((hmem_box vStar).mp hvStar_mem)
      hz'_fix hzStar_fix

/-- Componentwise planar global convergence on `R = Set.Icc a b ×ˢ Set.Icc c d`: if `f₁` and `f₂`
are continuous and coordinatewise non-decreasing on `R`, map `R` into `Set.Icc a b` and
`Set.Icc c d` respectively, and admit at most one simultaneous fixed point in `R`, then
`W = fun z ↦ (f₁ z, f₂ z)` has a unique fixed point `zStar ∈ R` and `W^[k] z₀ → zStar` for all
`z₀ ∈ R`. -/
theorem existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hcont₁ : ContinuousOn f₁ (Set.Icc a b ×ˢ Set.Icc c d))
    (hcont₂ : ContinuousOn f₂ (Set.Icc a b ×ˢ Set.Icc c d))
    (hmaps₁ : Set.MapsTo f₁ (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc a b))
    (hmaps₂ : Set.MapsTo f₂ (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc c d))
    (hmono₁ : MonotoneOn f₁ (Set.Icc a b ×ˢ Set.Icc c d))
    (hmono₂ : MonotoneOn f₂ (Set.Icc a b ×ˢ Set.Icc c d))
    (huniq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      f₁ p = p.1 ∧ f₂ p = p.2 → f₁ q = q.1 ∧ f₂ q = q.2 → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ×ˢ Set.Icc c d ∧
      Function.IsFixedPt (fun z ↦ (f₁ z, f₂ z)) zStar ∧
      ∀ z₀ ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Filter.Tendsto (fun k ↦ (fun z ↦ (f₁ z, f₂ z))^[k] z₀) Filter.atTop (nhds zStar) := by
  refine existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box hab hcd
    (hcont₁.prodMk hcont₂) (fun z hz ↦ ⟨hmaps₁ hz, hmaps₂ hz⟩) ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ hle
    exact ⟨hmono₁ hz₁ hz₂ (northEastLE_iff_le.mp hle), hmono₂ hz₁ hz₂ (northEastLE_iff_le.mp hle)⟩
  · intro p hp q hq hpfix hqfix
    exact huniq p hp q hq (Prod.ext_iff.mp hpfix) (Prod.ext_iff.mp hqfix)

/-- Sharpness of fixed-point uniqueness in monotone box convergence: on the unit square
`Set.Icc 0 1 ×ˢ Set.Icc 0 1`, the continuous cooperative self-map `W(x, y) = (x^2, y^2)` maps the
unit square into itself and fixes both `(0, 0)` and `(1, 1)`, while `W^[k] (1/2, 1/2) → (0, 0)`
and `W^[k] (1, 1) → (1, 1)`, so no single point attracts the entire unit square. -/
theorem exists_isCooperativeOn_unitSquare_two_fixedPts_not_same_limit :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Function.IsFixedPt W (0, 0) ∧
      Function.IsFixedPt W (1, 1) ∧
      Filter.Tendsto (fun k ↦ W^[k] (1 / 2, 1 / 2)) Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun k ↦ W^[k] (1, 1)) Filter.atTop (nhds (1, 1)) ∧
      ¬ ∃ zStar, ∀ z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (g z.1, g z.2)
  have hiter : ∀ k (x y : ℝ), W^[k] (x, y) = (g^[k] x, g^[k] y) := fun k x y ↦ by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => simpa only [Function.iterate_succ_apply] using ih (g x) (g y)
  have hg_bounds : ∀ k : ℕ,
      0 ≤ g^[k] (1 / 2) ∧ g^[k] (1 / 2) ≤ 1 / 2 ∧ g^[k] (1 / 2) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases ih with ⟨h0, hhalf, hpow⟩
      simp only [Function.iterate_succ_apply', g]
      refine ⟨sq_nonneg _, by nlinarith, ?_⟩
      calc
        (g^[k] (1 / 2)) ^ 2 = (1 / 2) * g^[k] (1 / 2) +
            (g^[k] (1 / 2) - 1 / 2) * g^[k] (1 / 2) := by ring
        _ ≤ (1 / 2) * g^[k] (1 / 2) := by nlinarith
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hg_tend : Filter.Tendsto (fun k ↦ g^[k] (1 / 2)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ (hg_bounds k).1) (fun k ↦ (hg_bounds k).2.2)
  have hW_half : Filter.Tendsto (fun k ↦ W^[k] (1 / 2, 1 / 2)) Filter.atTop (nhds (0, 0)) := by
    simp_rw [hiter]
    exact hg_tend.prodMk_nhds hg_tend
  have hfix1 : Function.IsFixedPt W (1, 1) := by ext <;> norm_num [W, g]
  have hW_one : Filter.Tendsto (fun k ↦ W^[k] (1, 1)) Filter.atTop (nhds (1, 1)) :=
    mem_discreteBasin_of_isFixedPt hfix1
  refine ⟨W, ((continuous_fst.pow 2).prodMk (continuous_snd.pow 2)).continuousOn, ?_, ?_,
    by ext <;> norm_num [W, g], hfix1, hW_half, hW_one, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨sq_nonneg x, by nlinarith⟩, ⟨sq_nonneg y, by nlinarith⟩⟩
  · rintro ⟨x₁, y₁⟩ ⟨⟨hx₁, -⟩, ⟨hy₁, -⟩⟩ ⟨x₂, y₂⟩ ⟨⟨hx₂, -⟩, ⟨hy₂, -⟩⟩ ⟨hxle, hyle⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨zStar, hzStar⟩
    have h0 : zStar = (0, 0) :=
      tendsto_nhds_unique (hzStar (1 / 2, 1 / 2) (by norm_num)) hW_half
    have h1 : zStar = (1, 1) :=
      tendsto_nhds_unique (hzStar (1, 1) (by norm_num)) hW_one
    exact zero_ne_one (congrArg Prod.fst (h0.symm.trans h1))

/-- Sharpness of monotonicity in monotone box convergence: on the unit square
`Set.Icc 0 1 ×ˢ Set.Icc 0 1`, the continuous non-cooperative self-map `W(x, y) = (1 - x, 1 - y)`
maps the unit square into itself and has a unique fixed point `(1/2, 1/2)`, yet the orbit of
`(0, 0)` alternates between `(0, 0)` and `(1, 1)` and fails to converge. -/
theorem exists_continuousOn_unitSquare_unique_fixedPt_not_convergent :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ¬ IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      (∃! zStar, zStar ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ Function.IsFixedPt W zStar) ∧
      ¬ ∃ zLim, Filter.Tendsto (fun k ↦ W^[k] (0, 0)) Filter.atTop (nhds zLim) := by
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (1 - z.1, 1 - z.2)
  have halt : ∀ m : ℕ, W^[2 * m] (0, 0) = (0, 0) ∧ W^[2 * m + 1] (0, 0) = (1, 1) := fun m ↦ by
    induction m with
    | zero => norm_num [W]
    | succ m ih =>
      have heven : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hodd : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
      constructor
      · rw [heven, Function.iterate_succ_apply', ih.2]
        norm_num [W]
      · rw [hodd, Function.iterate_add_apply, ih.2]
        norm_num [W]
  refine ⟨W, ((continuous_const.sub continuous_fst).prodMk
    (continuous_const.sub continuous_snd)).continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hcoop
    have hbad := hcoop (z₁ := (0, 0)) (by norm_num) (z₂ := (1, 1)) (by norm_num) (by norm_num)
    norm_num [W] at hbad
  · refine ⟨(1 / 2, 1 / 2), ⟨by norm_num, by ext <;> norm_num [W]⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨-, hfix⟩
    rcases Prod.ext_iff.mp hfix with ⟨hx, hy⟩
    dsimp only [W] at hx hy
    ext <;> linarith
  · rintro ⟨zLim, htend⟩
    have heven_tend : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have hodd_tend : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have h0 : zLim = (0, 0) := by
      have ht := htend.comp heven_tend
      simp only [Function.comp_def, fun m ↦ (halt m).1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have h1 : zLim = (1, 1) := by
      have ht := htend.comp hodd_tend
      simp only [Function.comp_def, fun m ↦ (halt m).2] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    exact zero_ne_one (congrArg Prod.fst (h0.symm.trans h1))

end MonotoneBoxConvergence

end PaperLib.Dynamics
