/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Klein Polyhedra, Klein Sails, and Multidimensional Continued Fractions

This module develops the geometric theory of multidimensional continued fractions in `ι → ℝ`
introduced by Klein (1895) and studied by Korkina (1995), German (2007), and Karpenkov (2013),
verified under standard Lean axioms.

For a line frame `l: ι → Submodule ℝ (ι → ℝ)`, its coordinate hyperfaces
`hyperfaceSpan l i = ⨆ j ≠ i, l j` partition the complement of `⋃ i, hyperfaceSpan l i` into the
interiors of `2 ^ |ι|` simplicial cones `simplicialCones l`. For each cone `C`,
`kleinPolyhedron C` is the convex hull of `(C ∩ integerLattice ι) \ {0}`, its frontier
`kleinSail C` is the Klein sail, and `continuedFraction l = ⋃ C ∈ simplicialCones l, kleinSail C`
is the multidimensional continued fraction. Under irrationality (`IsIrrationalCone` /
`IsIrrationalFrame`), `closure (kleinPolyhedron C) ⊆ interior C`, every interior ray (for nonempty
`ι`) hits `kleinSail C`, `kleinSail C = continuedFraction l ∩ C`, and `G ∈ GL(ι, ℤ)` preserves
`continuedFraction l` if and only if `glZLinearEquiv G` permutes the lines `l i`.

## Main declarations

* `KleinPolyhedron.integerLattice`, `KleinPolyhedron.integerLattice_inter_closedBall_finite`
* `KleinPolyhedron.IsLineFrame`, `KleinPolyhedron.hyperfaceSpan`,
  `KleinPolyhedron.iInf_hyperfaceSpan_ne_eq`
* `KleinPolyhedron.coneOfRays`, `KleinPolyhedron.openConeOfRays`,
  `KleinPolyhedron.simplicialCones`, `KleinPolyhedron.ncard_simplicialCones`,
  `KleinPolyhedron.disjoint_interior_of_ne`, `KleinPolyhedron.iUnion_interior_simplicialCones`
* `KleinPolyhedron.IsIrrationalCone`, `KleinPolyhedron.IsIrrationalFrame`,
  `KleinPolyhedron.kleinPolyhedron`, `KleinPolyhedron.kleinSail`,
  `KleinPolyhedron.continuedFraction`, `KleinPolyhedron.closure_kleinPolyhedron_subset_interior`,
  `KleinPolyhedron.exists_pos_smul_mem_kleinSail`,
  `KleinPolyhedron.kleinSail_eq_continuedFraction_inter`,
  `KleinPolyhedron.exists_pos_smul_mem_continuedFraction_iff`
* `KleinPolyhedron.glZLinearEquiv`,
  `KleinPolyhedron.glZLinearEquiv_image_continuedFraction_eq_iff`,
  `KleinPolyhedron.isIrrationalFrame_sqrtTwo`

## Source correspondence

* References: F. Klein (1895), Nachr. Ges. Wiss. Göttingen Math.-Phys. Kl., 357–359;
  E. I. Korkina (1995), Proc. Steklov Inst. Math. 209, 124–144; O. N. German (2007), J. Théor.
  Nombres Bordeaux 19, 175–190; O. Karpenkov (2013), *Geometry of Continued Fractions*, Springer.
* Companion exposition anchors:
 through.

## References

* Ibragim A. Tlyustangelov, *On symmetries of 3-dimensional algebraic continued fractions*,
  arXiv:2212.04758 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KleinPolyhedron

open scoped Pointwise Matrix

/-! ### Integer lattice in `ι → ℝ` -/

/-- The standard integer lattice `ℤ^ι` embedded into `ι → ℝ` via coordinatewise integer cast. -/
def integerLattice (ι : Type*) : Set (ι → ℝ) :=
  Set.range (fun z : ι → ℤ ↦ fun i ↦ (z i : ℝ))

/-- Definitional expansion of `integerLattice`. -/
theorem integerLattice_def (ι : Type*) :
    integerLattice ι = Set.range (fun z : ι → ℤ ↦ fun i ↦ (z i : ℝ)) := by rfl

@[simp]
theorem mem_integerLattice_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ integerLattice ι ↔ ∃ z : ι → ℤ, (fun i ↦ (z i : ℝ)) = x := by rfl

/-- Every coordinatewise integer cast vector belongs to `integerLattice ι`. -/
theorem intCast_mem_integerLattice {ι : Type*} (z : ι → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈ integerLattice ι := by exact ⟨z, rfl⟩

/-- The zero vector belongs to `integerLattice ι`. -/
theorem zero_mem_integerLattice {ι : Type*} : (0 : ι → ℝ) ∈ integerLattice ι := by
  exact ⟨0, by ext; simp⟩

/-- `integerLattice ι` is closed under addition. -/
theorem add_mem_integerLattice {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ integerLattice ι) (hy : y ∈ integerLattice ι) : x + y ∈ integerLattice ι := by
  rcases hx with ⟨zx, rfl⟩; rcases hy with ⟨zy, rfl⟩; exact ⟨zx + zy, by ext i; simp⟩

/-- `integerLattice ι` is closed under negation. -/
theorem neg_mem_integerLattice {ι : Type*} {x : ι → ℝ} (hx : x ∈ integerLattice ι) :
    -x ∈ integerLattice ι := by
  rcases hx with ⟨z, rfl⟩; exact ⟨-z, by ext i; simp⟩

/-- `integerLattice ι` is closed under subtraction. -/
theorem sub_mem_integerLattice {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ integerLattice ι) (hy : y ∈ integerLattice ι) : x - y ∈ integerLattice ι := by
  rcases hx with ⟨zx, rfl⟩; rcases hy with ⟨zy, rfl⟩; exact ⟨zx - zy, by ext i; simp⟩

/-- `integerLattice ι` is closed under `ℤ`-scalar multiplication. -/
theorem zsmul_mem_integerLattice {ι : Type*} (k : ℤ) {x : ι → ℝ} (hx : x ∈ integerLattice ι) :
    k • x ∈ integerLattice ι := by
  rcases hx with ⟨z, rfl⟩; exact ⟨k • z, by ext i; simp⟩

/-- Every closed ball in `ι → ℝ` (for finite `ι`) contains only finitely many points of
`integerLattice ι`. -/
theorem integerLattice_inter_closedBall_finite {ι : Type*} [Fintype ι] (R : ℝ) :
    (integerLattice ι ∩ Metric.closedBall 0 R).Finite := by
  let N : ℤ := ⌈max R 0⌉₊
  have hbox : (Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-N) N)).Finite :=
    Set.Finite.pi (fun _ ↦ Set.finite_Icc (-N) N)
  refine (hbox.image (fun z : ι → ℤ ↦ fun i ↦ (z i : ℝ))).subset ?_
  rintro x ⟨⟨z, rfl⟩, hxR⟩
  refine ⟨z, fun i _ ↦ abs_le.mp ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hxR
  have hi : |(z i : ℝ)| ≤ (N : ℝ) :=
    (Real.norm_eq_abs _).symm.trans_le <| (norm_le_pi_norm (fun j ↦ (z j : ℝ)) i).trans <|
      (hxR.trans (le_max_left R 0)).trans <| (Nat.le_ceil _).trans_eq (by simp [N])
  exact_mod_cast hi

/-! ### Line frames and coordinate hyperfaces -/

/-- A family `l : ι → Submodule ℝ (ι → ℝ)` of subspaces is a *line frame* if each `l i` is
one-dimensional and their supremum spans `ι → ℝ`. -/
def IsLineFrame {ι : Type*} (l : ι → Submodule ℝ (ι → ℝ)) : Prop :=
  (∀ i, Module.finrank ℝ (l i) = 1) ∧ ⨆ i, l i = ⊤

/-- Definitional equivalence for `IsLineFrame`. -/
theorem isLineFrame_def {ι : Type*} (l : ι → Submodule ℝ (ι → ℝ)) :
    IsLineFrame l ↔ (∀ i, Module.finrank ℝ (l i) = 1) ∧ ⨆ i, l i = ⊤ := by rfl

@[simp]
theorem isLineFrame_iff {ι : Type*} {l : ι → Submodule ℝ (ι → ℝ)} :
    IsLineFrame l ↔ (∀ i, Module.finrank ℝ (l i) = 1) ∧ ⨆ i, l i = ⊤ := by rfl

/-- Each line in a line frame has real dimension `1`. -/
theorem IsLineFrame.finrank_eq_one {ι : Type*} {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) (i : ι) : Module.finrank ℝ (l i) = 1 := hl.1 i

/-- The lines in a line frame jointly span the ambient space `ι → ℝ`. -/
theorem IsLineFrame.iSup_eq_top {ι : Type*} {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) : ⨆ i, l i = ⊤ := hl.2

/-- Every finite line frame arises as `i ↦ ℝ ∙ v i` for a basis `v` of `ι → ℝ`. -/
theorem IsLineFrame.exists_basis {ι : Type*} [Finite ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) : ∃ v : Module.Basis ι ℝ (ι → ℝ), ∀ i, l i = ℝ ∙ v i := by
  cases nonempty_fintype ι
  have hex : ∀ i, ∃ w : ι → ℝ, w ≠ 0 ∧ l i = ℝ ∙ w := fun i ↦ by
    have hne : ∃ x : l i, x ≠ 0 := by
      by_contra! hzero
      have _ : Subsingleton (l i) := ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩
      exact absurd (Module.finrank_zero_of_subsingleton.symm.trans (hl.1 i)) zero_ne_one
    rcases hne with ⟨⟨w, hw⟩, hw0⟩
    have hw0' : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    exact ⟨w, hw0', eq_span_singleton_of_mem_of_finrank_eq_one (hl.1 i) hw hw0'⟩
  choose w _ hwl using hex
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ := by
    rw [Submodule.span_range_eq_iSup]; simp_rw [← hwl]; exact hl.2
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Fintype.linearCombination ℝ w
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hspan
  have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hsurj
  have hli : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun c hc ↦
    congr_fun (hinj (by simp [f, Fintype.linearCombination_apply, hc] : f c = f 0))
  exact ⟨Module.Basis.mk hli hspan.ge, fun i ↦ by simp [hwl i]⟩

/-- Any basis `v` of `ι → ℝ` induces a line frame `i ↦ ℝ ∙ v i`. -/
theorem isLineFrame_of_basis {ι : Type*} (v : Module.Basis ι ℝ (ι → ℝ)) :
    IsLineFrame (fun i ↦ ℝ ∙ v i) :=
  ⟨fun i ↦ finrank_span_singleton (v.ne_zero i),
    by rw [← Submodule.span_range_eq_iSup, v.span_eq]⟩

/-- The family of lines in a finite-dimensional line frame is injective. -/
theorem IsLineFrame.injective {ι : Type*} [Finite ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) : Function.Injective l := by
  classical
  obtain ⟨v, hv⟩ := hl.exists_basis
  intro i j hij; by_contra hne
  have hmem : v i ∈ ℝ ∙ v j := by
    rw [← hv j, ← hij, hv i]; exact Submodule.mem_span_singleton_self (v i)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h1 : (v.repr (v i)) i = 1 := by simp
  have h2 : (v.repr (c • v j)) i = 0 := by simp [hne]
  exact one_ne_zero (h1.symm.trans (hc ▸ h2))

/-- The `i`-th coordinate hyperface subspace `⨆ j ≠ i, l j` spanned by all lines except `l i`. -/
def hyperfaceSpan {ι : Type*} (l : ι → Submodule ℝ (ι → ℝ)) (i : ι) : Submodule ℝ (ι → ℝ) :=
  ⨆ (j : ι) (_ : j ≠ i), l j

/-- Definitional expansion of `hyperfaceSpan`. -/
theorem hyperfaceSpan_def {ι : Type*} (l : ι → Submodule ℝ (ι → ℝ)) (i : ι) :
    hyperfaceSpan l i = ⨆ (j : ι) (_ : j ≠ i), l j := by rfl

/-- Relative to a basis `v` generating `l`, a vector `x` belongs to `hyperfaceSpan l i` if and
only if its `i`-th coordinate `v.repr x i` vanishes. -/
theorem mem_hyperfaceSpan_basis_iff {ι : Type*} [Finite ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (v : Module.Basis ι ℝ (ι → ℝ)) (hv : ∀ j, l j = ℝ ∙ v j) (i : ι) (x : ι → ℝ) :
    x ∈ hyperfaceSpan l i ↔ v.repr x i = 0 := by
  cases nonempty_fintype ι; classical
  constructor
  · intro hx
    refine (iSup₂_le (fun j hj ↦ ?_) : hyperfaceSpan l i ≤ LinearMap.ker (v.coord i)) hx
    rw [hv j, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp [Module.Basis.coord_apply, hj]
  · intro hxi
    rw [← v.sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [hxi]
    · have hle : l j ≤ hyperfaceSpan l i := by
        rw [hyperfaceSpan]; exact le_iSup₂_of_le j hj le_rfl
      exact hle (hv j ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (v j)))

/-- In a line frame, the intersection of all hyperfaces `hyperfaceSpan l j` for `j ≠ i` recovers
the `i`-th line `l i`. -/
theorem iInf_hyperfaceSpan_ne_eq {ι : Type*} [Finite ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) (i : ι) : (⨅ (j : ι) (_ : j ≠ i), hyperfaceSpan l j) = l i := by
  cases nonempty_fintype ι; classical
  obtain ⟨v, hv⟩ := hl.exists_basis
  ext x
  simp only [Submodule.mem_iInf, mem_hyperfaceSpan_basis_iff v hv, hv i,
    Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨v.repr x i, ?_⟩, ?_⟩
  · conv_rhs => rw [← v.sum_repr x]
    symm
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    simp [hx j hj]
  · rintro ⟨c, rfl⟩ j hj; simp [hj]

/-! ### Simplicial cones generated by a line frame -/

/-- The closed simplicial cone `{ ∑ i, c i • v i | ∀ i, 0 ≤ c i }` generated by rays `v`. -/
def coneOfRays {ι : Type*} [Fintype ι] (v : ι → (ι → ℝ)) : Set (ι → ℝ) :=
  { x | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i }

/-- Definitional expansion of `coneOfRays`. -/
theorem coneOfRays_def {ι : Type*} [Fintype ι] (v : ι → (ι → ℝ)) :
    coneOfRays v = { x | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i } := by rfl

/-- The open simplicial cone `{ ∑ i, c i • v i | ∀ i, 0 < c i }` generated by rays `v`. -/
def openConeOfRays {ι : Type*} [Fintype ι] (v : ι → (ι → ℝ)) : Set (ι → ℝ) :=
  { x | ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • v i }

/-- Definitional expansion of `openConeOfRays`. -/
theorem openConeOfRays_def {ι : Type*} [Fintype ι] (v : ι → (ι → ℝ)) :
    openConeOfRays v = { x | ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • v i } := by rfl

private theorem repr_sum_smul {ι : Type*} [Fintype ι] (v : Module.Basis ι ℝ (ι → ℝ))
    (c : ι → ℝ) (i : ι) : v.repr (∑ j, c j • v j) i = c i := by
  classical
  rw [← v.coord_apply, map_sum]; simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- Coordinate characterization of membership in `coneOfRays v` for a basis `v`. -/
theorem mem_coneOfRays_basis_iff {ι : Type*} [Fintype ι]
    (v : Module.Basis ι ℝ (ι → ℝ)) (x : ι → ℝ) :
    x ∈ coneOfRays v ↔ ∀ i, 0 ≤ v.repr x i :=
  ⟨fun ⟨c, hc, hx⟩ i ↦ hx ▸ (repr_sum_smul v c i).symm ▸ hc i,
    fun hx ↦ ⟨fun i ↦ v.repr x i, hx, (v.sum_repr x).symm⟩⟩

/-- Coordinate characterization of membership in `openConeOfRays v` for a basis `v`. -/
theorem mem_openConeOfRays_basis_iff {ι : Type*} [Fintype ι]
    (v : Module.Basis ι ℝ (ι → ℝ)) (x : ι → ℝ) :
    x ∈ openConeOfRays v ↔ ∀ i, 0 < v.repr x i :=
  ⟨fun ⟨c, hc, hx⟩ i ↦ hx ▸ (repr_sum_smul v c i).symm ▸ hc i,
    fun hx ↦ ⟨fun i ↦ v.repr x i, hx, (v.sum_repr x).symm⟩⟩

/-- The open cone `openConeOfRays v` is contained in `coneOfRays v`. -/
theorem openConeOfRays_subset_coneOfRays {ι : Type*} [Fintype ι] (v : ι → (ι → ℝ)) :
    openConeOfRays v ⊆ coneOfRays v := by
  rintro x ⟨c, hc, rfl⟩; exact ⟨c, fun i ↦ (hc i).le, rfl⟩

private theorem coneOfRays_eq_preimage {ι : Type*} [Fintype ι] (v : Module.Basis ι ℝ (ι → ℝ)) :
    coneOfRays v = v.equivFunL ⁻¹' Set.pi Set.univ (fun _ : ι ↦ Set.Ici (0 : ℝ)) := by
  ext x; simp only [mem_coneOfRays_basis_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ici]; rfl

private theorem openConeOfRays_eq_preimage {ι : Type*} [Fintype ι]
    (v : Module.Basis ι ℝ (ι → ℝ)) :
    openConeOfRays v = v.equivFunL ⁻¹' Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)) := by
  ext x; simp only [mem_openConeOfRays_basis_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi]
  rfl

/-- For a basis `v`, `openConeOfRays v` is an open subset of `ι → ℝ`. -/
theorem isOpen_openConeOfRays_basis {ι : Type*} [Fintype ι] (v : Module.Basis ι ℝ (ι → ℝ)) :
    IsOpen (openConeOfRays v) := by
  rw [openConeOfRays_eq_preimage v]
  exact (isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioi)).preimage v.equivFunL.continuous

/-- For a basis `v`, `coneOfRays v` is a closed subset of `ι → ℝ`. -/
theorem isClosed_coneOfRays_basis {ι : Type*} [Fintype ι] (v : Module.Basis ι ℝ (ι → ℝ)) :
    IsClosed (coneOfRays v) := by
  rw [coneOfRays_eq_preimage v]
  exact (isClosed_set_pi (fun _ _ ↦ isClosed_Ici)).preimage v.equivFunL.continuous

/-- For a basis `v`, the topological interior of `coneOfRays v` is `openConeOfRays v`. -/
theorem interior_coneOfRays_basis {ι : Type*} [Fintype ι] (v : Module.Basis ι ℝ (ι → ℝ)) :
    interior (coneOfRays v) = openConeOfRays v := by
  rw [coneOfRays_eq_preimage v, openConeOfRays_eq_preimage v]
  change interior (v.equivFunL.toHomeomorph ⁻¹' _) = v.equivFunL.toHomeomorph ⁻¹' _
  rw [← v.equivFunL.toHomeomorph.preimage_interior, interior_pi_set Set.finite_univ]; simp

/-- Any conical hull `coneOfRays v` is convex over `ℝ`. -/
theorem convex_coneOfRays {ι : Type*} [Fintype ι] (v : ι → (ι → ℝ)) :
    Convex ℝ (coneOfRays v) := by
  rintro x ⟨cx, hcx, rfl⟩ y ⟨cy, hcy, rfl⟩ a b ha hb _
  refine ⟨fun i ↦ a * cx i + b * cy i,
    fun i ↦ add_nonneg (mul_nonneg ha (hcx i)) (mul_nonneg hb (hcy i)), ?_⟩
  simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- The family of closed simplicial cones determined by choosing a nonzero ray generator on each
line `l i`. -/
def simplicialCones {ι : Type*} [Fintype ι] (l : ι → Submodule ℝ (ι → ℝ)) :
    Set (Set (ι → ℝ)) :=
  { C | ∃ v : ι → (ι → ℝ), (∀ i, v i ≠ 0 ∧ l i = ℝ ∙ v i) ∧ C = coneOfRays v }

/-- Definitional expansion of `simplicialCones`. -/
theorem simplicialCones_def {ι : Type*} [Fintype ι] (l : ι → Submodule ℝ (ι → ℝ)) :
    simplicialCones l =
      { C | ∃ v : ι → (ι → ℝ), (∀ i, v i ≠ 0 ∧ l i = ℝ ∙ v i) ∧ C = coneOfRays v } := by rfl

private noncomputable def signedBasis {ι : Type*} (v : Module.Basis ι ℝ (ι → ℝ))
    (σ : ι → Bool) : Module.Basis ι ℝ (ι → ℝ) :=
  v.unitsSMul (fun i ↦ if σ i then 1 else -1)

private theorem signedBasis_apply {ι : Type*} (v : Module.Basis ι ℝ (ι → ℝ))
    (σ : ι → Bool) (i : ι) : signedBasis v σ i = (if σ i then (1 : ℝ) else -1) • v i := by
  rw [signedBasis, Module.Basis.unitsSMul_apply]; cases σ i <;> simp

private theorem signedBasis_repr_apply {ι : Type*} [Finite ι] (v : Module.Basis ι ℝ (ι → ℝ))
    (σ : ι → Bool) (x : ι → ℝ) (i : ι) :
    (signedBasis v σ).repr x i = (if σ i then (1 : ℝ) else -1) * v.repr x i := by
  cases nonempty_fintype ι
  have h1 : v.repr x i = (signedBasis v σ).repr x i * (if σ i then (1 : ℝ) else -1) := by
    conv_lhs => rw [← (signedBasis v σ).sum_repr x]
    simp_rw [signedBasis_apply, smul_smul]
    exact repr_sum_smul v _ i
  rw [h1]; cases σ i <;> simp

private theorem span_signedBasis {ι : Type*} (v : Module.Basis ι ℝ (ι → ℝ))
    (σ : ι → Bool) (i : ι) : (ℝ ∙ signedBasis v σ i) = (ℝ ∙ v i) := by
  dsimp [signedBasis]; rw [Module.Basis.unitsSMul_apply]
  exact Submodule.span_singleton_smul_eq (Units.isUnit _) _

private theorem simplicialCones_eq_range_signedBasis {ι : Type*} [Fintype ι]
    {l : ι → Submodule ℝ (ι → ℝ)} (v : Module.Basis ι ℝ (ι → ℝ)) (hv : ∀ i, l i = ℝ ∙ v i) :
    simplicialCones l = Set.range (fun σ : ι → Bool ↦ coneOfRays (signedBasis v σ)) := by
  classical
  ext C; constructor
  · rintro ⟨w, hw, rfl⟩
    have ha : ∀ i, ∃ a : ℝ, a ≠ 0 ∧ w i = a • v i := fun i ↦ by
      rcases Submodule.mem_span_singleton.mp
        (hv i ▸ (hw i).2 ▸ Submodule.mem_span_singleton_self (w i)) with ⟨a, ha⟩
      exact ⟨a, fun h0 ↦ (hw i).1 (by simpa [h0] using ha.symm), ha.symm⟩
    choose a ha0 haw using ha
    let σ : ι → Bool := fun i ↦ decide (0 < a i)
    refine ⟨σ, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ c i / |a i|, fun i ↦ div_nonneg (hc i) (abs_nonneg _),
        Finset.sum_congr rfl fun i _ ↦ ?_⟩
      rw [signedBasis_apply, haw i, smul_smul, smul_smul]; congr 1
      by_cases hpos : 0 < a i
      · simp [σ, hpos, abs_of_pos hpos, div_mul_cancel₀ _ (ha0 i)]
      · simp [σ, hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (ha0 i))]; field_simp [ha0 i]
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ c i * |a i|, fun i ↦ mul_nonneg (hc i) (abs_nonneg _),
        Finset.sum_congr rfl fun i _ ↦ ?_⟩
      rw [signedBasis_apply, haw i, smul_smul, smul_smul]; congr 1
      by_cases hpos : 0 < a i
      · simp [σ, hpos, abs_of_pos hpos]
      · simp [σ, hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (ha0 i))]
  · rintro ⟨σ, rfl⟩
    exact ⟨signedBasis v σ, fun i ↦ ⟨(signedBasis v σ).ne_zero i, by rw [hv i, span_signedBasis]⟩,
      rfl⟩

private theorem coneOfRays_signedBasis_injective {ι : Type*} [Fintype ι]
    (v : Module.Basis ι ℝ (ι → ℝ)) :
    Function.Injective (fun σ : ι → Bool ↦ coneOfRays (signedBasis v σ)) := by
  classical
  intro σ₁ σ₂ hEq; dsimp only at hEq; funext i
  have hmem : signedBasis v σ₁ i ∈ coneOfRays (signedBasis v σ₂) := by
    rw [← hEq]; refine (mem_coneOfRays_basis_iff (signedBasis v σ₁) _).mpr fun j ↦ ?_
    by_cases hj : j = i <;> simp [hj]
  have hcoord := (mem_coneOfRays_basis_iff (signedBasis v σ₂) _).mp hmem i
  rw [signedBasis_repr_apply, signedBasis_apply] at hcoord
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hcoord
  by_contra hne; cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all <;> linarith

/-- A line frame in `ι → ℝ` determines exactly `2 ^ Fintype.card ι` simplicial cones. -/
theorem ncard_simplicialCones {ι : Type*} [Fintype ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) : (simplicialCones l).ncard = 2 ^ Fintype.card ι := by
  classical
  obtain ⟨v, hv⟩ := hl.exists_basis
  rw [simplicialCones_eq_range_signedBasis v hv,
    Set.ncard_range_of_injective (coneOfRays_signedBasis_injective v),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

/-- Distinct simplicial cones of a line frame have `interior C₁` disjoint from `C₂`. -/
theorem disjoint_interior_of_ne {ι : Type*} [Fintype ι] {l : ι → Submodule ℝ (ι → ℝ)}
    {C₁ C₂ : Set (ι → ℝ)} (hl : IsLineFrame l)
    (hC₁ : C₁ ∈ simplicialCones l) (hC₂ : C₂ ∈ simplicialCones l) (hne : C₁ ≠ C₂) :
    Disjoint (interior C₁) C₂ := by
  obtain ⟨v, hv⟩ := hl.exists_basis
  rw [simplicialCones_eq_range_signedBasis v hv] at hC₁ hC₂
  rcases hC₁ with ⟨σ₁, rfl⟩; rcases hC₂ with ⟨σ₂, rfl⟩
  have hσ : σ₁ ≠ σ₂ := fun h ↦ hne (h ▸ rfl)
  rcases Function.ne_iff.mp hσ with ⟨i, hi⟩
  rw [Set.disjoint_left, interior_coneOfRays_basis]
  intro x hx₁ hx₂
  have h₁ := (mem_openConeOfRays_basis_iff (signedBasis v σ₁) x).mp hx₁ i
  have h₂ := (mem_coneOfRays_basis_iff (signedBasis v σ₂) x).mp hx₂ i
  rw [signedBasis_repr_apply] at h₁ h₂
  cases hσ₁ : σ₁ i <;> cases hσ₂ : σ₂ i <;> simp_all <;> linarith

/-- The union of the interiors of the simplicial cones of a line frame equals the complement of
the coordinate hyperfaces. -/
theorem iUnion_interior_simplicialCones {ι : Type*} [Fintype ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) :
    (⋃ C ∈ simplicialCones l, interior C) = { x | ∀ i, x ∉ hyperfaceSpan l i } := by
  classical
  obtain ⟨v, hv⟩ := hl.exists_basis
  rw [simplicialCones_eq_range_signedBasis v hv, Set.biUnion_range]
  ext x
  simp only [Set.mem_iUnion, interior_coneOfRays_basis, mem_openConeOfRays_basis_iff,
    signedBasis_repr_apply, Set.mem_ofPred_eq, mem_hyperfaceSpan_basis_iff v hv]
  refine ⟨fun ⟨σ, hσ⟩ i hzero ↦ by have hi := hσ i; simp [hzero] at hi, fun hx ↦ ?_⟩
  refine ⟨fun i ↦ decide (0 < v.repr x i), fun i ↦ ?_⟩
  by_cases hpos : 0 < v.repr x i
  · simp [hpos]
  · simp [hpos, lt_of_le_of_ne (not_lt.mp hpos) (hx i)]

/-! ### Irrational cones and frames, Klein polyhedra, sails, and continued fractions -/

/-- A subset `C ⊆ ι → ℝ` is an *irrational simplicial cone* if `C = coneOfRays v` for a basis `v`
whose coordinate hyperfaces meet `integerLattice ι` only at `0`. -/
def IsIrrationalCone {ι : Type*} [Fintype ι] (C : Set (ι → ℝ)) : Prop :=
  ∃ v : Module.Basis ι ℝ (ι → ℝ), C = coneOfRays v ∧
    ∀ i, ((hyperfaceSpan (fun j ↦ ℝ ∙ v j) i : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) ∩
      integerLattice ι = {0}

/-- Definitional equivalence for `IsIrrationalCone`. -/
theorem isIrrationalCone_def {ι : Type*} [Fintype ι] (C : Set (ι → ℝ)) :
    IsIrrationalCone C ↔ ∃ v : Module.Basis ι ℝ (ι → ℝ), C = coneOfRays v ∧
      ∀ i, ((hyperfaceSpan (fun j ↦ ℝ ∙ v j) i : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) ∩
        integerLattice ι = {0} := by rfl

/-- A line frame `l` is an *irrational frame* if each hyperface `hyperfaceSpan l i` intersects
`integerLattice ι` only at `0`. -/
def IsIrrationalFrame {ι : Type*} (l : ι → Submodule ℝ (ι → ℝ)) : Prop :=
  IsLineFrame l ∧ ∀ i, (hyperfaceSpan l i : Set (ι → ℝ)) ∩ integerLattice ι = {0}

/-- Definitional equivalence for `IsIrrationalFrame`. -/
theorem isIrrationalFrame_def {ι : Type*} (l : ι → Submodule ℝ (ι → ℝ)) :
    IsIrrationalFrame l ↔
      IsLineFrame l ∧ ∀ i, (hyperfaceSpan l i : Set (ι → ℝ)) ∩ integerLattice ι = {0} := by rfl

@[simp]
theorem isIrrationalFrame_iff {ι : Type*} {l : ι → Submodule ℝ (ι → ℝ)} :
    IsIrrationalFrame l ↔
      IsLineFrame l ∧ ∀ i, (hyperfaceSpan l i : Set (ι → ℝ)) ∩ integerLattice ι = {0} := by rfl

/-- Every simplicial cone of an irrational frame is an irrational cone. -/
theorem IsIrrationalFrame.isIrrationalCone_of_mem {ι : Type*} [Fintype ι]
    {l : ι → Submodule ℝ (ι → ℝ)} {C : Set (ι → ℝ)}
    (hl : IsIrrationalFrame l) (hC : C ∈ simplicialCones l) : IsIrrationalCone C := by
  obtain ⟨v, hv⟩ := hl.1.exists_basis
  rw [simplicialCones_eq_range_signedBasis v hv] at hC
  rcases hC with ⟨σ, rfl⟩
  refine ⟨signedBasis v σ, rfl, fun i ↦ ?_⟩
  have hfun : (fun j ↦ ℝ ∙ signedBasis v σ j) = l := funext fun j ↦ by rw [span_signedBasis, hv j]
  rw [hfun]; exact hl.2 i

/-- The *Klein polyhedron* of a cone `C` is the convex hull of the nonzero integer lattice points
in `C`. -/
def kleinPolyhedron {ι : Type*} (C : Set (ι → ℝ)) : Set (ι → ℝ) :=
  convexHull ℝ ((C ∩ integerLattice ι) \ {0})

/-- Definitional expansion of `kleinPolyhedron`. -/
theorem kleinPolyhedron_def {ι : Type*} (C : Set (ι → ℝ)) :
    kleinPolyhedron C = convexHull ℝ ((C ∩ integerLattice ι) \ {0}) := by rfl

/-- The *Klein sail* of a cone `C` is the topological frontier of its Klein polyhedron. -/
def kleinSail {ι : Type*} (C : Set (ι → ℝ)) : Set (ι → ℝ) :=
  frontier (kleinPolyhedron C)

/-- Definitional expansion of `kleinSail`. -/
theorem kleinSail_def {ι : Type*} (C : Set (ι → ℝ)) :
    kleinSail C = frontier (kleinPolyhedron C) := by rfl

/-- The *multidimensional continued fraction* associated with a line frame `l` is the union of the
Klein sails across all `2 ^ |ι|` simplicial cones of `l`. -/
def continuedFraction {ι : Type*} [Fintype ι] (l : ι → Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  ⋃ C ∈ simplicialCones l, kleinSail C

/-- Definitional expansion of `continuedFraction`. -/
theorem continuedFraction_def {ι : Type*} [Fintype ι] (l : ι → Submodule ℝ (ι → ℝ)) :
    continuedFraction l = ⋃ C ∈ simplicialCones l, kleinSail C := by rfl

/-- For an irrational cone `C`, the closure of `kleinPolyhedron C` lies strictly inside
`interior C`. -/
theorem closure_kleinPolyhedron_subset_interior {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hC : IsIrrationalCone C) : closure (kleinPolyhedron C) ⊆ interior C := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemp : (C ∩ integerLattice ι) \ {0} = ∅ := by ext z; simp [Subsingleton.elim z 0]
    simp [kleinPolyhedron, hemp]
  rcases hC with ⟨v, rfl, hirr⟩
  rw [interior_coneOfRays_basis]; intro p hp
  let S : Set (ι → ℝ) := (coneOfRays v ∩ integerLattice ι) \ {0}
  have hS_open : S ⊆ openConeOfRays v := fun z ⟨⟨hzC, hzZ⟩, hz0⟩ ↦
    (mem_openConeOfRays_basis_iff v z).mpr fun i ↦
      lt_of_le_of_ne ((mem_coneOfRays_basis_iff v z).mp hzC i) fun hzero ↦ hz0 <| by
        have hzH := (mem_hyperfaceSpan_basis_iff v (fun _ ↦ rfl) i z).mpr hzero.symm
        have hm : z ∈ ((hyperfaceSpan (fun j ↦ ℝ ∙ v j) i : Submodule ℝ (ι → ℝ)) :
            Set (ι → ℝ)) ∩ integerLattice ι := ⟨hzH, hzZ⟩
        rwa [hirr i] at hm
  let φ : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ j : ι, (ContinuousLinearMap.proj j).comp v.equivFunL.toContinuousLinearMap
  have hφ_apply : ∀ y : ι → ℝ, φ y = ∑ j : ι, v.repr y j := fun y ↦ by
    simp [φ, Module.Basis.equivFunL]
  let M : ℝ := 1 + ∑ j : ι, ‖v j‖
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (v j))]
  have hnorm_le : ∀ y ∈ coneOfRays v, ‖y‖ ≤ M * φ y := fun y hy ↦ by
    have hy0 := (mem_coneOfRays_basis_iff v y).mp hy
    calc
      ‖y‖ = ‖∑ j, v.repr y j • v j‖ := by rw [v.sum_repr y]
      _ ≤ ∑ j, ‖v.repr y j • v j‖ := norm_sum_le _ _
      _ = ∑ j, v.repr y j * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy0 j)]
      _ ≤ ∑ j, v.repr y j * M := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [Finset.single_le_sum (fun k _ ↦ norm_nonneg (v k)) (Finset.mem_univ j)])
        (hy0 j)
      _ = M * φ y := by rw [← Finset.sum_mul, mul_comm, hφ_apply]
  let L₀ : ℝ := |φ p| + 1
  let R : ℝ := 2 * M * L₀
  have hSR_fin : (S ∩ Metric.closedBall 0 R).Finite :=
    (integerLattice_inter_closedBall_finite R).subset fun z hz ↦ ⟨hz.1.1.2, hz.2⟩
  let U : Set (ι → ℝ) := { x | φ x < L₀ }
  have hU_open : IsOpen U := isOpen_lt φ.continuous continuous_const
  have hpU : p ∈ U := by change φ p < |φ p| + 1; linarith [le_abs_self (φ p)]
  have hgood_weight : ∀ x ∈ U ∩ kleinPolyhedron (coneOfRays v),
      ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (z : κ → (ι → ℝ)),
        (∀ m, 0 ≤ w m) ∧ (∀ m, z m ∈ S) ∧ x = ∑ m, w m • z m ∧
        (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.univ.filter (fun m ↦ ‖z m‖ ≤ R), w m := by
    rintro x ⟨hxU, hxK⟩
    rw [kleinPolyhedron, convexHull_eq] at hxK
    rcases hxK with ⟨κ, t, w, z, hw0, hw1, hzS, rfl⟩
    have hx_eq : t.centerMass w z = ∑ m : t, w m • z m := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, ← t.sum_attach]; rfl
    refine ⟨t, inferInstance, fun m ↦ w m, fun m ↦ z m, fun m ↦ hw0 m m.property,
      fun m ↦ hzS m m.property, hx_eq, ?_⟩
    have hxφ_lt : φ (t.centerMass w z) < L₀ := hxU
    let good : Finset t := Finset.univ.filter (fun m : t ↦ ‖z m‖ ≤ R)
    let bad : Finset t := Finset.univ.filter (fun m : t ↦ ¬ ‖z m‖ ≤ R)
    have hsum_w : ∑ m : t, w m = 1 := by rw [← hw1, ← t.sum_attach]; rfl
    have hsplit : ∑ m ∈ good, w m + ∑ m ∈ bad, w m = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_w]
    have hbad_le : (∑ m ∈ bad, w m) * (2 * L₀) ≤ φ (t.centerMass w z) := by
      calc
        (∑ m ∈ bad, w m) * (2 * L₀) = ∑ m ∈ bad, w m * (2 * L₀) := Finset.sum_mul _ _ _
        _ ≤ ∑ m ∈ bad, w m * φ (z m) := Finset.sum_le_sum fun m hm ↦ by
          have hmR : R < ‖z m‖ := not_le.mp (Finset.mem_filter.mp hm).2
          have hleM : 2 * M * L₀ < M * φ (z m) :=
            hmR.trans_le (hnorm_le (z m) (hzS m m.property).1.1)
          exact mul_le_mul_of_nonneg_left
            (lt_of_mul_lt_mul_left (by linarith) hM_pos.le).le (hw0 m m.property)
        _ ≤ ∑ m : t, w m * φ (z m) := Finset.sum_le_univ_sum_of_nonneg fun m ↦
          mul_nonneg (hw0 m m.property) (by
            rw [hφ_apply]
            exact Finset.sum_nonneg fun j _ ↦
              (mem_coneOfRays_basis_iff v (z m)).mp (hzS m m.property).1.1 j)
        _ = φ (t.centerMass w z) := by rw [hx_eq, map_sum]; simp [map_smul]
    have hL₀_pos : 0 < L₀ := by positivity
    have h1 : (∑ m ∈ bad, w m) * (2 * L₀) ≤ L₀ := hbad_le.trans hxφ_lt.le
    nlinarith
  have hSR_nonempty : hSR_fin.toFinset.Nonempty := by
    rcases mem_closure_iff.mp hp U hU_open hpU with ⟨x₀, hx₀⟩
    rcases hgood_weight x₀ hx₀ with ⟨κ, _, w, z, _, hzS, _, hgw⟩
    have hne : (Finset.univ.filter (fun m : κ ↦ ‖z m‖ ≤ R)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hgw; norm_num at hgw
    rcases hne with ⟨m, hm⟩
    exact ⟨z m, hSR_fin.mem_toFinset.mpr ⟨hzS m, Metric.mem_closedBall.mpr
      (by simpa using (Finset.mem_filter.mp hm).2)⟩⟩
  rw [mem_openConeOfRays_basis_iff]; intro i
  let img := hSR_fin.toFinset.image (fun z ↦ v.repr z i)
  let δ : ℝ := img.min' (hSR_nonempty.image _)
  have hδ_pos : 0 < δ := by
    rcases Finset.mem_image.mp (img.min'_mem (hSR_nonempty.image _)) with ⟨z, hz, hzeq⟩
    change 0 < img.min' (hSR_nonempty.image _); rw [← hzeq]
    exact (mem_openConeOfRays_basis_iff v z).mp (hS_open (hSR_fin.mem_toFinset.mp hz).1) i
  have hx_bound : ∀ x ∈ U ∩ kleinPolyhedron (coneOfRays v), δ / 2 ≤ v.repr x i := fun x hx ↦ by
    rcases hgood_weight x hx with ⟨κ, _, w, z, hw0, hzS, rfl, hgw⟩
    let good : Finset κ := Finset.univ.filter (fun m : κ ↦ ‖z m‖ ≤ R)
    have hrepr_sum : v.repr (∑ m : κ, w m • z m) i = ∑ m : κ, w m * v.repr (z m) i := by
      simp [map_sum]
    rw [hrepr_sum]
    calc
      δ / 2 = (1 / 2 : ℝ) * δ := by ring
      _ ≤ (∑ m ∈ good, w m) * δ := mul_le_mul_of_nonneg_right hgw hδ_pos.le
      _ = ∑ m ∈ good, w m * δ := Finset.sum_mul _ _ _
      _ ≤ ∑ m ∈ good, w m * v.repr (z m) i := Finset.sum_le_sum fun m hm ↦
        mul_le_mul_of_nonneg_left (img.min'_le _ <| Finset.mem_image_of_mem _ <|
          hSR_fin.mem_toFinset.mpr ⟨hzS m, Metric.mem_closedBall.mpr
            (by simpa using (Finset.mem_filter.mp hm).2)⟩) (hw0 m)
      _ ≤ ∑ m : κ, w m * v.repr (z m) i := Finset.sum_le_univ_sum_of_nonneg fun m ↦
        mul_nonneg (hw0 m) ((mem_coneOfRays_basis_iff v (z m)).mp (hzS m).1.1 i)
  by_contra hlt; push Not at hlt
  have hcoord_cont : Continuous (fun x : ι → ℝ ↦ v.repr x i) :=
    ((ContinuousLinearMap.proj i).comp v.equivFunL.toContinuousLinearMap).continuous
  rcases mem_closure_iff.mp hp (U ∩ { x | v.repr x i < δ / 2 })
    (hU_open.inter (isOpen_lt hcoord_cont continuous_const))
    ⟨hpU, lt_of_le_of_lt hlt (half_pos hδ_pos)⟩ with ⟨x, ⟨hxU, hxlt⟩, hxK⟩
  exact not_le_of_gt hxlt (hx_bound x ⟨hxU, hxK⟩)

/-- For an irrational cone `C`, the Klein sail `kleinSail C` lies inside `interior C`. -/
theorem kleinSail_subset_interior {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hC : IsIrrationalCone C) : kleinSail C ⊆ interior C := by
  exact frontier_subset_closure.trans (closure_kleinPolyhedron_subset_interior hC)

/-- The origin does not belong to `closure (kleinPolyhedron C)` for any irrational cone `C`. -/
theorem zero_notMem_closure_kleinPolyhedron {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hC : IsIrrationalCone C) : (0 : ι → ℝ) ∉ closure (kleinPolyhedron C) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemp : (C ∩ integerLattice ι) \ {0} = ∅ := by ext z; simp [Subsingleton.elim z 0]
    simp [kleinPolyhedron, hemp]
  · intro h0
    obtain ⟨i₀⟩ := hι
    have hint := closure_kleinPolyhedron_subset_interior hC h0
    rcases hC with ⟨v, rfl, _⟩
    rw [interior_coneOfRays_basis, mem_openConeOfRays_basis_iff] at hint
    exact absurd (hint i₀) (by simp)

/-- For an irrational cone `C` in a nonempty coordinate space `ι → ℝ`, every ray through
`x ∈ interior C` intersects `kleinSail C` at some positive scalar multiple `r • x`. -/
theorem exists_pos_smul_mem_kleinSail {ι : Type*} [Fintype ι] [Nonempty ι] {C : Set (ι → ℝ)}
    (hC : IsIrrationalCone C) {x : ι → ℝ} (hx : x ∈ interior C) :
    ∃ r : ℝ, 0 < r ∧ r • x ∈ kleinSail C := by
  classical
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hstep : 0 < δ / (2 * Fintype.card ι) := by positivity
  choose q₀ hq₀_low hq₀_high using fun i : ι ↦
    exists_rat_btwn (show x i - δ / (2 * Fintype.card ι) < x i by linarith)
  let d : ι → ℝ := fun i ↦ x i - q₀ i
  have hd_pos : ∀ i, 0 < d i := fun i ↦ sub_pos.mpr (hq₀_high i)
  have hd_lt : ∀ i, d i < δ / (2 * Fintype.card ι) := fun i ↦ by dsimp [d]; linarith [hq₀_low i]
  let Ssum : ℝ := ∑ j : ι, d j
  have hSsum_lt : Ssum < δ / 2 :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hd_lt j).trans_eq
      (by simp; field_simp)
  obtain ⟨rq, hrq_low, hrq_high⟩ := exists_rat_btwn hSsum_lt
  have hSsum_pos : 0 < Ssum := Finset.sum_pos (fun j _ ↦ hd_pos j) Finset.univ_nonempty
  have hrq_pos : (0 : ℝ) < rq := hSsum_pos.trans hrq_low
  let p : Option ι → ι → ℚ
    | none => q₀
    | some j => Function.update q₀ j (q₀ j + rq)
  let pR : Option ι → ι → ℝ := fun o i ↦ (p o i : ℝ)
  have hd_lt_δ : ∀ i, |-d i| < δ := fun i ↦ by
    have hcard1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
    have hstep_le : δ / (2 * Fintype.card ι) ≤ δ / 2 :=
      div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith)
    rw [abs_neg, abs_of_pos (hd_pos i)]; linarith [hd_lt i]
  have hpR_int : ∀ o : Option ι, pR o ∈ interior C := fun o ↦ by
    refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ_pos).mpr fun i ↦ ?_))
    rw [Real.dist_eq]
    cases o with
    | none => simpa [pR, p, d] using hd_lt_δ i
    | some j =>
      by_cases hij : i = j
      · subst hij
        have h1 : pR (some i) i - x i = (rq : ℝ) - d i := by simp [pR, p, d]; ring
        have hdi_le := Finset.single_le_sum (fun k _ ↦ (hd_pos k).le) (Finset.mem_univ i)
        rw [h1, abs_of_pos (by linarith)]; linarith [hd_pos i]
      · simpa [pR, p, d, Function.update_of_ne hij] using hd_lt_δ i
  let w : Option ι → ℝ
    | none => 1 - Ssum / rq
    | some j => d j / rq
  have hw_nonneg : ∀ o : Option ι, 0 ≤ w o := fun o ↦ by
    cases o with
    | none => linarith [(div_lt_one hrq_pos).mpr hrq_low]
    | some j => exact div_nonneg (hd_pos j).le hrq_pos.le
  have hsum_some : ∑ j : ι, w (some j) = Ssum / rq := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul]; rfl
  have hw_sum : ∑ o : Option ι, w o = 1 := by rw [Fintype.sum_option, hsum_some]; dsimp [w]; ring
  have hw_comb : ∑ o : Option ι, w o • pR o = x := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option]
    have hupd : ∀ j : ι, pR (some j) i = (q₀ i : ℝ) + if j = i then (rq : ℝ) else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [pR, p]
      · simp [pR, p, hji, Function.update_of_ne (Ne.symm hji)]
    simp_rw [hupd, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hite : (∑ j : ι, w (some j) * if j = i then (rq : ℝ) else 0) = w (some i) * rq := by simp
    rw [hite, hsum_some]; dsimp [w, pR, p, d]
    have hrq_ne : (rq : ℝ) ≠ 0 := hrq_pos.ne'
    field_simp [hrq_ne]; ring
  let D : ℕ := ∏ o : Option ι, ∏ i : ι, (p o i).den
  have hT_pos : (0 : ℝ) < D :=
    Nat.cast_pos.mpr (Finset.prod_pos fun o _ ↦ Finset.prod_pos fun i _ ↦ (p o i).den_pos)
  let z : Option ι → ι → ℝ := fun o ↦ (D : ℝ) • pR o
  have hz_mem : ∀ o : Option ι, z o ∈ (C ∩ integerLattice ι) \ {0} := fun o ↦ by
    have hint_o : z o ∈ interior C := by
      rcases hC with ⟨v, rfl, _⟩
      simp_rw [interior_coneOfRays_basis, mem_openConeOfRays_basis_iff] at hpR_int ⊢
      exact fun i ↦ by simpa [z, smul_eq_mul] using mul_pos hT_pos (hpR_int o i)
    have hz_lat : z o ∈ integerLattice ι := by
      have hdvd : ∀ i : ι, (p o i).den ∣ D := fun i ↦
        dvd_trans (Finset.dvd_prod_of_mem (fun k : ι ↦ (p o k).den) (Finset.mem_univ i))
          (Finset.dvd_prod_of_mem (fun u : Option ι ↦ ∏ k : ι, (p u k).den) (Finset.mem_univ o))
      choose k hk using hdvd
      refine ⟨fun i ↦ (k i : ℤ) * (p o i).num, funext fun i ↦ ?_⟩
      simp only [z, pR, Pi.smul_apply, smul_eq_mul]
      have hden_ne : ((p o i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p o i).den_pos.ne'
      rw [Rat.cast_def, hk i]; push_cast; field_simp [hden_ne]
    have hz_ne : z o ≠ 0 := fun h0 ↦ by
      rcases hC with ⟨v, rfl, _⟩
      rw [h0, interior_coneOfRays_basis, mem_openConeOfRays_basis_iff] at hint_o
      obtain ⟨i₀⟩ := ‹Nonempty ι›; exact absurd (hint_o i₀) (by simp)
    exact ⟨⟨interior_subset hint_o, hz_lat⟩, hz_ne⟩
  have hTx_mem : (D : ℝ) • x ∈ kleinPolyhedron C := by
    have hcomb : (D : ℝ) • x = (Finset.univ : Finset (Option ι)).centerMass w z := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      simp_rw [z, smul_comm _ (D : ℝ), ← Finset.smul_sum, hw_comb]
    rw [hcomb, kleinPolyhedron]
    exact Finset.centerMass_mem_convexHull _ (fun o _ ↦ hw_nonneg o)
      (by linarith [hw_sum]) (fun o _ ↦ hz_mem o)
  have hcont_smul : Continuous (fun r : ℝ ↦ r • x) := continuous_id.smul continuous_const
  have h0_pre : (0 : ℝ) ∈ (fun r : ℝ ↦ r • x) ⁻¹' (closure (kleinPolyhedron C))ᶜ := by
    simp [Set.mem_compl_iff, zero_notMem_closure_kleinPolyhedron hC]
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ :=
    Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl.preimage hcont_smul) 0 h0_pre
  let s : ℝ := min (δ₀ / 2) (D : ℝ)
  have hs_pos : 0 < s := lt_min (half_pos hδ₀_pos) hT_pos
  have hs_le : s ≤ (D : ℝ) := min_le_right _ _
  have hs_not : s • x ∉ closure (kleinPolyhedron C) := hball₀ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  by_cases hTf : (D : ℝ) • x ∈ kleinSail C
  · exact ⟨D, hT_pos, hTf⟩
  have hTi : (D : ℝ) • x ∈ interior (kleinPolyhedron C) := by
    have hcl : (D : ℝ) • x ∈ closure (kleinPolyhedron C) := subset_closure hTx_mem
    rw [closure_eq_interior_union_frontier] at hcl; exact hcl.resolve_right hTf
  by_contra! hno
  let γ : Set (ι → ℝ) := (fun r : ℝ ↦ r • x) '' Set.Icc s (D : ℝ)
  have hγ_sub : γ ⊆ interior (kleinPolyhedron C) ∪ (closure (kleinPolyhedron C))ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases hcl : r • x ∈ closure (kleinPolyhedron C)
    · rw [closure_eq_interior_union_frontier] at hcl
      exact Or.inl (hcl.resolve_right (hno r (lt_of_lt_of_le hs_pos hr.1)))
    · exact Or.inr hcl
  have hγ_le := (isPreconnected_Icc.image _ hcont_smul.continuousOn).subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl
    (Disjoint.mono_left interior_subset_closure disjoint_compl_right) hγ_sub
    ⟨(D : ℝ) • x, ⟨D, ⟨hs_le, le_rfl⟩, rfl⟩, hTi⟩
  exact hs_not (interior_subset_closure (hγ_le ⟨s, ⟨le_rfl, hs_le⟩, rfl⟩))

/-- For an irrational frame `l` and any cone `C ∈ simplicialCones l`, the Klein sail `kleinSail C`
equals the intersection `continuedFraction l ∩ C`. -/
theorem kleinSail_eq_continuedFraction_inter {ι : Type*} [Fintype ι]
    {l : ι → Submodule ℝ (ι → ℝ)} {C : Set (ι → ℝ)}
    (hl : IsIrrationalFrame l) (hC : C ∈ simplicialCones l) :
    kleinSail C = continuedFraction l ∩ C := by
  ext x; constructor
  · exact fun hx ↦ ⟨Set.mem_biUnion hC hx,
      interior_subset (kleinSail_subset_interior (hl.isIrrationalCone_of_mem hC) hx)⟩
  · rintro ⟨hxCF, hxC⟩
    rw [continuedFraction, Set.mem_iUnion₂] at hxCF
    rcases hxCF with ⟨C', hC', hxC'⟩
    by_cases hEq : C' = C
    · exact hEq ▸ hxC'
    · exact (Set.disjoint_left.mp (disjoint_interior_of_ne hl.1 hC' hC hEq)
        (kleinSail_subset_interior (hl.isIrrationalCone_of_mem hC') hxC') hxC).elim

/-- For an irrational frame `l` in a nonempty coordinate space `ι → ℝ`, a vector `x` has a
positive scalar multiple in `continuedFraction l` if and only if `x` avoids every hyperface. -/
theorem exists_pos_smul_mem_continuedFraction_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {l : ι → Submodule ℝ (ι → ℝ)} (hl : IsIrrationalFrame l) (x : ι → ℝ) :
    (∃ r : ℝ, 0 < r ∧ r • x ∈ continuedFraction l) ↔ ∀ i, x ∉ hyperfaceSpan l i := by
  constructor
  · rintro ⟨r, _, hrx⟩ i hxi
    rw [continuedFraction, Set.mem_iUnion₂] at hrx
    rcases hrx with ⟨C, hC, hrxC⟩
    have hint : r • x ∈ ⋃ C' ∈ simplicialCones l, interior C' :=
      Set.mem_biUnion hC (kleinSail_subset_interior (hl.isIrrationalCone_of_mem hC) hrxC)
    rw [iUnion_interior_simplicialCones hl.1] at hint
    exact hint i (Submodule.smul_mem (hyperfaceSpan l i) r hxi)
  · intro hx
    have hint : x ∈ ⋃ C ∈ simplicialCones l, interior C := by
      rw [iUnion_interior_simplicialCones hl.1]; exact hx
    rcases Set.mem_iUnion₂.mp hint with ⟨C, hC, hxC⟩
    obtain ⟨r, hr, hrx⟩ := exists_pos_smul_mem_kleinSail (hl.isIrrationalCone_of_mem hC) hxC
    exact ⟨r, hr, Set.mem_biUnion hC hrx⟩

/-! ### Action of `GL(ι, ℤ)` and symmetry characterization -/

/-- The continuous linear automorphism of `ι → ℝ` induced by `G ∈ Matrix.GeneralLinearGroup ι ℤ`
via matrix-vector multiplication. -/
noncomputable def glZLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  (Matrix.GeneralLinearGroup.toLin
    (G.map (Int.castRingHom ℝ))).toLinearEquiv.toContinuousLinearEquiv

@[simp]
theorem glZLinearEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) (x : ι → ℝ) :
    glZLinearEquiv G x = (G.val.map (Int.cast : ℤ → ℝ)).mulVec x := by simp [glZLinearEquiv]

@[simp]
theorem glZLinearEquiv_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    glZLinearEquiv (1 : Matrix.GeneralLinearGroup ι ℤ) =
      ContinuousLinearEquiv.refl ℝ (ι → ℝ) := by ext x i; simp

@[simp]
theorem glZLinearEquiv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₁ G₂ : Matrix.GeneralLinearGroup ι ℤ) :
    glZLinearEquiv (G₁ * G₂) = (glZLinearEquiv G₂).trans (glZLinearEquiv G₁) := by
  have hmap : (G₁.val * G₂.val).map (Int.cast : ℤ → ℝ) =
      (G₁.val.map Int.cast) * (G₂.val.map Int.cast) := by ext r s; simp [Matrix.mul_apply]
  ext x i; simp [ContinuousLinearEquiv.trans_apply, Matrix.mulVec_mulVec, hmap]

@[simp]
theorem glZLinearEquiv_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) :
    (glZLinearEquiv G).symm = glZLinearEquiv G⁻¹ := by
  ext x i
  have h1 : (glZLinearEquiv G) ((glZLinearEquiv G⁻¹) x) = x := by
    have hmul := congr_arg (fun e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) ↦ e x) (glZLinearEquiv_mul G G⁻¹)
    simpa [ContinuousLinearEquiv.trans_apply] using hmul.symm
  exact congr_fun ((glZLinearEquiv G).symm_apply_eq.mpr h1.symm) i

/-- Every `G ∈ GL(ι, ℤ)` maps `integerLattice ι` bijectively onto itself. -/
theorem glZLinearEquiv_image_integerLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) :
    glZLinearEquiv G '' integerLattice ι = integerLattice ι := by
  have hsub : ∀ H : Matrix.GeneralLinearGroup ι ℤ,
      glZLinearEquiv H '' integerLattice ι ⊆ integerLattice ι := by
    rintro H _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨H.val.mulVec z, by ext i; simp [Matrix.mulVec, dotProduct]⟩
  refine Set.Subset.antisymm (hsub G) fun y hy ↦
    ⟨glZLinearEquiv G⁻¹ y, hsub G⁻¹ ⟨y, hy, rfl⟩, ?_⟩
  rw [← glZLinearEquiv_symm, ContinuousLinearEquiv.apply_symm_apply]

/-- `glZLinearEquiv G` maps `kleinPolyhedron C` onto `kleinPolyhedron (glZLinearEquiv G '' C)`. -/
theorem glZLinearEquiv_image_kleinPolyhedron {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) (C : Set (ι → ℝ)) :
    glZLinearEquiv G '' kleinPolyhedron C = kleinPolyhedron (glZLinearEquiv G '' C) := by
  let e := glZLinearEquiv G
  have himg : e '' ((C ∩ integerLattice ι) \ {0}) = ((e '' C) ∩ integerLattice ι) \ {0} := by
    rw [Set.image_sdiff e.bijective.injective, Set.image_inter e.bijective.injective,
      glZLinearEquiv_image_integerLattice G, Set.image_singleton, map_zero]
  rw [kleinPolyhedron, kleinPolyhedron, ← himg]
  exact e.toLinearMap.image_convexHull _

/-- `glZLinearEquiv G` maps `kleinSail C` onto `kleinSail (glZLinearEquiv G '' C)`. -/
theorem glZLinearEquiv_image_kleinSail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) (C : Set (ι → ℝ)) :
    glZLinearEquiv G '' kleinSail C = kleinSail (glZLinearEquiv G '' C) := by
  rw [kleinSail, kleinSail, ← glZLinearEquiv_image_kleinPolyhedron]
  exact (glZLinearEquiv G).toHomeomorph.image_frontier (kleinPolyhedron C)

private theorem linearEquiv_image_coneOfRays {ι : Type*} [Fintype ι]
    (e : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (v : ι → (ι → ℝ)) :
    e '' coneOfRays v = coneOfRays (fun i ↦ e (v i)) := by
  ext y; constructor
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, by simp [map_sum, map_smul]⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨∑ i, c i • v i, ⟨c, hc, rfl⟩, by simp [map_sum, map_smul]⟩

/-- `glZLinearEquiv G` maps `continuedFraction l` onto the continued fraction of the transformed
line family `i ↦ Submodule.map (glZLinearEquiv G).toLinearMap (l i)`. -/
theorem glZLinearEquiv_image_continuedFraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.GeneralLinearGroup ι ℤ) (l : ι → Submodule ℝ (ι → ℝ)) :
    glZLinearEquiv G '' continuedFraction l =
      continuedFraction (fun i ↦ Submodule.map (glZLinearEquiv G).toLinearMap (l i)) := by
  let e := glZLinearEquiv G
  have hcones : simplicialCones (fun i ↦ Submodule.map e.toLinearMap (l i)) =
      (fun C ↦ e '' C) '' simplicialCones l := by
    ext C'; constructor
    · rintro ⟨w, hw, rfl⟩; dsimp only at hw
      refine ⟨coneOfRays (fun i ↦ e.symm (w i)), ⟨fun i ↦ e.symm (w i), fun i ↦ ?_, rfl⟩, ?_⟩
      · refine ⟨fun h0 ↦ (hw i).1 (by simpa using congrArg e h0), ?_⟩
        apply Submodule.map_injective_of_injective e.injective
        rw [(hw i).2, Submodule.map_span, Set.image_singleton]
        change ℝ ∙ w i = ℝ ∙ e (e.symm (w i)); rw [e.apply_symm_apply]
      · dsimp only; rw [linearEquiv_image_coneOfRays]
        congr 1; funext i; exact e.apply_symm_apply (w i)
    · rintro ⟨C, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨fun i ↦ e (v i), fun i ↦ ⟨?_, ?_⟩, linearEquiv_image_coneOfRays e v⟩
      · exact fun h0 ↦ (hv i).1 (e.injective (by simpa using h0))
      · dsimp only; rw [(hv i).2, Submodule.map_span, Set.image_singleton]; rfl
  change e '' continuedFraction l =
    continuedFraction (fun i ↦ Submodule.map e.toLinearMap (l i))
  rw [continuedFraction, continuedFraction, hcones, Set.biUnion_image, Set.image_iUnion]
  simp_rw [Set.image_iUnion, e, glZLinearEquiv_image_kleinSail]

private theorem exists_submodule_le_of_subset_biUnion {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (W : ι → Submodule ℝ E) :
    ∀ s : Finset ι, (V : Set E) ⊆ (⋃ j ∈ s, (W j : Set E)) → ∃ j ∈ s, V ≤ W j := by
  classical
  intro s; induction s using Finset.induction with
  | empty =>
    intro hsub
    have h0 : (0 : E) ∈ (⋃ j ∈ (∅ : Finset ι), (W j : Set E)) := hsub V.zero_mem
    simp at h0
  | @insert j₀ s _ ih =>
    intro hsub
    by_cases hVj₀ : V ≤ W j₀
    · exact ⟨j₀, Finset.mem_insert_self j₀ s, hVj₀⟩
    by_cases hVs : (V : Set E) ⊆ ⋃ j ∈ s, (W j : Set E)
    · rcases ih hVs with ⟨j, hjs, hVj⟩; exact ⟨j, Finset.mem_insert_of_mem hjs, hVj⟩
    exfalso
    rcases Set.not_subset.mp hVj₀ with ⟨x, hxV, hxnot⟩
    rcases Set.not_subset.mp hVs with ⟨y, hyV, hynot_u⟩
    have hynot : ∀ j ∈ s, y ∉ W j := fun j hjs hyj ↦ hynot_u (Set.mem_biUnion hjs hyj)
    have hyj₀ : y ∈ W j₀ := by
      have hmem := hsub hyV; simp only [Finset.mem_insert, Set.mem_iUnion] at hmem
      rcases hmem with ⟨j, rfl | hjs, hyj⟩
      · exact hyj
      · exact (hynot j hjs hyj).elim
    let c : Fin (s.card + 1) → ℝ := fun k ↦ (k : ℕ) + 1
    have hc_ne : ∀ k, c k ≠ 0 := fun k ↦ by positivity
    have hline_s : ∀ k : Fin (s.card + 1), ∃ j : s, y + c k • x ∈ W j := fun k ↦ by
      have hmem := hsub (V.add_mem hyV (V.smul_mem (c k) hxV))
      simp only [Finset.mem_insert, Set.mem_iUnion] at hmem
      rcases hmem with ⟨j, rfl | hjs, hkj⟩
      · exfalso
        have hcx : c k • x ∈ W j := by simpa using (W j).sub_mem hkj hyj₀
        exact hxnot (by simpa [smul_smul, inv_mul_cancel₀ (hc_ne k)] using
          (W j).smul_mem (c k)⁻¹ hcx)
      · exact ⟨⟨j, hjs⟩, hkj⟩
    choose f hf using hline_s
    obtain ⟨k₁, k₂, hk_ne, hfk⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt f (by simp : Fintype.card s < _)
    have hm₁ : y + c k₁ • x ∈ W (f k₁) := hf k₁
    have hm₂ : y + c k₂ • x ∈ W (f k₁) := hfk ▸ hf k₂
    have hdiff : (c k₁ - c k₂) • x ∈ W (f k₁) := by
      simpa [sub_smul] using (W (f k₁)).sub_mem hm₁ hm₂
    have hsub_ne : c k₁ - c k₂ ≠ 0 := fun h0 ↦
      hk_ne (Fin.ext (Nat.cast_injective (R := ℝ) (by dsimp [c] at h0; linarith)))
    have hxj : x ∈ W (f k₁) := by
      simpa [smul_smul, inv_mul_cancel₀ hsub_ne] using (W (f k₁)).smul_mem (c k₁ - c k₂)⁻¹ hdiff
    exact hynot (f k₁).val (f k₁).property
      (by simpa using (W (f k₁)).sub_mem hm₁ ((W (f k₁)).smul_mem (c k₁) hxj))

private theorem finrank_hyperfaceSpan {ι : Type*} [Fintype ι] {l : ι → Submodule ℝ (ι → ℝ)}
    (hl : IsLineFrame l) (i : ι) :
    Module.finrank ℝ (hyperfaceSpan l i) + 1 = Fintype.card ι := by
  obtain ⟨v, hv⟩ := hl.exists_basis
  have hcompl : IsCompl (hyperfaceSpan l i) (l i) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]; constructor
      · rintro ⟨hxH, hxl⟩
        rw [mem_hyperfaceSpan_basis_iff v hv i x] at hxH
        rcases Submodule.mem_span_singleton.mp (hv i ▸ hxl) with ⟨c, rfl⟩
        have hc : c = 0 := by simpa using hxH
        simp [hc]
      · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff, ← hl.2]; refine iSup_le fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; exact le_sup_right
      · exact (show l j ≤ hyperfaceSpan l i by
          rw [hyperfaceSpan]; exact le_iSup₂_of_le j hj le_rfl).trans le_sup_left
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rwa [hl.1 i, Module.finrank_pi] at hsum

private theorem mem_map_equiv_iff {ι : Type*} (e : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (S : Submodule ℝ (ι → ℝ)) (y : ι → ℝ) :
    y ∈ Submodule.map e.toLinearMap S ↔ e.symm y ∈ S :=
  ⟨fun ⟨z, hz, hzy⟩ ↦ (show e.symm y = z by rw [← hzy]; exact e.symm_apply_apply z) ▸ hz,
    fun hz ↦ ⟨e.symm y, hz, e.apply_symm_apply y⟩⟩

private theorem coneOfRays_comp_perm {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → (ι → ℝ)) : coneOfRays (fun i ↦ v (σ i)) = coneOfRays v := by
  ext x; simp only [coneOfRays, Set.mem_ofPred_eq]; constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun k ↦ c (σ.symm k), fun k ↦ hc (σ.symm k),
      (Equiv.sum_comp σ.symm (fun i ↦ c i • v (σ i))).symm.trans (by simp)⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i ↦ c (σ i), fun i ↦ hc (σ i), (Equiv.sum_comp σ (fun k ↦ c k • v k)).symm⟩

/-- An integer matrix `G ∈ GL(ι, ℤ)` preserves the multidimensional continued fraction
`continuedFraction l` of an irrational frame `l` if and only if `glZLinearEquiv G` permutes the
frame lines `l i`. -/
theorem glZLinearEquiv_image_continuedFraction_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : ι → Submodule ℝ (ι → ℝ)} (hl : IsIrrationalFrame l)
    (G : Matrix.GeneralLinearGroup ι ℤ) :
    glZLinearEquiv G '' continuedFraction l = continuedFraction l ↔
      ∃ σ : Equiv.Perm ι, ∀ i, Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (σ i) := by
  let e := glZLinearEquiv G
  constructor
  · intro hcf
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨Equiv.refl ι, fun i ↦ (IsEmpty.false i).elim⟩
    have hcomp : ∀ y : ι → ℝ, (∃ i, y ∈ Submodule.map e.toLinearMap (hyperfaceSpan l i)) ↔
        (∃ j, y ∈ hyperfaceSpan l j) := fun y ↦ by
      rw [← not_iff_not]; push Not
      simp_rw [mem_map_equiv_iff]
      rw [← exists_pos_smul_mem_continuedFraction_iff hl (e.symm y),
        ← exists_pos_smul_mem_continuedFraction_iff hl y]
      refine exists_congr fun r ↦ and_congr_right fun _ ↦ ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · have himg : e (r • e.symm y) ∈ e '' continuedFraction l := ⟨_, hmem, rfl⟩
        rwa [map_smul, e.apply_symm_apply, hcf] at himg
      · rcases hcf ▸ hmem with ⟨z, hz, hzy⟩
        exact (e.injective (by rw [map_smul, e.apply_symm_apply, hzy]) : r • e.symm y = z) ▸ hz
    have hτ_ex : ∀ i : ι, ∃ j : ι,
        Submodule.map e.toLinearMap (hyperfaceSpan l i) = hyperfaceSpan l j := fun i ↦ by
      have hsub : ((Submodule.map e.toLinearMap (hyperfaceSpan l i) : Submodule ℝ (ι → ℝ)) :
          Set (ι → ℝ)) ⊆ ⋃ j ∈ (Finset.univ : Finset ι), (hyperfaceSpan l j : Set (ι → ℝ)) :=
        fun y hy ↦ let ⟨j, hj⟩ := (hcomp y).mp ⟨i, hy⟩; Set.mem_biUnion (Finset.mem_univ j) hj
      rcases exists_submodule_le_of_subset_biUnion _ _ Finset.univ hsub with ⟨j, _, hle⟩
      refine ⟨j, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
      have hfr1 := finrank_hyperfaceSpan hl.1 i
      have hfr2 := finrank_hyperfaceSpan hl.1 j
      have hmap := e.toLinearEquiv.finrank_map_eq (hyperfaceSpan l i)
      omega
    choose τ hτ using hτ_ex
    have hH_inj : Function.Injective (hyperfaceSpan l) := by
      obtain ⟨v, hv⟩ := hl.1.exists_basis
      intro i₁ i₂ hEq; by_contra hne
      have hmem : v i₁ ∈ hyperfaceSpan l i₂ := by
        rw [mem_hyperfaceSpan_basis_iff v hv i₂]; simp [hne]
      rw [← hEq, mem_hyperfaceSpan_basis_iff v hv i₁] at hmem; simp at hmem
    have hτ_inj : Function.Injective τ := fun i₁ i₂ hEq ↦ hH_inj
      (Submodule.map_injective_of_injective e.injective (by rw [hτ i₁, hEq, ← hτ i₂]))
    let σ : Equiv.Perm ι := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
    have hσ : ∀ j, Submodule.map e.toLinearMap (hyperfaceSpan l j) = hyperfaceSpan l (σ j) := hτ
    refine ⟨σ, fun i ↦ ?_⟩
    ext y
    rw [mem_map_equiv_iff, ← iInf_hyperfaceSpan_ne_eq hl.1 i,
      ← iInf_hyperfaceSpan_ne_eq hl.1 (σ i)]
    simp only [Submodule.mem_iInf]
    refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ ?_⟩
    · have hj : σ.symm k ≠ i := fun hji ↦ hk (by simp [← hji])
      have hyH : y ∈ Submodule.map e.toLinearMap (hyperfaceSpan l (σ.symm k)) :=
        (mem_map_equiv_iff e _ y).mpr (h (σ.symm k) hj)
      rw [hσ] at hyH; simpa using hyH
    · exact (mem_map_equiv_iff e _ y).mp (by rw [hσ j]; exact h (σ j) (σ.injective.ne hj))
  · rintro ⟨σ, hσ⟩
    rw [glZLinearEquiv_image_continuedFraction]
    have hcones : simplicialCones (fun i ↦ Submodule.map e.toLinearMap (l i)) =
        simplicialCones l := by
      ext C; constructor
      · rintro ⟨w, hw, rfl⟩; dsimp only at hw
        refine ⟨fun k ↦ w (σ.symm k), fun k ↦ ⟨(hw _).1, ?_⟩,
          (coneOfRays_comp_perm σ.symm w).symm⟩
        have hk := hσ (σ.symm k); simp only [Equiv.apply_symm_apply] at hk
        change l k = ℝ ∙ w (σ.symm k); rw [← hk]; exact (hw (σ.symm k)).2
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun i ↦ v (σ i), fun i ↦ ⟨(hv (σ i)).1, ?_⟩, (coneOfRays_comp_perm σ v).symm⟩
        dsimp only; change Submodule.map (glZLinearEquiv G).toLinearMap (l i) = ℝ ∙ v (σ i)
        rw [hσ i, (hv (σ i)).2]
    change continuedFraction (fun i ↦ Submodule.map e.toLinearMap (l i)) = continuedFraction l
    rw [continuedFraction, continuedFraction, hcones]

/-! ### Concrete two-dimensional irrational frame -/

private theorem span_sqrtTwo_inter_integerLattice (s : ℝ)
    (hs : s = Real.sqrt 2 ∨ s = -Real.sqrt 2) :
    ((ℝ ∙ (![1, s] : Fin 2 → ℝ) : Submodule ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩
      integerLattice (Fin 2) = {0} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton,
    mem_integerLattice_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, zero_smul _ _⟩, ⟨0, by ext; simp⟩⟩⟩
  rintro ⟨⟨c, rfl⟩, ⟨z, hz⟩⟩
  have hc0 : c = (z 0 : ℝ) := by simpa using (congr_fun hz 0).symm
  have hc1 : c * s = (z 1 : ℝ) := by simpa using (congr_fun hz 1).symm
  have hz0 : z 0 = 0 := by
    by_contra hne
    have hz0R : (z 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    rcases hs with rfl | rfl
    · exact irrational_sqrt_two.ne_rational (z 1) (z 0)
        (by rw [hc0] at hc1; field_simp [hz0R]; linarith)
    · exact irrational_sqrt_two.ne_rational (-z 1) (z 0)
        (by rw [hc0] at hc1; rw [Int.cast_neg]; field_simp [hz0R]; linarith)
  simp [hc0, hz0]

/-- Non-vacuity check: the two-dimensional frame spanned by `(1, √2)` and `(1, -√2)` in
`Fin 2 → ℝ` is an irrational frame. -/
theorem isIrrationalFrame_sqrtTwo :
    IsIrrationalFrame
      (fun i : Fin 2 ↦ if i = 0 then ℝ ∙ ![1, Real.sqrt 2] else ℝ ∙ ![1, -Real.sqrt 2]) := by
  let u : Fin 2 → Fin 2 → ℝ :=
    fun i ↦ if i = 0 then ![1, Real.sqrt 2] else ![1, -Real.sqrt 2]
  have hfun : (fun i : Fin 2 ↦ if i = 0 then ℝ ∙ ![1, Real.sqrt 2] else ℝ ∙ ![1, -Real.sqrt 2]) =
      fun i ↦ ℝ ∙ u i := by funext i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  rw [hfun]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two, u] using congr_fun hc 0
    have hc1 : c 0 * Real.sqrt 2 + -(c 1 * Real.sqrt 2) = 0 := by
      simpa [Fin.sum_univ_two, u] using congr_fun hc 1
    have hsub0 : c 0 - c 1 = 0 :=
      (mul_eq_zero.mp (show (c 0 - c 1) * Real.sqrt 2 = 0 by linarith)).resolve_right hsqrt_ne
    rw [Fin.forall_fin_two]; exact ⟨by linarith, by linarith⟩
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  refine ⟨by rw [← Module.Basis.coe_mk hli hspan.ge]; exact isLineFrame_of_basis _, ?_⟩
  rw [Fin.forall_fin_two]
  have hH0 : hyperfaceSpan (fun j ↦ ℝ ∙ u j) 0 = ℝ ∙ ![1, -Real.sqrt 2] := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (le_iSup₂_of_le 1 one_ne_zero le_rfl)
    revert hj; revert j; rw [Fin.forall_fin_two]
    exact ⟨fun h ↦ (h rfl).elim, fun _ ↦ le_rfl⟩
  have hH1 : hyperfaceSpan (fun j ↦ ℝ ∙ u j) 1 = ℝ ∙ ![1, Real.sqrt 2] := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (le_iSup₂_of_le 0 zero_ne_one le_rfl)
    revert hj; revert j; rw [Fin.forall_fin_two]
    exact ⟨fun _ ↦ le_rfl, fun h ↦ (h rfl).elim⟩
  exact ⟨hH0 ▸ span_sqrtTwo_inter_integerLattice _ (Or.inr rfl),
    hH1 ▸ span_sqrtTwo_inter_integerLattice _ (Or.inl rfl)⟩

end KleinPolyhedron
