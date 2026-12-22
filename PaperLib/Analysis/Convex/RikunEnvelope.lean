/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Rikun's Separable Convex Envelope Theorem and Graph Hull Decomposition

Dual concave-envelope theory over arbitrary subsets, vertical fiber characterization of the convex
hull of a bounded graph, and Rikun's (1997) separable convex-envelope additivity theorem for sums
coupled through a shared simplex variable:

1. **Concave envelope and bounded graph (`Convex.concaveEnvelopeOf`, `Convex.boundedGraph`)**:
   duality `concaveEnvelopeOf S f x = -convexEnvelopeOf S (-f) x`, concavity on `convexHull ℝ S`,
   majorization on `S`, reverse Jensen bound, ordering `convexEnvelopeOf ≤ concaveEnvelopeOf`,
   Carathéodory attainment, and the fiber theorem `mem_convexHull_boundedGraph_iff`.
2. **Closed-simplex polytope and barycentric uniqueness**:
   `closedInterior_eq_convexHull_range`, `isPolytope_closedInterior`, `convex_closedInterior`,
   `isCompact_closedInterior`, `barycentric_eq_of_sum_smul_eq`, and
   `existsUnique_barycentric_closedInterior` for `Affine.Simplex ℝ E₀ m`.
3. **Rikun's separable convex-envelope theorem**
   (`Convex.convexEnvelopeOf_sum_eq_of_simplex_concaveOn`): over `s.closedInterior ×ˢ Set.univ.pi P`
   for `s : Affine.Simplex ℝ E₀ m` and compact convex blocks `P i`, if each continuous `ω i` is
   concave in `x₀` for fixed `yᵢ ∈ P i`, then `convexEnvelopeOf` commutes with summation.
4. **Specializations, graph-hull decomposition, and sharpness counterexample**:
   polytope blocks (`convexEnvelopeOf_sum_eq_of_simplex_isPolytope`), concave-envelope duals
   (`concaveEnvelopeOf_sum_eq_of_simplex_convexOn`), affine-in-`x₀` bounded-graph convex hulls
   (`convexHull_boundedGraph_sum_eq_of_simplex_affine`), compact intervals `[l₀, u₀]`
   (`simplexOfIcc`, `convexHull_boundedGraph_sum_eq_of_Icc_affine`), disjoint Cartesian products
   (`convexEnvelopeOf_sum_eq_of_pi`, `convexHull_boundedGraph_sum_eq_of_pi`), and the unit-square
   counterexample (`exists_square_not_convexEnvelopeOf_sum_eq`).

## Main declarations

* `Convex.concaveEnvelopeOf`, `Convex.concaveEnvelopeOf_def`, `Convex.concaveEnvelopeOf_apply`,
  `Convex.concaveEnvelopeOf_neg`, `Convex.concaveEnvelopeOf_singleton`,
  `Convex.concaveOn_concaveEnvelopeOf`, `Convex.le_concaveEnvelopeOf_of_mem`,
  `Convex.concaveEnvelopeOf_ge_sum_of_convexComb`, `Convex.convexEnvelopeOf_le_concaveEnvelopeOf`,
  `Convex.exists_caratheodory_concaveEnvelopeOf`.
* `Convex.boundedGraph`, `Convex.boundedGraph_def`, `Convex.mem_boundedGraph_iff`,
  `Convex.mem_convexHull_boundedGraph_iff`, `Convex.mem_convexHull_boundedGraph_iff_of_convex`.
* `Convex.closedInterior_eq_convexHull_range`, `Convex.isPolytope_closedInterior`,
  `Convex.convex_closedInterior`, `Convex.isCompact_closedInterior`,
  `Convex.barycentric_eq_of_sum_smul_eq`, `Convex.existsUnique_barycentric_closedInterior`.
* `Convex.convexEnvelopeOf_sum_eq_of_simplex_concaveOn`,
  `Convex.convexEnvelopeOf_sum_eq_of_simplex_isPolytope`,
  `Convex.concaveEnvelopeOf_sum_eq_of_simplex_convexOn`,
  `Convex.concaveEnvelopeOf_sum_eq_of_simplex_isPolytope`,
  `Convex.convexHull_boundedGraph_sum_eq_of_simplex_affine`.
* `Convex.simplexOfIcc`, `Convex.closedInterior_simplexOfIcc`,
  `Convex.convexEnvelopeOf_sum_eq_of_Icc_concaveOn`,
  `Convex.concaveEnvelopeOf_sum_eq_of_Icc_convexOn`,
  `Convex.convexHull_boundedGraph_sum_eq_of_Icc_affine`,
  `Convex.convexEnvelopeOf_sum_eq_of_pi`, `Convex.concaveEnvelopeOf_sum_eq_of_pi`,
  `Convex.convexHull_boundedGraph_sum_eq_of_pi`,
  `Convex.exists_square_not_convexEnvelopeOf_sum_eq`.

## References

* Gabor Riccardi, Ambrogio Maria Bernardelli, Stefano Gualandi, *Theoretical Perspectives on
  Jabr-Type Convex Relaxations for AC Optimal Power Flow*, arXiv:2604.00664 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Finset

namespace Convex

/-! ### 1. Concave Envelope Dual API and Graph Convex-Hull Fiber Characterization -/

section ConcaveEnvelopeBasic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The canonical concave envelope of `f : E → ℝ` over a possibly nonconvex domain `S : Set E`,
defined by duality as `-convexEnvelopeOf S (-f) x`. -/
noncomputable def concaveEnvelopeOf (S : Set E) (f : E → ℝ) (x : E) : ℝ :=
  -convexEnvelopeOf S (-f) x

/-- Unapplied definitional expansion of `Convex.concaveEnvelopeOf`. -/
theorem concaveEnvelopeOf_def (S : Set E) (f : E → ℝ) :
    concaveEnvelopeOf S f = fun x ↦ -convexEnvelopeOf S (-f) x := by rfl

/-- Pointwise evaluation of `Convex.concaveEnvelopeOf` in terms of `Convex.convexEnvelopeOf`. -/
theorem concaveEnvelopeOf_apply (S : Set E) (f : E → ℝ) (x : E) :
    concaveEnvelopeOf S f x = -convexEnvelopeOf S (-f) x := by rfl

@[simp, grind =]
theorem concaveEnvelopeOf_neg (S : Set E) (f : E → ℝ) (x : E) :
    concaveEnvelopeOf S (-f) x = -convexEnvelopeOf S f x := by
  simp [concaveEnvelopeOf_apply]

/-- Congruence of `Convex.concaveEnvelopeOf` under pointwise equality on `S`. -/
theorem concaveEnvelopeOf_congr {S : Set E} {f₁ f₂ : E → ℝ} (hf : Set.EqOn f₁ f₂ S) (x : E) :
    concaveEnvelopeOf S f₁ x = concaveEnvelopeOf S f₂ x := by
  rw [concaveEnvelopeOf_apply, concaveEnvelopeOf_apply]
  exact congrArg Neg.neg (convexEnvelopeOf_congr (fun y hy ↦ congrArg Neg.neg (hf hy)) x)

end ConcaveEnvelopeBasic

section ConcaveEnvelopeProps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {f f₁ f₂ g : E → ℝ}

private lemma bddBelow_neg_image {X : Type*} {A : Set X} {h : X → ℝ} (hb : BddAbove (h '' A)) :
    BddBelow ((-h) '' A) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨-M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact neg_le_neg (hM ⟨x, hx, rfl⟩)

@[simp, grind =]
theorem concaveEnvelopeOf_singleton (f : E → ℝ) (x : E) :
    concaveEnvelopeOf ({x} : Set E) f x = f x := by simp [concaveEnvelopeOf_apply]

/-- `concaveEnvelopeOf S f` is concave on `convexHull ℝ S` whenever `f` is bounded above on `S`. -/
theorem concaveOn_concaveEnvelopeOf (hb : BddAbove (f '' S)) :
    ConcaveOn ℝ (convexHull ℝ S) (concaveEnvelopeOf S f) := by
  rw [concaveEnvelopeOf_def]
  exact (convexOn_convexEnvelopeOf (bddBelow_neg_image hb)).neg

/-- At every `x ∈ S`, if `f` is bounded above on `S`, then `f x ≤ concaveEnvelopeOf S f x`. -/
theorem le_concaveEnvelopeOf_of_mem (hb : BddAbove (f '' S)) {x : E} (hx : x ∈ S) :
    f x ≤ concaveEnvelopeOf S f x := by
  rw [concaveEnvelopeOf_apply]
  have h := convexEnvelopeOf_le_of_mem (bddBelow_neg_image hb) hx
  simp only [Pi.neg_apply] at h; linarith

/-- Every function `g` concave on `convexHull ℝ S` that majorizes `f` on `S` bounds
`concaveEnvelopeOf S f` from above on `convexHull ℝ S`. -/
theorem concaveEnvelopeOf_le_of_concaveOn (hg : ConcaveOn ℝ (convexHull ℝ S) g)
    (hfg : ∀ x ∈ S, f x ≤ g x) {x : E} (hx : x ∈ convexHull ℝ S) :
    concaveEnvelopeOf S f x ≤ g x := by
  rw [concaveEnvelopeOf_apply]
  have h := le_convexEnvelopeOf_of_mem (f := -f) ⟨hg.neg, fun y hy ↦ neg_le_neg (hfg y hy)⟩ hx
  simp only [Pi.neg_apply] at h; linarith

/-- Monotonicity of `concaveEnvelopeOf` in the majorized function on `convexHull ℝ S`. -/
theorem concaveEnvelopeOf_mono_fun (hb₂ : BddAbove (f₂ '' S)) (hle : ∀ x ∈ S, f₁ x ≤ f₂ x)
    {x : E} (hx : x ∈ convexHull ℝ S) :
    concaveEnvelopeOf S f₁ x ≤ concaveEnvelopeOf S f₂ x := by
  rw [concaveEnvelopeOf_apply, concaveEnvelopeOf_apply]
  exact neg_le_neg (convexEnvelopeOf_mono_fun (bddBelow_neg_image hb₂)
    (fun y hy ↦ neg_le_neg (hle y hy)) hx)

/-- Reverse Jensen lower bound for `concaveEnvelopeOf` on any finite convex combination in `S`. -/
theorem concaveEnvelopeOf_ge_sum_of_convexComb {ι : Type*} (hb : BddAbove (f '' S))
    {s : Finset ι} {w : ι → ℝ} {p : ι → E} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, p i ∈ S) :
    ∑ i ∈ s, w i * f (p i) ≤ concaveEnvelopeOf S f (∑ i ∈ s, w i • p i) := by
  rw [concaveEnvelopeOf_apply]
  have h := convexEnvelopeOf_le_sum_of_convexComb (bddBelow_neg_image hb) hw hsum hp
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h; linarith

/-- On `convexHull ℝ S`, the convex envelope never exceeds the concave envelope whenever `f '' S`
is bounded both below and above. -/
theorem convexEnvelopeOf_le_concaveEnvelopeOf (hb_lo : BddBelow (f '' S))
    (hb_hi : BddAbove (f '' S)) {x : E} (hx : x ∈ convexHull ℝ S) :
    convexEnvelopeOf S f x ≤ concaveEnvelopeOf S f x := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  obtain ⟨t, hts, hxt⟩ := by simpa only [mem_iUnion, exists_prop] using hx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxt
  have hmem : ∀ p ∈ t, p ∈ S := fun p hp ↦ hts (Finset.mem_coe.mpr hp)
  exact (convexEnvelopeOf_le_sum_of_convexComb hb_lo hw0 hw1 hmem).trans
    (concaveEnvelopeOf_ge_sum_of_convexComb hb_hi hw0 hw1 hmem)

end ConcaveEnvelopeProps

section BoundedGraphAndFiber

/-- The bounded graph `{(x, t) : x ∈ S ∧ t = f x}` of a real-valued function `f` over `S`. -/
def boundedGraph {E : Type*} (S : Set E) (f : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 = f p.1}

/-- Definitional expansion of `Convex.boundedGraph`. -/
theorem boundedGraph_def {E : Type*} (S : Set E) (f : E → ℝ) :
    boundedGraph S f = {p | p.1 ∈ S ∧ p.2 = f p.1} := by rfl

@[simp, grind =]
theorem mem_boundedGraph_iff {E : Type*} {S : Set E} {f : E → ℝ} {p : E × ℝ} :
    p ∈ boundedGraph S f ↔ p.1 ∈ S ∧ p.2 = f p.1 := by rfl

/-- Image representation of `Convex.boundedGraph`. -/
theorem boundedGraph_eq_image {E : Type*} (S : Set E) (f : E → ℝ) :
    boundedGraph S f = (fun x ↦ (x, f x)) '' S := by ext ⟨x, t⟩; simp [eq_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma lowerSemicontinuousOn_neg_of_upper {X : Type*} [TopologicalSpace X] {A : Set X}
    {h : X → ℝ} (hh : UpperSemicontinuousOn h A) : LowerSemicontinuousOn (-h) A := fun x hx r hr ↦
  by filter_upwards [hh x hx (-r) (lt_neg.mp hr)] with _ hy using lt_neg.mpr hy

/-- **Carathéodory attainment for the concave envelope**: for compact `S` and
`UpperSemicontinuousOn f S`, every `x ∈ convexHull ℝ S` admits `finrank ℝ E + 1` weights and points
in `S` attaining `concaveEnvelopeOf S f x`. -/
theorem exists_caratheodory_concaveEnvelopeOf {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : UpperSemicontinuousOn f S) {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ S) ∧
        (∑ i, w i • p i = x) ∧ (∑ i, w i * f (p i) = concaveEnvelopeOf S f x) := by
  obtain ⟨w, p, hw0, hw1, hpS, hwp, hval⟩ :=
    exists_caratheodory_convexEnvelopeOf hS (lowerSemicontinuousOn_neg_of_upper hf) hx
  refine ⟨w, p, hw0, hw1, hpS, hwp, ?_⟩
  rw [concaveEnvelopeOf_apply, ← hval]; simp [mul_neg, Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ E] in
private lemma pair_mem_convexHull_boundedGraph {k : ℕ} {S : Set E} {f : E → ℝ}
    {w : Fin k → ℝ} {y : Fin k → E} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hy : ∀ i, y i ∈ S) :
    (∑ i, w i • y i, ∑ i, w i * f (y i)) ∈ convexHull ℝ (boundedGraph S f) := by
  have hcomb := (convex_convexHull ℝ (boundedGraph S f)).sum_mem
    (z := fun i ↦ (y i, f (y i))) (fun i _ ↦ hw0 i) (by simpa using hw1) fun i _ ↦
      subset_convexHull ℝ (boundedGraph S f) ⟨hy i, rfl⟩
  convert hcomb using 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- **Vertical fiber characterization of the convex hull of a bounded graph**: on a compact subset
`S` of a finite-dimensional real normed space `E`, for any `f : E → ℝ` continuous on `S`, a pair
`p : E × ℝ` lies in `convexHull ℝ (boundedGraph S f)` if and only if `p.1 ∈ convexHull ℝ S` and
`convexEnvelopeOf S f p.1 ≤ p.2 ≤ concaveEnvelopeOf S f p.1`. -/
theorem mem_convexHull_boundedGraph_iff {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : ContinuousOn f S) {p : E × ℝ} :
    p ∈ convexHull ℝ (boundedGraph S f) ↔
      p.1 ∈ convexHull ℝ S ∧
        convexEnvelopeOf S f p.1 ≤ p.2 ∧ p.2 ≤ concaveEnvelopeOf S f p.1 := by
  have hcomp_img : IsCompact (f '' S) := hS.image_of_continuousOn hf
  refine ⟨fun hp ↦ ?_, fun ⟨hp1, hlo, hhi⟩ ↦ ?_⟩
  · classical
    rw [convexHull_eq_union_convexHull_finite_subsets] at hp
    obtain ⟨t, hts, hpt⟩ := by simpa only [mem_iUnion, exists_prop] using hp
    obtain ⟨w, hw0, hw1, hcomb⟩ := Finset.mem_convexHull'.mp hpt
    have hqS : ∀ q ∈ t, q.1 ∈ S := fun q hq ↦ (mem_boundedGraph_iff.mp (hts hq)).1
    have hp1_eq : p.1 = ∑ q ∈ t, w q • q.1 := by rw [← hcomb, Prod.fst_sum]; rfl
    have hp2_eq : p.2 = ∑ q ∈ t, w q * f q.1 := by
      rw [← hcomb, Prod.snd_sum]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [Prod.smul_snd, smul_eq_mul, (mem_boundedGraph_iff.mp (hts hq)).2]
    exact ⟨hp1_eq ▸ (convex_convexHull ℝ S).sum_mem hw0 hw1 fun q hq ↦
        subset_convexHull ℝ S (hqS q hq),
      hp1_eq ▸ hp2_eq ▸ convexEnvelopeOf_le_sum_of_convexComb hcomp_img.bddBelow hw0 hw1 hqS,
      hp1_eq ▸ hp2_eq ▸ concaveEnvelopeOf_ge_sum_of_convexComb hcomp_img.bddAbove hw0 hw1 hqS⟩
  · obtain ⟨w₁, y₁, hw₁0, hw₁1, hy₁S, hy₁x, hval₁⟩ :=
      exists_caratheodory_convexEnvelopeOf hS hf.lowerSemicontinuousOn hp1
    obtain ⟨w₂, y₂, hw₂0, hw₂1, hy₂S, hy₂x, hval₂⟩ :=
      exists_caratheodory_concaveEnvelopeOf hS hf.upperSemicontinuousOn hp1
    have hend₁ : (p.1, convexEnvelopeOf S f p.1) ∈ convexHull ℝ (boundedGraph S f) := by
      convert pair_mem_convexHull_boundedGraph hw₁0 hw₁1 hy₁S using 1
      exact Prod.ext hy₁x.symm hval₁.symm
    have hend₂ : (p.1, concaveEnvelopeOf S f p.1) ∈ convexHull ℝ (boundedGraph S f) := by
      convert pair_mem_convexHull_boundedGraph hw₂0 hw₂1 hy₂S using 1
      exact Prod.ext hy₂x.symm hval₂.symm
    set a := convexEnvelopeOf S f p.1
    set b := concaveEnvelopeOf S f p.1
    rcases eq_or_lt_of_le (hlo.trans hhi) with hab | hab
    · exact (Prod.ext rfl (le_antisymm (hhi.trans_eq hab.symm) hlo) : p = (p.1, a)) ▸ hend₁
    · let θ : ℝ := (p.2 - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hab
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hba.le
      have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hba]; linarith
      have hconv :=
        (convex_convexHull ℝ (boundedGraph S f)) hend₁ hend₂ hθ1 hθ0 (sub_add_cancel 1 θ)
      convert hconv using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, ← add_smul, sub_add_cancel, one_smul]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        calc p.2 = a + θ * (b - a) := by rw [div_mul_cancel₀ _ hba.ne']; ring
          _ = (1 - θ) * a + θ * b := by ring

/-- Specialization of `mem_convexHull_boundedGraph_iff` when the compact domain `S` is convex. -/
theorem mem_convexHull_boundedGraph_iff_of_convex {S : Set E} {f : E → ℝ}
    (hS_conv : Convex ℝ S) (hS : IsCompact S) (hf : ContinuousOn f S) {p : E × ℝ} :
    p ∈ convexHull ℝ (boundedGraph S f) ↔
      p.1 ∈ S ∧ convexEnvelopeOf S f p.1 ≤ p.2 ∧ p.2 ≤ concaveEnvelopeOf S f p.1 := by
  rw [mem_convexHull_boundedGraph_iff hS hf, hS_conv.convexHull_eq]

end BoundedGraphAndFiber

/-! ### 2. Simplex Closed Interior and Unique Barycentric Coordinates -/

section SimplexBarycentric

variable {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] {m : ℕ}

/-- The closed interior `s.closedInterior` of a real `m`-simplex equals the convex hull of its
vertex range. -/
theorem closedInterior_eq_convexHull_range (s : Affine.Simplex ℝ E₀ m) :
    s.closedInterior = convexHull ℝ (Set.range s.points) :=
  s.convexHull_eq_closedInterior.symm

/-- The closed interior of any real `m`-simplex is a convex polytope. -/
theorem isPolytope_closedInterior (s : Affine.Simplex ℝ E₀ m) :
    IsPolytope s.closedInterior := by
  classical
  exact ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, closedInterior_eq_convexHull_range]⟩

/-- The closed interior of any real `m`-simplex is convex. -/
theorem convex_closedInterior (s : Affine.Simplex ℝ E₀ m) :
    Convex ℝ s.closedInterior := (isPolytope_closedInterior s).convex

/-- In any real topological vector group with continuous scalar multiplication, the closed interior
of an `m`-simplex is compact. -/
theorem isCompact_closedInterior [TopologicalSpace E₀] [IsTopologicalAddGroup E₀]
    [ContinuousSMul ℝ E₀] (s : Affine.Simplex ℝ E₀ m) :
    IsCompact s.closedInterior := (isPolytope_closedInterior s).isCompact

/-- Affine-independence injectivity of normalized barycentric weights on a real `m`-simplex. -/
theorem barycentric_eq_of_sum_smul_eq (s : Affine.Simplex ℝ E₀ m)
    {μ ν : Fin (m + 1) → ℝ} (hμ : ∑ r, μ r = 1) (hν : ∑ r, ν r = 1)
    (heq : ∑ r, μ r • s.points r = ∑ r, ν r • s.points r) : μ = ν := by
  rw [← Finset.affineCombination_eq_linear_combination Finset.univ s.points μ hμ,
    ← Finset.affineCombination_eq_linear_combination Finset.univ s.points ν hν] at heq
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
    s.independent μ ν hμ hν heq

/-- Every point `x₀ ∈ s.closedInterior` admits a unique nonnegative barycentric coordinate tuple
`μ : Fin (m + 1) → ℝ` with `∑ r, μ r = 1` and `∑ r, μ r • s.points r = x₀`. -/
theorem existsUnique_barycentric_closedInterior (s : Affine.Simplex ℝ E₀ m) {x₀ : E₀}
    (hx₀ : x₀ ∈ s.closedInterior) :
    ∃! μ : Fin (m + 1) → ℝ,
      (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r = 1) ∧ ∑ r, μ r • s.points r = x₀ := by
  obtain ⟨μ, hμ1, hμIcc, hcomb⟩ := hx₀
  rw [Finset.affineCombination_eq_linear_combination Finset.univ s.points μ hμ1] at hcomb
  exact ⟨μ, ⟨fun r ↦ (hμIcc r).1, hμ1, hcomb⟩, fun ν ⟨_, hν1, hνcomb⟩ ↦
    barycentric_eq_of_sum_smul_eq s hν1 hμ1 (hνcomb.trans hcomb.symm)⟩

end SimplexBarycentric

/-! ### 3. Rikun's Separable Convex Envelope Additivity Theorem -/

section RikunHelpers

private lemma convexOn_sum_finset {E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {ι : Type*} (t : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ t, ConvexOn ℝ C (g i)) :
    ConvexOn ℝ C (fun z ↦ ∑ i ∈ t, g i z) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hC
  | insert i t hi ih =>
    rw [show (fun z ↦ ∑ j ∈ insert i t, g j z) = fun z ↦ g i z + ∑ j ∈ t, g j z from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {X : Type*} [TopologicalSpace X] {C : Set X}
    {ι : Type*} (t : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ t, ContinuousOn (g i) C) :
    ContinuousOn (fun z ↦ ∑ i ∈ t, g i z) C := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    rw [show (fun z ↦ ∑ j ∈ insert i t, g j z) = fun z ↦ g i z + ∑ j ∈ t, g j z from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma sum_pi_prod_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ j, Fintype (κ j)] {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : ∀ j, κ j → ℝ) (hp : ∀ j, ∑ b, p j b = 1) (i : ι) (g : κ i → M) :
    ∑ α : ∀ j, κ j, (∏ j, p j (α j)) • g (α i) = ∑ a : κ i, p i a • g a := by
  classical
  have hmarg (a₀ : κ i) :
      ∑ α : ∀ j, κ j, (if α i = a₀ then ∏ j, p j (α j) else 0) = p i a₀ := by
    let P : ∀ j, κ j → ℝ := fun j b ↦
      if h : j = i then (if h ▸ b = a₀ then p i a₀ else 0) else p j b
    have hprod_eq (α : ∀ j, κ j) :
        ∏ j, P j (α j) = if α i = a₀ then ∏ j, p j (α j) else 0 := by
      have hPe : ∏ j ∈ Finset.univ.erase i, P j (α j) =
          ∏ j ∈ Finset.univ.erase i, p j (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [P, Finset.ne_of_mem_erase hj]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ P j (α j)) (Finset.mem_univ i), hPe]
      simp only [P, dite_true]
      split_ifs with hα
      · rw [← hα, Finset.mul_prod_erase Finset.univ (fun j ↦ p j (α j)) (Finset.mem_univ i)]
      · ring
    have hsum_P : ∏ j, ∑ b, P j b = p i a₀ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ b, P j b) (Finset.mem_univ i),
        show ∑ b, P i b = p i a₀ by simp [P],
        Finset.prod_eq_one fun j hj ↦ by simpa [P, Finset.ne_of_mem_erase hj] using hp j,
        mul_one]
    exact (Finset.sum_congr rfl fun α _ ↦ (hprod_eq α).symm).trans
      ((Fintype.prod_sum P).symm.trans hsum_P)
  calc
    ∑ α : ∀ j, κ j, (∏ j, p j (α j)) • g (α i)
      = ∑ α : ∀ j, κ j, ∑ a : κ i, (if α i = a then (∏ j, p j (α j)) • g a else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp
    _ = ∑ a : κ i, (∑ α : ∀ j, κ j, if α i = a then ∏ j, p j (α j) else 0) • g a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    _ = ∑ a : κ i, p i a • g a := Finset.sum_congr rfl fun a _ ↦ by rw [hmarg a]

private lemma exists_sum_eq_of_mem_Icc_sum {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) {t : ℝ} (hlo : ∑ i, a i ≤ t) (hhi : t ≤ ∑ i, b i) :
    ∃ w : ι → ℝ, t = ∑ i, w i ∧ ∀ i, a i ≤ w i ∧ w i ≤ b i := by
  set A := ∑ i, a i; set B := ∑ i, b i
  rcases eq_or_lt_of_le (hlo.trans hhi) with hAB | hAB
  · exact ⟨a, (le_antisymm hlo (hhi.trans_eq hAB.symm)).symm, fun i ↦ ⟨le_rfl, hab i⟩⟩
  · let θ : ℝ := (t - A) / (B - A)
    have hBA : 0 < B - A := sub_pos.mpr hAB
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hBA.le
    have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hBA]; linarith
    refine ⟨fun i ↦ (1 - θ) * a i + θ * b i, ?_,
      fun i ↦ ⟨by nlinarith [hab i], by nlinarith [hab i]⟩⟩
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change t = (1 - θ) * A + θ * B
    calc t = A + θ * (B - A) := by rw [div_mul_cancel₀ _ hBA.ne']; ring
      _ = (1 - θ) * A + θ * B := by ring

end RikunHelpers

section SimplexCoupled

variable {E₀ : Type*} {ι : Type*} [Fintype ι] {E : ι → Type*} {m : ℕ}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- **Rikun's Separable Convex Envelope Additivity Theorem**: if `s : Affine.Simplex ℝ E₀ m`, each
`P i ⊆ E i` is compact and convex, and each `ω i : E₀ × E i → ℝ` is continuous on
`s.closedInterior ×ˢ P i` and concave in `x₀ ∈ s.closedInterior` for every fixed `yᵢ ∈ P i`, then
the convex envelope of `z ↦ ∑ i, ω i (z.1, z.2 i)` over `s.closedInterior ×ˢ Set.univ.pi P` equals
the sum of the individual convex envelopes over `s.closedInterior ×ˢ P i`. -/
theorem convexEnvelopeOf_sum_eq_of_simplex_concaveOn
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)}
    (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i)) {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : E₀} (hx₀ : x₀ ∈ s.closedInterior) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    convexEnvelopeOf (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, convexEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) := by
  classical
  let S_big : Set (E₀ × (∀ i, E i)) := s.closedInterior ×ˢ Set.univ.pi P
  let S_i : ∀ i, Set (E₀ × E i) := fun i ↦ s.closedInterior ×ˢ P i
  let F : E₀ × (∀ i, E i) → ℝ := fun z ↦ ∑ i, ω i (z.1, z.2 i)
  have hS_big_conv : Convex ℝ S_big :=
    (convex_closedInterior s).prod (convex_pi fun i _ ↦ hP_conv i)
  have hS_i_conv : ∀ i, Convex ℝ (S_i i) := fun i ↦ (convex_closedInterior s).prod (hP_conv i)
  have hS_i_comp : ∀ i, IsCompact (S_i i) := fun i ↦ (isCompact_closedInterior s).prod (hP_comp i)
  have hb_i : ∀ i, BddBelow (ω i '' S_i i) :=
    fun i ↦ ((hS_i_comp i).image_of_continuousOn (hcont i)).bddBelow
  have hb_big : BddBelow (F '' S_big) := ⟨∑ i, (hb_i i).some, by
    rintro _ ⟨z, hz, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦
      (hb_i i).choose_spec ⟨(z.1, z.2 i), ⟨hz.1, hz.2 i (Set.mem_univ i)⟩, rfl⟩⟩
  apply le_antisymm
  · obtain ⟨μ₀, ⟨hμ₀_nn, hμ₀_sum, hμ₀_comb⟩, hμ₀_uniq⟩ :=
      existsUnique_barycentric_closedInterior s hx₀
    let k : ι → ℕ := fun i ↦ Module.finrank ℝ (E₀ × E i) + 1
    have hcara : ∀ i, ∃ (lam : Fin (k i) → ℝ) (q : Fin (k i) → E₀ × E i),
        (∀ a, 0 ≤ lam a) ∧ (∑ a, lam a = 1) ∧ (∀ a, q a ∈ S_i i) ∧
          (∑ a, lam a • q a = (x₀, x i)) ∧
          (∑ a, lam a * ω i (q a) = convexEnvelopeOf (S_i i) (ω i) (x₀, x i)) := fun i ↦
      exists_caratheodory_convexEnvelopeOf (hS_i_comp i) (hcont i).lowerSemicontinuousOn
        (subset_convexHull ℝ (S_i i) ⟨hx₀, hx i (Set.mem_univ i)⟩)
    let lam : ∀ i, Fin (k i) → ℝ := fun i ↦ (hcara i).choose
    let q : ∀ i, Fin (k i) → E₀ × E i := fun i ↦ (hcara i).choose_spec.choose
    have hlam_nn : ∀ i a, 0 ≤ lam i a := fun i ↦ (hcara i).choose_spec.choose_spec.1
    have hlam_sum : ∀ i, ∑ a, lam i a = 1 := fun i ↦ (hcara i).choose_spec.choose_spec.2.1
    have hq_mem : ∀ i a, q i a ∈ S_i i := fun i ↦ (hcara i).choose_spec.choose_spec.2.2.1
    have hq_comb : ∀ i, ∑ a, lam i a • q i a = (x₀, x i) :=
      fun i ↦ (hcara i).choose_spec.choose_spec.2.2.2.1
    have hq_val : ∀ i, ∑ a, lam i a * ω i (q i a) = convexEnvelopeOf (S_i i) (ω i) (x₀, x i) :=
      fun i ↦ (hcara i).choose_spec.choose_spec.2.2.2.2
    have hbary_pt : ∀ i a, ∃ μ : Fin (m + 1) → ℝ,
        (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r = 1) ∧ ∑ r, μ r • s.points r = (q i a).1 := fun i a ↦
      (existsUnique_barycentric_closedInterior s (hq_mem i a).1).exists
    let μ_pt : ∀ i, Fin (k i) → Fin (m + 1) → ℝ := fun i a ↦ (hbary_pt i a).choose
    have hμpt_nn : ∀ i a r, 0 ≤ μ_pt i a r := fun i a ↦ (hbary_pt i a).choose_spec.1
    have hμpt_sum : ∀ i a, ∑ r, μ_pt i a r = 1 := fun i a ↦ (hbary_pt i a).choose_spec.2.1
    have hμpt_comb : ∀ i a, ∑ r, μ_pt i a r • s.points r = (q i a).1 :=
      fun i a ↦ (hbary_pt i a).choose_spec.2.2
    have hjensen : ∀ i a,
        ∑ r, μ_pt i a r * ω i (s.points r, (q i a).2) ≤ ω i (q i a) := fun i a ↦ by
      have hj : ∑ r, μ_pt i a r • ω i (s.points r, (q i a).2) ≤
          ω i (∑ r, μ_pt i a r • s.points r, (q i a).2) :=
        (hconc i (q i a).2 (hq_mem i a).2).le_map_sum
          (fun r _ ↦ hμpt_nn i a r) (hμpt_sum i a) (fun r _ ↦ s.point_mem_closedInterior r)
      simpa only [smul_eq_mul, hμpt_comb i a, Prod.mk.eta] using hj
    have hα_eq : ∀ i r, ∑ a, lam i a * μ_pt i a r = μ₀ r := fun i r ↦ by
      let α : Fin (m + 1) → ℝ := fun r' ↦ ∑ a, lam i a * μ_pt i a r'
      refine congrFun (hμ₀_uniq α ⟨fun r' ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (hlam_nn i a) (hμpt_nn i a r'), ?_, ?_⟩) r
      · dsimp only [α]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hμpt_sum i, mul_one, hlam_sum i]
      · dsimp only [α]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
        simp_rw [mul_smul, ← Finset.smul_sum, hμpt_comb i]
        simpa [Prod.fst_sum] using congrArg Prod.fst (hq_comb i)
    let p : ∀ (i : ι), Fin (m + 1) → Fin (k i) → ℝ := fun i r a ↦
      if μ₀ r = 0 then (if a = 0 then 1 else 0) else lam i a * μ_pt i a r / μ₀ r
    have hp_nn : ∀ i r a, 0 ≤ p i r a := fun i r a ↦ by
      by_cases h0 : μ₀ r = 0
      · by_cases ha : a = 0 <;> simp [p, h0, ha]
      · simp only [p, h0, ↓reduceIte]
        exact div_nonneg (mul_nonneg (hlam_nn i a) (hμpt_nn i a r)) (hμ₀_nn r)
    have hp_sum : ∀ i r, ∑ a, p i r a = 1 := fun i r ↦ by
      by_cases h0 : μ₀ r = 0
      · simp [p, h0]
      · simp only [p, h0, ↓reduceIte]; rw [← Finset.sum_div, hα_eq i r, div_self h0]
    have hp_mul : ∀ i r a, μ₀ r * p i r a = lam i a * μ_pt i a r := fun i r a ↦ by
      by_cases h0 : μ₀ r = 0
      · rw [h0, zero_mul]
        have hsum0 : ∑ b, lam i b * μ_pt i b r = 0 := by rw [hα_eq i r, h0]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (hlam_nn i b) (hμpt_nn i b r)).mp hsum0 a (Finset.mem_univ a)).symm
      · simp only [p, h0, ↓reduceIte]; exact mul_div_cancel₀ _ h0
    let Idx := Fin (m + 1) × (∀ i, Fin (k i))
    let W : Idx → ℝ := fun u ↦ μ₀ u.1 * ∏ i, p i u.1 (u.2 i)
    let pt : Idx → E₀ × (∀ i, E i) := fun u ↦ (s.points u.1, fun i ↦ (q i (u.2 i)).2)
    have hprod_sum : ∀ r, ∑ α : ∀ i, Fin (k i), ∏ i, p i r (α i) = 1 := fun r ↦ by
      rw [← Fintype.prod_sum (fun i a ↦ p i r a)]
      exact Finset.prod_eq_one fun i _ ↦ hp_sum i r
    have hW_nn : ∀ u ∈ (Finset.univ : Finset Idx), 0 ≤ W u := fun u _ ↦
      mul_nonneg (hμ₀_nn u.1) (Finset.prod_nonneg fun i _ ↦ hp_nn i u.1 (u.2 i))
    have hW_sum : ∑ u : Idx, W u = 1 := by
      rw [Fintype.sum_prod_type]; simp_rw [W, ← Finset.mul_sum, hprod_sum, mul_one, hμ₀_sum]
    have hpt_mem : ∀ u ∈ (Finset.univ : Finset Idx), pt u ∈ S_big := fun u _ ↦
      ⟨s.point_mem_closedInterior u.1, fun i _ ↦ (hq_mem i (u.2 i)).2⟩
    have hpt_comb : ∑ u : Idx, W u • pt u = (x₀, x) := by
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · rw [Prod.fst_sum, Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hμ₀_comb
        change ∑ α : ∀ j, Fin (k j), (μ₀ r * ∏ j, p j r (α j)) • s.points r = μ₀ r • s.points r
        rw [← Finset.sum_smul, ← Finset.mul_sum, hprod_sum, mul_one]
      · have hproj : (∑ u : Idx, W u • pt u).2 i =
            ∑ r, ∑ α : ∀ j, Fin (k j), (μ₀ r * ∏ j, p j r (α j)) • (q i (α i)).2 := by
          rw [Prod.snd_sum, Finset.sum_apply, Fintype.sum_prod_type]; rfl
        rw [hproj]
        calc
          ∑ r, ∑ α : ∀ j, Fin (k j), (μ₀ r * ∏ j, p j r (α j)) • (q i (α i)).2
            = ∑ r, μ₀ r • ∑ α : ∀ j, Fin (k j), (∏ j, p j r (α j)) • (q i (α i)).2 :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
          _ = ∑ r, μ₀ r • ∑ a : Fin (k i), p i r a • (q i a).2 :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rw [sum_pi_prod_smul (fun j ↦ p j r) (fun j ↦ hp_sum j r) i (fun a ↦ (q i a).2)]
          _ = ∑ r, ∑ a : Fin (k i), (lam i a * μ_pt i a r) • (q i a).2 :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rw [Finset.smul_sum]
                  exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_smul, hp_mul]
          _ = ∑ a : Fin (k i), (lam i a * ∑ r, μ_pt i a r) • (q i a).2 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum, Finset.sum_smul]
          _ = x i := by
                simp_rw [hμpt_sum, mul_one]
                simpa [Prod.snd_sum] using congrArg Prod.snd (hq_comb i)
    have hval_le : ∑ u : Idx, W u * F (pt u) ≤
        ∑ i, convexEnvelopeOf (S_i i) (ω i) (x₀, x i) := by
      have hterm : ∀ i, ∑ u : Idx, W u * ω i ((pt u).1, (pt u).2 i) ≤
          convexEnvelopeOf (S_i i) (ω i) (x₀, x i) := fun i ↦ by
        rw [Fintype.sum_prod_type]
        calc
          ∑ r, ∑ α : ∀ j, Fin (k j),
              (μ₀ r * ∏ j, p j r (α j)) * ω i (s.points r, (q i (α i)).2)
            = ∑ r, μ₀ r * ∑ α : ∀ j, Fin (k j),
                (∏ j, p j r (α j)) * ω i (s.points r, (q i (α i)).2) :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          _ = ∑ r, μ₀ r * ∑ a : Fin (k i), p i r a * ω i (s.points r, (q i a).2) :=
                Finset.sum_congr rfl fun r _ ↦ congrArg (μ₀ r * ·) <| by
                  simpa only [smul_eq_mul] using sum_pi_prod_smul (M := ℝ)
                    (fun j ↦ p j r) (fun j ↦ hp_sum j r) i (fun a ↦ ω i (s.points r, (q i a).2))
          _ = ∑ a : Fin (k i), lam i a * ∑ r, μ_pt i a r * ω i (s.points r, (q i a).2) := by
                simp_rw [Finset.mul_sum, ← mul_assoc, hp_mul]
                rw [Finset.sum_comm]
          _ ≤ ∑ a : Fin (k i), lam i a * ω i (q i a) :=
                Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hjensen i a) (hlam_nn i a)
          _ = convexEnvelopeOf (S_i i) (ω i) (x₀, x i) := hq_val i
      rw [show (∑ u : Idx, W u * F (pt u)) = ∑ i, ∑ u : Idx, W u * ω i ((pt u).1, (pt u).2 i) by
        simp_rw [F, Finset.mul_sum]; rw [Finset.sum_comm]]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    rw [← hpt_comb]
    exact (convexEnvelopeOf_le_sum_of_convexComb hb_big hW_nn hW_sum hpt_mem).trans hval_le
  · let g : ∀ i, E₀ × E i → ℝ := fun i ↦ convexEnvelopeOf (S_i i) (ω i)
    let π : ∀ i, (E₀ × (∀ j, E j)) →ₗ[ℝ] (E₀ × E i) := fun i ↦
      (LinearMap.fst ℝ E₀ (∀ j, E j)).prod
        ((LinearMap.proj i).comp (LinearMap.snd ℝ E₀ (∀ j, E j)))
    have hg_pull : ∀ i,
        IsConvexMinorantOn S_big (fun z ↦ ω i (z.1, z.2 i)) (fun z ↦ g i (z.1, z.2 i)) :=
      fun i ↦ (((isConvexMinorantOf_of_convex (hS_i_conv i)).mp
        (isConvexEnvelopeOf_convexEnvelopeOf (hb_i i)).1).comp_linearMap (π i)).mono_set
        (fun z hz ↦ show (z.1, z.2 i) ∈ S_i i from ⟨hz.1, hz.2 i (Set.mem_univ i)⟩) hS_big_conv
    have hsum_min : IsConvexMinorantOf S_big F (fun z ↦ ∑ i, g i (z.1, z.2 i)) :=
      (isConvexMinorantOf_of_convex hS_big_conv).mpr
        ⟨convexOn_sum_finset hS_big_conv Finset.univ fun i _ ↦ (hg_pull i).1,
          fun z hz ↦ Finset.sum_le_sum fun i _ ↦ (hg_pull i).2 z hz⟩
    exact le_convexEnvelopeOf_of_mem hsum_min (x := (x₀, x))
      (subset_convexHull ℝ S_big ⟨hx₀, hx⟩)

/-! ### 4. Polytope, Concave-Dual, Graph-Hull, Interval, Product, and Sharpness Results -/

/-- Specialization of Rikun's convex-envelope additivity theorem when each block domain `P i` is a
convex polytope (`Convex.IsPolytope`). -/
theorem convexEnvelopeOf_sum_eq_of_simplex_isPolytope
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)} (hP : ∀ i, IsPolytope (P i))
    {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : E₀} (hx₀ : x₀ ∈ s.closedInterior) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    convexEnvelopeOf (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, convexEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) :=
  convexEnvelopeOf_sum_eq_of_simplex_concaveOn s
    (fun i ↦ (hP i).isCompact) (fun i ↦ (hP i).convex) hcont hconc hx₀ hx

/-- **Concave-envelope dual of Rikun's theorem**: if each `x₀ ↦ ω i (x₀, yᵢ)` is convex on
`s.closedInterior` for every `yᵢ ∈ P i`, then `concaveEnvelopeOf` is additive over
`s.closedInterior ×ˢ Set.univ.pi P`. -/
theorem concaveEnvelopeOf_sum_eq_of_simplex_convexOn
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)}
    (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i)) {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconv : ∀ i, ∀ yᵢ ∈ P i, ConvexOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : E₀} (hx₀ : x₀ ∈ s.closedInterior) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    concaveEnvelopeOf (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, concaveEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) := by
  have hneg_fun : -(fun z : E₀ × (∀ i, E i) ↦ ∑ i, ω i (z.1, z.2 i)) =
      fun z ↦ ∑ i, (-ω i) (z.1, z.2 i) := by ext z; simp [Finset.sum_neg_distrib]
  rw [concaveEnvelopeOf_apply, hneg_fun,
    convexEnvelopeOf_sum_eq_of_simplex_concaveOn s hP_comp hP_conv
      (fun i ↦ (hcont i).neg) (fun i yᵢ hyᵢ ↦ (hconv i yᵢ hyᵢ).neg) hx₀ hx,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (concaveEnvelopeOf_apply _ _ _).symm

/-- Polytope specialization of the concave-envelope additivity theorem over a simplex. -/
theorem concaveEnvelopeOf_sum_eq_of_simplex_isPolytope
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)} (hP : ∀ i, IsPolytope (P i))
    {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconv : ∀ i, ∀ yᵢ ∈ P i, ConvexOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : E₀} (hx₀ : x₀ ∈ s.closedInterior) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    concaveEnvelopeOf (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, concaveEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) :=
  concaveEnvelopeOf_sum_eq_of_simplex_convexOn s
    (fun i ↦ (hP i).isCompact) (fun i ↦ (hP i).convex) hcont hconv hx₀ hx

/-- **Bounded-graph convex-hull sum decomposition over a simplex**: when each `x₀ ↦ ω i (x₀, yᵢ)`
is both concave and convex on `s.closedInterior` (e.g. affine in `x₀`), the convex hull of the
bounded graph of `z ↦ ∑ i, ω i (z.1, z.2 i)` decomposes fiberwise as the sum of the factor
bounded-graph convex hulls. -/
theorem convexHull_boundedGraph_sum_eq_of_simplex_affine
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)}
    (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i)) {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    (hconv : ∀ i, ∀ yᵢ ∈ P i, ConvexOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ))) :
    convexHull ℝ (boundedGraph (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i))) =
      {p | p.1.1 ∈ s.closedInterior ∧ p.1.2 ∈ Set.univ.pi P ∧
        ∃ w : ι → ℝ, p.2 = ∑ i, w i ∧
          ∀ i, ((p.1.1, p.1.2 i), w i) ∈
            convexHull ℝ (boundedGraph (s.closedInterior ×ˢ P i) (ω i))} := by
  have hS_conv : Convex ℝ (s.closedInterior ×ˢ Set.univ.pi P) :=
    (convex_closedInterior s).prod (convex_pi fun i _ ↦ hP_conv i)
  have hS_comp : IsCompact (s.closedInterior ×ˢ Set.univ.pi P) :=
    (isCompact_closedInterior s).prod (isCompact_univ_pi hP_comp)
  have hF_cont : ContinuousOn (fun z : E₀ × (∀ i, E i) ↦ ∑ i, ω i (z.1, z.2 i))
      (s.closedInterior ×ˢ Set.univ.pi P) :=
    continuousOn_sum_finset Finset.univ fun i _ ↦
      (hcont i).comp (continuousOn_fst.prodMk ((continuous_apply i).continuousOn.comp
        continuousOn_snd (mapsTo_univ _ _))) (fun z hz ↦ ⟨hz.1, hz.2 i (Set.mem_univ i)⟩)
  ext ⟨⟨x₀, x⟩, t⟩
  rw [mem_convexHull_boundedGraph_iff_of_convex hS_conv hS_comp hF_cont]
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hx₀, hx⟩, hlo, hhi⟩ ↦ ⟨hx₀, hx, ?_⟩,
    fun ⟨hx₀, hx, w, hw_eq, hw_mem⟩ ↦ ⟨⟨hx₀, hx⟩, ?_, ?_⟩⟩
  · rw [convexEnvelopeOf_sum_eq_of_simplex_concaveOn s hP_comp hP_conv hcont hconc hx₀ hx] at hlo
    rw [concaveEnvelopeOf_sum_eq_of_simplex_convexOn s hP_comp hP_conv hcont hconv hx₀ hx] at hhi
    have hab : ∀ i, convexEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) ≤
        concaveEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) := fun i ↦ by
      have hcomp_img :=
        ((isCompact_closedInterior s).prod (hP_comp i)).image_of_continuousOn (hcont i)
      exact convexEnvelopeOf_le_concaveEnvelopeOf hcomp_img.bddBelow hcomp_img.bddAbove
        (subset_convexHull ℝ _ ⟨hx₀, hx i (Set.mem_univ i)⟩)
    obtain ⟨w, htw, hwIcc⟩ := exists_sum_eq_of_mem_Icc_sum hab hlo hhi
    refine ⟨w, htw, fun i ↦ ?_⟩
    rw [mem_convexHull_boundedGraph_iff_of_convex ((convex_closedInterior s).prod (hP_conv i))
      ((isCompact_closedInterior s).prod (hP_comp i)) (hcont i)]
    exact ⟨⟨hx₀, hx i (Set.mem_univ i)⟩, (hwIcc i).1, (hwIcc i).2⟩
  · rw [convexEnvelopeOf_sum_eq_of_simplex_concaveOn s hP_comp hP_conv hcont hconc hx₀ hx, hw_eq]
    exact Finset.sum_le_sum fun i _ ↦ ((mem_convexHull_boundedGraph_iff_of_convex
      ((convex_closedInterior s).prod (hP_conv i))
      ((isCompact_closedInterior s).prod (hP_comp i)) (hcont i)).mp (hw_mem i)).2.1
  · rw [concaveEnvelopeOf_sum_eq_of_simplex_convexOn s hP_comp hP_conv hcont hconv hx₀ hx, hw_eq]
    exact Finset.sum_le_sum fun i _ ↦ ((mem_convexHull_boundedGraph_iff_of_convex
      ((convex_closedInterior s).prod (hP_conv i))
      ((isCompact_closedInterior s).prod (hP_comp i)) (hcont i)).mp (hw_mem i)).2.2

end SimplexCoupled

section IntervalAndPi

/-- Canonical `1`-simplex in `ℝ` with vertices `l₀` and `u₀` for `l₀ < u₀`. -/
def simplexOfIcc {l₀ u₀ : ℝ} (h : l₀ < u₀) : Affine.Simplex ℝ ℝ 1 where
  points := ![l₀, u₀]
  independent := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro w₁ w₂ hw₁ hw₂ heq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂] at heq
    have hw₁' : w₁ 0 + w₁ 1 = 1 := by simpa [Fin.sum_univ_two] using hw₁
    have hw₂' : w₂ 0 + w₂ 1 = 1 := by simpa [Fin.sum_univ_two] using hw₂
    have heq' : w₁ 0 * l₀ + w₁ 1 * u₀ = w₂ 0 * l₀ + w₂ 1 * u₀ := by
      simpa [Fin.sum_univ_two] using heq
    have hmul : (w₁ 0 - w₂ 0) * (l₀ - u₀) = 0 := by
      calc (w₁ 0 - w₂ 0) * (l₀ - u₀)
        _ = (w₁ 0 * l₀ + (1 - w₁ 0) * u₀) - (w₂ 0 * l₀ + (1 - w₂ 0) * u₀) := by ring
        _ = (w₁ 0 * l₀ + w₁ 1 * u₀) - (w₂ 0 * l₀ + w₂ 1 * u₀) := by
            rw [show 1 - w₁ 0 = w₁ 1 by linarith, show 1 - w₂ 0 = w₂ 1 by linarith]
        _ = 0 := sub_eq_zero.mpr heq'
    have hw0 : w₁ 0 = w₂ 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h.ne))
    ext i; fin_cases i <;> dsimp <;> linarith

/-- Definitional vertex tuple of `Convex.simplexOfIcc`. -/
theorem simplexOfIcc_points {l₀ u₀ : ℝ} (h : l₀ < u₀) :
    (simplexOfIcc h).points = ![l₀, u₀] := by rfl

@[simp, grind =]
theorem simplexOfIcc_points_zero {l₀ u₀ : ℝ} (h : l₀ < u₀) :
    (simplexOfIcc h).points 0 = l₀ := by rfl

@[simp, grind =]
theorem simplexOfIcc_points_one {l₀ u₀ : ℝ} (h : l₀ < u₀) :
    (simplexOfIcc h).points 1 = u₀ := by rfl

/-- The closed interior of `simplexOfIcc h` (`l₀ < u₀`) is the compact interval `Set.Icc l₀ u₀`. -/
@[simp, grind =]
theorem closedInterior_simplexOfIcc {l₀ u₀ : ℝ} (h : l₀ < u₀) :
    (simplexOfIcc h).closedInterior = Set.Icc l₀ u₀ := by
  have hrange : Set.range (![l₀, u₀] : Fin 2 → ℝ) = {l₀, u₀} := by
    ext z; refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
    rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [closedInterior_eq_convexHull_range, simplexOfIcc_points, hrange, convexHull_pair,
    segment_eq_Icc h.le]

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- **Interval specialization of Rikun's convex-envelope theorem**: for any `l₀ ≤ u₀` in `ℝ`, if
each `x₀ ↦ ω i (x₀, yᵢ)` is concave on `Set.Icc l₀ u₀`, then `convexEnvelopeOf` is additive over
`Set.Icc l₀ u₀ ×ˢ Set.univ.pi P`. -/
theorem convexEnvelopeOf_sum_eq_of_Icc_concaveOn
    {l₀ u₀ : ℝ} (hl : l₀ ≤ u₀) {P : ∀ i, Set (E i)}
    (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i)) {ω : ∀ i, ℝ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (Set.Icc l₀ u₀ ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ (Set.Icc l₀ u₀) (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc l₀ u₀) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    convexEnvelopeOf (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, convexEnvelopeOf (Set.Icc l₀ u₀ ×ˢ P i) (ω i) (x₀, x i) := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · let s₀ : Affine.Simplex ℝ ℝ 0 := Affine.Simplex.mkOfPoint ℝ l₀
    have hs₀ : s₀.closedInterior = Set.Icc l₀ l₀ := by simp [s₀]
    simp_rw [← hs₀] at hcont hconc hx₀ ⊢
    exact convexEnvelopeOf_sum_eq_of_simplex_concaveOn s₀ hP_comp hP_conv hcont hconc hx₀ hx
  · have hs₁ := closedInterior_simplexOfIcc hlt
    simp_rw [← hs₁] at hcont hconc hx₀ ⊢
    exact convexEnvelopeOf_sum_eq_of_simplex_concaveOn (simplexOfIcc hlt) hP_comp hP_conv
      hcont hconc hx₀ hx

/-- **Interval specialization of the concave-envelope dual theorem** for any `l₀ ≤ u₀` in `ℝ`. -/
theorem concaveEnvelopeOf_sum_eq_of_Icc_convexOn
    {l₀ u₀ : ℝ} (hl : l₀ ≤ u₀) {P : ∀ i, Set (E i)}
    (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i)) {ω : ∀ i, ℝ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (Set.Icc l₀ u₀ ×ˢ P i))
    (hconv : ∀ i, ∀ yᵢ ∈ P i, ConvexOn ℝ (Set.Icc l₀ u₀) (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc l₀ u₀) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    concaveEnvelopeOf (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, concaveEnvelopeOf (Set.Icc l₀ u₀ ×ˢ P i) (ω i) (x₀, x i) := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · let s₀ : Affine.Simplex ℝ ℝ 0 := Affine.Simplex.mkOfPoint ℝ l₀
    have hs₀ : s₀.closedInterior = Set.Icc l₀ l₀ := by simp [s₀]
    simp_rw [← hs₀] at hcont hconv hx₀ ⊢
    exact concaveEnvelopeOf_sum_eq_of_simplex_convexOn s₀ hP_comp hP_conv hcont hconv hx₀ hx
  · have hs₁ := closedInterior_simplexOfIcc hlt
    simp_rw [← hs₁] at hcont hconv hx₀ ⊢
    exact concaveEnvelopeOf_sum_eq_of_simplex_convexOn (simplexOfIcc hlt) hP_comp hP_conv
      hcont hconv hx₀ hx

/-- **Bounded-graph convex-hull sum decomposition over any compact interval `Set.Icc l₀ u₀`**
(`l₀ ≤ u₀` in `ℝ`) when each `x₀ ↦ ω i (x₀, yᵢ)` is both concave and convex on `Set.Icc l₀ u₀`. -/
theorem convexHull_boundedGraph_sum_eq_of_Icc_affine
    {l₀ u₀ : ℝ} (hl : l₀ ≤ u₀) {P : ∀ i, Set (E i)}
    (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i)) {ω : ∀ i, ℝ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (Set.Icc l₀ u₀ ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ (Set.Icc l₀ u₀) (fun x₀ ↦ ω i (x₀, yᵢ)))
    (hconv : ∀ i, ∀ yᵢ ∈ P i, ConvexOn ℝ (Set.Icc l₀ u₀) (fun x₀ ↦ ω i (x₀, yᵢ))) :
    convexHull ℝ (boundedGraph (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i))) =
      {p | p.1.1 ∈ Set.Icc l₀ u₀ ∧ p.1.2 ∈ Set.univ.pi P ∧
        ∃ w : ι → ℝ, p.2 = ∑ i, w i ∧
          ∀ i, ((p.1.1, p.1.2 i), w i) ∈
            convexHull ℝ (boundedGraph (Set.Icc l₀ u₀ ×ˢ P i) (ω i))} := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · let s₀ : Affine.Simplex ℝ ℝ 0 := Affine.Simplex.mkOfPoint ℝ l₀
    have hs₀ : s₀.closedInterior = Set.Icc l₀ l₀ := by simp [s₀]
    simp_rw [← hs₀] at hcont hconc hconv ⊢
    exact convexHull_boundedGraph_sum_eq_of_simplex_affine s₀ hP_comp hP_conv hcont hconc hconv
  · have hs₁ := closedInterior_simplexOfIcc hlt
    simp_rw [← hs₁] at hcont hconc hconv ⊢
    exact convexHull_boundedGraph_sum_eq_of_simplex_affine (simplexOfIcc hlt) hP_comp hP_conv
      hcont hconc hconv

private lemma convexEnvelopeOf_zero_singleton_prod {F : Type*} [AddCommGroup F] [Module ℝ F]
    {S : Set F} (hS : Convex ℝ S) {g : F → ℝ} (hb : BddBelow (g '' S)) {y : F} (hy : y ∈ S) :
    convexEnvelopeOf ({(0 : ℝ)} ×ˢ S) (fun z ↦ g z.2) (0, y) = convexEnvelopeOf S g y := by
  have h0S : Convex ℝ ({(0 : ℝ)} ×ˢ S) := (convex_singleton (0 : ℝ)).prod hS
  have hb0 : BddBelow ((fun z : ℝ × F ↦ g z.2) '' ({(0 : ℝ)} ×ˢ S)) := by
    obtain ⟨c, hc⟩ := hb; refine ⟨c, ?_⟩; rintro _ ⟨z, hz, rfl⟩; exact hc ⟨z.2, hz.2, rfl⟩
  apply le_antisymm
  · have hk : IsConvexMinorantOn ({(0 : ℝ)} ×ˢ S) (fun z ↦ g z.2)
        (convexEnvelopeOf ({(0 : ℝ)} ×ˢ S) (fun z ↦ g z.2)) :=
      (isConvexMinorantOf_of_convex h0S).mp (isConvexEnvelopeOf_convexEnvelopeOf hb0).1
    let emb : F →ₗ[ℝ] ℝ × F := (0 : F →ₗ[ℝ] ℝ).prod LinearMap.id
    have hpull : IsConvexMinorantOf S g
        (fun y' ↦ convexEnvelopeOf ({(0 : ℝ)} ×ˢ S) (fun z ↦ g z.2) (0, y')) :=
      (isConvexMinorantOf_of_convex hS).mpr ((hk.comp_linearMap emb).mono_set
        (fun y' hy' ↦ show ((0 : ℝ), y') ∈ {(0 : ℝ)} ×ˢ S from ⟨Set.mem_singleton 0, hy'⟩) hS)
    exact le_convexEnvelopeOf_of_mem hpull (subset_convexHull ℝ S hy)
  · have hh : IsConvexMinorantOn S g (convexEnvelopeOf S g) :=
      (isConvexMinorantOf_of_convex hS).mp (isConvexEnvelopeOf_convexEnvelopeOf hb).1
    have hpull : IsConvexMinorantOf ({(0 : ℝ)} ×ˢ S) (fun z ↦ g z.2)
        (fun z ↦ convexEnvelopeOf S g z.2) :=
      (isConvexMinorantOf_of_convex h0S).mpr
        ((hh.comp_linearMap (LinearMap.snd ℝ ℝ F)).mono_set (fun _ hz ↦ hz.2) h0S)
    have hy0 : ((0 : ℝ), y) ∈ {(0 : ℝ)} ×ˢ S := ⟨Set.mem_singleton 0, hy⟩
    exact le_convexEnvelopeOf_of_mem hpull (subset_convexHull ℝ ({(0 : ℝ)} ×ˢ S) hy0)

/-- **Disjoint Cartesian-product convex-envelope additivity**: for continuous functions `f i` on
compact convex sets `P i ⊆ E i`, the convex envelope of `x ↦ ∑ i, f i (x i)` over `Set.univ.pi P`
equals the sum of the individual convex envelopes. -/
theorem convexEnvelopeOf_sum_eq_of_pi
    {P : ∀ i, Set (E i)} (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i))
    {f : ∀ i, E i → ℝ} (hcont : ∀ i, ContinuousOn (f i) (P i))
    {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    convexEnvelopeOf (Set.univ.pi P) (fun z ↦ ∑ i, f i (z i)) x =
      ∑ i, convexEnvelopeOf (P i) (f i) (x i) := by
  let s₀ : Affine.Simplex ℝ ℝ 0 := Affine.Simplex.mkOfPoint ℝ 0
  have hs₀ : s₀.closedInterior = {(0 : ℝ)} := by simp [s₀]
  have hb_i : ∀ i, BddBelow (f i '' P i) :=
    fun i ↦ ((hP_comp i).image_of_continuousOn (hcont i)).bddBelow
  have hb_big : BddBelow ((fun z : ∀ i, E i ↦ ∑ i, f i (z i)) '' Set.univ.pi P) :=
    ⟨∑ i, (hb_i i).some, by
      rintro _ ⟨z, hz, rfl⟩
      exact Finset.sum_le_sum fun i _ ↦ (hb_i i).choose_spec ⟨z i, hz i (Set.mem_univ i), rfl⟩⟩
  have hrik := convexEnvelopeOf_sum_eq_of_simplex_concaveOn s₀ hP_comp hP_conv
    (ω := fun i z ↦ f i z.2) (fun i ↦ (hcont i).comp continuousOn_snd fun _ hz ↦ hz.2)
    (fun i yᵢ _ ↦ concaveOn_const (f i yᵢ) (convex_closedInterior s₀))
    (x₀ := 0) (by rw [hs₀]; exact Set.mem_singleton 0) hx
  simp only [hs₀] at hrik
  rw [← convexEnvelopeOf_zero_singleton_prod (convex_pi fun i _ ↦ hP_conv i) hb_big hx, hrik]
  exact Finset.sum_congr rfl fun i _ ↦
    convexEnvelopeOf_zero_singleton_prod (hP_conv i) (hb_i i) (hx i (Set.mem_univ i))

/-- **Disjoint Cartesian-product concave-envelope additivity**. -/
theorem concaveEnvelopeOf_sum_eq_of_pi
    {P : ∀ i, Set (E i)} (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i))
    {f : ∀ i, E i → ℝ} (hcont : ∀ i, ContinuousOn (f i) (P i))
    {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    concaveEnvelopeOf (Set.univ.pi P) (fun z ↦ ∑ i, f i (z i)) x =
      ∑ i, concaveEnvelopeOf (P i) (f i) (x i) := by
  have hneg : -(fun z : ∀ i, E i ↦ ∑ i, f i (z i)) = fun z ↦ ∑ i, (-f i) (z i) := by
    ext z; simp [Finset.sum_neg_distrib]
  rw [concaveEnvelopeOf_apply, hneg,
    convexEnvelopeOf_sum_eq_of_pi hP_comp hP_conv (fun i ↦ (hcont i).neg) hx,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (concaveEnvelopeOf_apply _ _ _).symm

/-- **Disjoint Cartesian-product bounded-graph convex-hull decomposition**. -/
theorem convexHull_boundedGraph_sum_eq_of_pi
    {P : ∀ i, Set (E i)} (hP_comp : ∀ i, IsCompact (P i)) (hP_conv : ∀ i, Convex ℝ (P i))
    {f : ∀ i, E i → ℝ} (hcont : ∀ i, ContinuousOn (f i) (P i)) :
    convexHull ℝ (boundedGraph (Set.univ.pi P) (fun z ↦ ∑ i, f i (z i))) =
      {p | p.1 ∈ Set.univ.pi P ∧
        ∃ w : ι → ℝ, p.2 = ∑ i, w i ∧
          ∀ i, (p.1 i, w i) ∈ convexHull ℝ (boundedGraph (P i) (f i))} := by
  have hS_conv : Convex ℝ (Set.univ.pi P) := convex_pi fun i _ ↦ hP_conv i
  have hS_comp : IsCompact (Set.univ.pi P) := isCompact_univ_pi hP_comp
  have hF_cont : ContinuousOn (fun z : ∀ i, E i ↦ ∑ i, f i (z i)) (Set.univ.pi P) :=
    continuousOn_sum_finset Finset.univ fun i _ ↦
      (hcont i).comp (continuous_apply i).continuousOn fun z hz ↦ hz i (Set.mem_univ i)
  ext ⟨x, t⟩
  rw [mem_convexHull_boundedGraph_iff_of_convex hS_conv hS_comp hF_cont]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hlo, hhi⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, w, hw_eq, hw_mem⟩ ↦ ⟨hx, ?_, ?_⟩⟩
  · rw [convexEnvelopeOf_sum_eq_of_pi hP_comp hP_conv hcont hx] at hlo
    rw [concaveEnvelopeOf_sum_eq_of_pi hP_comp hP_conv hcont hx] at hhi
    have hab : ∀ i, convexEnvelopeOf (P i) (f i) (x i) ≤
        concaveEnvelopeOf (P i) (f i) (x i) := fun i ↦ by
      have hcomp_img := (hP_comp i).image_of_continuousOn (hcont i)
      exact convexEnvelopeOf_le_concaveEnvelopeOf hcomp_img.bddBelow hcomp_img.bddAbove
        (subset_convexHull ℝ _ (hx i (Set.mem_univ i)))
    obtain ⟨w, htw, hwIcc⟩ := exists_sum_eq_of_mem_Icc_sum hab hlo hhi
    refine ⟨w, htw, fun i ↦ ?_⟩
    rw [mem_convexHull_boundedGraph_iff_of_convex (hP_conv i) (hP_comp i) (hcont i)]
    exact ⟨hx i (Set.mem_univ i), (hwIcc i).1, (hwIcc i).2⟩
  · rw [convexEnvelopeOf_sum_eq_of_pi hP_comp hP_conv hcont hx, hw_eq]
    exact Finset.sum_le_sum fun i _ ↦
      ((mem_convexHull_boundedGraph_iff_of_convex (hP_conv i) (hP_comp i) (hcont i)).mp
        (hw_mem i)).2.1
  · rw [concaveEnvelopeOf_sum_eq_of_pi hP_comp hP_conv hcont hx, hw_eq]
    exact Finset.sum_le_sum fun i _ ↦
      ((mem_convexHull_boundedGraph_iff_of_convex (hP_conv i) (hP_comp i) (hcont i)).mp
        (hw_mem i)).2.2

end IntervalAndPi

section SharpnessCounterexample

private lemma convexEnvelopeOf_le_midpoint {F : Type*} [AddCommGroup F] [Module ℝ F]
    {S : Set F} {g : F → ℝ} (hb : BddBelow (g '' S)) {p₀ p₁ q : F}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hq : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ = q) :
    convexEnvelopeOf S g q ≤ (1 / 2 : ℝ) * g p₀ + (1 / 2 : ℝ) * g p₁ := by
  let pt : Fin 2 → F := fun j ↦ if j = 0 then p₀ else p₁
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  rw [← (by simpa [Fin.sum_univ_two, w, pt] using hq : ∑ j : Fin 2, w j • pt j = q)]
  simpa [Fin.sum_univ_two, w, pt] using
    convexEnvelopeOf_le_sum_of_convexComb hb (s := Finset.univ) (w := w) (p := pt)
      (fun _ _ ↦ by norm_num [w]) (by simp [w]) (fun j _ ↦ by fin_cases j <;> simp [pt, hp₀, hp₁])

/-- **Sharpness of the simplex hypothesis on non-simplex convex polytopes**: on the unit square
`P₀ = Set.Icc (0 : Fin 2 → ℝ) 1` (a nonempty compact convex polytope) and compact intervals
`P i = Set.Icc (0 : ℝ) 1` (`i : Fin 2`), there exist continuous bilinear maps
`ω : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ` (each linear, hence both concave and convex, in `x₀ ∈ P₀`) and an
interior point `(x₀, y) ∈ P₀ ×ˢ Set.univ.pi P` at which
`convexEnvelopeOf (P₀ ×ˢ Set.univ.pi P) (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, y) = 0`, whereas
`∑ i, convexEnvelopeOf (P₀ ×ˢ P i) (ω i) (x₀, y i) = -1 / 2`. -/
theorem exists_square_not_convexEnvelopeOf_sum_eq :
    let P₀ : Set (Fin 2 → ℝ) := Set.Icc 0 1
    let P : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
    ∃ (ω : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ) (x₀ : Fin 2 → ℝ) (y : Fin 2 → ℝ),
      IsPolytope P₀ ∧ P₀.Nonempty ∧ (∀ i, ContinuousOn (ω i) (P₀ ×ˢ P i)) ∧
      (∀ i, ∀ t ∈ P i,
        ConcaveOn ℝ P₀ (fun u ↦ ω i (u, t)) ∧ ConvexOn ℝ P₀ (fun u ↦ ω i (u, t))) ∧
      x₀ ∈ P₀ ∧ y ∈ Set.univ.pi P ∧
      convexEnvelopeOf (P₀ ×ˢ Set.univ.pi P) (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, y) = 0 ∧
      ∑ i, convexEnvelopeOf (P₀ ×ˢ P i) (ω i) (x₀, y i) = -1 / 2 ∧
      convexEnvelopeOf (P₀ ×ˢ Set.univ.pi P) (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, y) ≠
        ∑ i, convexEnvelopeOf (P₀ ×ˢ P i) (ω i) (x₀, y i) := by
  classical
  dsimp only
  let P₀ : Set (Fin 2 → ℝ) := Set.Icc 0 1
  let P : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
  let ω : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ :=
    fun i z ↦ if i = 0 then (z.1 0 + z.1 1) * z.2 else (z.1 0 - z.1 1) * z.2
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP₀_conv : Convex ℝ P₀ := convex_Icc 0 1
  have hmem_P₀_iff : ∀ u : Fin 2 → ℝ, u ∈ P₀ ↔
      (0 ≤ u 0 ∧ u 0 ≤ 1) ∧ (0 ≤ u 1 ∧ u 1 ≤ 1) := fun u ↦ by
    simp only [P₀, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Fin.forall_fin_two]; tauto
  have hP₀_poly : IsPolytope P₀ := by
    let v : Bool × Bool → (Fin 2 → ℝ) := fun c k ↦ if (if k = 0 then c.1 else c.2) then 1 else 0
    refine ⟨Finset.univ.image v, le_antisymm (convexHull_min ?_ hP₀_conv) fun u hu ↦ ?_⟩
    · intro z hz
      obtain ⟨⟨b₀, b₁⟩, -, rfl⟩ := Finset.mem_image.mp hz
      cases b₀ <;> cases b₁ <;> rw [hmem_P₀_iff] <;> norm_num [v]
    · obtain ⟨⟨hu00, hu01⟩, ⟨hu10, hu11⟩⟩ := (hmem_P₀_iff u).mp hu
      let w : Bool × Bool → ℝ :=
        fun c ↦ (if c.1 then u 0 else 1 - u 0) * (if c.2 then u 1 else 1 - u 1)
      have hw0 : ∀ c ∈ (Finset.univ : Finset (Bool × Bool)), 0 ≤ w c := fun ⟨b₀, b₁⟩ _ ↦ by
        cases b₀ <;> cases b₁ <;> dsimp [w] <;> nlinarith
      have hv_mem : ∀ c ∈ (Finset.univ : Finset (Bool × Bool)),
          v c ∈ convexHull ℝ (↑(Finset.univ.image v) : Set (Fin 2 → ℝ)) := fun c _ ↦
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (mem_univ c)))
      convert (convex_convexHull ℝ (↑(Finset.univ.image v) : Set (Fin 2 → ℝ))).sum_mem
        hw0 (by simp [Fintype.sum_prod_type, w]; ring) hv_mem using 1
      ext k; fin_cases k <;> simp [Fintype.sum_prod_type, w, v] <;> ring
  have hx₀ : x₀ ∈ P₀ := by rw [hmem_P₀_iff]; norm_num [x₀]
  have hy : y ∈ Set.univ.pi P := fun _ _ ↦ by simp [P, y]; norm_num
  have hω_cont : ∀ i, ContinuousOn (ω i) (P₀ ×ˢ P i) := fun i ↦ by
    fin_cases i
    · exact Continuous.continuousOn (show Continuous fun z : (Fin 2 → ℝ) × ℝ ↦
        (z.1 0 + z.1 1) * z.2 by fun_prop)
    · exact Continuous.continuousOn (show Continuous fun z : (Fin 2 → ℝ) × ℝ ↦
        (z.1 0 - z.1 1) * z.2 by fun_prop)
  have hω_aff : ∀ i, ∀ t ∈ P i,
      ConcaveOn ℝ P₀ (fun u ↦ ω i (u, t)) ∧ ConvexOn ℝ P₀ (fun u ↦ ω i (u, t)) := fun i t _ ↦ by
    let p₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
    let p₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
    let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := if i = 0 then t • (p₀ + p₁) else t • (p₀ - p₁)
    rw [show (fun u : Fin 2 → ℝ ↦ ω i (u, t)) = L by
      ext u; fin_cases i <;> simp [ω, L, p₀, p₁] <;> ring]
    exact ⟨(concaveOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_linearMap L
      |>.subset (subset_univ P₀) hP₀_conv,
      (convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_linearMap L
      |>.subset (subset_univ P₀) hP₀_conv⟩
  have hval_big :
      convexEnvelopeOf (P₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, y) = 0 := by
    let S_big : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := P₀ ×ˢ Set.univ.pi P
    let F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun z ↦ ∑ i, ω i (z.1, z.2 i)
    have hS_big_conv : Convex ℝ S_big := hP₀_conv.prod (convex_pi fun _ _ ↦ convex_Icc 0 1)
    have hF_eq : F = fun z ↦ (z.1 0 + z.1 1) * z.2 0 + (z.1 0 - z.1 1) * z.2 1 := by
      ext z; simp [F, Fin.sum_univ_two, ω]
    have hb_big : BddBelow (F '' S_big) :=
      ((isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image_of_continuousOn
        (hF_eq ▸ Continuous.continuousOn (by fun_prop))).bddBelow
    apply le_antisymm
    · let u₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun k ↦ if k = 0 then 0 else 1, fun _ ↦ 1)
      let u₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun k ↦ if k = 0 then 1 else 0, fun _ ↦ 0)
      have hu₀ : u₀ ∈ S_big := ⟨by rw [hmem_P₀_iff]; norm_num [u₀], fun _ _ ↦ by simp [P, u₀]⟩
      have hu₁ : u₁ ∈ S_big := ⟨by rw [hmem_P₀_iff]; norm_num [u₁], fun _ _ ↦ by simp [P, u₁]⟩
      refine (convexEnvelopeOf_le_midpoint hb_big hu₀ hu₁ ?_).trans (by simp [hF_eq, u₀, u₁])
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
        fin_cases k <;> norm_num [u₀, u₁, x₀, y]
    · let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ :=
        (LinearMap.proj (R := ℝ) (0 : Fin 2)).comp (LinearMap.fst ℝ _ _) +
          (LinearMap.proj (R := ℝ) (0 : Fin 2)).comp (LinearMap.snd ℝ _ _)
      have hmin : IsConvexMinorantOf S_big F (fun z ↦ L z + (-1)) := by
        rw [isConvexMinorantOf_of_convex hS_big_conv]
        refine ⟨((convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_linearMap L
          |>.subset (subset_univ S_big) hS_big_conv).add_const (-1), fun z hz ↦ ?_⟩
        obtain ⟨⟨hu00, hu01⟩, ⟨hu10, hu11⟩⟩ := (hmem_P₀_iff z.1).mp hz.1
        obtain ⟨hy00, hy01⟩ := hz.2 0 (Set.mem_univ 0)
        obtain ⟨hy10, hy11⟩ := hz.2 1 (Set.mem_univ 1)
        rw [congrFun hF_eq z]
        change z.1 0 + z.2 0 + -1 ≤ (z.1 0 + z.1 1) * z.2 0 + (z.1 0 - z.1 1) * z.2 1
        have hid : (z.1 0 + z.1 1) * z.2 0 + (z.1 0 - z.1 1) * z.2 1 - (z.1 0 + z.2 0 + -1) =
            (1 - z.1 0) * ((1 - z.1 1) * (1 - z.2 0) + z.1 1 * (1 - z.2 1)) +
              z.1 0 * ((1 - z.1 1) * z.2 1 + z.1 1 * z.2 0) := by ring
        have hnn : 0 ≤ (1 - z.1 0) * ((1 - z.1 1) * (1 - z.2 0) + z.1 1 * (1 - z.2 1)) +
            z.1 0 * ((1 - z.1 1) * z.2 1 + z.1 1 * z.2 0) := by
          have h1 : 0 ≤ 1 - z.1 0 := by linarith
          have h2 : 0 ≤ 1 - z.1 1 := by linarith
          have h3 : 0 ≤ 1 - z.2 0 := by linarith
          have h4 : 0 ≤ 1 - z.2 1 := by linarith
          positivity
        linarith
      have hmem_xy : (x₀, y) ∈ S_big := ⟨hx₀, hy⟩
      have hle := le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ S_big hmem_xy)
      have hL_xy : L (x₀, y) + (-1) = 0 := by norm_num [L, x₀, y]
      exact hL_xy ▸ hle
  have hval_0 : convexEnvelopeOf (P₀ ×ˢ P 0) (ω 0) (x₀, y 0) = 0 := by
    have hb0 : BddBelow (ω 0 '' (P₀ ×ˢ P 0)) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hω_cont 0)).bddBelow
    apply le_antisymm
    · refine (convexEnvelopeOf_le_midpoint hb0
        (p₀ := (fun _ ↦ 0, 1)) (p₁ := (fun _ ↦ 1, 0))
        ⟨by rw [hmem_P₀_iff]; norm_num, by simp [P]⟩
        ⟨by rw [hmem_P₀_iff]; norm_num, by simp [P]⟩
        (Prod.ext (funext fun _ ↦ by norm_num [x₀]) (by norm_num [y]))).trans (by simp [ω])
    · have hmem0 : (x₀, y 0) ∈ P₀ ×ˢ P 0 := ⟨hx₀, hy 0 (Set.mem_univ 0)⟩
      refine le_convexEnvelopeOf_of_mem (IsConvexMinorantOf.const fun z hz ↦ ?_)
        (subset_convexHull ℝ (P₀ ×ˢ P 0) hmem0)
      obtain ⟨⟨hu00, _⟩, ⟨hu10, _⟩⟩ := (hmem_P₀_iff z.1).mp hz.1
      obtain ⟨ht0, _⟩ := hz.2; simp only [ω, ↓reduceIte]; positivity
  have hval_1 : convexEnvelopeOf (P₀ ×ˢ P 1) (ω 1) (x₀, y 1) = -1 / 2 := by
    have hconv1 : Convex ℝ (P₀ ×ˢ P 1) := hP₀_conv.prod (convex_Icc 0 1)
    have hb1 : BddBelow (ω 1 '' (P₀ ×ˢ P 1)) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hω_cont 1)).bddBelow
    apply le_antisymm
    · refine (convexEnvelopeOf_le_midpoint hb1
        (p₀ := (fun k ↦ if k = 0 then 0 else 1, 1)) (p₁ := (fun k ↦ if k = 0 then 1 else 0, 0))
        ⟨by rw [hmem_P₀_iff]; norm_num, by simp [P]⟩
        ⟨by rw [hmem_P₀_iff]; norm_num, by simp [P]⟩
        (Prod.ext (funext fun k ↦ by fin_cases k <;> norm_num [x₀]) (by norm_num [y]))).trans
        (by simp [ω]; norm_num)
    · let L : ((Fin 2 → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        -((LinearMap.proj (R := ℝ) (1 : Fin 2)).comp (LinearMap.fst ℝ _ _))
      have hmin : IsConvexMinorantOf (P₀ ×ˢ P 1) (ω 1) L := by
        rw [isConvexMinorantOf_of_convex hconv1]
        refine ⟨(convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_linearMap L
          |>.subset (subset_univ _) hconv1, fun z hz ↦ ?_⟩
        obtain ⟨⟨hu00, _⟩, ⟨hu10, _⟩⟩ := (hmem_P₀_iff z.1).mp hz.1
        obtain ⟨ht0, ht1⟩ := hz.2
        change -z.1 1 ≤ (z.1 0 - z.1 1) * z.2
        have hid : (z.1 0 - z.1 1) * z.2 - (-z.1 1) = z.1 0 * z.2 + z.1 1 * (1 - z.2) := by ring
        have hnn : 0 ≤ z.1 0 * z.2 + z.1 1 * (1 - z.2) := by
          have h1 : 0 ≤ 1 - z.2 := by linarith
          positivity
        linarith
      have hmem1 : (x₀, y 1) ∈ P₀ ×ˢ P 1 := ⟨hx₀, hy 1 (Set.mem_univ 1)⟩
      have hle := le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ (P₀ ×ˢ P 1) hmem1)
      have hL_xy1 : L (x₀, y 1) = -1 / 2 := by norm_num [L, x₀]
      exact hL_xy1 ▸ hle
  have hsum_val : ∑ i : Fin 2, convexEnvelopeOf (P₀ ×ˢ P i) (ω i) (x₀, y i) = -1 / 2 := by
    rw [Fin.sum_univ_two, hval_0, hval_1]; norm_num
  exact ⟨ω, x₀, y, hP₀_poly, ⟨x₀, hx₀⟩, hω_cont, hω_aff, hx₀, hy, hval_big, hsum_val,
    by rw [hval_big, hsum_val]; norm_num⟩

end SharpnessCounterexample

end Convex
