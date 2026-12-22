/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Polyhedral Unions: Positive Separation, Connected Components, and Piecewise Constancy

This module develops finite unions of convex polyhedra (`TauCeti.IsConvexPolyhedron`) in
finite-dimensional real inner product spaces. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Positive separation of disjoint convex polyhedra**: any two disjoint convex polyhedra
   `P` and `Q` in a finite-dimensional real inner product space are separated by a strictly
   positive Euclidean distance (`∃ δ > 0, ∀ x ∈ P, ∀ y ∈ Q, δ ≤ dist x y`), proved via
   finitely generated pointed-cone duality (`PointedCone.FG`).
2. **Connected-component decomposition of polyhedral unions**: every finite union `⋃ P ∈ s, P` of
   convex polyhedra decomposes into a finite set `comps` of nonempty, closed, connected components,
   each itself a finite union of convex polyhedra from `s`, pairwise separated by a uniform
   `δ > 0`, and coinciding with the topological connected components `connectedComponentIn` of the
   union.
3. **Constancy on connected components**: any function constant on each polyhedral piece `P ∈ s`
   is constant on each connected component of `⋃ P ∈ s, P`.
4. **Sharpness counterexample**: failure of positive separation for the disjoint closed convex
   non-polyhedral hyperbola epigraph `{(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ x * y}` and axis `{y = 0}` in
   `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `Optimization.exists_pos_dist_of_disjoint_isConvexPolyhedron`: positive distance separation for
  disjoint convex polyhedra.
* `Optimization.exists_polyhedral_connectedComponents`: finite connected-component decomposition
  of a finite union of convex polyhedra with uniform positive separation and topological
  `connectedComponentIn` identification.
* `Optimization.eq_on_polyhedral_component_of_piecewise_const`: constancy on each connected
  component of a function constant on each piece.
* `Optimization.not_pos_dist_disjoint_closed_convex_hyperbola_fin2`: sharpness counterexample in
  `EuclideanSpace ℝ (Fin 2)` showing polyhedrality is necessary for positive separation.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series **28**, Section 19
  (Theorem 19.3, Corollary 19.3.1) and Section 22, ISBN 0-691-08069-0.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis* (1998), Grundlehren der
  mathematischen Wissenschaften **317**, Chapters 2 and 6, ISBN 3-540-62772-3.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Sections 2.2, 2.5, and 5.8, ISBN 978-0-521-83378-3.
* Nguyen Nang Thieu, *Dynamical Systems and Nonconvex Quadratic Programs*, arXiv:2609.06088
  (2026) (source licensed under CC BY 4.0).

## Tags

convex polyhedron, polyhedral union, positive separation, connected component, Farkas lemma
-/

public section

open Metric Set
open scoped BigOperators InnerProductSpace

namespace Optimization

section Separation

private lemma exists_inner_le_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ (m : ℕ) (a : Fin m → E) (b : Fin m → ℝ), P = {x : E | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  refine ⟨m, fun i ↦ (InnerProductSpace.toDual ℝ E).symm (g i).contLinear, fun i ↦ -(g i) 0, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hgx : g i x = (g i).contLinear x + g i 0 := by
    have h := (g i).map_vadd (0 : E) x
    simpa only [vadd_eq_add, add_zero] using h
  rw [InnerProductSpace.toDual_symm_apply, hgx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Positive separation of disjoint convex polyhedra**: if `P` and `Q` are disjoint convex
polyhedra (`TauCeti.IsConvexPolyhedron`) in a finite-dimensional real inner product space `E`, then
there exists `δ > 0` such that `δ ≤ dist x y` for all `x ∈ P` and `y ∈ Q`. -/
theorem exists_pos_dist_of_disjoint_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hQ : TauCeti.IsConvexPolyhedron Q)
    (hdisj : Disjoint P Q) :
    ∃ δ > 0, ∀ x ∈ P, ∀ y ∈ Q, δ ≤ dist x y := by
  classical
  -- Step 1: Represent `P` and `Q` as finite intersections of inner-product half-spaces.
  obtain ⟨m₁, a₁, b₁, rfl⟩ := exists_inner_le_of_isConvexPolyhedron hP
  obtain ⟨m₂, a₂, b₂, rfl⟩ := exists_inner_le_of_isConvexPolyhedron hQ
  let gen : Option (Fin m₁ ⊕ Fin m₂) → E × ℝ :=
    Option.elim' (0, 1) (Sum.elim (fun i ↦ (a₁ i, b₁ i)) (fun j ↦ (a₂ j, b₂ j)))
  -- Step 2: By finitely generated cone duality, disjointness places `(0, -1)` in the cone.
  have hmem : ((0 : E), (-1 : ℝ)) ∈ PointedCone.hull ℝ (Set.range gen) := by
    by_contra hnot
    obtain ⟨f, hfC, hf_neg⟩ :=
      (Submodule.fg_span (Set.finite_range gen)).exists_cone_dual_nonneg_and_lt_zero hnot
    have hf1_pos : 0 < f (0, 1) := by
      have hneg : f (0, -1) = -f (0, 1) := by simpa using map_neg f ((0 : E), (1 : ℝ))
      linarith
    let g : E →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ -(f (0, 1))⁻¹ * f (u, 0)
        map_add' := fun u₁ u₂ ↦ by
          rw [show (u₁ + u₂, (0 : ℝ)) = (u₁, 0) + (u₂, 0) by ext <;> simp, map_add]; ring
        map_smul' := fun r u ↦ by
          rw [show (r • u, (0 : ℝ)) = r • (u, (0 : ℝ)) by ext <;> simp, map_smul]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
    let x : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
    have hle_of_nonneg : ∀ (a : E) (b : ℝ), 0 ≤ f (a, b) → ⟪a, x⟫_ℝ ≤ b := fun a b hge ↦ by
      have hsplit : f (a, b) = f (a, 0) + b * f (0, 1) := by
        rw [show (a, b) = (a, 0) + b • ((0 : E), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]
      have hinner : ⟪a, x⟫_ℝ = -(f (0, 1))⁻¹ * f (a, 0) := by
        rw [real_inner_comm]; simp [x, g]
      rw [hinner]
      have hdiv := mul_nonneg (inv_nonneg.mpr hf1_pos.le) (hsplit ▸ hge)
      rw [mul_add, ← mul_assoc, mul_comm (f (0, 1))⁻¹ b, mul_assoc,
        inv_mul_cancel₀ hf1_pos.ne', mul_one] at hdiv
      linarith
    have hxP : x ∈ {x : E | ∀ i, ⟪a₁ i, x⟫_ℝ ≤ b₁ i} := fun i ↦
      hle_of_nonneg (a₁ i) (b₁ i) (hfC _ (PointedCone.subset_hull ⟨some (Sum.inl i), rfl⟩))
    have hxQ : x ∈ {x : E | ∀ j, ⟪a₂ j, x⟫_ℝ ≤ b₂ j} := fun j ↦
      hle_of_nonneg (a₂ j) (b₂ j) (hfC _ (PointedCone.subset_hull ⟨some (Sum.inr j), rfl⟩))
    exact (Set.disjoint_left.mp hdisj hxP) hxQ
  -- Step 3: Extract nonnegative Farkas multipliers and derive the Cauchy--Schwarz separation bound.
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  have hw_fst :
      (∑ i : Fin m₁, (w (some (Sum.inl i)) : ℝ) • a₁ i) +
        (∑ j : Fin m₂, (w (some (Sum.inr j)) : ℝ) • a₂ j) = 0 := by
    have h1 := congrArg Prod.fst hw
    simpa [Fintype.sum_option, Fintype.sum_sum_type, gen, Prod.fst_sum, Nonneg.coe_smul] using h1
  have hw_snd :
      (w none : ℝ) + (∑ i : Fin m₁, (w (some (Sum.inl i)) : ℝ) * b₁ i) +
        (∑ j : Fin m₂, (w (some (Sum.inr j)) : ℝ) * b₂ j) = -1 := by
    have h2 := congrArg Prod.snd hw
    simp only [Fintype.sum_option, Fintype.sum_sum_type, gen, Option.elim'_none,
      Option.elim'_some, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum,
      Prod.smul_snd] at h2
    change (w none : ℝ) * 1 + ((∑ i : Fin m₁, (w (some (Sum.inl i)) : ℝ) * b₁ i) +
      ∑ j : Fin m₂, (w (some (Sum.inr j)) : ℝ) * b₂ j) = -1 at h2
    linarith
  let v : E := ∑ i : Fin m₁, (w (some (Sum.inl i)) : ℝ) • a₁ i
  have hv_neg : ∑ j : Fin m₂, (w (some (Sum.inr j)) : ℝ) • a₂ j = -v :=
    eq_neg_of_add_eq_zero_right hw_fst
  refine ⟨(‖v‖ + 1)⁻¹, by positivity, fun x hx y hy ↦ ?_⟩
  have hx_sum : ⟪v, x⟫_ℝ ≤ ∑ i : Fin m₁, (w (some (Sum.inl i)) : ℝ) * b₁ i := by
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hx i) (w (some (Sum.inl i))).val_nonneg
  have hy_sum : ⟪-v, y⟫_ℝ ≤ ∑ j : Fin m₂, (w (some (Sum.inr j)) : ℝ) * b₂ j := by
    rw [← hv_neg, sum_inner]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hy j) (w (some (Sum.inr j))).val_nonneg
  have hinner_neg : 1 ≤ ⟪-v, x - y⟫_ℝ := by
    have hxy : ⟪-v, x - y⟫_ℝ = -⟪v, x⟫_ℝ - ⟪-v, y⟫_ℝ := by
      rw [inner_sub_right, inner_neg_left]
    linarith [(w none).val_nonneg]
  have hcs : ⟪-v, x - y⟫_ℝ ≤ ‖v‖ * dist x y := by
    rw [dist_eq_norm]
    simpa [norm_neg] using real_inner_le_norm (-v) (x - y)
  have h1 : 1 ≤ dist x y * (‖v‖ + 1) := by
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr h1

end Separation

section ConnectedComponents

private def pieceRel {E : Type*} (s : Finset (Set E)) (A B : Set E) : Prop :=
  A ∈ s ∧ A.Nonempty ∧ B ∈ s ∧ B.Nonempty ∧ (A ∩ B).Nonempty

private lemma pieceRel_mem_of_eqvGen_both {E : Type*} {s : Finset (Set E)}
    {A B : Set E} (hAB : Relation.EqvGen (pieceRel s) A B) :
    (A ∈ s ∧ A.Nonempty) ↔ (B ∈ s ∧ B.Nonempty) := by
  induction hAB with
  | rel _ _ h => exact ⟨fun _ ↦ ⟨h.2.2.1, h.2.2.2.1⟩, fun _ ↦ ⟨h.1, h.2.1⟩⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def pieceComponent {E : Type*} (s : Finset (Set E)) (A : Set E) : Set E :=
  ⋃ B ∈ s, ⋃ (_ : B.Nonempty ∧ Relation.EqvGen (pieceRel s) A B), B

private lemma mem_pieceComponent_iff {E : Type*} (s : Finset (Set E)) (A : Set E) (x : E) :
    x ∈ pieceComponent s A ↔
      ∃ B ∈ s, B.Nonempty ∧ Relation.EqvGen (pieceRel s) A B ∧ x ∈ B := by
  simp only [pieceComponent, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨B, hBs, ⟨hBne, hrel⟩, hx⟩ ↦ ⟨B, hBs, hBne, hrel, hx⟩,
    fun ⟨B, hBs, hBne, hrel, hx⟩ ↦ ⟨B, hBs, ⟨hBne, hrel⟩, hx⟩⟩

private lemma subset_pieceComponent {E : Type*} (s : Finset (Set E))
    {A B : Set E} (hBs : B ∈ s) (hBne : B.Nonempty)
    (hAB : Relation.EqvGen (pieceRel s) A B) :
    B ⊆ pieceComponent s A := fun x hx ↦
  (mem_pieceComponent_iff s A x).mpr ⟨B, hBs, hBne, hAB, hx⟩

private lemma eqvGen_pieceRel_of_mem_inter {E : Type*} {s : Finset (Set E)}
    {A B : Set E} {z : E} (hzA : z ∈ pieceComponent s A) (hzB : z ∈ pieceComponent s B) :
    Relation.EqvGen (pieceRel s) A B := by
  rw [mem_pieceComponent_iff] at hzA hzB
  obtain ⟨A', hA's, hA'ne, hAA', hzA'⟩ := hzA
  obtain ⟨B', hB's, hB'ne, hBB', hzB'⟩ := hzB
  exact Relation.EqvGen.trans _ _ _ hAA'
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨hA's, hA'ne, hB's, hB'ne, ⟨z, hzA', hzB'⟩⟩)
      (Relation.EqvGen.symm _ _ hBB'))

private lemma isConnected_pieceComponent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset (Set E)) (hs : ∀ P ∈ s, TauCeti.IsConvexPolyhedron P)
    {A : Set E} (hAs : A ∈ s) (hAne : A.Nonempty) :
    IsConnected (pieceComponent s A) := by
  have ⟨x₀, hx₀A⟩ := hAne
  have hx₀ : x₀ ∈ pieceComponent s A :=
    subset_pieceComponent s hAs hAne (Relation.EqvGen.refl A) hx₀A
  have hcomp_eq : ∀ {B C : Set E},
      Relation.EqvGen (pieceRel s) B C →
      Relation.EqvGen (pieceRel s) A B →
      ∀ b ∈ B, ∀ c ∈ C,
        connectedComponentIn (pieceComponent s A) b =
          connectedComponentIn (pieceComponent s A) c := by
    intro B C hBC
    induction hBC with
    | rel X Y hrel =>
      intro hAX b hb c hc
      have ⟨hXs, hXne, hYs, hYne, z, hzX, hzY⟩ := hrel
      have hAY : Relation.EqvGen (pieceRel s) A Y :=
        Relation.EqvGen.trans _ _ _ hAX (Relation.EqvGen.rel _ _ hrel)
      have hX_pre : IsPreconnected X := (hs X hXs).convex.isPreconnected
      have hY_pre : IsPreconnected Y := (hs Y hYs).convex.isPreconnected
      have h1 := hX_pre.subset_connectedComponentIn hb (subset_pieceComponent s hXs hXne hAX)
      have h2 := hY_pre.subset_connectedComponentIn hc (subset_pieceComponent s hYs hYne hAY)
      have hz1 : z ∈ connectedComponentIn (pieceComponent s A) b := h1 hzX
      have hz2 : z ∈ connectedComponentIn (pieceComponent s A) c := h2 hzY
      exact (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
    | refl X =>
      intro hAX b hb c hc
      have hX := (pieceRel_mem_of_eqvGen_both hAX).mp ⟨hAs, hAne⟩
      have hX_pre : IsPreconnected X := (hs X hX.1).convex.isPreconnected
      exact connectedComponentIn_eq
        (hX_pre.subset_connectedComponentIn hb (subset_pieceComponent s hX.1 hX.2 hAX) hc)
    | symm X Y hXY ih =>
      intro hAY b hb c hc
      have hAX : Relation.EqvGen (pieceRel s) A X :=
        Relation.EqvGen.trans _ _ _ hAY (Relation.EqvGen.symm _ _ hXY)
      exact (ih hAX c hc b hb).symm
    | trans X Y Z hXY hYZ ihXY ihYZ =>
      intro hAX b hb d hd
      have hAY : Relation.EqvGen (pieceRel s) A Y :=
        Relation.EqvGen.trans _ _ _ hAX hXY
      have hY := (pieceRel_mem_of_eqvGen_both hAY).mp ⟨hAs, hAne⟩
      obtain ⟨c, hc⟩ := hY.2
      exact (ihXY hAX b hb c hc).trans (ihYZ hAY c hc d hd)
  refine ⟨⟨x₀, hx₀⟩, fun U V hU hV hsub hU_ne hV_ne ↦ ?_⟩
  obtain ⟨x, hxcomp, hxU⟩ := hU_ne
  obtain ⟨y, hycomp, hyV⟩ := hV_ne
  rw [mem_pieceComponent_iff] at hxcomp hycomp
  obtain ⟨B, hBs, hBne, hAB, hxB⟩ := hxcomp
  obtain ⟨C, hCs, hCne, hAC, hyC⟩ := hycomp
  have hsub_of : ∀ {D : Set E}, D ∈ s → D.Nonempty → Relation.EqvGen (pieceRel s) A D →
      D ⊆ connectedComponentIn (pieceComponent s A) x₀ := fun hDs hDne hAD z hz ↦ by
    rw [hcomp_eq hAD (Relation.EqvGen.refl A) x₀ hx₀A z hz]
    exact mem_connectedComponentIn (subset_pieceComponent s hDs hDne hAD hz)
  have hconn_UV : connectedComponentIn (pieceComponent s A) x₀ ⊆ U ∪ V :=
    (connectedComponentIn_subset (pieceComponent s A) x₀).trans hsub
  obtain ⟨z, hz_cc, hz_UV⟩ := isPreconnected_connectedComponentIn U V hU hV hconn_UV
    ⟨x, hsub_of hBs hBne hAB hxB, hxU⟩ ⟨y, hsub_of hCs hCne hAC hyC, hyV⟩
  exact ⟨z, connectedComponentIn_subset (pieceComponent s A) x₀ hz_cc, hz_UV⟩

private lemma pieceComponent_eq_of_eqvGen {E : Type*} (s : Finset (Set E))
    {A B : Set E} (hAB : Relation.EqvGen (pieceRel s) A B) :
    pieceComponent s A = pieceComponent s B := by
  ext x
  simp only [mem_pieceComponent_iff]
  exact ⟨fun ⟨C, hCs, hCne, hAC, hx⟩ ↦
      ⟨C, hCs, hCne, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hAB) hAC, hx⟩,
    fun ⟨C, hCs, hCne, hBC, hx⟩ ↦
      ⟨C, hCs, hCne, Relation.EqvGen.trans _ _ _ hAB hBC, hx⟩⟩

private lemma eq_on_pieceComponent_of_piecewise_const {E α : Type*} (s : Finset (Set E))
    (f : E → α) (hf : ∀ P ∈ s, ∀ x ∈ P, ∀ y ∈ P, f x = f y)
    {A : Set E} {x y : E}
    (hx : x ∈ pieceComponent s A) (hy : y ∈ pieceComponent s A) :
    f x = f y := by
  have hrel_const : ∀ {B C : Set E}, Relation.EqvGen (pieceRel s) B C →
      B ∈ s → ∀ b ∈ B, ∀ c ∈ C, f b = f c := by
    intro B C hBC
    induction hBC with
    | rel X Y h =>
      intro _ b hb c hc
      obtain ⟨hXs, _, hYs, _, z, hzX, hzY⟩ := h
      exact (hf X hXs b hb z hzX).trans (hf Y hYs z hzY c hc)
    | refl X => intro hXs b hb c hc; exact hf X hXs b hb c hc
    | symm X Y hXY ih =>
      intro hYs b hb c hc
      have hXs := ((pieceRel_mem_of_eqvGen_both hXY).mpr ⟨hYs, ⟨b, hb⟩⟩).1
      exact (ih hXs c hc b hb).symm
    | trans X Y Z hXY hYZ ih1 ih2 =>
      intro hXs b hb d hd
      have hY := (pieceRel_mem_of_eqvGen_both hXY).mp ⟨hXs, ⟨b, hb⟩⟩
      obtain ⟨c, hc⟩ := hY.2
      exact (ih1 hXs b hb c hc).trans (ih2 hY.1 c hc d hd)
  rw [mem_pieceComponent_iff] at hx hy
  obtain ⟨B, hBs, _, hAB, hxB⟩ := hx
  obtain ⟨C, _, _, hAC, hyC⟩ := hy
  exact hrel_const (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hAB) hAC)
    hBs x hxB y hyC

private lemma exists_polyhedral_connectedComponents_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset (Set E)) (hs : ∀ P ∈ s, TauCeti.IsConvexPolyhedron P) :
    ∃ comps : Finset (Set E),
      (∀ K ∈ comps, ∃ A ∈ s, A.Nonempty ∧ K = pieceComponent s A) ∧
      (∀ K ∈ comps, K.Nonempty ∧ IsClosed K ∧ IsConnected K) ∧
      (∀ K ∈ comps, ∃ sK : Finset (Set E),
        (∀ P ∈ sK, P ∈ s ∧ TauCeti.IsConvexPolyhedron P) ∧ K = ⋃ P ∈ sK, P) ∧
      (∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ → Disjoint K₁ K₂) ∧
      (⋃ K ∈ comps, K) = (⋃ P ∈ s, P) ∧
      (∃ δ > 0, ∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ →
        ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y) ∧
      (∀ K ∈ comps, ∀ x ∈ K, connectedComponentIn (⋃ P ∈ s, P) x = K) := by
  classical
  -- Step 1: Group nonempty polyhedra by overlap equivalence classes and verify basic properties.
  let sNe : Finset (Set E) := s.filter Set.Nonempty
  let comps : Finset (Set E) := sNe.image (pieceComponent s)
  have hcomp_rep : ∀ K ∈ comps, ∃ A ∈ s, A.Nonempty ∧ K = pieceComponent s A := by
    intro K hK
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨A, (Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2, rfl⟩
  have hcomp_props : ∀ K ∈ comps, K.Nonempty ∧ IsClosed K ∧ IsConnected K := by
    intro K hK
    obtain ⟨A, hAs, hAne, rfl⟩ := hcomp_rep K hK
    have hconn := isConnected_pieceComponent s hs hAs hAne
    refine ⟨hconn.nonempty, ?_, hconn⟩
    refine isClosed_biUnion_finset fun B hB ↦ ?_
    exact isClosed_iUnion_of_finite fun _ ↦ (hs B hB).isClosed
  have hcomp_union : ∀ K ∈ comps, ∃ sK : Finset (Set E),
      (∀ P ∈ sK, P ∈ s ∧ TauCeti.IsConvexPolyhedron P) ∧ K = ⋃ P ∈ sK, P := by
    intro K hK
    obtain ⟨A, _, _, rfl⟩ := hcomp_rep K hK
    let sK := s.filter (fun B ↦ B.Nonempty ∧ Relation.EqvGen (pieceRel s) A B)
    refine ⟨sK, fun P hP ↦ ⟨(Finset.mem_filter.mp hP).1, hs P (Finset.mem_filter.mp hP).1⟩, ?_⟩
    ext x
    rw [mem_pieceComponent_iff]
    simp [sK, and_assoc]
  -- Step 2: Distinct components are disjoint and cover the union.
  have hdisj_pieces : ∀ {A B : Set E},
      pieceComponent s A ≠ pieceComponent s B → ¬ Relation.EqvGen (pieceRel s) A B :=
    fun hne hrel ↦ hne (pieceComponent_eq_of_eqvGen s hrel)
  have hcomp_disj : ∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨A, _, _, rfl⟩ := hcomp_rep K₁ hK₁
    obtain ⟨B, _, _, rfl⟩ := hcomp_rep K₂ hK₂
    exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hdisj_pieces hne (eqvGen_pieceRel_of_mem_inter hx₁ hx₂)
  have hunion_eq : (⋃ K ∈ comps, K) = ⋃ P ∈ s, P := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨K, hK, hxK⟩
      obtain ⟨sK, hsK, rfl⟩ := hcomp_union K hK
      simp only [Set.mem_iUnion, exists_prop] at hxK
      obtain ⟨P, hP, hxP⟩ := hxK
      exact ⟨P, (hsK P hP).1, hxP⟩
    · rintro ⟨P, hP, hxP⟩
      have hPne : P.Nonempty := ⟨x, hxP⟩
      refine ⟨pieceComponent s P,
        Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hPne⟩, rfl⟩, ?_⟩
      exact subset_pieceComponent s hP hPne (Relation.EqvGen.refl P) hxP
  -- Step 3: Take the minimum pairwise polyhedral separation across distinct components.
  have hsep_pair : ∀ P Q : Set E, ∃ δ > 0,
      P ∈ s → Q ∈ s → Disjoint P Q → ∀ x ∈ P, ∀ y ∈ Q, δ ≤ dist x y := by
    intro P Q
    by_cases h : P ∈ s ∧ Q ∈ s ∧ Disjoint P Q
    · obtain ⟨δ, hδ_pos, hδ⟩ :=
        exists_pos_dist_of_disjoint_isConvexPolyhedron (hs P h.1) (hs Q h.2.1) h.2.2
      exact ⟨δ, hδ_pos, fun _ _ _ ↦ hδ⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h⟩
  choose δpair hδpair_pos hδpair using hsep_pair
  let allPairs : Finset (Set E × Set E) := sNe ×ˢ sNe
  have hδ_exists : ∃ δ > 0, ∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ →
      ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
    by_cases hall : allPairs.Nonempty
    · refine ⟨allPairs.inf' hall (fun p ↦ δpair p.1 p.2),
        (Finset.lt_inf'_iff hall).mpr fun p _ ↦ hδpair_pos p.1 p.2,
        fun K₁ hK₁ K₂ hK₂ hne x hx y hy ↦ ?_⟩
      obtain ⟨A, _, _, rfl⟩ := hcomp_rep K₁ hK₁
      obtain ⟨B, _, _, rfl⟩ := hcomp_rep K₂ hK₂
      rw [mem_pieceComponent_iff] at hx hy
      obtain ⟨C, hCs, hCne, hAC, hxC⟩ := hx
      obtain ⟨D, hDs, hDne, hBD, hyD⟩ := hy
      have hdisjCD : Disjoint C D := Set.disjoint_left.mpr fun _ hzC hzD ↦
        hdisj_pieces hne <| eqvGen_pieceRel_of_mem_inter
          (subset_pieceComponent s hCs hCne hAC hzC)
          (subset_pieceComponent s hDs hDne hBD hzD)
      have hmem : (C, D) ∈ allPairs := Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hCs, hCne⟩, Finset.mem_filter.mpr ⟨hDs, hDne⟩⟩
      exact (Finset.inf'_le (fun p ↦ δpair p.1 p.2) hmem).trans
        (hδpair C D hCs hDs hdisjCD x hxC y hyD)
    · refine ⟨1, zero_lt_one, fun K₁ hK₁ ↦ ?_⟩
      exfalso
      obtain ⟨A, hAs, hAne, _⟩ := hcomp_rep K₁ hK₁
      exact hall ⟨(A, A), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hAs, hAne⟩, Finset.mem_filter.mpr ⟨hAs, hAne⟩⟩⟩
  -- Step 4: Separate each `K` from the other components by `δ / 2`-balls.
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_exists
  refine ⟨comps, hcomp_rep, hcomp_props, hcomp_union, hcomp_disj, hunion_eq, ⟨δ, hδ_pos, hδ⟩,
    fun K hK x hx ↦ ?_⟩
  let S : Set E := ⋃ P ∈ s, P
  have hKS : K ⊆ S := by
    intro z hz
    have : z ∈ ⋃ K' ∈ comps, K' := Set.mem_biUnion hK hz
    rwa [hunion_eq] at this
  refine le_antisymm ?_ ((hcomp_props K hK).2.2.isPreconnected.subset_connectedComponentIn hx hKS)
  let U : Set E := ⋃ z ∈ K, Metric.ball z (δ / 2)
  let V : Set E := ⋃ K' ∈ comps.erase K, ⋃ z ∈ K', Metric.ball z (δ / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hS_sub : S ⊆ U ∪ V := fun y hy ↦ by
    have hy' : y ∈ ⋃ K' ∈ comps, K' := hunion_eq ▸ hy
    rw [Set.mem_iUnion₂] at hy'
    obtain ⟨K', hK', hyK'⟩ := hy'
    by_cases hKK' : K' = K
    · left; subst hKK'; exact Set.mem_biUnion hyK' (Metric.mem_ball_self (half_pos hδ_pos))
    · right
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hKK', hK'⟩)
        (Set.mem_biUnion hyK' (Metric.mem_ball_self (half_pos hδ_pos)))
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro w hwU hwV
    simp only [U, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hwU
    simp only [V, Finset.mem_erase, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hwV
    obtain ⟨z₁, hz₁, hdz₁⟩ := hwU
    obtain ⟨K', ⟨hKK', hK'⟩, z₂, hz₂, hdz₂⟩ := hwV
    have hsep := hδ K hK K' hK' (Ne.symm hKK') z₁ hz₁ z₂ hz₂
    have htri : dist z₁ z₂ ≤ dist z₁ w + dist w z₂ := dist_triangle z₁ w z₂
    rw [dist_comm w z₁] at hdz₁
    linarith
  have hconn_sub : connectedComponentIn S x ⊆ U := by
    have hxU : x ∈ U := Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hδ_pos))
    have hconn_S := isPreconnected_connectedComponentIn (F := S) (x := x)
    have hsub_UV : connectedComponentIn S x ⊆ U ∪ V :=
      (connectedComponentIn_subset S x).trans hS_sub
    exact hconn_S.subset_left_of_subset_union hU_open hV_open hUV_disj hsub_UV
      ⟨x, mem_connectedComponentIn (hKS hx), hxU⟩
  intro y hy
  have hyS : y ∈ S := connectedComponentIn_subset S x hy
  have hyU : y ∈ U := hconn_sub hy
  have hyS' : y ∈ ⋃ K' ∈ comps, K' := hunion_eq ▸ hyS
  rw [Set.mem_iUnion₂] at hyS'
  obtain ⟨K', hK', hyK'⟩ := hyS'
  by_cases hKK' : K' = K
  · rwa [← hKK']
  · exfalso
    simp only [U, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hyU
    obtain ⟨z₁, hz₁, hdz₁⟩ := hyU
    have hsep := hδ K hK K' hK' (Ne.symm hKK') z₁ hz₁ y hyK'
    rw [dist_comm y z₁] at hdz₁
    linarith

/-- **Connected-component decomposition of a finite union of convex polyhedra**: in a
finite-dimensional real inner product space `E`, every finite union `S = ⋃ P ∈ s, P` of convex
polyhedra decomposes into a finite family `comps : Finset (Set E)` of nonempty, closed, connected
sets such that:
1. each `K ∈ comps` is itself a finite union of convex polyhedra from `s`;
2. distinct elements of `comps` are disjoint and uniformly separated by some `δ > 0`;
3. `⋃ K ∈ comps, K = S`; and
4. each `K ∈ comps` is literally the topological connected component `connectedComponentIn S x`
   for every `x ∈ K`. -/
theorem exists_polyhedral_connectedComponents {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset (Set E)) (hs : ∀ P ∈ s, TauCeti.IsConvexPolyhedron P) :
    ∃ comps : Finset (Set E),
      (∀ K ∈ comps, K.Nonempty ∧ IsClosed K ∧ IsConnected K) ∧
      (∀ K ∈ comps, ∃ sK : Finset (Set E),
        (∀ P ∈ sK, P ∈ s ∧ TauCeti.IsConvexPolyhedron P) ∧ K = ⋃ P ∈ sK, P) ∧
      (∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ → Disjoint K₁ K₂) ∧
      (⋃ K ∈ comps, K) = (⋃ P ∈ s, P) ∧
      (∃ δ > 0, ∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ →
        ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y) ∧
      (∀ K ∈ comps, ∀ x ∈ K, connectedComponentIn (⋃ P ∈ s, P) x = K) :=
  let ⟨comps, _, h⟩ := exists_polyhedral_connectedComponents_aux s hs
  ⟨comps, h⟩

/-- **Constancy on connected components of a polyhedral union**: if a function `f : E → α` is
constant on each polyhedral piece `P ∈ s`, then `f` is constant on every topological connected
component `connectedComponentIn (⋃ P ∈ s, P) x` of the union. -/
theorem eq_on_polyhedral_component_of_piecewise_const {E α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset (Set E)) (hs : ∀ P ∈ s, TauCeti.IsConvexPolyhedron P)
    (f : E → α) (hf : ∀ P ∈ s, ∀ x ∈ P, ∀ y ∈ P, f x = f y)
    {x₀ x y : E} (hx : x ∈ connectedComponentIn (⋃ P ∈ s, P) x₀)
    (hy : y ∈ connectedComponentIn (⋃ P ∈ s, P) x₀) :
    f x = f y := by
  obtain ⟨comps, hrep, _, _, _, hunion_eq, _, hcomp_cc⟩ :=
    exists_polyhedral_connectedComponents_aux s hs
  have hxS : x ∈ ⋃ P ∈ s, P := connectedComponentIn_subset _ _ hx
  have hx_comps : x ∈ ⋃ K ∈ comps, K := hunion_eq ▸ hxS
  rw [Set.mem_iUnion₂] at hx_comps
  obtain ⟨K, hK, hxK⟩ := hx_comps
  have hcc_eq : connectedComponentIn (⋃ P ∈ s, P) x₀ = K :=
    (connectedComponentIn_eq hx).trans (hcomp_cc K hK x hxK)
  have hyK : y ∈ K := by rwa [← hcc_eq]
  obtain ⟨A, _, _, rfl⟩ := hrep K hK
  exact eq_on_pieceComponent_of_piecewise_const s f hf hxK hyK

end ConnectedComponents

section Witnesses

/-- **Sharpness counterexample (polyhedrality is essential for positive separation)**: in
`EuclideanSpace ℝ (Fin 2)`, the closed convex hyperbola branch
`H = {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1}` and the horizontal axis `L = {x | x 1 = 0}` are
nonempty, closed, convex, and disjoint, yet have zero infimal distance (`∀ δ > 0, ∃ x ∈ H, ∃ y ∈ L,
dist x y < δ`), demonstrating that neither can be separated positively without polyhedrality. -/
theorem not_pos_dist_disjoint_closed_convex_hyperbola_fin2 :
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    H.Nonempty ∧ L.Nonempty ∧ IsClosed H ∧ IsClosed L ∧
      Convex ℝ H ∧ Convex ℝ L ∧ Disjoint H L ∧ ¬ TauCeti.IsConvexPolyhedron H ∧
      ¬ ∃ δ > 0, ∀ x ∈ H, ∀ y ∈ L, δ ≤ dist x y := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1}
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  have hH_ne : H.Nonempty := ⟨WithLp.toLp 2 ![1, 1], by norm_num [H]⟩
  have hL_ne : L.Nonempty := ⟨0, rfl⟩
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj 1).continuous
  have hH_closed : IsClosed H :=
    (isClosed_le continuous_const hc0).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le continuous_const (hc0.mul hc1)))
  have hL_closed : IsClosed L := isClosed_eq hc1 continuous_const
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    have hcross_sq : 4 ≤ (x 0 * y 1 + x 1 * y 0) ^ 2 := by
      have h1 : 1 ≤ (x 0 * x 1) * (y 0 * y 1) :=
        one_mul (1 : ℝ) ▸ mul_le_mul hx.2.2 hy.2.2 zero_le_one (mul_nonneg hx.1 hx.2.1)
      have h2 : 0 ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 := sq_nonneg _
      nlinarith
    have hcross : 2 ≤ x 0 * y 1 + x 1 * y 0 := by
      have hnn : 0 ≤ x 0 * y 1 + x 1 * y 0 :=
        add_nonneg (mul_nonneg hx.1 hy.2.1) (mul_nonneg hx.2.1 hy.1)
      nlinarith
    calc (1 : ℝ) = (a + b) ^ 2 := by rw [hab, one_pow]
      _ = a ^ 2 * 1 + b ^ 2 * 1 + a * b * 2 := by ring
      _ ≤ a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + a * b * (x 0 * y 1 + x 1 * y 0) := by
        gcongr
        · exact hx.2.2
        · exact hy.2.2
      _ = (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by ring
  have hL_conv : Convex ℝ L := by
    intro x hx y hy a b _ _ _
    change a * x 1 + b * y 1 = 0
    rw [hx, hy, mul_zero, mul_zero, add_zero]
  have hdisj : Disjoint H L := Set.disjoint_left.mpr fun x hxH hxL ↦ by
    have h1 := hxH.2.2
    change x 1 = 0 at hxL
    rw [hxL, mul_zero] at h1
    linarith
  have hno_sep : ¬ ∃ δ > 0, ∀ x ∈ H, ∀ y ∈ L, δ ≤ dist x y := by
    rintro ⟨δ, hδ, hsep⟩
    let k : ℝ := max 1 (2 / δ)
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![k, k⁻¹]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![k, 0]
    have hxH : x ∈ H := ⟨hk_pos.le, (inv_pos.mpr hk_pos).le, by simp [x, hk_pos.ne']⟩
    have hyL : y ∈ L := by simp [L, y]
    have hdist : dist x y = k⁻¹ := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin 2, dist (x i) (y i) ^ 2 = (k⁻¹) ^ 2 := by
        simp [x, y, Fin.sum_univ_two]
      rw [hsum, Real.sqrt_sq (inv_pos.mpr hk_pos).le]
    have hle := hsep x hxH y hyL
    rw [hdist] at hle
    have h2 : 2 / δ ≤ k := le_max_right _ _
    have hk_lt : k⁻¹ ≤ δ / 2 := by
      rw [inv_le_comm₀ hk_pos (half_pos hδ), inv_div]
      exact h2
    linarith
  have hnot_poly : ¬ TauCeti.IsConvexPolyhedron H := fun hpoly ↦ by
    have hL_poly : TauCeti.IsConvexPolyhedron L := by
      have h1 := TauCeti.isConvexPolyhedron_setOf_le
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousAffineMap
      have h2 := TauCeti.isConvexPolyhedron_setOf_le
        (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).toContinuousAffineMap
      convert h1.inter h2 using 1
      ext x
      simp only [L, Set.mem_ofPred_eq, Set.mem_inter_iff]
      change x 1 = 0 ↔ x 1 ≤ 0 ∧ -x 1 ≤ 0
      exact ⟨fun h ↦ ⟨h.le, by linarith⟩, fun ⟨hx1, hx2⟩ ↦ by linarith⟩
    exact hno_sep (exists_pos_dist_of_disjoint_isConvexPolyhedron hpoly hL_poly hdisj)
  exact ⟨hH_ne, hL_ne, hH_closed, hL_closed, hH_conv, hL_conv, hdisj, hnot_poly, hno_sep⟩

end Witnesses

end Optimization
