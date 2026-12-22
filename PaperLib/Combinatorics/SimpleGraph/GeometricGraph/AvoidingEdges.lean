module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.PlanarExtremal.GirthBound

/-!
# Antipodal Spherical Lift and the Katchalski--Last--Valtr Avoiding-Edges Bound

Proof of Pinchasi's antipodal spherical-lift planarity theorem (2008) and the sharp
Katchalski--Last (1998) / Valtr (1998) upper bound $|E(G)| \le 2|V(G)| - 2$ for planar
straight-line geometric graphs without avoiding edges:

* **Pinchasi's bipartite double-cover planarity theorem
  (`PaperLib.SimpleGraph.isTopologicallyPlanar_bipartiteDoubleCover_of_not_hasAvoidingEdges`)**:
  for any finite geometric graph `(G, p)` with `EuclideanSpace.InGeneralPosition p` and
  `¬ PaperLib.SimpleGraph.HasAvoidingEdges G p`, lifting vertices via the gnomonic map
  $\varphi(x) = (x_0, x_1, 1) / \sqrt{x_0^2 + x_1^2 + 1} \in S^2$ to $+\varphi(p(v))$ on the left
  part and $-\varphi(p(v))$ on the right part, connecting adjacent vertices by shortest
  great-circle arcs, and projecting stereographically from an equatorial point outside the finitely
  many arc-equator crossings yields a topological planar drawing of `G.bipartiteDoubleCover` in `ℂ`.
* **Katchalski--Last--Valtr upper bound
  (`PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw`)**: combining
  topological planarity and bipartiteness (cycle length at least `4`) of `G.bipartiteDoubleCover`
  with Euler's planar girth bound yields `G.edgeSet.ncard ≤ 2 * Nat.card V - 2` (and
  `(G.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) - 2` when `1 ≤ Nat.card V`), both in general
  position and under interior-only collinearity.
* **Tightness for all $n \ge 4$
  (`PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges_ncard_eq`)**: explicit
  construction of an $n$-vertex geometric graph in general position with no avoiding edges and
  exact edge count `2 * n - 2` for every `4 ≤ n`.

## Main declarations

* `PaperLib.SimpleGraph.isTopologicallyPlanar_bipartiteDoubleCover_of_not_hasAvoidingEdges`.
* `PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges`,
  `PaperLib.SimpleGraph.cast_ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges`.
* `PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw`,
  `PaperLib.SimpleGraph.cast_ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw`.
* `PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges_ncard_eq`.

## References

* Rom Pinchasi, *A note on lenses in arrangements of pairwise intersecting circles in the
  plane*, arXiv:2403.05270 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.EuclideanGeometry PaperLib.EuclideanGeometry Function Set
open scoped _root_.EuclideanGeometry

/-! ### 1. Pinchasi's Antipodal Spherical Lift and Stereographic Planar Drawing -/

section PinchasiLift

private def gnomonicRaw (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := ![x 0, x 1, 1]

private def vec3NormSq (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private noncomputable def vec3Norm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (vec3NormSq v)

private lemma vec3NormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3NormSq v := by
  dsimp [vec3NormSq]; positivity

private lemma vec3NormSq_gnomonicRaw_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < vec3NormSq (gnomonicRaw x) := by dsimp [vec3NormSq, gnomonicRaw]; positivity

private lemma vec3Norm_gnomonicRaw_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < vec3Norm (gnomonicRaw x) := Real.sqrt_pos.mpr (vec3NormSq_gnomonicRaw_pos x)

private noncomputable def gnomonicLift (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun i ↦ gnomonicRaw x i / vec3Norm (gnomonicRaw x)

private lemma vec3NormSq_gnomonicLift (x : EuclideanSpace ℝ (Fin 2)) :
    vec3NormSq (gnomonicLift x) = 1 := by
  have hpos := vec3NormSq_gnomonicRaw_pos x
  have hsq : vec3Norm (gnomonicRaw x) ^ 2 = vec3NormSq (gnomonicRaw x) :=
    Real.sq_sqrt (le_of_lt hpos)
  dsimp [gnomonicLift, vec3NormSq]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq]
  exact div_self (ne_of_gt hpos)

private lemma gnomonicLift_two_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < gnomonicLift x 2 :=
  div_pos zero_lt_one (vec3Norm_gnomonicRaw_pos x)

private lemma gnomonicLift_injective : Injective gnomonicLift := by
  intro x y hxy
  have h2 : 1 / vec3Norm (gnomonicRaw x) = 1 / vec3Norm (gnomonicRaw y) := congrFun hxy 2
  have h0 : x 0 / vec3Norm (gnomonicRaw x) = y 0 / vec3Norm (gnomonicRaw y) := congrFun hxy 0
  have h1 : x 1 / vec3Norm (gnomonicRaw x) = y 1 / vec3Norm (gnomonicRaw y) := congrFun hxy 1
  have hny : vec3Norm (gnomonicRaw y) ≠ 0 := ne_of_gt (vec3Norm_gnomonicRaw_pos y)
  have hn_eq : vec3Norm (gnomonicRaw x) = vec3Norm (gnomonicRaw y) :=
    inv_inj.mp (by simpa only [one_div] using h2)
  rw [hn_eq] at h0 h1
  ext j; fin_cases j <;> [exact (div_left_inj₀ hny).mp h0; exact (div_left_inj₀ hny).mp h1]

private noncomputable def doubleCoverSphereVert {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) : V ⊕ V → (Fin 3 → ℝ)
  | .inl u => gnomonicLift (p u)
  | .inr v => -gnomonicLift (p v)

private lemma vec3NormSq_doubleCoverSphereVert {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) (w : V ⊕ V) :
    vec3NormSq (doubleCoverSphereVert p w) = 1 := by
  cases w with
  | inl u => exact vec3NormSq_gnomonicLift (p u)
  | inr v => simpa [doubleCoverSphereVert, vec3NormSq] using vec3NormSq_gnomonicLift (p v)

private lemma doubleCoverSphereVert_two_ne_zero {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) (w : V ⊕ V) :
    doubleCoverSphereVert p w 2 ≠ 0 := by
  cases w with
  | inl u => exact ne_of_gt (gnomonicLift_two_pos (p u))
  | inr v => exact neg_ne_zero.mpr (ne_of_gt (gnomonicLift_two_pos (p v)))

private lemma doubleCoverSphereVert_injective {V : Type*}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : Injective p) :
    Injective (doubleCoverSphereVert p) := by
  rintro (u₁ | v₁) (u₂ | v₂) heq
  · exact congrArg Sum.inl (hp (gnomonicLift_injective heq))
  · exfalso; have h2 := congrFun heq 2; dsimp [doubleCoverSphereVert] at h2
    linarith [gnomonicLift_two_pos (p u₁), gnomonicLift_two_pos (p v₂)]
  · exfalso; have h2 := congrFun heq 2; dsimp [doubleCoverSphereVert] at h2
    linarith [gnomonicLift_two_pos (p v₁), gnomonicLift_two_pos (p u₂)]
  · exact congrArg Sum.inr (hp (gnomonicLift_injective (neg_injective heq)))

private noncomputable def arcChord (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (1 - t) * gnomonicLift x i - t * gnomonicLift y i

private lemma vec3NormSq_arcChord_pos {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < vec3NormSq (arcChord x y t) := by
  refine lt_of_le_of_ne (vec3NormSq_nonneg _) fun hzero ↦ hxy ?_
  have hz := hzero.symm; dsimp [vec3NormSq] at hz
  have hs0 := sq_nonneg (arcChord x y t 0); have hs1 := sq_nonneg (arcChord x y t 1)
  have hs2 := sq_nonneg (arcChord x y t 2)
  have hc0 : (1 - t) * (x 0 / vec3Norm (gnomonicRaw x)) -
      t * (y 0 / vec3Norm (gnomonicRaw y)) = 0 := by change arcChord x y t 0 = 0; nlinarith
  have hc1 : (1 - t) * (x 1 / vec3Norm (gnomonicRaw x)) -
      t * (y 1 / vec3Norm (gnomonicRaw y)) = 0 := by change arcChord x y t 1 = 0; nlinarith
  have hc2 : (1 - t) * (1 / vec3Norm (gnomonicRaw x)) -
      t * (1 / vec3Norm (gnomonicRaw y)) = 0 := by change arcChord x y t 2 = 0; nlinarith
  have hnx := vec3Norm_gnomonicRaw_pos x; have hny := vec3Norm_gnomonicRaw_pos y
  have hcoef : (1 - t) / vec3Norm (gnomonicRaw x) = t / vec3Norm (gnomonicRaw y) := by
    simpa only [mul_one_div, sub_eq_zero] using hc2
  have ht_pos : 0 < t := (eq_or_lt_of_le ht.1).resolve_left fun ht0 ↦ by
    subst ht0; simp only [sub_zero, one_div, zero_div] at hcoef
    exact ne_of_gt (inv_pos.mpr hnx) hcoef
  have hα_pos : 0 < t / vec3Norm (gnomonicRaw y) := div_pos ht_pos hny
  have h0' : (1 - t) / vec3Norm (gnomonicRaw x) * x 0 -
      t / vec3Norm (gnomonicRaw y) * y 0 = 0 := by linear_combination hc0
  have h1' : (1 - t) / vec3Norm (gnomonicRaw x) * x 1 -
      t / vec3Norm (gnomonicRaw y) * y 1 = 0 := by linear_combination hc1
  rw [hcoef] at h0' h1'
  ext j; fin_cases j <;> [exact (by nlinarith : x 0 = y 0); exact (by nlinarith : x 1 = y 1)]

private noncomputable def greatArc (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ arcChord x y t i / vec3Norm (arcChord x y t)

private lemma greatArc_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    greatArc x y 0 = gnomonicLift x := by
  have hchord : arcChord x y 0 = gnomonicLift x := by ext i; simp [arcChord]
  have hnorm : vec3Norm (gnomonicLift x) = 1 := by
    dsimp [vec3Norm]; rw [vec3NormSq_gnomonicLift, Real.sqrt_one]
  ext i; simp [greatArc, hchord, hnorm]

private lemma greatArc_one (x y : EuclideanSpace ℝ (Fin 2)) :
    greatArc x y 1 = -gnomonicLift y := by
  have hchord : arcChord x y 1 = -gnomonicLift y := by ext i; simp [arcChord]
  have hnorm : vec3Norm (-gnomonicLift y) = 1 := by
    dsimp [vec3Norm, vec3NormSq]; have h := vec3NormSq_gnomonicLift y
    dsimp [vec3NormSq] at h; simp [h]
  ext i; simp [greatArc, hchord, hnorm]

private lemma vec3NormSq_greatArc {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : vec3NormSq (greatArc x y t) = 1 := by
  have hpos := vec3NormSq_arcChord_pos hxy ht
  have hsq : vec3Norm (arcChord x y t) ^ 2 = vec3NormSq (arcChord x y t) :=
    Real.sq_sqrt (le_of_lt hpos)
  dsimp [greatArc, vec3NormSq]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq]
  exact div_self (ne_of_gt hpos)

private lemma continuous_greatArc_unitInterval {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Continuous (fun t : unitInterval ↦ greatArc x y (t : ℝ)) := by
  have hchord : ∀ j : Fin 3, Continuous (fun t : unitInterval ↦ arcChord x y (t : ℝ) j) := by
    intro j; dsimp [arcChord]; fun_prop
  have hnsq : Continuous (fun t : unitInterval ↦ vec3NormSq (arcChord x y (t : ℝ))) := by
    dsimp [vec3NormSq]; have h0 := hchord 0; have h1 := hchord 1; have h2 := hchord 2; fun_prop
  have hnorm : Continuous (fun t : unitInterval ↦ vec3Norm (arcChord x y (t : ℝ))) :=
    Real.continuous_sqrt.comp hnsq
  have hne : ∀ t : unitInterval, vec3Norm (arcChord x y (t : ℝ)) ≠ 0 := fun t ↦
    ne_of_gt (Real.sqrt_pos.mpr (vec3NormSq_arcChord_pos hxy ⟨t.property.1, t.property.2⟩))
  exact continuous_pi fun i ↦ (hchord i).div hnorm hne

private lemma injective_greatArc_unitInterval {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Injective (fun t : unitInterval ↦ greatArc x y (t : ℝ)) := by
  intro s t hst
  have hNt : 0 < vec3Norm (arcChord x y (t : ℝ)) :=
    Real.sqrt_pos.mpr (vec3NormSq_arcChord_pos hxy ⟨t.property.1, t.property.2⟩)
  have hnx := vec3Norm_gnomonicRaw_pos x; have hny := vec3Norm_gnomonicRaw_pos y
  set a : ℝ := (1 - (s : ℝ)) / vec3Norm (arcChord x y (s : ℝ)) -
    (1 - (t : ℝ)) / vec3Norm (arcChord x y (t : ℝ))
  set b : ℝ := (s : ℝ) / vec3Norm (arcChord x y (s : ℝ)) -
    (t : ℝ) / vec3Norm (arcChord x y (t : ℝ))
  have hrel : ∀ i : Fin 3, a * gnomonicLift x i = b * gnomonicLift y i := fun i ↦ by
    have hi : ((1 - (s : ℝ)) * gnomonicLift x i - (s : ℝ) * gnomonicLift y i) /
        vec3Norm (arcChord x y (s : ℝ)) =
        ((1 - (t : ℝ)) * gnomonicLift x i - (t : ℝ) * gnomonicLift y i) /
          vec3Norm (arcChord x y (t : ℝ)) := congrFun hst i
    dsimp [a, b]
    linarith [sub_div ((1 - (s : ℝ)) * gnomonicLift x i) ((s : ℝ) * gnomonicLift y i)
        (vec3Norm (arcChord x y (s : ℝ))),
      sub_div ((1 - (t : ℝ)) * gnomonicLift x i) ((t : ℝ) * gnomonicLift y i)
        (vec3Norm (arcChord x y (t : ℝ))),
      mul_div_right_comm (1 - (s : ℝ)) (gnomonicLift x i) (vec3Norm (arcChord x y (s : ℝ))),
      mul_div_right_comm (s : ℝ) (gnomonicLift y i) (vec3Norm (arcChord x y (s : ℝ))),
      mul_div_right_comm (1 - (t : ℝ)) (gnomonicLift x i) (vec3Norm (arcChord x y (t : ℝ))),
      mul_div_right_comm (t : ℝ) (gnomonicLift y i) (vec3Norm (arcChord x y (t : ℝ)))]
  have h2 : a * (1 / vec3Norm (gnomonicRaw x)) = b * (1 / vec3Norm (gnomonicRaw y)) := hrel 2
  have h0 : a * (x 0 / vec3Norm (gnomonicRaw x)) = b * (y 0 / vec3Norm (gnomonicRaw y)) := hrel 0
  have h1 : a * (x 1 / vec3Norm (gnomonicRaw x)) = b * (y 1 / vec3Norm (gnomonicRaw y)) := hrel 1
  have hab_zero : a = 0 ∧ b = 0 := by
    by_contra hne_ab
    have ha_ne : a / vec3Norm (gnomonicRaw x) ≠ 0 := fun ha0 ↦ by
      have ha_z : a = 0 := (div_eq_zero_iff.mp ha0).resolve_right (ne_of_gt hnx)
      rw [ha_z, zero_mul] at h2
      exact hne_ab ⟨ha_z, (mul_eq_zero.mp h2.symm).resolve_right
        (ne_of_gt (div_pos zero_lt_one hny))⟩
    have hcoef : a / vec3Norm (gnomonicRaw x) = b / vec3Norm (gnomonicRaw y) := by
      simpa only [mul_one_div] using h2
    have hx0 : a / vec3Norm (gnomonicRaw x) * x 0 =
        b / vec3Norm (gnomonicRaw y) * y 0 := by linear_combination h0
    have hx1 : a / vec3Norm (gnomonicRaw x) * x 1 =
        b / vec3Norm (gnomonicRaw y) * y 1 := by linear_combination h1
    rw [← hcoef] at hx0 hx1
    exact hxy (by ext j; fin_cases j <;> exact mul_left_cancel₀ ha_ne ‹_›)
  have hsum : 1 / vec3Norm (arcChord x y (s : ℝ)) = 1 / vec3Norm (arcChord x y (t : ℝ)) := by
    have ha0 := hab_zero.1; have hb0 := hab_zero.2; dsimp [a, b] at ha0 hb0
    have hadd : (1 - (s : ℝ)) / vec3Norm (arcChord x y (s : ℝ)) +
        (s : ℝ) / vec3Norm (arcChord x y (s : ℝ)) =
        (1 - (t : ℝ)) / vec3Norm (arcChord x y (t : ℝ)) +
          (t : ℝ) / vec3Norm (arcChord x y (t : ℝ)) := by linarith
    rwa [← add_div, ← add_div, sub_add_cancel, sub_add_cancel] at hadd
  have hN_eq : vec3Norm (arcChord x y (s : ℝ)) = vec3Norm (arcChord x y (t : ℝ)) :=
    inv_inj.mp (by simpa only [one_div] using hsum)
  have hb0 := hab_zero.2; dsimp [b] at hb0
  rw [hN_eq, ← sub_div, div_eq_zero_iff] at hb0
  exact Subtype.ext (sub_eq_zero.mp (hb0.resolve_right (ne_of_gt hNt)))

private lemma exists_pos_cone_of_mem_greatArc_Ioo {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    ∃ (lam mu : ℝ), 0 < lam ∧ 0 < mu ∧
      greatArc x y (t : ℝ) = lam • gnomonicRaw x - mu • gnomonicRaw y := by
  have ht0 : 0 < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  have hN : 0 < vec3Norm (arcChord x y (t : ℝ)) :=
    Real.sqrt_pos.mpr (vec3NormSq_arcChord_pos hxy ⟨le_of_lt ht0, le_of_lt ht1⟩)
  refine ⟨(1 - (t : ℝ)) / (vec3Norm (gnomonicRaw x) * vec3Norm (arcChord x y (t : ℝ))),
    (t : ℝ) / (vec3Norm (gnomonicRaw y) * vec3Norm (arcChord x y (t : ℝ))),
    div_pos (sub_pos.mpr ht1) (mul_pos (vec3Norm_gnomonicRaw_pos x) hN),
    div_pos ht0 (mul_pos (vec3Norm_gnomonicRaw_pos y) hN), ?_⟩
  ext i; simp only [greatArc, arcChord, gnomonicLift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

private def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

private lemma det3_gnomonicRaw (a b c : EuclideanSpace ℝ (Fin 2)) :
    det3 (gnomonicRaw a) (gnomonicRaw b) (gnomonicRaw c) =
      stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) := by
  simp only [det3, gnomonicRaw, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring

private lemma det3_linear_combination_right (u v w₁ w₂ : Fin 3 → ℝ) (a b : ℝ) :
    det3 u v (a • w₁ - b • w₂) = a * det3 u v w₁ - b * det3 u v w₂ := by
  simp only [det3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma det3_self_first (u v : Fin 3 → ℝ) : det3 u v u = 0 := by dsimp [det3]; ring

private lemma det3_self_second (u v : Fin 3 → ℝ) : det3 u v v = 0 := by dsimp [det3]; ring

private lemma gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition {V : Type*}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    stdPlaneOrientation.areaForm (p v -ᵥ p u) (p w -ᵥ p u) ≠ 0 := by
  classical
  let s : Finset V := {u, v, w}
  have hs_card : s.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  let emb : Fin 3 ↪ s :=
    ⟨![⟨u, by simp [s]⟩, ⟨v, by simp [s]⟩, ⟨w, by simp [s]⟩], fun i j hij ↦ by
      have hval := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp at hval ⊢ <;>
        (first | exact (huv hval).elim | exact (huw hval).elim |
          exact (hvw hval).elim | exact (huv hval.symm).elim |
          exact (huw hval.symm).elim | exact (hvw hval.symm).elim)⟩
  have haff3 : AffineIndependent ℝ ![p u, p v, p w] := by
    simpa only [show ((fun x : s ↦ p x.val) ∘ emb) = ![p u, p v, p w] by ext i; fin_cases i <;> rfl]
      using (hp.affineIndependent hs_card).comp_embedding emb
  exact (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent (p u) (p v) (p w)).mpr haff3

private lemma eq_of_gnomonicRaw_comb {x y : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hb : b ≠ 0) (h : a • gnomonicRaw x = b • gnomonicRaw y) : x = y := by
  have h2 : a = b := by simpa [gnomonicRaw] using congrFun h 2
  have h0 : a * x 0 = b * y 0 := by simpa [gnomonicRaw] using congrFun h 0
  have h1 : a * x 1 = b * y 1 := by simpa [gnomonicRaw] using congrFun h 1
  rw [h2] at h0 h1
  ext j; fin_cases j <;> [exact mul_left_cancel₀ hb h0; exact mul_left_cancel₀ hb h1]

private lemma doubleCoverSphereVert_notMem_greatArc_Ioo {V : Type*}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    {u v : V} (huv : u ≠ v) (w : V ⊕ V) :
    doubleCoverSphereVert p w ∉
      (fun t : unitInterval ↦ greatArc (p u) (p v) (t : ℝ)) '' Ioo (0 : unitInterval) 1 := by
  have hp_inj : Injective p := hp.injective (by decide)
  rintro ⟨t, ht, hEq⟩
  dsimp only at hEq
  obtain ⟨lam, mu, hlam, hmu, hcone⟩ := exists_pos_cone_of_mem_greatArc_Ioo (hp_inj.ne huv) ht
  obtain ⟨z, c, hc_ne, hw_eq⟩ :
      ∃ (z : V) (c : ℝ), c ≠ 0 ∧ doubleCoverSphereVert p w = c • gnomonicRaw (p z) := by
    cases w with
    | inl z =>
      exact ⟨z, (vec3Norm (gnomonicRaw (p z)))⁻¹,
        inv_ne_zero (ne_of_gt (vec3Norm_gnomonicRaw_pos _)),
        by ext i; simp [doubleCoverSphereVert, gnomonicLift, div_eq_inv_mul]⟩
    | inr z =>
      exact ⟨z, -(vec3Norm (gnomonicRaw (p z)))⁻¹,
        neg_ne_zero.mpr (inv_ne_zero (ne_of_gt (vec3Norm_gnomonicRaw_pos _))),
        by ext i; simp [doubleCoverSphereVert, gnomonicLift, div_eq_inv_mul]⟩
  rw [hcone, hw_eq] at hEq
  by_cases hzu : z = u
  · subst hzu
    have hcomb : (lam - c) • gnomonicRaw (p z) = mu • gnomonicRaw (p v) := by
      ext i; have hi := congrFun hEq i; dsimp at hi ⊢; linarith
    exact hp_inj.ne huv (eq_of_gnomonicRaw_comb (ne_of_gt hmu) hcomb)
  · by_cases hzv : z = v
    · subst hzv
      have hcomb : (mu + c) • gnomonicRaw (p z) = lam • gnomonicRaw (p u) := by
        ext i; have hi := congrFun hEq i; dsimp at hi ⊢; linarith
      exact hp_inj.ne huv (eq_of_gnomonicRaw_comb (ne_of_gt hlam) hcomb).symm
    · have hd := congrArg (det3 (gnomonicRaw (p u)) (gnomonicRaw (p v))) hEq
      rw [det3_linear_combination_right, det3_self_first, det3_self_second,
        show c • gnomonicRaw (p z) = c • gnomonicRaw (p z) - (0 : ℝ) • gnomonicRaw (p z) by simp,
        det3_linear_combination_right, det3_gnomonicRaw] at hd
      simp only [mul_zero, zero_mul, sub_zero] at hd
      exact gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp huv (Ne.symm hzu)
        (Ne.symm hzv) ((mul_eq_zero.mp hd.symm).resolve_left hc_ne)

private lemma disjoint_greatArc_Ioo_of_not_hasAvoidingEdges {V : Type*} {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    (h_no_avoid : ¬ HasAvoidingEdges G p)
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) (hne : (u, v) ≠ (x, y)) :
    Disjoint ((fun t : unitInterval ↦ greatArc (p u) (p v) (t : ℝ)) '' Ioo (0 : unitInterval) 1)
      ((fun t : unitInterval ↦ greatArc (p x) (p y) (t : ℝ)) '' Ioo (0 : unitInterval) 1) := by
  have hp_inj : Injective p := hp.injective (by decide)
  refine Set.disjoint_left.mpr fun z ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩ ↦ ?_
  dsimp only at hzs hzt
  obtain ⟨lam₁, mu₁, hlam₁, hmu₁, hcone₁⟩ :=
    exists_pos_cone_of_mem_greatArc_Ioo (hp_inj.ne huv.ne) hs
  obtain ⟨lam₂, mu₂, hlam₂, hmu₂, hcone₂⟩ :=
    exists_pos_cone_of_mem_greatArc_Ioo (hp_inj.ne hxy.ne) ht
  have hEq : lam₁ • gnomonicRaw (p u) - mu₁ • gnomonicRaw (p v) =
      lam₂ • gnomonicRaw (p x) - mu₂ • gnomonicRaw (p y) := by
    rw [← hcone₁, hzs, ← hzt, hcone₂]
  have hd_uv := congrArg (det3 (gnomonicRaw (p u)) (gnomonicRaw (p v))) hEq
  rw [det3_linear_combination_right, det3_linear_combination_right,
    det3_self_first, det3_self_second, det3_gnomonicRaw, det3_gnomonicRaw] at hd_uv
  simp only [mul_zero, sub_zero] at hd_uv
  have hd_xy := congrArg (det3 (gnomonicRaw (p x)) (gnomonicRaw (p y))) hEq
  rw [det3_linear_combination_right, det3_linear_combination_right,
    det3_self_first, det3_self_second, det3_gnomonicRaw, det3_gnomonicRaw] at hd_xy
  simp only [mul_zero, sub_zero] at hd_xy
  by_cases hux : u = x
  · subst hux
    rw [vsub_self, map_zero, mul_zero, zero_sub] at hd_uv
    have h0_uv : mu₂ * stdPlaneOrientation.areaForm (p v -ᵥ p u) (p y -ᵥ p u) = 0 := by linarith
    exact gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp huv.ne hxy.ne
      (fun hvy ↦ hne (Prod.ext rfl hvy)) ((mul_eq_zero.mp h0_uv).resolve_left (ne_of_gt hmu₂))
  · by_cases hvy : v = y
    · subst hvy
      rw [stdPlaneOrientation.areaForm_apply_self, mul_zero, sub_zero] at hd_uv
      exact gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp huv.ne hux hxy.ne.symm
        ((mul_eq_zero.mp hd_uv.symm).resolve_left (ne_of_gt hlam₂))
    · by_cases huy : u = y
      · subst huy
        by_cases hvx : v = x
        · subst hvx
          have hcomb : (lam₁ + mu₂) • gnomonicRaw (p u) = (mu₁ + lam₂) • gnomonicRaw (p v) := by
            ext i; have hi := congrFun hEq i; dsimp at hi ⊢; linarith
          exact hp_inj.ne huv.ne (eq_of_gnomonicRaw_comb (by positivity) hcomb.symm).symm
        · rw [vsub_self, map_zero, mul_zero, sub_zero] at hd_uv
          exact gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp huv.ne hxy.ne.symm hvx
            ((mul_eq_zero.mp hd_uv.symm).resolve_left (ne_of_gt hlam₂))
      · by_cases hvx : v = x
        · subst hvx
          rw [stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_sub] at hd_uv
          have h0_uv : mu₂ * stdPlaneOrientation.areaForm (p v -ᵥ p u) (p y -ᵥ p u) = 0 := by
            linarith
          exact gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp huv.ne huy hxy.ne
            ((mul_eq_zero.mp h0_uv).resolve_left (ne_of_gt hmu₂))
        · have huv_rel : lam₂ * stdPlaneOrientation.areaForm (p v -ᵥ p u) (p x -ᵥ p u) =
              mu₂ * stdPlaneOrientation.areaForm (p v -ᵥ p u) (p y -ᵥ p u) := by linarith
          have hxy_rel : lam₁ * stdPlaneOrientation.areaForm (p y -ᵥ p x) (p u -ᵥ p x) =
              mu₁ * stdPlaneOrientation.areaForm (p y -ᵥ p x) (p v -ᵥ p x) := by linarith
          have hsq₁ := sq_pos_of_ne_zero
            (gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp huv.ne hux hvx)
          have hsq₂ := sq_pos_of_ne_zero
            (gnomonicRaw_areaForm_ne_zero_of_inGeneralPosition hp hxy.ne (Ne.symm hux)
              (Ne.symm huy))
          have hid₁ : mu₂ * (stdPlaneOrientation.areaForm (p v -ᵥ p u) (p x -ᵥ p u) *
              stdPlaneOrientation.areaForm (p v -ᵥ p u) (p y -ᵥ p u)) =
              lam₂ * stdPlaneOrientation.areaForm (p v -ᵥ p u) (p x -ᵥ p u) ^ 2 := by
            linear_combination
              stdPlaneOrientation.areaForm (p v -ᵥ p u) (p x -ᵥ p u) * huv_rel.symm
          have hid₂ : mu₁ * (stdPlaneOrientation.areaForm (p y -ᵥ p x) (p u -ᵥ p x) *
              stdPlaneOrientation.areaForm (p y -ᵥ p x) (p v -ᵥ p x)) =
              lam₁ * stdPlaneOrientation.areaForm (p y -ᵥ p x) (p u -ᵥ p x) ^ 2 := by
            linear_combination
              stdPlaneOrientation.areaForm (p y -ᵥ p x) (p u -ᵥ p x) * hxy_rel.symm
          exact h_no_avoid (hasAvoidingEdges_iff.mpr ⟨u, v, x, y, huv, hxy,
            areAvoidingSegments_iff_areaForm_mul_pos.mpr ⟨by nlinarith, by nlinarith⟩⟩)

private noncomputable def equatorParam (s : ℝ) : Fin 3 → ℝ :=
  ![(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2), 0]

private lemma equatorParam_norm_and_two (s : ℝ) :
    equatorParam s 0 ^ 2 + equatorParam s 1 ^ 2 = 1 ∧ equatorParam s 2 = 0 := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  exact ⟨by simp only [equatorParam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp; ring, rfl⟩

private lemma equatorParam_injective : Injective equatorParam := by
  intro s t hst
  have h0 := congrFun hst 0; have h1 := congrFun hst 1
  simp only [equatorParam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hsum_s : 1 + (1 - s ^ 2) / (1 + s ^ 2) = 2 / (1 + s ^ 2) := by field_simp; ring
  have hsum_t : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by field_simp; ring
  have hd_eq : 2 / (1 + s ^ 2) = 2 / (1 + t ^ 2) := by linarith
  have hden_eq : 1 + s ^ 2 = 1 + t ^ 2 := by field_simp at hd_eq; linarith
  rw [hden_eq] at h1
  linarith [(div_left_inj₀ ht).mp h1]

private noncomputable def equatorArcCrossing (x y : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  greatArc x y (gnomonicLift x 2 / (gnomonicLift x 2 + gnomonicLift y 2))

private lemma eq_equatorArcCrossing_of_two_eq_zero {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : greatArc x y t 2 = 0) :
    greatArc x y t = equatorArcCrossing x y := by
  have hN : vec3Norm (arcChord x y t) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (vec3NormSq_arcChord_pos hxy ht))
  have hc2 : arcChord x y t 2 = 0 := (div_eq_zero_iff.mp hz).resolve_right hN
  dsimp [arcChord] at hc2
  have hcx := gnomonicLift_two_pos x; have hcy := gnomonicLift_two_pos y
  have ht_eq : t = gnomonicLift x 2 / (gnomonicLift x 2 + gnomonicLift y 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [ht_eq]; rfl

private noncomputable def stereoFromEquator (q v : Fin 3 → ℝ) : ℂ :=
  let x' := q 0 * v 0 + q 1 * v 1
  ⟨(-q 1 * v 0 + q 0 * v 1) / (1 - x'), v 2 / (1 - x')⟩

private lemma stereoFromEquator_denom_ne_zero {q v : Fin 3 → ℝ}
    (hq : q 0 ^ 2 + q 1 ^ 2 = 1) (hq2 : q 2 = 0)
    (hv : vec3NormSq v = 1) (hne : v ≠ q) :
    1 - (q 0 * v 0 + q 1 * v 1) ≠ 0 := by
  intro hzero
  have hx' : q 0 * v 0 + q 1 * v 1 = 1 := by linarith
  set y' : ℝ := -q 1 * v 0 + q 0 * v 1
  have hrot : (q 0 * v 0 + q 1 * v 1) ^ 2 + y' ^ 2 + v 2 ^ 2 = 1 := by
    dsimp [y']; dsimp [vec3NormSq] at hv
    linear_combination hv + (v 0 ^ 2 + v 1 ^ 2) * hq
  rw [hx', one_pow] at hrot
  have hy'0 : y' = 0 := by nlinarith [sq_nonneg y', sq_nonneg (v 2)]
  have hv20 : v 2 = 0 := by nlinarith [sq_nonneg y', sq_nonneg (v 2)]
  have hv0 : v 0 = q 0 := by
    dsimp [y'] at hy'0; linear_combination q 0 * hx' - q 1 * hy'0 - v 0 * hq
  have hv1 : v 1 = q 1 := by
    dsimp [y'] at hy'0; linear_combination q 1 * hx' + q 0 * hy'0 - v 1 * hq
  exact hne (by ext i; fin_cases i <;> [exact hv0; exact hv1; exact hv20.trans hq2.symm])

private lemma stereoFromEquator_eq_iff {q v₁ v₂ : Fin 3 → ℝ}
    (hq : q 0 ^ 2 + q 1 ^ 2 = 1) (hq2 : q 2 = 0)
    (hv₁ : vec3NormSq v₁ = 1) (hne₁ : v₁ ≠ q)
    (hv₂ : vec3NormSq v₂ = 1) (hne₂ : v₂ ≠ q) :
    stereoFromEquator q v₁ = stereoFromEquator q v₂ ↔ v₁ = v₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hd₁ := stereoFromEquator_denom_ne_zero hq hq2 hv₁ hne₁
  have hd₂ := stereoFromEquator_denom_ne_zero hq hq2 hv₂ hne₂
  set x₁ := q 0 * v₁ 0 + q 1 * v₁ 1; set y₁ := -q 1 * v₁ 0 + q 0 * v₁ 1
  set x₂ := q 0 * v₂ 0 + q 1 * v₂ 1; set y₂ := -q 1 * v₂ 0 + q 0 * v₂ 1
  set u := y₁ / (1 - x₁); set w := v₁ 2 / (1 - x₁)
  have hy₁ : y₁ = u * (1 - x₁) := (div_eq_iff hd₁).mp rfl
  have hv₁2 : v₁ 2 = w * (1 - x₁) := (div_eq_iff hd₁).mp rfl
  have hy₂ : y₂ = u * (1 - x₂) := (div_eq_iff hd₂).mp (congrArg Complex.re heq).symm
  have hv₂2 : v₂ 2 = w * (1 - x₂) := (div_eq_iff hd₂).mp (congrArg Complex.im heq).symm
  have hrot₁ : x₁ ^ 2 + y₁ ^ 2 + v₁ 2 ^ 2 = 1 := by
    dsimp [x₁, y₁]; dsimp [vec3NormSq] at hv₁; linear_combination hv₁ + (v₁ 0 ^ 2 + v₁ 1 ^ 2) * hq
  have hrot₂ : x₂ ^ 2 + y₂ ^ 2 + v₂ 2 ^ 2 = 1 := by
    dsimp [x₂, y₂]; dsimp [vec3NormSq] at hv₂; linear_combination hv₂ + (v₂ 0 ^ 2 + v₂ 1 ^ 2) * hq
  have hx₁_rel : (1 - x₁) * ((1 + u ^ 2 + w ^ 2) * x₁ - (u ^ 2 + w ^ 2 - 1)) = 0 := by
    linear_combination -hrot₁ + (u * (1 - x₁) + y₁) * hy₁ + (w * (1 - x₁) + v₁ 2) * hv₁2
  have hx₂_rel : (1 - x₂) * ((1 + u ^ 2 + w ^ 2) * x₂ - (u ^ 2 + w ^ 2 - 1)) = 0 := by
    linear_combination -hrot₂ + (u * (1 - x₂) + y₂) * hy₂ + (w * (1 - x₂) + v₂ 2) * hv₂2
  have hx₁_lin := (mul_eq_zero.mp hx₁_rel).resolve_left hd₁
  have hx₂_lin := (mul_eq_zero.mp hx₂_rel).resolve_left hd₂
  have hden_uw : 0 < 1 + u ^ 2 + w ^ 2 := by positivity
  have hx_eq : x₁ = x₂ := by nlinarith
  have hy_eq : y₁ = y₂ := by rw [hy₁, hy₂, hx_eq]
  have hz_eq : v₁ 2 = v₂ 2 := by rw [hv₁2, hv₂2, hx_eq]
  have hv0_eq : v₁ 0 = v₂ 0 := by
    dsimp [x₁, y₁, x₂, y₂] at hx_eq hy_eq
    linear_combination q 0 * hx_eq - q 1 * hy_eq - (v₁ 0 - v₂ 0) * hq
  have hv1_eq : v₁ 1 = v₂ 1 := by
    dsimp [x₁, y₁, x₂, y₂] at hx_eq hy_eq
    linear_combination q 1 * hx_eq + q 0 * hy_eq - (v₁ 1 - v₂ 1) * hq
  ext i; fin_cases i <;> [exact hv0_eq; exact hv1_eq; exact hz_eq]

private lemma exists_equator_avoiding_crossings {V : Type*} [Finite V]
    (p : V → EuclideanSpace ℝ (Fin 2)) :
    ∃ q : Fin 3 → ℝ, q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = 0 ∧
      ∀ u v : V, q ≠ equatorArcCrossing (p u) (p v) := by
  let F : Set (Fin 3 → ℝ) := range fun pair : V × V ↦ equatorArcCrossing (p pair.1) (p pair.2)
  have hF : F.Finite := Set.finite_range _
  obtain ⟨s, hs⟩ := (Set.infinite_univ.sdiff (hF.preimage equatorParam_injective.injOn)).nonempty
  obtain ⟨hq_norm, hq2⟩ := equatorParam_norm_and_two s
  exact ⟨equatorParam s, hq_norm, hq2, fun u v heq ↦ hs.2 ⟨(u, v), heq.symm⟩⟩

private noncomputable def stereoGreatArcPath (q : Fin 3 → ℝ) (hq : q 0 ^ 2 + q 1 ^ 2 = 1)
    (hq2 : q 2 = 0) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hq_avoid : q ≠ equatorArcCrossing x y) :
    _root_.Path (stereoFromEquator q (gnomonicLift x))
      (stereoFromEquator q (-gnomonicLift y)) where
  toFun t := stereoFromEquator q (greatArc x y (t : ℝ))
  continuous_toFun := by
    have hg := continuous_greatArc_unitInterval hxy
    have hg0 : Continuous (fun t : unitInterval ↦ greatArc x y (t : ℝ) 0) :=
      (continuous_apply 0).comp hg
    have hg1 : Continuous (fun t : unitInterval ↦ greatArc x y (t : ℝ) 1) :=
      (continuous_apply 1).comp hg
    have hg2 : Continuous (fun t : unitInterval ↦ greatArc x y (t : ℝ) 2) :=
      (continuous_apply 2).comp hg
    have hden : ∀ t : unitInterval,
        1 - (q 0 * greatArc x y (t : ℝ) 0 + q 1 * greatArc x y (t : ℝ) 1) ≠ 0 := fun t ↦
      stereoFromEquator_denom_ne_zero hq hq2
          (vec3NormSq_greatArc hxy ⟨t.property.1, t.property.2⟩) fun heq ↦
        hq_avoid (heq.symm.trans
            (eq_equatorArcCrossing_of_two_eq_zero hxy ⟨t.property.1, t.property.2⟩
          ((congrFun heq 2).trans hq2)))
    have hre : Continuous (fun t : unitInterval ↦
        (-q 1 * greatArc x y (t : ℝ) 0 + q 0 * greatArc x y (t : ℝ) 1) /
          (1 - (q 0 * greatArc x y (t : ℝ) 0 + q 1 * greatArc x y (t : ℝ) 1))) :=
      (by fun_prop : Continuous (fun t : unitInterval ↦
        -q 1 * greatArc x y (t : ℝ) 0 + q 0 * greatArc x y (t : ℝ) 1)).div (by fun_prop) hden
    have him := hg2.div (by fun_prop) hden
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)
  source' := by change stereoFromEquator q (greatArc x y 0) = _; rw [greatArc_zero]
  target' := by change stereoFromEquator q (greatArc x y 1) = _; rw [greatArc_one]

private lemma injective_stereoGreatArcPath {q : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 = 1)
    (hq2 : q 2 = 0) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hq_avoid : q ≠ equatorArcCrossing x y) :
    Injective (stereoGreatArcPath q hq hq2 hxy hq_avoid) := by
  intro s t hst
  have hneq_s : greatArc x y (s : ℝ) ≠ q := fun heq ↦
    hq_avoid (heq.symm.trans (eq_equatorArcCrossing_of_two_eq_zero hxy ⟨s.property.1, s.property.2⟩
      ((congrFun heq 2).trans hq2)))
  have hneq_t : greatArc x y (t : ℝ) ≠ q := fun heq ↦
    hq_avoid (heq.symm.trans (eq_equatorArcCrossing_of_two_eq_zero hxy ⟨t.property.1, t.property.2⟩
      ((congrFun heq 2).trans hq2)))
  exact injective_greatArc_unitInterval hxy ((stereoFromEquator_eq_iff hq hq2
    (vec3NormSq_greatArc hxy ⟨s.property.1, s.property.2⟩) hneq_s
    (vec3NormSq_greatArc hxy ⟨t.property.1, t.property.2⟩) hneq_t).mp hst)

private lemma injective_path_symm {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    Injective α.symm := fun _ _ hst ↦ Subtype.ext <| by
  have h := congrArg Subtype.val (hα hst); dsimp [unitInterval.symm] at h; linarith

private lemma image_Ioo_symm_eq {x y : ℂ} (α : _root_.Path x y) :
    α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
  ext z; simp only [mem_image]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨unitInterval.symm t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨unitInterval.symm t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩,
      by simpa [unitInterval.symm] using h⟩⟩

/-- **Pinchasi's Antipodal Sphere Theorem (2008)**: for any finite geometric graph `(G, p)` in
`EuclideanSpace ℝ (Fin 2)` with vertices in general position and no avoiding edges, the bipartite
double cover `G.bipartiteDoubleCover` is topologically planar. -/
theorem isTopologicallyPlanar_bipartiteDoubleCover_of_not_hasAvoidingEdges {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) (h_no_avoid : ¬ HasAvoidingEdges G p) :
    G.bipartiteDoubleCover.IsTopologicallyPlanar := by
  have hp_inj : Injective p := hp.injective (by decide)
  obtain ⟨q, hq_norm, hq2, hq_avoid⟩ := exists_equator_avoiding_crossings p
  let ν : V ⊕ V → ℂ := fun w ↦ stereoFromEquator q (doubleCoverSphereVert p w)
  have hvert_ne_q : ∀ w : V ⊕ V, doubleCoverSphereVert p w ≠ q := fun w heq ↦
    doubleCoverSphereVert_two_ne_zero p w ((congrFun heq 2).trans hq2)
  have hν_inj : Injective ν := fun w₁ w₂ hEq ↦ doubleCoverSphereVert_injective hp_inj <|
    (stereoFromEquator_eq_iff hq_norm hq2 (vec3NormSq_doubleCoverSphereVert p w₁) (hvert_ne_q w₁)
      (vec3NormSq_doubleCoverSphereVert p w₂) (hvert_ne_q w₂)).mp hEq
  let γ : ∀ ⦃a b : V ⊕ V⦄, G.bipartiteDoubleCover.Adj a b → _root_.Path (ν a) (ν b) := by
    intro a b hab
    match a, b with
    | .inl u, .inr v =>
      exact stereoGreatArcPath q hq_norm hq2 (hp_inj.ne (G.ne_of_adj hab)) (hq_avoid u v)
    | .inr v, .inl u =>
      exact (stereoGreatArcPath q hq_norm hq2 (hp_inj.ne (G.ne_of_adj hab.symm))
        (hq_avoid u v)).symm
    | .inl _, .inl _ | .inr _, .inr _ => exact False.elim hab
  have hγ_inj : ∀ ⦃a b : V ⊕ V⦄ (hab : G.bipartiteDoubleCover.Adj a b), Injective (γ hab) := by
    rintro (u | v) (u' | v') hab
    · exact False.elim hab
    · exact injective_stereoGreatArcPath hq_norm hq2 (hp_inj.ne (G.ne_of_adj hab)) (hq_avoid u v')
    · exact injective_path_symm (injective_stereoGreatArcPath hq_norm hq2
        (hp_inj.ne (G.ne_of_adj hab.symm)) (hq_avoid u' v))
    · exact False.elim hab
  have hγ_ioo : ∀ ⦃a b : V ⊕ V⦄ (hab : G.bipartiteDoubleCover.Adj a b),
      ∃ (u v : V) (huv : G.Adj u v), s(a, b) = s(.inl u, .inr v) ∧
        γ hab '' Ioo (0 : unitInterval) 1 =
          stereoGreatArcPath q hq_norm hq2 (hp_inj.ne huv.ne) (hq_avoid u v) ''
            Ioo (0 : unitInterval) 1 := by
    rintro (u | v) (u' | v') hab
    · exact False.elim hab
    · exact ⟨u, v', hab, rfl, rfl⟩
    · exact ⟨u', v, G.adj_symm hab, Sym2.eq_swap, image_Ioo_symm_eq _⟩
    · exact False.elim hab
  refine IsPlanarDrawing.of_unsymmetrized hν_inj γ hγ_inj ?_ ?_
  · intro a b hab w hz
    obtain ⟨u, v, huv, _, hioo_eq⟩ := hγ_ioo hab
    rw [hioo_eq] at hz; obtain ⟨t, ht, hEq⟩ := hz
    have hga_ne_q : greatArc (p u) (p v) (t : ℝ) ≠ q := fun heq ↦
      hq_avoid u v (heq.symm.trans (eq_equatorArcCrossing_of_two_eq_zero (hp_inj.ne huv.ne)
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ((congrFun heq 2).trans hq2)))
    exact doubleCoverSphereVert_notMem_greatArc_Ioo hp huv.ne w ⟨t, ht,
      (stereoFromEquator_eq_iff hq_norm hq2
        (vec3NormSq_greatArc (hp_inj.ne huv.ne) ⟨le_of_lt ht.1, le_of_lt ht.2⟩) hga_ne_q
        (vec3NormSq_doubleCoverSphereVert p w) (hvert_ne_q w)).mp hEq⟩
  · intro a b a' b' hab hab' hne_edge
    obtain ⟨u, v, huv, hs₁, hioo₁⟩ := hγ_ioo hab
    obtain ⟨x, y, hxy, hs₂, hioo₂⟩ := hγ_ioo hab'
    have hne_pair : (u, v) ≠ (x, y) := fun heq ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hne_edge (hs₁.trans hs₂.symm)
    rw [hioo₁, hioo₂]
    refine Set.disjoint_left.mpr fun z ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩ ↦ ?_
    have hs_ne_q : greatArc (p u) (p v) (s : ℝ) ≠ q := fun heq ↦
      hq_avoid u v (heq.symm.trans (eq_equatorArcCrossing_of_two_eq_zero (hp_inj.ne huv.ne)
        ⟨le_of_lt hs.1, le_of_lt hs.2⟩ ((congrFun heq 2).trans hq2)))
    have ht_ne_q : greatArc (p x) (p y) (t : ℝ) ≠ q := fun heq ↦
      hq_avoid x y (heq.symm.trans (eq_equatorArcCrossing_of_two_eq_zero (hp_inj.ne hxy.ne)
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ((congrFun heq 2).trans hq2)))
    have hsp_eq := (stereoFromEquator_eq_iff hq_norm hq2
      (vec3NormSq_greatArc (hp_inj.ne huv.ne) ⟨le_of_lt hs.1, le_of_lt hs.2⟩) hs_ne_q
      (vec3NormSq_greatArc (hp_inj.ne hxy.ne) ⟨le_of_lt ht.1, le_of_lt ht.2⟩) ht_ne_q).mp
      (hzs.trans hzt.symm)
    exact Set.disjoint_left.mp
      (disjoint_greatArc_Ioo_of_not_hasAvoidingEdges hp h_no_avoid huv hxy hne_pair)
      ⟨s, hs, rfl⟩ ⟨t, ht, hsp_eq.symm⟩

end PinchasiLift

/-! ### 2. The Katchalski--Last--Valtr $2n - 2$ Upper Bound -/

section UpperBound

private lemma walk_isLeft_eq_iff_even_length {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V ⊕ V} (w : G.bipartiteDoubleCover.Walk a b),
      (a.isLeft = b.isLeft) ↔ Even w.length
  | _, _, .nil => by simp
  | a, c, .cons (v := b) hab w => by
    have hb : a.isLeft = !b.isLeft := by
      cases a <;> cases b <;> first | exact False.elim hab | rfl
    have hbool : ((!b.isLeft) = c.isLeft) ↔ ¬ (b.isLeft = c.isLeft) := by
      cases b.isLeft <;> cases c.isLeft <;> decide
    rw [Walk.length_cons, hb, hbool, walk_isLeft_eq_iff_even_length w, Nat.even_add_one]

private lemma four_le_length_of_isCycle_bipartiteDoubleCover {V : Type*} {G : SimpleGraph V}
    {w : V ⊕ V} {c : G.bipartiteDoubleCover.Walk w w} (hc : c.IsCycle) :
    4 ≤ c.length := by
  have h3 := hc.three_le_length
  obtain ⟨k, hk⟩ := (walk_isLeft_eq_iff_even_length c).mp rfl
  omega

private lemma ncard_edgeSet_bipartiteDoubleCover {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.bipartiteDoubleCover.edgeSet.ncard = 2 * G.edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  rw [← G.bipartiteDoubleCover.coe_edgeFinset, ← G.coe_edgeFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact G.card_edgeFinset_bipartiteDoubleCover

/-- **Katchalski--Last (1998) / Valtr (1998) upper bound (general-position form)**: a finite
geometric graph `(G, p)` in general position in `EuclideanSpace ℝ (Fin 2)` with no avoiding edges
has at most `2 * Nat.card V - 2` edges. -/
theorem ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) (h_no_avoid : ¬ HasAvoidingEdges G p) :
    G.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  by_cases hcard : 2 ≤ Nat.card V
  · have hplan := isTopologicallyPlanar_bipartiteDoubleCover_of_not_hasAvoidingEdges hp h_no_avoid
    have hcard_sum : Nat.card (V ⊕ V) = 2 * Nat.card V := by
      cases nonempty_fintype V; simp only [Nat.card_eq_fintype_card, Fintype.card_sum]; omega
    have hgirth := hplan.mul_ncard_edgeSet_le_of_forall_isCycle_length (g := 4) (by decide)
      (by omega) fun _ _ hc ↦ four_le_length_of_isCycle_bipartiteDoubleCover hc
    rw [ncard_edgeSet_bipartiteDoubleCover, hcard_sum] at hgirth; omega
  · cases nonempty_fintype V; rw [Nat.card_eq_fintype_card] at hcard
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : G.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      exact ⟨fun hab ↦ False.elim (hab.ne (Subsingleton.elim u v)), False.elim⟩
    simp [hempty]

/-- Integer-cast formulation of the Katchalski--Last--Valtr upper bound in general position,
avoiding `ℕ` truncated subtraction whenever `1 ≤ Nat.card V`. -/
theorem cast_ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (hV : 1 ≤ Nat.card V)
    (hp : EuclideanSpace.InGeneralPosition p) (h_no_avoid : ¬ HasAvoidingEdges G p) :
    (G.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) - 2 := by
  have hnat := ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges hp h_no_avoid; omega

/-- **Katchalski--Last--Valtr upper bound under interior-only collinearity**: if `(G, p)` is a
finite geometric graph with injective vertex placement `p`, no avoiding edges, and every vertex
collinear with an edge lies strictly between its endpoints, then
`G.edgeSet.ncard ≤ 2 * Nat.card V - 2`. -/
theorem ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (hp_inj : Injective p)
    (h_no_avoid : ¬ HasAvoidingEdges G p)
    (h_sbtw : ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v →
      Collinear ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) →
        Sbtw ℝ (p u) (p w) (p v)) :
    G.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  obtain ⟨p', hp'_gp, hp'_no_avoid⟩ :=
    exists_inGeneralPosition_not_hasAvoidingEdges hp_inj h_no_avoid h_sbtw
  exact ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges hp'_gp hp'_no_avoid

/-- Integer-cast formulation of
`PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw` for nonempty
vertex types (`1 ≤ Nat.card V`). -/
theorem cast_ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (hV : 1 ≤ Nat.card V)
    (hp_inj : Injective p) (h_no_avoid : ¬ HasAvoidingEdges G p)
    (h_sbtw : ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v →
      Collinear ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) →
        Sbtw ℝ (p u) (p w) (p v)) :
    (G.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) - 2 := by
  have hnat := ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw hp_inj h_no_avoid h_sbtw
  omega

end UpperBound

/-! ### 3. Tightness of $2n - 2$ for All $n \ge 4$ -/

section Tightness

private def spineEdgeFinset (n : ℕ) (hn : 4 ≤ n) : Finset (Sym2 (Fin n)) :=
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩; let i_top : Fin n := ⟨n - 1, by omega⟩
  let spine : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val)
  insert s(i₂, i_top) (insert s(i₀, i₁)
    (spine.image (fun k ↦ s(i₀, k)) ∪ spine.image (fun k ↦ s(i₁, k))))

private lemma fin_val_eq_of_sym2 {n : ℕ} {a b c d : Fin n} (h : s(a, b) = s(c, d)) :
    (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val) :=
  (Sym2.eq_iff.mp h).imp (fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)

private lemma card_spineEdgeFinset (n : ℕ) (hn : 4 ≤ n) :
    (spineEdgeFinset n hn).card = 2 * n - 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩; let i_top : Fin n := ⟨n - 1, by omega⟩
  let spine : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val)
  let E₀ : Finset (Sym2 (Fin n)) := spine.image (fun k ↦ s(i₀, k))
  let E₁ : Finset (Sym2 (Fin n)) := spine.image (fun k ↦ s(i₁, k))
  have hspine_compl : spineᶜ = ({i₀, i₁} : Finset (Fin n)) := by
    ext k; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i₀, i₁, spine]; omega
  have hspine_card : spine.card = n - 2 := by
    have hadd := Finset.card_add_card_compl spine
    rw [hspine_compl, Finset.card_pair (by simp [Fin.ext_iff, i₀, i₁]), Fintype.card_fin] at hadd
    omega
  have hE₀_card : E₀.card = n - 2 := by
    rw [Finset.card_image_of_injOn, hspine_card]
    intro a ha b _ heq
    have ha2 := (Finset.mem_filter.mp ha).2
    rcases fin_val_eq_of_sym2 heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Fin.ext h2
    · change a.val = 0 at h2; omega
  have hE₁_card : E₁.card = n - 2 := by
    rw [Finset.card_image_of_injOn, hspine_card]
    intro a ha b _ heq
    have ha2 := (Finset.mem_filter.mp ha).2
    rcases fin_val_eq_of_sym2 heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Fin.ext h2
    · change a.val = 1 at h2; omega
  have hdisj : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun e he₀ he₁ ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he₀
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp he₁
    have hb2 := (Finset.mem_filter.mp hb).2
    rcases fin_val_eq_of_sym2 heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · change 1 = 0 at h1; omega
    · change b.val = 0 at h2; omega
  have hbase_notMem : s(i₀, i₁) ∉ E₀ ∪ E₁ := by
    rw [Finset.mem_union]; rintro (he₀ | he₁)
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp he₀
      have ha2 := (Finset.mem_filter.mp ha).2
      rcases fin_val_eq_of_sym2 heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · change a.val = 1 at h2; omega
      · change a.val = 0 at h2; omega
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp he₁
      have ha2 := (Finset.mem_filter.mp ha).2
      rcases fin_val_eq_of_sym2 heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · change a.val = 1 at h2; omega
      · change a.val = 0 at h2; omega
  have htop_notMem : s(i₂, i_top) ∉ insert s(i₀, i₁) (E₀ ∪ E₁) := by
    rw [Finset.mem_insert, Finset.mem_union]; rintro (heq | he₀ | he₁)
    · rcases fin_val_eq_of_sym2 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · change 2 = 0 at h1; omega
      · change 2 = 1 at h1; omega
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp he₀
      rcases fin_val_eq_of_sym2 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · change 0 = 2 at h1; omega
      · change 0 = n - 1 at h1; omega
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp he₁
      rcases fin_val_eq_of_sym2 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · change 1 = 2 at h1; omega
      · change 1 = n - 1 at h1; omega
  change (insert s(i₂, i_top) (insert s(i₀, i₁) (E₀ ∪ E₁))).card = 2 * n - 2
  rw [Finset.card_insert_of_notMem htop_notMem, Finset.card_insert_of_notMem hbase_notMem,
    Finset.card_union_of_disjoint hdisj, hE₀_card, hE₁_card]; omega

private lemma not_isDiag_of_mem_spineEdgeFinset {n : ℕ} {hn : 4 ≤ n}
    {e : Sym2 (Fin n)} (he : e ∈ spineEdgeFinset n hn) : ¬ e.IsDiag := by
  simp only [spineEdgeFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    simp only [Sym2.mk_isDiag_iff, Fin.ext_iff] <;> omega

private noncomputable def spinePlacement (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  if k.val = 0 then !₂[-1, 0] else if k.val = 1 then !₂[1, 0] else !₂[0, (k.val : ℝ) - 1]

private lemma spinePlacement_injective (n : ℕ) : Injective (spinePlacement n) := by
  intro a b hab
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hab
  dsimp [spinePlacement] at h0 h1
  split_ifs at h0 h1 with ha0 hb0 hb1 ha1 hb0 hb1
  · exact Fin.ext (ha0.trans hb0.symm)
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact Fin.ext (ha1.trans hb1.symm)
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at h1
    have hval : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)

private lemma spinePlacement_eq_of_two_le {n : ℕ} {k : Fin n} (hk : 2 ≤ k.val) :
    spinePlacement n k = !₂[0, (k.val : ℝ) - 1] := by
  dsimp [spinePlacement]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma areaForm_mk2 (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    stdPlaneOrientation.areaForm (!₂[b₀, b₁] -ᵥ !₂[a₀, a₁]) (!₂[c₀, c₁] -ᵥ !₂[a₀, a₁]) =
      (b₀ - a₀) * (c₁ - a₁) - (b₁ - a₁) * (c₀ - a₀) := by
  simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]

private lemma spinePlacement_collinear_sbtw {n : ℕ} (hn : 4 ≤ n) {u v w : Fin n}
    (huv : (fromEdgeSet (spineEdgeFinset n hn : Set (Sym2 (Fin n)))).Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v)
    (hcol : Collinear ℝ ({spinePlacement n u, spinePlacement n v, spinePlacement n w} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    Sbtw ℝ (spinePlacement n u) (spinePlacement n w) (spinePlacement n v) := by
  have hzero : stdPlaneOrientation.areaForm
      (spinePlacement n v -ᵥ spinePlacement n u)
      (spinePlacement n w -ᵥ spinePlacement n u) = 0 := by
    by_contra hne
    exact ((affineIndependent_iff_not_collinear_set (k := ℝ)).mp
      ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp hne)) hcol
  have hp0 : spinePlacement n ⟨0, by omega⟩ = !₂[-1, 0] := by simp [spinePlacement]
  have hp1 : spinePlacement n ⟨1, by omega⟩ = !₂[1, 0] := by simp [spinePlacement]
  have h_areaForm_swap : ∀ {x y z : EuclideanSpace ℝ (Fin 2)},
      stdPlaneOrientation.areaForm (x -ᵥ y) (z -ᵥ y) = 0 →
      stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) = 0 := by
    intro x y z hz
    have hv : stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) =
        -stdPlaneOrientation.areaForm (x -ᵥ y) (z -ᵥ y) := by
      simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring
    rw [hv, hz, neg_zero]
  have he : s(u, v) ∈ spineEdgeFinset n hn := ((fromEdgeSet_adj _).mp huv).1
  simp only [spineEdgeFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with htop | hbase | ⟨k, hk, hk0⟩ | ⟨k, hk, hk1⟩
  · have h_top : ∀ {w₀ : Fin n}, w₀ ≠ ⟨2, by omega⟩ → w₀ ≠ ⟨n - 1, by omega⟩ →
        stdPlaneOrientation.areaForm
          (spinePlacement n ⟨n - 1, by omega⟩ -ᵥ spinePlacement n ⟨2, by omega⟩)
          (spinePlacement n w₀ -ᵥ spinePlacement n ⟨2, by omega⟩) = 0 →
        Sbtw ℝ (spinePlacement n ⟨2, by omega⟩) (spinePlacement n w₀)
          (spinePlacement n ⟨n - 1, by omega⟩) := by
      intro w₀ hw2 hwn hz
      have hp2 : spinePlacement n ⟨2, by omega⟩ = !₂[0, 1] := by
        rw [spinePlacement_eq_of_two_le (by simp)]; norm_num
      have hpn := spinePlacement_eq_of_two_le (n := n) (k := ⟨n - 1, by omega⟩) (by simp; omega)
      have hn_ge : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
      by_cases hw0 : w₀.val = 0
      · exfalso; rw [hp2, hpn, show spinePlacement n w₀ = !₂[-1, 0] by simp [spinePlacement, hw0],
          areaForm_mk2] at hz; linarith
      · by_cases hw1 : w₀.val = 1
        · exfalso; rw [hp2, hpn, show spinePlacement n w₀ = !₂[1, 0] by simp [spinePlacement, hw1],
            areaForm_mk2] at hz; linarith
        · have hw_gt2 : 2 < w₀.val := by
            have : w₀.val ≠ 2 := fun h ↦ hw2 (Fin.ext h); omega
          have hw_lt : w₀.val < n - 1 := by
            have : w₀.val ≠ n - 1 := fun h ↦ hwn (Fin.ext h); omega
          have hpw := spinePlacement_eq_of_two_le (n := n) (k := w₀) (by omega)
          let t : ℝ := ((w₀.val : ℝ) - 2) / (((n - 1 : ℕ) : ℝ) - 2)
          have hden : 0 < ((n - 1 : ℕ) : ℝ) - 2 := by linarith
          have hline : AffineMap.lineMap (spinePlacement n ⟨2, by omega⟩)
              (spinePlacement n ⟨n - 1, by omega⟩) t = spinePlacement n w₀ := by
            rw [hp2, hpn, hpw]; ext j; fin_cases j
            · simp [AffineMap.lineMap_apply]
            · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
                PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
                Matrix.cons_val_zero, Fin.isValue, t]; field_simp; ring
          rw [← hline]
          exact sbtw_lineMap_iff.mpr
            ⟨(spinePlacement_injective n).ne
                (fun h ↦ by have hv : 2 = n - 1 := congrArg Fin.val h; omega),
              div_pos (sub_pos.mpr (by exact_mod_cast hw_gt2)) hden,
              (div_lt_one hden).mpr (sub_lt_sub_right (by exact_mod_cast hw_lt) 2)⟩
    rcases Sym2.eq_iff.mp htop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h_top hwu hwv hzero
    · exact (h_top hwv hwu (h_areaForm_swap hzero)).symm
  · exfalso
    have h01 : ∀ {w₀ : Fin n}, w₀ ≠ ⟨0, by omega⟩ → w₀ ≠ ⟨1, by omega⟩ →
        stdPlaneOrientation.areaForm
          (spinePlacement n ⟨1, by omega⟩ -ᵥ spinePlacement n ⟨0, by omega⟩)
          (spinePlacement n w₀ -ᵥ spinePlacement n ⟨0, by omega⟩) ≠ 0 := by
      intro w₀ hw0 hw1
      have hge2 : 2 ≤ w₀.val := by
        have : w₀.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        have : w₀.val ≠ 1 := fun h ↦ hw1 (Fin.ext h); omega
      rw [hp0, hp1, spinePlacement_eq_of_two_le hge2, areaForm_mk2]
      have hw_real : (2 : ℝ) ≤ (w₀.val : ℝ) := by exact_mod_cast hge2
      linarith
    rcases Sym2.eq_iff.mp hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01 hwu hwv hzero
    · exact h01 hwv hwu (h_areaForm_swap hzero)
  · exfalso
    have h0k : ∀ {w₀ : Fin n}, w₀ ≠ ⟨0, by omega⟩ → w₀ ≠ k →
        stdPlaneOrientation.areaForm
          (spinePlacement n k -ᵥ spinePlacement n ⟨0, by omega⟩)
          (spinePlacement n w₀ -ᵥ spinePlacement n ⟨0, by omega⟩) ≠ 0 := by
      intro w₀ hw0 hwk
      have hk_real : (2 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
      by_cases hw1 : w₀.val = 1
      · rw [hp0, spinePlacement_eq_of_two_le hk,
          show spinePlacement n w₀ = !₂[1, 0] by simp [spinePlacement, hw1], areaForm_mk2]
        linarith
      · have hw_ne0 : w₀.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        rw [hp0, spinePlacement_eq_of_two_le hk,
          spinePlacement_eq_of_two_le (k := w₀) (by omega), areaForm_mk2]
        intro hz
        exact hwk (Fin.ext (Nat.cast_injective (show (w₀.val : ℝ) = (k.val : ℝ) by linarith)))
    rcases Sym2.eq_iff.mp hk0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0k hwu hwv hzero
    · exact h0k hwv hwu (h_areaForm_swap hzero)
  · exfalso
    have h1k : ∀ {w₀ : Fin n}, w₀ ≠ ⟨1, by omega⟩ → w₀ ≠ k →
        stdPlaneOrientation.areaForm
          (spinePlacement n k -ᵥ spinePlacement n ⟨1, by omega⟩)
          (spinePlacement n w₀ -ᵥ spinePlacement n ⟨1, by omega⟩) ≠ 0 := by
      intro w₀ hw1 hwk
      have hk_real : (2 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
      by_cases hw0 : w₀.val = 0
      · rw [hp1, spinePlacement_eq_of_two_le hk,
          show spinePlacement n w₀ = !₂[-1, 0] by simp [spinePlacement, hw0], areaForm_mk2]
        linarith
      · have hw_ne1 : w₀.val ≠ 1 := fun h ↦ hw1 (Fin.ext h)
        rw [hp1, spinePlacement_eq_of_two_le hk,
          spinePlacement_eq_of_two_le (k := w₀) (by omega), areaForm_mk2]
        intro hz
        exact hwk (Fin.ext (Nat.cast_injective (show (w₀.val : ℝ) = (k.val : ℝ) by linarith)))
    rcases Sym2.eq_iff.mp hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1k hwu hwv hzero
    · exact h1k hwv hwu (h_areaForm_swap hzero)

private lemma not_hasAvoidingEdges_spinePlacement {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasAvoidingEdges (fromEdgeSet (spineEdgeFinset n hn : Set (Sym2 (Fin n))))
        (spinePlacement n) := by
  let G := fromEdgeSet (spineEdgeFinset n hn : Set (Sym2 (Fin n)))
  let p := spinePlacement n
  have hp0 : p ⟨0, by omega⟩ = !₂[-1, 0] := by simp [p, spinePlacement]
  have hp1 : p ⟨1, by omega⟩ = !₂[1, 0] := by simp [p, spinePlacement]
  have hp2 : p ⟨2, by omega⟩ = !₂[0, 1] := by
    rw [show p ⟨2, by omega⟩ = _ from spinePlacement_eq_of_two_le (by simp)]; norm_num
  have hpn : p ⟨n - 1, by omega⟩ = !₂[0, ((n - 1 : ℕ) : ℝ) - 1] :=
    spinePlacement_eq_of_two_le (by simp; omega)
  have hn_ge : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
  have h_not_top : ∀ e : Sym2 (Fin n), e ∈ spineEdgeFinset n hn →
      ¬ AreAvoidingEdges G p s(⟨2, by omega⟩, ⟨n - 1, by omega⟩) e := by
    intro e he hav_e
    simp only [spineEdgeFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact not_areAvoidingEdges_self G p _ hav_e
    · have hmul := (areAvoidingSegments_iff_areaForm_mul_pos.mp
        (areAvoidingEdges_mk_iff.mp hav_e).2.2).1
      rw [hp2, hpn, hp0, hp1, areaForm_mk2, areaForm_mk2] at hmul; nlinarith
    · have hmul := (areAvoidingSegments_iff_areaForm_mul_pos.mp
        (areAvoidingEdges_mk_iff.mp hav_e).2.2).1
      rw [hp2, hpn, hp0, show p k = _ from spinePlacement_eq_of_two_le hk,
        areaForm_mk2, areaForm_mk2] at hmul; nlinarith
    · have hmul := (areAvoidingSegments_iff_areaForm_mul_pos.mp
        (areAvoidingEdges_mk_iff.mp hav_e).2.2).1
      rw [hp2, hpn, hp1, show p k = _ from spinePlacement_eq_of_two_le hk,
        areaForm_mk2, areaForm_mk2] at hmul; nlinarith
  have h_not_cross : ∀ {j k : Fin n}, 2 ≤ j.val → 2 ≤ k.val →
      ¬ AreAvoidingEdges G p s(⟨0, by omega⟩, j) s(⟨1, by omega⟩, k) := by
    intro j k hj hk hav_e
    have hav := (areAvoidingEdges_mk_iff.mp hav_e).2.2
    have hjk : j ≠ k := fun heq ↦
      (by decide : (1 : Fin 4) ≠ 3) (hav.injective_vertices (congrArg p heq))
    obtain ⟨hmul1, hmul2⟩ := areAvoidingSegments_iff_areaForm_mul_pos.mp hav
    rw [hp0, hp1, show p j = _ from spinePlacement_eq_of_two_le hj,
      show p k = _ from spinePlacement_eq_of_two_le hk,
      areaForm_mk2, areaForm_mk2] at hmul1 hmul2
    have hj_r : (2 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
    have hk_r : (2 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · have : (j.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : (k.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hgt
      nlinarith
  rw [hasAvoidingEdges_def]
  rintro ⟨e₁, e₂, hav_e⟩
  have he₁ : e₁ ∈ spineEdgeFinset n hn := by
    rcases areAvoidingEdges_iff.mp hav_e with ⟨a, b, _, _, rfl, _, hab, _, _⟩
    exact ((fromEdgeSet_adj _).mp hab).1
  have he₂ : e₂ ∈ spineEdgeFinset n hn := by
    rcases areAvoidingEdges_iff.mp hav_e with ⟨_, _, c, d, _, rfl, _, hcd, _⟩
    exact ((fromEdgeSet_adj _).mp hcd).1
  have hshare : ∀ {a b c d : Fin n}, AreAvoidingEdges G p s(a, b) s(c, d) →
      ∀ x : Fin n, x ∈ ({a, b} : Set _) → x ∈ ({c, d} : Set _) → False :=
    fun h _ hx1 hx2 ↦ Set.disjoint_left.mp (AreAvoidingEdges.disjoint_pair h) hx1 hx2
  have hm₁ := he₁; have hm₂ := he₂
  simp only [spineEdgeFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
  rcases hm₁ with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact h_not_top e₂ he₂ hav_e
  · rcases hm₂ with rfl | rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact h_not_top _ he₁ hav_e.symm
    · exact not_areAvoidingEdges_self G p _ hav_e
    · exact hshare hav_e ⟨0, by omega⟩ (mem_insert _ _) (mem_insert _ _)
    · exact hshare hav_e ⟨1, by omega⟩ (mem_insert_of_mem _ rfl) (mem_insert _ _)
  · rcases hm₂ with rfl | rfl | ⟨k, _, rfl⟩ | ⟨k, hk, rfl⟩
    · exact h_not_top _ he₁ hav_e.symm
    · exact hshare hav_e ⟨0, by omega⟩ (mem_insert _ _) (mem_insert _ _)
    · exact hshare hav_e ⟨0, by omega⟩ (mem_insert _ _) (mem_insert _ _)
    · exact h_not_cross hj hk hav_e
  · rcases hm₂ with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, _, rfl⟩
    · exact h_not_top _ he₁ hav_e.symm
    · exact hshare hav_e ⟨1, by omega⟩ (mem_insert _ _) (mem_insert_of_mem _ rfl)
    · exact h_not_cross hk hj hav_e.symm
    · exact hshare hav_e ⟨1, by omega⟩ (mem_insert _ _) (mem_insert _ _)

/-- **Tightness of the Katchalski--Last--Valtr bound ($n \ge 4$)**: for every integer `n ≥ 4`,
there exist a simple graph `G` on `Fin n` and a general-position vertex placement
`p : Fin n → EuclideanSpace ℝ (Fin 2)` such that `(G, p)` has no avoiding edges and
`G.edgeSet.ncard = 2 * n - 2`. -/
theorem exists_inGeneralPosition_not_hasAvoidingEdges_ncard_eq {n : ℕ} (hn : 4 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.InGeneralPosition p ∧
      ¬ HasAvoidingEdges G p ∧
      G.edgeSet.ncard = 2 * n - 2 := by
  let G : SimpleGraph (Fin n) :=
    fromEdgeSet (spineEdgeFinset n hn : Set (Sym2 (Fin n)))
  obtain ⟨p', hp'_gp, hp'_no_avoid⟩ := exists_inGeneralPosition_not_hasAvoidingEdges
    (G := G) (spinePlacement_injective n) (not_hasAvoidingEdges_spinePlacement hn)
    (fun _ _ _ huv hwu hwv hcol ↦ spinePlacement_collinear_sbtw hn huv hwu hwv hcol)
  have hedge_eq : G.edgeSet = (spineEdgeFinset n hn : Set (Sym2 (Fin n))) := by
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr <| Set.disjoint_left.mpr fun e he hdiag ↦
      not_isDiag_of_mem_spineEdgeFinset he hdiag
  refine ⟨G, p', hp'_gp, hp'_no_avoid, ?_⟩
  rw [hedge_eq, Set.ncard_coe_finset, card_spineEdgeFinset]

end Tightness

end PaperLib.SimpleGraph

end
