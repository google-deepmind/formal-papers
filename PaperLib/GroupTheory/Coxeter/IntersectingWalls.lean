/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.ParallelWall

import PaperLib.GroupTheory.Coxeter.DihedralBruhat
import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroupRank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Intersecting Walls in Coxeter Groups

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple generators
indexed by `B`. Building on `PaperLib.GroupTheory.Coxeter.ParallelWall`, this module defines
intersecting walls `cs.WallsIntersect r q` in the right Cayley graph `cs.cayleyGraph` and proves
their geometric, dihedral-closure, and symmetry characterizations unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definition (`CoxeterSystem.WallsIntersect`)**: two distinct walls `cs.wallEdges r` and
   `cs.wallEdges q` (`r ≠ q` reflections) *intersect* if `cs.wallEdges r` is not contained in any
   single half-space of `q` (equivalently, `cs.wallEdges r` meets both half-spaces of `q`).
2. **Geometric characterization (`CoxeterSystem.wallsIntersect_iff_abs_geometricForm_lt_one`)**:
   for distinct positive geometric roots `α ≠ β`, the walls of `s_α` and `s_β` intersect if and
   only if `|M.geometricForm α.1 β.1| < 1`.
3. **Dihedral-closure characterization (`CoxeterSystem.wallsIntersect_iff_finite_closure`) and
   symmetry (`CoxeterSystem.wallsIntersect_symm`)**: for distinct reflections `r ≠ q`,
   `cs.WallsIntersect r q` holds if and only if the dihedral reflection subgroup
   `Subgroup.closure {r, q}` is finite; consequently `WallsIntersect` is symmetric.

## Main definitions

* `CoxeterSystem.WallsIntersect`: predicate asserting that distinct reflection walls
  `cs.wallEdges r` and `cs.wallEdges q` are not contained in any single half-space of `q`.

## Main results

* `CoxeterSystem.wallsIntersect_def`, `CoxeterSystem.wallsIntersect_iff`: definitional unfolding
  and two-half-space characterization of `WallsIntersect`.
* `CoxeterSystem.wallsIntersect_iff_abs_geometricForm_lt_one`: equivalence with
  `|M.geometricForm α.1 β.1| < 1`.
* `CoxeterSystem.wallsIntersect_iff_finite_closure`, `CoxeterSystem.wallsIntersect_symm`:
  dihedral-closure finiteness equivalence and symmetry.
* `CoxeterSystem.not_wallsIntersect_infiniteDihedral_witness`,
  `CoxeterSystem.wallsIntersect_permThree_witness`: concrete witnesses on `I₂(∞)` and `A₂`.

## References

* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Springer (2025; original ed.
  2008), doi:10.1007/978-3-031-91303-7.
* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer (2008),
  ISBN 978-0-387-78834-0, doi:10.1007/978-0-387-78835-7.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, New York (2005), Chapters 1, 2, and 4 (§4.6), ISBN 3-540-44238-3,
  MR2133266.
* B. Brink and R. B. Howlett, *A finiteness property and an automatic structure for Coxeter
  groups*, Math. Ann. **296** (1993), no. 1, 179–190, doi:10.1007/bf01445101.
* Damian Osajda, Piotr Przytycki, *Coxeter groups are biautomatic*, arXiv:2206.07804 (2022)
  (source licensed under CC BY 4.0).

## Tags

Coxeter group, reflection wall, intersecting walls, Cayley graph, geometric representation,
dihedral reflection subgroup, dominance order
-/

public section

namespace CoxeterSystem

section IntersectingWalls

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma isReflection_ne_one {r : W} (hr : cs.IsReflection r) : r ≠ 1 :=
  fun h ↦ cs.not_isReflection_one (h ▸ hr)

private lemma isReflection_mem_leftInversions_self {r : W} (hr : cs.IsReflection r) :
    r ∈ cs.leftInversions r :=
  cs.mem_leftInversions.mpr
    ⟨hr, by rw [hr.mul_self, cs.length_one]; exact hr.odd_length.pos⟩

private lemma self_mem_rootInversions (β : cs.posGeometricRoots) :
    β.val ∈ cs.rootInversions (cs.reflectionOfPosRoot β).val := by
  rw [← cs.mem_leftInversions_reflectionOfPosRoot_iff]
  exact cs.isReflection_mem_leftInversions_self (cs.reflectionOfPosRoot β).property

private lemma mem_leftInversions_iff_of_mem_wallEdges {r q : W} (hq : cs.IsReflection q)
    (hne : r ≠ q) {e : Sym2 W} (he : e ∈ cs.wallEdges r) {u v : W} (hu : u ∈ e) (hv : v ∈ e) :
    q ∈ cs.leftInversions u ↔ q ∈ cs.leftInversions v := by
  induction e using Sym2.ind with
  | _ a b =>
    have hnot_sep : ¬ cs.WallSeparatesVertices q a b := fun hsep ↦ by
      obtain ⟨_, i, rfl, _⟩ := cs.pair_mem_wallEdges_iff.mp he
      have hqe := (cs.wallSeparatesVertices_of_adj_iff (cs.cayleyGraph_adj.mpr ⟨i, rfl⟩)).mp hsep
      exact hne (cs.eq_of_mem_wallEdges he hqe)
    simp only [wallSeparatesVertices_iff, hq, true_and] at hnot_sep
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
      tauto

private lemma not_wallSeparatesFromWall_one_iff {r q : W} (hr : cs.IsReflection r)
    (hq : cs.IsReflection q) (hne : r ≠ q) :
    ¬ cs.WallSeparatesFromWall q 1 r ↔ ∃ e ∈ cs.wallEdges r, ∀ u ∈ e, q ∉ cs.leftInversions u := by
  rw [wallSeparatesFromWall_iff]
  simp only [hr, hq, true_and, not_forall]
  constructor
  · rintro ⟨e, he, u, hu, hnot⟩
    rw [cs.wallSeparatesVertices_one_iff] at hnot
    exact ⟨e, he, fun v hv ↦
      (cs.mem_leftInversions_iff_of_mem_wallEdges hq hne he hv hu).not.mpr hnot⟩
  · rintro ⟨e, he, hall⟩
    obtain ⟨⟨u, v⟩, hp⟩ := Quot.exists_rep e
    rw [← hp] at he hall
    exact ⟨s(u, v), he, u, Sym2.mem_mk_left u v,
      by rw [cs.wallSeparatesVertices_one_iff]; exact hall u (Sym2.mem_mk_left u v)⟩

private lemma not_wallSeparatesFromWall_self_iff {r q : W} (hr : cs.IsReflection r)
    (hq : cs.IsReflection q) (hne : r ≠ q) :
    ¬ cs.WallSeparatesFromWall q q r ↔ ∃ e ∈ cs.wallEdges r, ∀ u ∈ e, q ∈ cs.leftInversions u := by
  rw [wallSeparatesFromWall_iff]
  have hqq : q ∈ cs.leftInversions q := cs.isReflection_mem_leftInversions_self hq
  simp only [hr, hq, wallSeparatesVertices_iff, hqq, true_and, true_iff, not_forall, not_not]
  constructor
  · rintro ⟨e, he, u, hu, hmem⟩
    exact ⟨e, he, fun v hv ↦ (cs.mem_leftInversions_iff_of_mem_wallEdges hq hne he hv hu).mpr hmem⟩
  · rintro ⟨e, he, hall⟩
    obtain ⟨⟨u, v⟩, hp⟩ := Quot.exists_rep e
    rw [← hp] at he hall
    exact ⟨s(u, v), he, u, Sym2.mem_mk_left u v, hall u (Sym2.mem_mk_left u v)⟩

/-- Two distinct walls `cs.wallEdges r` and `cs.wallEdges q` *intersect* if `r ≠ q` are
reflections and `cs.wallEdges r` is not contained in any single half-space of `q`. -/
@[expose]
def WallsIntersect (r q : W) : Prop :=
  cs.IsReflection r ∧ cs.IsReflection q ∧ r ≠ q ∧
    ¬ ∃ x : W, ∀ e ∈ cs.wallEdges r, ∀ u ∈ e, u ∈ cs.wallHalfSpace q x

/-- Definitional unfolding of `CoxeterSystem.WallsIntersect`. -/
theorem wallsIntersect_def (r q : W) :
    cs.WallsIntersect r q = (cs.IsReflection r ∧ cs.IsReflection q ∧ r ≠ q ∧
      ¬ ∃ x : W, ∀ e ∈ cs.wallEdges r, ∀ u ∈ e, u ∈ cs.wallHalfSpace q x) := rfl

/-- Logical characterization of `CoxeterSystem.WallsIntersect`: `r ≠ q` are reflections and
`cs.wallEdges r` meets both half-spaces of `q`. -/
@[simp, grind =]
theorem wallsIntersect_iff {r q : W} :
    cs.WallsIntersect r q ↔ cs.IsReflection r ∧ cs.IsReflection q ∧ r ≠ q ∧
      (∃ e ∈ cs.wallEdges r, ∀ u ∈ e, q ∉ cs.leftInversions u) ∧
      (∃ e ∈ cs.wallEdges r, ∀ u ∈ e, q ∈ cs.leftInversions u) := by
  rw [wallsIntersect_def]
  constructor
  · rintro ⟨hr, hq, hne, hnot⟩
    refine ⟨hr, hq, hne, ?_, ?_⟩
    · by_contra hno
      apply hnot
      refine ⟨q, fun e he u hu ↦
        ⟨hq, (iff_true_right (cs.isReflection_mem_leftInversions_self hq)).mpr ?_⟩⟩
      by_contra hunot
      exact hno ⟨e, he, fun v hv ↦
        (cs.mem_leftInversions_iff_of_mem_wallEdges hq hne he hv hu).not.mpr hunot⟩
    · by_contra hno
      apply hnot
      refine ⟨1, fun e he u hu ↦ ⟨hq, ?_⟩⟩
      simp only [cs.leftInversions_one, Set.mem_empty_iff_false, iff_false]
      by_contra humem
      exact hno ⟨e, he, fun v hv ↦
        (cs.mem_leftInversions_iff_of_mem_wallEdges hq hne he hv hu).mpr humem⟩
  · rintro ⟨hr, hq, hne, ⟨e₁, he₁, h₁⟩, ⟨e₂, he₂, h₂⟩⟩
    refine ⟨hr, hq, hne, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨⟨u₁, v₁⟩, hp₁⟩ := Quot.exists_rep e₁
    obtain ⟨⟨u₂, v₂⟩, hp₂⟩ := Quot.exists_rep e₂
    rw [← hp₁] at he₁ h₁
    rw [← hp₂] at he₂ h₂
    have hu₁ : u₁ ∈ s(u₁, v₁) := Sym2.mem_mk_left u₁ v₁
    have hu₂ : u₂ ∈ s(u₂, v₂) := Sym2.mem_mk_left u₂ v₂
    have hx₁ := (hx s(u₁, v₁) he₁ u₁ hu₁).2
    have hx₂ := (hx s(u₂, v₂) he₂ u₂ hu₂).2
    exact (h₁ u₁ hu₁) (hx₁.mpr (hx₂.mp (h₂ u₂ hu₂)))

private lemma wallsIntersect_iff_not_wallSeparatesFromWall {r q : W} :
    cs.WallsIntersect r q ↔ cs.IsReflection r ∧ cs.IsReflection q ∧ r ≠ q ∧
      ¬ cs.WallSeparatesFromWall q 1 r ∧ ¬ cs.WallSeparatesFromWall q q r := by
  rw [wallsIntersect_iff]
  constructor
  · rintro ⟨hr, hq, hne, h1, h2⟩
    exact ⟨hr, hq, hne,
      (cs.not_wallSeparatesFromWall_one_iff hr hq hne).mpr h1,
      (cs.not_wallSeparatesFromWall_self_iff hr hq hne).mpr h2⟩
  · rintro ⟨hr, hq, hne, h1, h2⟩
    exact ⟨hr, hq, hne,
      (cs.not_wallSeparatesFromWall_one_iff hr hq hne).mp h1,
      (cs.not_wallSeparatesFromWall_self_iff hr hq hne).mp h2⟩

private lemma fin2_eq (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma rankTwo_sub_closure_ncard {r q : W} (hr : cs.IsReflection r)
    (hq : cs.IsReflection q) (hne : r ≠ q) :
    let H := Subgroup.closure ({r, q} : Set W)
    cs.IsReflectionSubgroup H ∧ (cs.canonicalGenerators H).Finite ∧
      (cs.canonicalGenerators H).ncard = 2 := by
  intro H
  have hR_refl : ∀ t ∈ ({r, q} : Set W), cs.IsReflection t := by
    rintro t (rfl | rfl) <;> assumption
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr ⟨{r, q}, hR_refl, rfl⟩
  have hS_fin := cs.finite_canonicalGenerators_of_finite hR_refl (Set.toFinite _)
  have hS_le : (cs.canonicalGenerators H).ncard ≤ 2 :=
    (cs.ncard_canonicalGenerators_le_ncard hR_refl (Set.toFinite _)).trans
      ((Set.ncard_insert_le r {q}).trans (by simp))
  have hr1 : r ≠ 1 := cs.isReflection_ne_one hr
  have hq1 : q ≠ 1 := cs.isReflection_ne_one hq
  refine ⟨hH, hS_fin, by_contra fun hne2 ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (cs.canonicalGenerators H).ncard ≤ 1)
      with h0 | h1
  · have hHbot : H = ⊥ := by
      rw [← cs.closure_canonicalGenerators_eq hH, (Set.ncard_eq_zero hS_fin).mp h0,
        Subgroup.closure_empty]
    exact hr1 (Subgroup.mem_bot.mp (hHbot ▸ Subgroup.subset_closure (by simp)))
  · obtain ⟨t, ht_eq⟩ := Set.ncard_eq_one.mp h1
    have htR : cs.IsReflection t := (cs.mem_canonicalGenerators.mp (ht_eq ▸ Set.mem_singleton t)).1
    have hH_sub : ∀ x ∈ H, x = 1 ∨ x = t := fun x hx ↦ by
      rw [← cs.closure_canonicalGenerators_eq hH, ht_eq] at hx
      exact Subgroup.closure_induction (p := fun y _ ↦ y = 1 ∨ y = t)
        (fun y hy ↦ Or.inr (Set.mem_singleton_iff.mp hy)) (Or.inl rfl)
        (fun a b _ _ ha hb ↦ by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [htR.mul_self])
        (fun a _ ha ↦ by rcases ha with rfl | rfl <;> simp [htR.inv]) hx
    exact hne (((hH_sub r (Subgroup.subset_closure (by simp))).resolve_left hr1).trans
      ((hH_sub q (Subgroup.subset_closure (by simp))).resolve_left hq1).symm)

private noncomputable def chebU (c : ℝ) (n : ℕ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval c

private lemma chebU_zero (c : ℝ) : chebU c 0 = 0 := by simp [chebU]

private lemma chebU_one (c : ℝ) : chebU c 1 = 1 := by simp [chebU]

private lemma chebU_add_two (c : ℝ) (n : ℕ) :
    chebU c (n + 2) = 2 * c * chebU c (n + 1) - chebU c n := by
  unfold chebU
  push_cast
  rw [show (n : ℤ) + 2 - 1 = (n : ℤ) - 1 + 2 by omega, Polynomial.Chebyshev.U_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, sub_add_cancel, add_sub_cancel_right]

private lemma chebU_eq_sin_div {c θ : ℝ} (hcos : Real.cos θ = c) (hsin : Real.sin θ ≠ 0)
    (n : ℕ) : chebU c n = Real.sin (n * θ) / Real.sin θ := by
  apply (eq_div_iff hsin).mpr
  simp [chebU, ← hcos]

private noncomputable def dihedRay (c : ℝ) (γ₀ γ₁ : B →₀ ℝ) (b : Fin 2) (n : ℕ) : B →₀ ℝ :=
  if b = 0 then chebU c (n + 1) • γ₀ + chebU c n • γ₁
  else chebU c n • γ₀ + chebU c (n + 1) • γ₁

private lemma geometricRepresentation_dihedRay_succ {γ₀ γ₁ : cs.posGeometricRoots} {c : ℝ}
    (hc : M.geometricForm γ₀.val γ₁.val = -c) (n : ℕ) :
    cs.geometricRepresentation (cs.reflectionOfPosRoot γ₀).val (dihedRay c γ₀.val γ₁.val 1 n) =
      dihedRay c γ₀.val γ₁.val 0 (n + 1) ∧
    cs.geometricRepresentation (cs.reflectionOfPosRoot γ₁).val (dihedRay c γ₀.val γ₁.val 0 n) =
      dihedRay c γ₀.val γ₁.val 1 (n + 1) := by
  have h00 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₀.property).1
  have h11 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₁.property).1
  have h10 : M.geometricForm γ₁.val γ₀.val = -c := (M.geometricForm_comm γ₁.val γ₀.val).trans hc
  have hch := chebU_add_two c n
  constructor
  · simp only [dihedRay, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      cs.geometricRepresentation_reflectionOfPosRoot_apply, map_add, map_smul, h00, hc,
      smul_eq_mul]
    rw [hch]; module
  · simp only [dihedRay, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      cs.geometricRepresentation_reflectionOfPosRoot_apply, map_add, map_smul, h11, h10,
      smul_eq_mul]
    rw [hch]; module

private lemma sub_rootInversions_iff_mem_leftInversions {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (u : H)
    (γ : cs.posGeometricRoots) (hγH : (cs.reflectionOfPosRoot γ).val ∈ H) :
    γ.val ∈ cs.rootInversions u.val ↔
      (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) ∈
        (cs.reflectionSubgroupSystem hH).leftInversions u := by
  rw [← cs.mem_leftInversions_reflectionOfPosRoot_iff]
  have hmem : (cs.reflectionOfPosRoot γ).val ∈ cs.subLeftInversions H u.val ↔
      (cs.reflectionOfPosRoot γ).val ∈ cs.leftInversions u.val := by
    simp [cs.mem_subLeftInversions, hγH]
  rw [← hmem, cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH u]
  exact ⟨fun ⟨x, hx, hxe⟩ ↦ (Subtype.ext hxe : x = ⟨(cs.reflectionOfPosRoot γ).val, hγH⟩) ▸ hx,
    fun h ↦ ⟨_, h, rfl⟩⟩

private lemma sub_rootInversions_iff_reindex_leftInversions {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (e : Fin 2 ≃ cs.canonicalGenerators H) (u : H)
    (γ : cs.posGeometricRoots) (hγH : (cs.reflectionOfPosRoot γ).val ∈ H) :
    γ.val ∈ cs.rootInversions u.val ↔
      (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) ∈
        ((cs.reflectionSubgroupSystem hH).reindex e.symm).leftInversions u := by
  let csH := cs.reflectionSubgroupSystem hH
  let csH2 := csH.reindex e.symm
  rw [cs.sub_rootInversions_iff_mem_leftInversions hH u γ hγH]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨w, i, hi⟩, hlt⟩ := csH.mem_leftInversions.mp h
    exact csH2.mem_leftInversions.mpr
      ⟨⟨w, e.symm i, by simpa [csH2] using hi⟩, by simpa [csH2] using hlt⟩
  · obtain ⟨⟨w, i, hi⟩, hlt⟩ := csH2.mem_leftInversions.mp h
    exact csH.mem_leftInversions.mpr ⟨⟨w, e i, hi⟩, by simpa [csH2] using hlt⟩

private lemma reflectionOfPosRoot_conj_apply {u : W} {γ η : cs.posGeometricRoots}
    (hη : η.val = cs.geometricRepresentation u γ.val ∨
        η.val = -cs.geometricRepresentation u γ.val) :
    (cs.reflectionOfPosRoot η).val = u * (cs.reflectionOfPosRoot γ).val * u⁻¹ := by
  obtain ⟨v, j, hvj⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp γ.property).1
  have hγ_ref := cs.reflectionOfPosRoot_coe_of_eq (β := γ) hvj
  rcases hη with hpos | hneg
  · rw [cs.reflectionOfPosRoot_coe_of_eq (u := u * v) (i := j)
      (by rw [map_mul, mul_apply_eq_comp, hvj, hpos]), hγ_ref]; group
  · rw [cs.reflectionOfPosRoot_coe_of_eq (u := u * v * cs.simple j) (i := j) (by
      rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
        M.geometricReflection_apply_single_self, map_neg, map_mul, mul_apply_eq_comp, hvj, hneg]),
      hγ_ref]; group

private lemma infiniteDihedral_one_le_neg_geometricForm {H : Subgroup W}
    (e : Fin 2 ≃ cs.canonicalGenerators H)
    {M₂ : CoxeterMatrix (Fin 2)} (hM₂ : M₂ = CoxeterMatrix.infiniteDihedral)
    (csH₂ : CoxeterSystem M₂ H)
    (hcsH₂_s : ∀ b : Fin 2, (csH₂.simple b).val = (e b).val)
    (hlinv_eq : ∀ u : H, ∀ γ : cs.posGeometricRoots, (hγH : (cs.reflectionOfPosRoot γ).val ∈ H) →
      (γ.val ∈ cs.rootInversions u.val ↔
        (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) ∈ csH₂.leftInversions u))
    {γ₀ γ₁ : cs.posGeometricRoots}
    (hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (e 0).val)
    (hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (e 1).val)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : M.geometricForm γ₀.val γ₁.val = -c) : 1 ≤ c := by
  subst hM₂
  have hγ₀' : (cs.reflectionOfPosRoot γ₀).val = (csH₂.simple 0).val :=
    hγ₀.trans (hcsH₂_s 0).symm
  have hγ₁' : (cs.reflectionOfPosRoot γ₁).val = (csH₂.simple 1).val :=
    hγ₁.trans (hcsH₂_s 1).symm
  by_contra hlt
  push Not at hlt
  -- Step 1: Rule out `c = 0`, where the orthogonal reflections commute and force `(s₀ s₁)^2 = 1`.
  by_cases hcz : c = 0
  · have h01 : M.geometricForm γ₀.val γ₁.val = 0 := by rw [hc, hcz, neg_zero]
    have h10 : M.geometricForm γ₁.val γ₀.val = 0 := (M.geometricForm_comm γ₁.val γ₀.val).trans h01
    have hcomm : cs.geometricRepresentation (csH₂.simple 0).val *
        cs.geometricRepresentation (csH₂.simple 1).val =
        cs.geometricRepresentation (csH₂.simple 1).val *
        cs.geometricRepresentation (csH₂.simple 0).val := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, ← hγ₀', ← hγ₁',
        cs.geometricRepresentation_reflectionOfPosRoot_apply, map_sub, map_smul, h01, h10]
      module
    have hsq0 : cs.geometricRepresentation (csH₂.simple 0).val ^ 2 = 1 := by
      rw [sq, ← map_mul, ← Subgroup.coe_mul, csH₂.simple_mul_simple_self, Subgroup.coe_one, map_one]
    have hsq1 : cs.geometricRepresentation (csH₂.simple 1).val ^ 2 = 1 := by
      rw [sq, ← map_mul, ← Subgroup.coe_mul, csH₂.simple_mul_simple_self, Subgroup.coe_one, map_one]
    have hpow_end : (cs.geometricRepresentation (csH₂.simple 0).val *
        cs.geometricRepresentation (csH₂.simple 1).val) ^ 2 = 1 := by
      calc (cs.geometricRepresentation (csH₂.simple 0).val *
            cs.geometricRepresentation (csH₂.simple 1).val) ^ 2
          = (cs.geometricRepresentation (csH₂.simple 0).val *
              cs.geometricRepresentation (csH₂.simple 1).val) *
            (cs.geometricRepresentation (csH₂.simple 1).val *
              cs.geometricRepresentation (csH₂.simple 0).val) := by rw [sq, ← hcomm]
        _ = cs.geometricRepresentation (csH₂.simple 0).val *
              (cs.geometricRepresentation (csH₂.simple 1).val ^ 2) *
              cs.geometricRepresentation (csH₂.simple 0).val := by rw [sq]; group
        _ = cs.geometricRepresentation (csH₂.simple 0).val ^ 2 := by rw [hsq1, mul_one, sq]
        _ = 1 := hsq0
    have hpow_H : (csH₂.simple 0 * csH₂.simple 1) ^ 2 = 1 := Subtype.ext
      (cs.geometricRepresentation_injective (by
        rw [Subgroup.coe_pow, Subgroup.coe_mul, map_pow, map_mul, hpow_end, Subgroup.coe_one,
          map_one]))
    exact (orderOf_ne_zero_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hpow_H⟩))
      csH₂.orderOf_infiniteDihedral_simple_zero_mul_simple_one
  -- Step 2: For `0 < c < 1`, write `c = cos θ` and pick `n` with `π < n θ < (n + 1) θ < 2 π`.
  · set θ : ℝ := Real.arccos c
    have hcosθ : Real.cos θ = c := Real.cos_arccos (by linarith) (by linarith)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hlt
    have hθ_lt : θ < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (lt_of_le_of_ne hc0 (Ne.symm hcz))
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
    set n : ℕ := Nat.floor (Real.pi / θ) + 1
    have hn_gt : Real.pi < (n : ℝ) * θ :=
      (div_lt_iff₀ hθ_pos).mp (by simpa [n] using Nat.lt_floor_add_one (Real.pi / θ))
    have hn1_lt : ((n + 1 : ℕ) : ℝ) * θ < 2 * Real.pi := by
      have hfl := Nat.floor_le (div_nonneg Real.pi_pos.le hθ_pos.le)
      have := mul_le_mul_of_nonneg_right
        (show ((n + 1 : ℕ) : ℝ) ≤ Real.pi / θ + 2 by simp only [n]; push_cast; linarith) hθ_pos.le
      have : (Real.pi / θ + 2) * θ = Real.pi + 2 * θ := by field_simp
      linarith
    have hsin_neg : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := fun x hx1 hx2 ↦ by
      rw [show Real.sin x = -Real.sin (x - Real.pi) by rw [← Real.sin_add_pi, sub_add_cancel],
        neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hray_neg : dihedRay c γ₀.val γ₁.val 0 n < 0 := by
      have hcn : chebU c n < 0 := by
        rw [chebU_eq_sin_div hcosθ hsinθ.ne']
        exact div_neg_of_neg_of_pos (hsin_neg _ hn_gt (by push_cast at hn1_lt; nlinarith)) hsinθ
      have hcn1 : chebU c (n + 1) < 0 := by
        rw [chebU_eq_sin_div hcosθ hsinθ.ne']
        exact div_neg_of_neg_of_pos (hsin_neg _ (by push_cast; nlinarith) hn1_lt) hsinθ
      simp only [dihedRay, ↓reduceIte]
      exact add_neg (smul_neg_of_neg_of_pos hcn1 (cs.mem_posGeometricRoots.mp γ₀.property).2)
        (smul_neg_of_neg_of_pos hcn (cs.mem_posGeometricRoots.mp γ₁.property).2)
    -- Step 3: Walk along alternating `I₂(∞)` elements to contradict `dihedRay c γ₀ γ₁ 0 n < 0`.
    have hwalk : ∀ k : ℕ,
        cs.geometricRepresentation (csH₂.ofSignedLength (k : ℤ)).val
          (if Even k then γ₀.val else γ₁.val) = dihedRay c γ₀.val γ₁.val 0 k ∧
        cs.geometricRepresentation (csH₂.ofSignedLength (-(k : ℤ))).val
          (if Even k then γ₁.val else γ₀.val) = dihedRay c γ₀.val γ₁.val 1 k := fun k ↦ by
      induction k with
      | zero => simp [dihedRay, chebU_zero, chebU_one]
      | succ k ih =>
        have heq0 : csH₂.ofSignedLength ((k + 1 : ℕ) : ℤ) =
            csH₂.simple 0 * csH₂.ofSignedLength (-(k : ℤ)) := by
          rw [csH₂.simple_zero_mul_ofSignedLength]; congr 1; omega
        have heq1 : csH₂.ofSignedLength (-((k + 1 : ℕ) : ℤ)) =
            csH₂.simple 1 * csH₂.ofSignedLength (k : ℤ) := by
          rw [csH₂.simple_one_mul_ofSignedLength]; congr 1; omega
        by_cases hk : Even k <;>
          simp only [hk, Nat.even_add_one, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            heq0, heq1, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, ← hγ₀', ← hγ₁'] at ih ⊢ <;>
          rw [ih.1, ih.2, (cs.geometricRepresentation_dihedRay_succ hc k).1,
            (cs.geometricRepresentation_dihedRay_succ hc k).2] <;> exact ⟨rfl, rfl⟩
    have hnot_inv : csH₂.simple (if Even n then 0 else 1) ∉
        csH₂.leftInversions (csH₂.ofSignedLength (n : ℤ))⁻¹ := fun hmem ↦ by
      have hlt_l := (csH₂.mem_leftInversions.mp hmem).2
      have hlen_inv : csH₂.length (csH₂.ofSignedLength (n : ℤ))⁻¹ = n := by
        rw [csH₂.length_inv, csH₂.length_ofSignedLength]; omega
      have hmul_inv : csH₂.length (csH₂.simple (if Even n then 0 else 1) *
          (csH₂.ofSignedLength (n : ℤ))⁻¹) = n + 1 := by
        rw [← csH₂.length_inv, mul_inv_rev, inv_inv, csH₂.inv_simple]
        by_cases hn : Even n
        · have hmod : (n : ℤ) % 2 = 0 := by obtain ⟨k, hk⟩ := hn; omega
          simp only [hn, ↓reduceIte, ← csH₂.ofSignedLength_one, csH₂.ofSignedLength_mul, hmod,
            csH₂.length_ofSignedLength]; omega
        · have hmod : (n : ℤ) % 2 ≠ 0 := fun h0 ↦ hn ⟨n / 2, by omega⟩
          simp only [hn, ↓reduceIte, ← csH₂.ofSignedLength_neg_one, csH₂.ofSignedLength_mul,
            hmod, csH₂.length_ofSignedLength]; omega
      omega
    have hstep_pos : ∀ (b : Fin 2) (γ : cs.posGeometricRoots),
        (cs.reflectionOfPosRoot γ).val = (csH₂.simple b).val →
        csH₂.simple b ∉ csH₂.leftInversions (csH₂.ofSignedLength (n : ℤ))⁻¹ →
        0 < cs.geometricRepresentation (csH₂.ofSignedLength (n : ℤ)).val γ.val := fun b γ hγ hb ↦ by
      have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff
        (csH₂.ofSignedLength (n : ℤ)).val).mpr (cs.mem_posGeometricRoots.mp γ.property).1
      refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ hb ?_
      have hγH : (cs.reflectionOfPosRoot γ).val ∈ H := hγ ▸ (csH₂.simple b).property
      have hsub := (hlinv_eq (csH₂.ofSignedLength (n : ℤ))⁻¹ γ hγH).mp
        (cs.mem_rootInversions.mpr ⟨γ.property, cs.mem_negGeometricRoots.mpr
          (by rw [Subgroup.coe_inv, inv_inv]; exact ⟨hroot, hneg⟩)⟩)
      rwa [show (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) = csH₂.simple b from
        Subtype.ext hγ] at hsub
    refine lt_asymm ?_ hray_neg
    rw [← (hwalk n).1]
    by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hnot_inv ⊢
    · exact hstep_pos 0 γ₀ hγ₀' hnot_inv
    · exact hstep_pos 1 γ₁ hγ₁' hnot_inv

private lemma posGeometricRoots_mem_span_rankTwo {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (e : Fin 2 ≃ cs.canonicalGenerators H)
    (γ₀ γ₁ : cs.posGeometricRoots)
    (hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (e 0).val)
    (hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (e 1).val)
    {δ : cs.posGeometricRoots} (hδH : (cs.reflectionOfPosRoot δ).val ∈ H) :
    δ.val ∈ Submodule.span ℝ ({γ₀.val, γ₁.val} : Set (B →₀ ℝ)) := by
  let csH := cs.reflectionSubgroupSystem hH
  let csH2 := csH.reindex e.symm
  have hcsH2_s : ∀ b : Fin 2, (csH2.simple b).val = (e b).val := fun b ↦ by
    change (csH.simple (e.symm.symm b)).val = (e b).val
    simp [csH, cs.reflectionSubgroupSystem_simple]
  set P := Submodule.span ℝ ({γ₀.val, γ₁.val} : Set (B →₀ ℝ))
  have hinv_span : ∀ u : H, ∀ x ∈ P, cs.geometricRepresentation u.val x ∈ P := fun u ↦ by
    induction u using csH2.simple_induction_left with
    | one => intro x hx; simpa using hx
    | mul_simple_left u b ih =>
      intro x hx
      rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hcsH2_s b]
      rcases fin2_eq b with rfl | rfl
      · rw [← hγ₀, cs.geometricRepresentation_reflectionOfPosRoot_apply]
        exact P.sub_mem (ih x hx) (P.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
      · rw [← hγ₁, cs.geometricRepresentation_reflectionOfPosRoot_apply]
        exact P.sub_mem (ih x hx)
          (P.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  obtain ⟨u, i, hui⟩ := (cs.reflectionSubgroupSystem_isReflection_iff hH
    ⟨(cs.reflectionOfPosRoot δ).val, hδH⟩).mpr (cs.reflectionOfPosRoot δ).property
  have hact : ∀ γ : cs.posGeometricRoots, (cs.reflectionOfPosRoot γ).val = i.val → γ.val ∈ P →
      δ.val ∈ P := fun γ hγi hγsp ↦ by
    have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u.val).mpr
      (cs.mem_posGeometricRoots.mp γ.property).1
    have hui_c : (cs.reflectionOfPosRoot δ).val =
        u.val * (cs.reflectionOfPosRoot γ).val * u.val⁻¹ := by
      rw [hγi]; simpa [csH, cs.reflectionSubgroupSystem_simple] using congrArg Subtype.val hui
    obtain ⟨η, hη_eq, hηP⟩ : ∃ η : cs.posGeometricRoots,
        (η.val = cs.geometricRepresentation u.val γ.val ∨
            η.val = -cs.geometricRepresentation u.val γ.val) ∧
        η.val ∈ P := by
      rcases cs.pos_or_neg_of_mem_geometricRoots hroot with hp | hn
      · exact ⟨⟨_, cs.mem_posGeometricRoots.mpr ⟨hroot, hp⟩⟩, Or.inl rfl, hinv_span u γ.val hγsp⟩
      · exact ⟨⟨_, cs.mem_posGeometricRoots.mpr
          ⟨cs.neg_mem_geometricRoots_iff.mpr hroot, neg_pos.mpr hn⟩⟩,
          Or.inr rfl, P.neg_mem (hinv_span u γ.val hγsp)⟩
    rwa [congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext
      ((cs.reflectionOfPosRoot_conj_apply hη_eq).trans hui_c.symm)))] at hηP
  rcases fin2_eq (e.symm i) with h0 | h1
  · exact hact γ₀ (hγ₀.trans (congrArg Subtype.val (by rw [← h0, e.apply_symm_apply])))
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact hact γ₁ (hγ₁.trans (congrArg Subtype.val (by rw [← h1, e.apply_symm_apply])))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma infinite_rankTwo_one_le_abs_geometricForm {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (e : Fin 2 ≃ cs.canonicalGenerators H)
    (hinf : (cs.reflectionSubgroupMatrix H).reindex e.symm 0 1 = 0)
    {α β : cs.posGeometricRoots}
    (hsαH : (cs.reflectionOfPosRoot α).val ∈ H) (hsβH : (cs.reflectionOfPosRoot β).val ∈ H) :
    1 ≤ |M.geometricForm α.val β.val| := by
  let csH := cs.reflectionSubgroupSystem hH
  let csH2 := csH.reindex e.symm
  have hM2 : (cs.reflectionSubgroupMatrix H).reindex e.symm = CoxeterMatrix.infiniteDihedral := by
    ext i j
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp
    · simpa [CoxeterMatrix.infiniteDihedral_apply] using hinf
    · rw [CoxeterMatrix.symmetric _ 1 0]
      simpa [CoxeterMatrix.infiniteDihedral_apply] using hinf
    · simp
  let γ₀ : cs.posGeometricRoots :=
    cs.reflectionOfPosRoot.symm ⟨(e 0).val, (cs.mem_canonicalGenerators.mp (e 0).property).1⟩
  let γ₁ : cs.posGeometricRoots :=
    cs.reflectionOfPosRoot.symm ⟨(e 1).val, (cs.mem_canonicalGenerators.mp (e 1).property).1⟩
  have hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (e 0).val := by simp [γ₀]
  have hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (e 1).val := by simp [γ₁]
  have hγ_ne : γ₀.val ≠ γ₁.val := fun h ↦ absurd
    (e.injective (Subtype.ext (by rw [← hγ₀, ← hγ₁, show γ₀ = γ₁ from Subtype.ext h])) :
      (0 : Fin 2) = 1) (by decide)
  have hcsH2_s : ∀ b : Fin 2, (csH2.simple b).val = (e b).val := fun b ↦ by
    change (csH.simple (e.symm.symm b)).val = (e b).val
    simp [csH, cs.reflectionSubgroupSystem_simple]
  set c : ℝ := -M.geometricForm γ₀.val γ₁.val
  have hc0 : 0 ≤ c := by
    have := cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots
      (by rw [cs.mem_canonicalSimpleRoots_iff, hγ₀]; exact (e 0).property)
      (by rw [cs.mem_canonicalSimpleRoots_iff, hγ₁]; exact (e 1).property) hγ_ne
    linarith
  have hc : M.geometricForm γ₀.val γ₁.val = -c := by simp [c]
  have hc_ge : 1 ≤ c := cs.infiniteDihedral_one_le_neg_geometricForm e hM2 csH2 hcsH2_s
    (fun u γ hγH ↦ cs.sub_rootInversions_iff_reindex_leftInversions hH e u γ hγH) hγ₀ hγ₁ hc0 hc
  obtain ⟨a₁, b₁, hab₁⟩ := Submodule.mem_span_pair.mp
    (cs.posGeometricRoots_mem_span_rankTwo hH e γ₀ γ₁ hγ₀ hγ₁ hsαH)
  obtain ⟨a₂, b₂, hab₂⟩ := Submodule.mem_span_pair.mp
    (cs.posGeometricRoots_mem_span_rankTwo hH e γ₀ γ₁ hγ₀ hγ₁ hsβH)
  have h00 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₀.property).1
  have h11 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₁.property).1
  have h10 : M.geometricForm γ₁.val γ₀.val = -c := (M.geometricForm_comm γ₁.val γ₀.val).trans hc
  have hαα := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp α.property).1
  have hββ := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β.property).1
  have hdet : 1 - (M.geometricForm α.val β.val) ^ 2 =
      (a₁ * b₂ - b₁ * a₂) ^ 2 * (1 - c ^ 2) := by
    have h1 : M.geometricForm α.val α.val = a₁ ^ 2 - 2 * c * a₁ * b₁ + b₁ ^ 2 := by
      rw [← hab₁]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        h00, h11, hc, h10, smul_eq_mul]; ring
    have h2 : M.geometricForm β.val β.val = a₂ ^ 2 - 2 * c * a₂ * b₂ + b₂ ^ 2 := by
      rw [← hab₂]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        h00, h11, hc, h10, smul_eq_mul]; ring
    have h12 : M.geometricForm α.val β.val = a₁ * a₂ - c * (a₁ * b₂ + b₁ * a₂) + b₁ * b₂ := by
      rw [← hab₁, ← hab₂]; simp only [map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, h00, h11, hc, h10, smul_eq_mul]; ring
    calc
      1 - (M.geometricForm α.val β.val) ^ 2
          = M.geometricForm α.val α.val * M.geometricForm β.val β.val -
              (M.geometricForm α.val β.val) ^ 2 := by rw [hαα, hββ, one_mul]
      _ = (a₁ ^ 2 - 2 * c * a₁ * b₁ + b₁ ^ 2) * (a₂ ^ 2 - 2 * c * a₂ * b₂ + b₂ ^ 2) -
            (a₁ * a₂ - c * (a₁ * b₂ + b₁ * a₂) + b₁ * b₂) ^ 2 := by rw [h1, h2, h12]
      _ = (a₁ * b₂ - b₁ * a₂) ^ 2 * (1 - c ^ 2) := by ring
  have hnonpos : 1 - (M.geometricForm α.val β.val) ^ 2 ≤ 0 := by
    rw [hdet]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
  by_contra hlt
  push Not at hlt
  nlinarith [abs_nonneg (M.geometricForm α.val β.val), sq_abs (M.geometricForm α.val β.val)]

private lemma no_dom_pair_of_finite_closure {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    {w₀ : H} (hw₀ : (cs.reflectionSubgroupSystem hH).IsLongest w₀)
    (x y : cs.posGeometricRoots)
    (hxH : (cs.reflectionOfPosRoot x).val ∈ H) (hyH : (cs.reflectionOfPosRoot y).val ∈ H)
    (hxy : x ≠ y) : ¬ cs.Dominates x.val y.val := by
  intro hdom
  let csH := cs.reflectionSubgroupSystem hH
  have hw₀' : csH.IsLongest w₀ := hw₀
  have hcompl : ∀ t : H, csH.IsReflection t → ∀ u : H,
      t ∈ csH.leftInversions (u * w₀) ↔ t ∉ csH.leftInversions u := fun t ht u ↦ by
    have h1 := hw₀'.length_mul_add_length (t * u)
    have h2 := hw₀'.length_mul_add_length u
    have hne_l := ht.length_mul_right_ne u
    refine ⟨fun h hm ↦ ?_, fun hnot ↦ csH.mem_leftInversions.mpr ⟨ht, ?_⟩⟩
    · have ha := (csH.mem_leftInversions.mp h).2
      have hb := (csH.mem_leftInversions.mp hm).2
      rw [← mul_assoc] at ha; omega
    · have hge : csH.length u ≤ csH.length (t * u) :=
        by_contra fun hlt ↦ hnot (csH.mem_leftInversions.mpr ⟨ht, by omega⟩)
      rw [← mul_assoc]; omega
  have hx_H : csH.IsReflection ⟨(cs.reflectionOfPosRoot x).val, hxH⟩ :=
    (cs.reflectionSubgroupSystem_isReflection_iff hH _).mpr (cs.reflectionOfPosRoot x).property
  have hy_H : csH.IsReflection ⟨(cs.reflectionOfPosRoot y).val, hyH⟩ :=
    (cs.reflectionSubgroupSystem_isReflection_iff hH _).mpr (cs.reflectionOfPosRoot y).property
  have himp : ∀ u : H, (⟨(cs.reflectionOfPosRoot y).val, hyH⟩ : H) ∈ csH.leftInversions u →
      (⟨(cs.reflectionOfPosRoot x).val, hxH⟩ : H) ∈ csH.leftInversions u := fun u hu ↦
    (cs.sub_rootInversions_iff_mem_leftInversions hH u x hxH).mp
      ((cs.dominates_iff_forall_mem_rootInversions x.property y.property).mp hdom u.val
        ((cs.sub_rootInversions_iff_mem_leftInversions hH u y hyH).mpr hu))
  have hiff : ∀ u : H, (⟨(cs.reflectionOfPosRoot y).val, hyH⟩ : H) ∈ csH.leftInversions u ↔
      (⟨(cs.reflectionOfPosRoot x).val, hxH⟩ : H) ∈ csH.leftInversions u := fun u ↦
    ⟨himp u, fun h1 ↦ by_contra fun h2 ↦
      (hcompl _ hx_H u).mp (himp (u * w₀) ((hcompl _ hy_H u).mpr h2)) h1⟩
  let αx := csH.reflectionOfPosRoot.symm ⟨_, hx_H⟩
  let αy := csH.reflectionOfPosRoot.symm ⟨_, hy_H⟩
  have hαx : (csH.reflectionOfPosRoot αx).val = ⟨(cs.reflectionOfPosRoot x).val, hxH⟩ := by
      simp [αx]
  have hαy : (csH.reflectionOfPosRoot αy).val = ⟨(cs.reflectionOfPosRoot y).val, hyH⟩ := by
      simp [αy]
  have hdom_xy : csH.Dominates αx.val αy.val :=
    (csH.dominates_iff_forall_mem_rootInversions αx.property αy.property).mpr fun u hu ↦ by
      rw [← csH.mem_leftInversions_reflectionOfPosRoot_iff] at hu ⊢
      rw [hαx]; rw [hαy] at hu; exact (hiff u).mp hu
  have hdom_yx : csH.Dominates αy.val αx.val :=
    (csH.dominates_iff_forall_mem_rootInversions αy.property αx.property).mpr fun u hu ↦ by
      rw [← csH.mem_leftInversions_reflectionOfPosRoot_iff] at hu ⊢
      rw [hαy]; rw [hαx] at hu; exact (hiff u).mpr hu
  have hαxy : αx = αy := Subtype.ext (csH.dominates_antisymm hdom_xy hdom_yx)
  have hval : (⟨(cs.reflectionOfPosRoot x).val, hxH⟩ : H) =
      ⟨(cs.reflectionOfPosRoot y).val, hyH⟩ := by rw [← hαx, ← hαy, hαxy]
  exact hxy (cs.reflectionOfPosRoot.injective
    (Subtype.ext (congrArg (Subtype.val : H → W) hval)))

private lemma finite_closure_pair_imp_abs_geometricForm_lt_one {α β : cs.posGeometricRoots}
    (hne : α ≠ β)
    (hfin : (Subgroup.closure ({(cs.reflectionOfPosRoot α).val,
      (cs.reflectionOfPosRoot β).val} : Set W) : Set W).Finite) :
    |M.geometricForm α.val β.val| < 1 := by
  set r := (cs.reflectionOfPosRoot α).val
  set q := (cs.reflectionOfPosRoot β).val
  set H := Subgroup.closure ({r, q} : Set W)
  have hr : cs.IsReflection r := (cs.reflectionOfPosRoot α).property
  have hq : cs.IsReflection q := (cs.reflectionOfPosRoot β).property
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr
      ⟨{r, q}, by rintro t (rfl | rfl) <;> assumption, rfl⟩
  let csH := cs.reflectionSubgroupSystem hH
  have : Finite H := Set.finite_coe_iff.mpr hfin
  obtain ⟨w₀, hw₀, -⟩ := csH.existsUnique_isLongest
  have hw₀_inv : ∀ t : H, csH.IsReflection t → t ∈ csH.leftInversions w₀ := fun t ht ↦
    csH.mem_leftInversions.mpr ⟨ht, by
      have := hw₀.length_mul_add_length t; have := ht.odd_length.pos; omega⟩
  have hrH : r ∈ H := Subgroup.subset_closure (by simp)
  have hqH : q ∈ H := Subgroup.subset_closure (by simp)
  have hrw₀ : (⟨r, hrH⟩ : H) ∈ csH.leftInversions w₀ :=
    hw₀_inv _ ((cs.reflectionSubgroupSystem_isReflection_iff hH _).mpr hr)
  have hqw₀ : (⟨q, hqH⟩ : H) ∈ csH.leftInversions w₀ :=
    hw₀_inv _ ((cs.reflectionSubgroupSystem_isReflection_iff hH _).mpr hq)
  have hnot_neg : ¬ cs.Dominates (-α.val) β.val := fun hdom ↦ by
    have h1 := hdom.2.2 w₀.val⁻¹
      (cs.mem_rootInversions.mp ((cs.sub_rootInversions_iff_mem_leftInversions hH w₀ β hqH).mpr
        hqw₀)).2
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff] at h1
    exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
      (cs.mem_posGeometricRoots.mp h1).1).mp h1
      (cs.mem_rootInversions.mp ((cs.sub_rootInversions_iff_mem_leftInversions hH w₀ α hrH).mpr
        hrw₀)).2
  have hnot_dom1 := cs.no_dom_pair_of_finite_closure hH hw₀ α β hrH hqH hne
  have hnot_dom2 := cs.no_dom_pair_of_finite_closure hH hw₀ β α hqH hrH hne.symm
  have hnot_ge : ¬ 1 ≤ M.geometricForm α.val β.val := by
    rw [← cs.dominates_or_dominates_iff_one_le_geometricForm
      (cs.mem_posGeometricRoots.mp α.property).1 (cs.mem_posGeometricRoots.mp β.property).1]
    exact not_or.mpr ⟨hnot_dom1, hnot_dom2⟩
  have hnot_le : ¬ M.geometricForm α.val β.val ≤ -1 := fun hle ↦ by
    have hneg_ge : 1 ≤ M.geometricForm (-α.val) β.val := by
      rw [map_neg, LinearMap.neg_apply]; linarith
    rcases (cs.dominates_or_dominates_iff_one_le_geometricForm
      (cs.neg_mem_geometricRoots_iff.mpr (cs.mem_posGeometricRoots.mp α.property).1)
      (cs.mem_posGeometricRoots.mp β.property).1).mpr hneg_ge with h1 | h2
    · exact hnot_neg h1
    · have hneg_neg := cs.neg_mem_negGeometricRoots_iff.mpr (cs.pos_of_dominates h2 β.property)
      rw [neg_neg] at hneg_neg
      exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        (cs.mem_posGeometricRoots.mp α.property).1).mp α.property hneg_neg
  exact abs_lt.mpr ⟨lt_of_not_ge hnot_le, lt_of_not_ge hnot_ge⟩

private lemma abs_geometricForm_lt_one_imp_finite_closure {α β : cs.posGeometricRoots}
    (hne : α ≠ β) (hlt : |M.geometricForm α.val β.val| < 1) :
    (Subgroup.closure ({(cs.reflectionOfPosRoot α).val,
      (cs.reflectionOfPosRoot β).val} : Set W) : Set W).Finite := by
  set r := (cs.reflectionOfPosRoot α).val
  set q := (cs.reflectionOfPosRoot β).val
  set H := Subgroup.closure ({r, q} : Set W)
  have hr : cs.IsReflection r := (cs.reflectionOfPosRoot α).property
  have hq : cs.IsReflection q := (cs.reflectionOfPosRoot β).property
  have hne_rq : r ≠ q := fun h ↦ hne (cs.reflectionOfPosRoot.injective (Subtype.ext h))
  obtain ⟨hH, hS_fin, hS_ncard⟩ := cs.rankTwo_sub_closure_ncard hr hq hne_rq
  let _ : Fintype (cs.canonicalGenerators H) := hS_fin.fintype
  have hS_card : Fintype.card (cs.canonicalGenerators H) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hS_ncard
  let e : Fin 2 ≃ cs.canonicalGenerators H := (Fintype.equivFinOfCardEq hS_card).symm
  let M₂ : CoxeterMatrix (Fin 2) := (cs.reflectionSubgroupMatrix H).reindex e.symm
  by_cases hinf : M₂ 0 1 = 0
  · exfalso
    have hge := cs.infinite_rankTwo_one_le_abs_geometricForm hH e hinf
      (hsαH := Subgroup.subset_closure (Set.mem_insert r {q}))
      (hsβH := Subgroup.subset_closure (Set.mem_insert_of_mem r (Set.mem_singleton q)))
    linarith
  · have hne01 : M₂ 0 1 ≠ 1 := M₂.off_diagonal 0 1 (by decide)
    have hM₂ : M₂ = CoxeterMatrix.I (M₂ 0 1 - 2) := by
      ext i j
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
      · simp [CoxeterMatrix.I]
      · simp [CoxeterMatrix.I]; omega
      · rw [CoxeterMatrix.symmetric _ 1 0]; simp [CoxeterMatrix.I]; omega
      · simp [CoxeterMatrix.I]
    let csH2 : CoxeterSystem (CoxeterMatrix.I (M₂ 0 1 - 2)) H :=
      hM₂ ▸ ((cs.reflectionSubgroupSystem hH).reindex e.symm)
    have : Finite H := csH2.finite_dihedral
    exact Set.toFinite (H : Set W)

private lemma ne_conj_self_of_ne {r q : W} (hq : cs.IsReflection q) (hne : r ≠ q) :
    q * r * q ≠ q := fun h ↦ hne (by
  have h1 : q * r = 1 := mul_right_cancel (b := q) (by simpa using h)
  calc r = (q * q) * r := by rw [hq.mul_self, one_mul]
    _ = q * (q * r) := mul_assoc q q r
    _ = q := by rw [h1, mul_one])

private lemma finite_closure_imp_wallsIntersect {α β : cs.posGeometricRoots} (hne : α ≠ β)
    (hfin : (Subgroup.closure ({(cs.reflectionOfPosRoot α).val,
      (cs.reflectionOfPosRoot β).val} : Set W) : Set W).Finite) :
    cs.WallsIntersect (cs.reflectionOfPosRoot α).val (cs.reflectionOfPosRoot β).val := by
  set r := (cs.reflectionOfPosRoot α).val
  set q := (cs.reflectionOfPosRoot β).val
  have hr : cs.IsReflection r := (cs.reflectionOfPosRoot α).property
  have hq : cs.IsReflection q := (cs.reflectionOfPosRoot β).property
  have hne_rq : r ≠ q := fun h ↦ hne (cs.reflectionOfPosRoot.injective (Subtype.ext h))
  have hsep_conj : ¬ cs.WallSeparatesFromWall q q r := fun hsep_q ↦ by
    rw [cs.wallSeparatesFromWall_iff_inv_conj, hq.inv,
      show q * q * q = q by rw [hq.mul_self, one_mul]] at hsep_q
    let γ : cs.posGeometricRoots :=
      cs.reflectionOfPosRoot.symm ⟨q * r * q, by simpa [hq.inv] using hr.conj q⟩
    have hγ_ref : (cs.reflectionOfPosRoot γ).val = q * r * q := by simp [γ]
    have hne_βγ : β ≠ γ := fun h ↦
      cs.ne_conj_self_of_ne hq hne_rq (by rw [← hγ_ref, ← h])
    rw [← hγ_ref, cs.wallSeparatesFromWall_one_iff_strictDominates] at hsep_q
    have hge1 : 1 ≤ M.geometricForm β.val γ.val :=
      (cs.dominates_or_dominates_iff_one_le_geometricForm
        (cs.mem_posGeometricRoots.mp β.property).1
        (cs.mem_posGeometricRoots.mp γ.property).1).mp (Or.inl hsep_q.1)
    have hsub_cl : Subgroup.closure ({q, (cs.reflectionOfPosRoot γ).val} : Set W) ≤
        Subgroup.closure ({r, q} : Set W) := by
      rw [Subgroup.closure_le, hγ_ref]
      rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
    have hlt1 := cs.finite_closure_pair_imp_abs_geometricForm_lt_one hne_βγ (hfin.subset hsub_cl)
    linarith [le_abs_self (M.geometricForm β.val γ.val)]
  have hsep_one : ¬ cs.WallSeparatesFromWall q 1 r := fun hsep_1 ↦ by
    rw [cs.wallSeparatesFromWall_one_iff_strictDominates] at hsep_1
    have hge1 : 1 ≤ M.geometricForm β.val α.val :=
      (cs.dominates_or_dominates_iff_one_le_geometricForm
        (cs.mem_posGeometricRoots.mp β.property).1
        (cs.mem_posGeometricRoots.mp α.property).1).mp (Or.inl hsep_1.1)
    have hlt1 := cs.finite_closure_pair_imp_abs_geometricForm_lt_one hne hfin
    rw [M.geometricForm_comm] at hlt1
    linarith [le_abs_self (M.geometricForm β.val α.val)]
  exact cs.wallsIntersect_iff_not_wallSeparatesFromWall.mpr ⟨hr, hq, hne_rq, hsep_one, hsep_conj⟩

/-- **Geometric Characterization of Intersecting Walls**: for distinct positive geometric roots
`α ≠ β`, the walls of `s_α` and `s_β` intersect if and only if `|M.geometricForm α.1 β.1| < 1`. -/
theorem wallsIntersect_iff_abs_geometricForm_lt_one (α β : cs.posGeometricRoots) (hne : α ≠ β) :
    cs.WallsIntersect (cs.reflectionOfPosRoot α).val (cs.reflectionOfPosRoot β).val ↔
      |M.geometricForm α.val β.val| < 1 := by
  refine ⟨fun hwi ↦ ?_, fun hlt ↦
    cs.finite_closure_imp_wallsIntersect hne
      (cs.abs_geometricForm_lt_one_imp_finite_closure hne hlt)⟩
  by_contra hge
  push Not at hge
  set r := (cs.reflectionOfPosRoot α).val
  set q := (cs.reflectionOfPosRoot β).val
  obtain ⟨_, hq, hne_rq, hsep_not_one, hsep_not_q⟩ :=
    cs.wallsIntersect_iff_not_wallSeparatesFromWall.mp hwi
  have hne_ab : α.val ≠ β.val := fun h ↦ hne (Subtype.ext h)
  -- Step 1: By root comparability, `|B_M(α, β)| ≥ 1` places `±α` and `β` in dominance relation.
  have hord : cs.Dominates α.val β.val ∨ cs.Dominates β.val α.val ∨
      cs.Dominates (-α.val) β.val ∨ cs.Dominates β.val (-α.val) := by
    rcases le_abs.mp hge with hpos | hneg
    · obtain h1 | h2 := (cs.dominates_or_dominates_iff_one_le_geometricForm
        (cs.mem_posGeometricRoots.mp α.property).1
            (cs.mem_posGeometricRoots.mp β.property).1).mpr hpos
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have h1 : 1 ≤ M.geometricForm (-α.val) β.val := by rw [map_neg, LinearMap.neg_apply]; linarith
      obtain h2 | h3 := (cs.dominates_or_dominates_iff_one_le_geometricForm
        (cs.neg_mem_geometricRoots_iff.mpr (cs.mem_posGeometricRoots.mp α.property).1)
        (cs.mem_posGeometricRoots.mp β.property).1).mpr h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
  -- Step 2: Helper showing `β` cannot dominate the `q`-conjugate root `γ` of `α`.
  have hdom_q_imp : ∀ (γ : cs.posGeometricRoots),
      (cs.reflectionOfPosRoot γ).val = q * r * q →
      (∀ w : W, γ.val ∈ cs.rootInversions w → β.val ∈ cs.rootInversions w) → False :=
    fun γ hγ_ref himp ↦ by
      apply hsep_not_q
      rw [cs.wallSeparatesFromWall_iff_inv_conj, hq.inv,
        show q * q * q = q by rw [hq.mul_self, one_mul], ← hγ_ref,
        cs.wallSeparatesFromWall_one_iff_strictDominates]
      have hne_bg : β.val ≠ γ.val := fun h ↦
        cs.ne_conj_self_of_ne hq hne_rq (by rw [← hγ_ref, ← Subtype.ext h])
      exact ⟨(cs.dominates_iff_forall_mem_rootInversions β.property γ.property).mpr himp, hne_bg⟩
  have hqw_not : ∀ w : W, β.val ∉ cs.rootInversions (q * w) → β.val ∈ cs.rootInversions w :=
    fun w hnot ↦ by
      by_contra hnw
      have hqw := (cs.mem_leftInversions_reflectionOfPosRoot_iff w β).not.mpr hnw
      have hq_qw := (cs.mem_leftInversions_reflectionOfPosRoot_iff (q * w) β).not.mpr hnot
      rw [cs.mem_leftInversions] at hqw hq_qw
      have hlt1 : cs.length w ≤ cs.length (q * w) :=
        by_contra fun hlt ↦ hqw ⟨hq, by change cs.length (q * w) < cs.length w; omega⟩
      have hlt2 : cs.length (q * w) ≤ cs.length (q * (q * w)) :=
        by_contra fun hlt ↦ hq_qw ⟨hq, by change cs.length (q * (q * w)) < cs.length (q * w); omega⟩
      rw [← mul_assoc, hq.mul_self, one_mul] at hlt2
      exact absurd (hq.length_mul_right_ne w) (by omega)
  -- Step 3: Rule out all four dominance cases via wall separation of `1` or `q`.
  rcases hord with hdom_ab | hdom_ba | hdom_nab | hdom_bna
  · have hα_inv_q : α.val ∈ cs.rootInversions q :=
      (cs.dominates_iff_forall_mem_rootInversions α.property β.property).mp hdom_ab q
        (cs.self_mem_rootInversions β)
    have hδ_neg : cs.geometricRepresentation q α.val ∈ cs.negGeometricRoots := by
      have h := (cs.mem_rootInversions.mp hα_inv_q).2; rwa [hq.inv] at h
    let γ : cs.posGeometricRoots :=
      ⟨-cs.geometricRepresentation q α.val,
        cs.neg_mem_negGeometricRoots_iff.mp (by rwa [neg_neg])⟩
    refine hdom_q_imp γ ?_ fun w hw ↦ ?_
    · rw [cs.reflectionOfPosRoot_conj_apply (Or.inr rfl), hq.inv]
    · have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff (q * w)⁻¹).mpr
        (cs.mem_posGeometricRoots.mp α.property).1
      have hγ_neg := (cs.mem_rootInversions.mp hw).2
      have heq :
          cs.geometricRepresentation w⁻¹ γ.val = -cs.geometricRepresentation (q * w)⁻¹ α.val := by
        dsimp only [γ]; rw [map_neg, mul_inv_rev, hq.inv, map_mul, mul_apply_eq_comp]
      rw [heq, cs.neg_mem_negGeometricRoots_iff] at hγ_neg
      have hα_not : α.val ∉ cs.rootInversions (q * w) := fun hm ↦
        (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mp hγ_neg
          (cs.mem_rootInversions.mp hm).2
      exact hqw_not w fun hm ↦ hα_not
        ((cs.dominates_iff_forall_mem_rootInversions α.property β.property).mp hdom_ab (q * w) hm)
  · exact hsep_not_one ((cs.wallSeparatesFromWall_one_iff_strictDominates α β).mpr
      ⟨hdom_ba, hne_ab.symm⟩)
  · have hα_not_q : α.val ∉ cs.rootInversions q := fun hm ↦ by
      have hβ_q : cs.geometricRepresentation q⁻¹ β.val ∈ cs.negGeometricRoots :=
        (cs.mem_rootInversions.mp (cs.self_mem_rootInversions β)).2
      have h1 := hdom_nab.2.2 q⁻¹ hβ_q
      rw [map_neg, cs.neg_mem_negGeometricRoots_iff] at h1
      exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        (cs.mem_posGeometricRoots.mp h1).1).mp h1 (cs.mem_rootInversions.mp hm).2
    have hδ_pos : cs.geometricRepresentation q α.val ∈ cs.posGeometricRoots := by
      have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff q).mpr
        (cs.mem_posGeometricRoots.mp α.property).1
      rcases cs.pos_or_neg_of_mem_geometricRoots hroot with hp | hn
      · exact cs.mem_posGeometricRoots.mpr ⟨hroot, hp⟩
      · exact absurd (cs.mem_rootInversions.mpr
          ⟨α.property, by simpa [hq.inv] using cs.mem_negGeometricRoots.mpr ⟨hroot, hn⟩⟩) hα_not_q
    let γ : cs.posGeometricRoots := ⟨cs.geometricRepresentation q α.val, hδ_pos⟩
    refine hdom_q_imp γ ?_ fun w hw ↦ ?_
    · rw [cs.reflectionOfPosRoot_conj_apply (Or.inl rfl), hq.inv]
    · have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff (q * w)⁻¹).mpr
        (cs.mem_posGeometricRoots.mp α.property).1
      have hγ_neg := (cs.mem_rootInversions.mp hw).2
      have heq : cs.geometricRepresentation w⁻¹ γ.val =
          cs.geometricRepresentation (q * w)⁻¹ α.val := by
        dsimp only [γ]; rw [mul_inv_rev, hq.inv, map_mul, mul_apply_eq_comp]
      rw [heq] at hγ_neg
      exact hqw_not w fun hm ↦ by
        have h1 := hdom_nab.2.2 (q * w)⁻¹ (cs.mem_rootInversions.mp hm).2
        rw [map_neg, cs.neg_mem_negGeometricRoots_iff] at h1
        exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mp h1 hγ_neg
  · have hneg := cs.neg_mem_negGeometricRoots_iff.mpr (cs.pos_of_dominates hdom_bna β.property)
    rw [neg_neg] at hneg
    exact absurd hneg ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
      (cs.mem_posGeometricRoots.mp α.property).1).mp α.property)

/-- **Finite-Closure Characterization of Intersecting Walls**: two distinct walls `cs.wallEdges r`
and `cs.wallEdges q` (`r, q` reflections, `r ≠ q`) intersect if and only if the dihedral
reflection subgroup `Subgroup.closure {r, q}` is finite. -/
theorem wallsIntersect_iff_finite_closure {r q : W} (hr : cs.IsReflection r)
    (hq : cs.IsReflection q) (hne : r ≠ q) :
    cs.WallsIntersect r q ↔ (Subgroup.closure ({r, q} : Set W) : Set W).Finite := by
  let α : cs.posGeometricRoots := cs.reflectionOfPosRoot.symm ⟨r, hr⟩
  let β : cs.posGeometricRoots := cs.reflectionOfPosRoot.symm ⟨q, hq⟩
  have hα : (cs.reflectionOfPosRoot α).val = r := by simp [α]
  have hβ : (cs.reflectionOfPosRoot β).val = q := by simp [β]
  have hne_ab : α ≠ β := fun h ↦ hne (by rw [← hα, ← hβ, h])
  rw [← hα, ← hβ, cs.wallsIntersect_iff_abs_geometricForm_lt_one α β hne_ab]
  exact ⟨cs.abs_geometricForm_lt_one_imp_finite_closure hne_ab,
    cs.finite_closure_pair_imp_abs_geometricForm_lt_one hne_ab⟩

/-- Symmetry of wall intersection `CoxeterSystem.WallsIntersect`. -/
theorem wallsIntersect_symm {r q : W} :
    cs.WallsIntersect r q ↔ cs.WallsIntersect q r := by
  have h1 : ∀ {a b : W}, cs.WallsIntersect a b → cs.WallsIntersect b a := fun hab ↦
    (cs.wallsIntersect_iff_finite_closure hab.2.1 hab.1 hab.2.2.1.symm).mpr
      (by
        rw [Set.pair_comm]
        exact (cs.wallsIntersect_iff_finite_closure hab.1 hab.2.1 hab.2.2.1).mp hab)
  exact ⟨h1, h1⟩

/-- Concrete non-vacuity and sharpness witness on the infinite dihedral Coxeter system
`CoxeterMatrix.infiniteDihedral`: the two simple reflection walls do not intersect
(`¬ WallsIntersect`), illustrating parallel walls in hyperbolic/infinite Coxeter groups. -/
theorem not_wallsIntersect_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    ¬ cs.WallsIntersect (cs.simple 0) (cs.simple 1) := by
  intro cs hwi
  have hfin := (cs.wallsIntersect_iff_finite_closure
    (cs.isReflection_simple 0) (cs.isReflection_simple 1)
    (fun h ↦ absurd (cs.simple_injective h) (by decide))).mp hwi
  have hmem_cl : ∀ ω : List (Fin 2),
      cs.wordProd ω ∈ Subgroup.closure ({cs.simple 0, cs.simple 1} : Set _) := fun ω ↦ by
    induction ω with
    | nil => exact Subgroup.one_mem _
    | cons b ω ih =>
      rw [cs.wordProd_cons]
      refine Subgroup.mul_mem _ ?_ ih
      rcases fin2_eq b with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
  have hcl : Subgroup.closure ({cs.simple 0, cs.simple 1} : Set _) = ⊤ := by
    rw [eq_top_iff]; intro w _
    obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
    exact hmem_cl ω
  rw [hcl, Subgroup.coe_top] at hfin
  have hfinG : Finite CoxeterMatrix.infiniteDihedral.Group := Set.finite_univ_iff.mp hfin
  have : Finite ℤ := Finite.of_equiv CoxeterMatrix.infiniteDihedral.Group cs.signedLengthEquiv
  exact not_finite ℤ

/-- Concrete non-vacuity witness on the finite dihedral Coxeter system `CoxeterMatrix.I 1`
(type `A₂` / `S₃`): the two simple reflection walls intersect (`cs.WallsIntersect`). -/
theorem wallsIntersect_permThree_witness :
    let cs := (CoxeterMatrix.I 1).toCoxeterSystem
    cs.WallsIntersect (cs.simple 0) (cs.simple 1) := by
  intro cs
  refine (cs.wallsIntersect_iff_finite_closure
    (cs.isReflection_simple 0) (cs.isReflection_simple 1)
    (fun h ↦ absurd (cs.simple_injective h) (by decide))).mpr ?_
  have : Finite ((CoxeterMatrix.I 1).Group) := cs.finite_dihedral
  exact Set.toFinite _

end IntersectingWalls

end CoxeterSystem
