module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision

import PaperLib.Combinatorics.RibbonGraph.Contraction
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Dart-Level Edge Deletion, Rooted Rigidity, and Planar Bridge Splitting

This module develops the dart-level combinatorial toolkit for edge-peeling and edge-deletion
recursions on uncolored finite ribbon graphs (`PaperLib.RibbonGraph`):
two-point cycle-skipping (`skipPerm`), cyclic vertex/face enumerations and period identities
(`rot_pow_vertexDegree`, `facePerm_pow_faceDegree`, `vertexCycleEquiv`, `faceCycleEquiv`),
rooted rigidity (`IsConnected.iso_eq_of_apply_eq`), connected-component restriction and Euler
bounds (`ConnectedComponent`, `restrict`, `componentRibbonGraph`,
`eulerChar_eq_sum_componentRibbonGraph`, `eulerChar_le_two_mul_componentCount`), dart-level edge
deletion (`deleteEdge`), the exact face-permutation splice law (`facePerm_deleteEdge`),
face-merge and leaf-deletion invariance, planar bridge splitting, and `planarBouquet`/`torusBouquet`
witnesses.

## Main declarations

* `TauCeti.skipPerm`, `TauCeti.skipPerm_inv`, `TauCeti.droppedCycles`,
  `TauCeti.orbitCount_skipPerm_add_dropped`: two-point cycle-skipping permutation and orbit count.
* `PaperLib.RibbonGraph.rot_pow_vertexDegree`, `PaperLib.RibbonGraph.facePerm_pow_faceDegree`,
  `PaperLib.RibbonGraph.vertexCycleEquiv`, `PaperLib.RibbonGraph.faceCycleEquiv`:
  degree-period identities and cyclic dart enumerations.
* `PaperLib.RibbonGraph.IsConnected.iso_eq_of_apply_eq`,
  `PaperLib.RibbonGraph.IsConnected.aut_eq_refl_of_fix`: rooted rigidity for connected ribbon
    graphs.
* `PaperLib.RibbonGraph.ConnectedComponent`, `PaperLib.RibbonGraph.componentOf`,
  `PaperLib.RibbonGraph.componentCount`, `PaperLib.RibbonGraph.restrict`,
  `PaperLib.RibbonGraph.componentRibbonGraph`,
  `PaperLib.RibbonGraph.eulerChar_eq_sum_componentRibbonGraph`,
  `PaperLib.RibbonGraph.eulerChar_le_two_mul_componentCount`:
  connected-component decomposition and component Euler bound.
* `PaperLib.RibbonGraph.DeleteDart`, `PaperLib.RibbonGraph.deleteEdge`,
  `PaperLib.RibbonGraph.facePerm_deleteEdge`, `PaperLib.RibbonGraph.Iso.deleteEdge`:
  dart-level edge deletion, face-permutation splice law, and isomorphism functoriality.
* `PaperLib.RibbonGraph.IsConnected.isConnected_deleteEdge_of_faceOf_ne`,
  `PaperLib.RibbonGraph.IsConnected.eulerChar_deleteEdge_of_faceOf_ne`,
  `PaperLib.RibbonGraph.IsConnected.isPlanar_deleteEdge_iff_of_faceOf_ne`,
  `PaperLib.RibbonGraph.IsPlanar.isPlanar_deleteEdge_of_rot_eq`,
  `PaperLib.RibbonGraph.IsPlanar.componentCount_deleteEdge_of_bridge`,
  `PaperLib.RibbonGraph.IsPlanar.isPlanar_componentRibbonGraph_deleteEdge_of_bridge`:
  face-merge, leaf-deletion, and planar bridge-splitting theorems.
* `PaperLib.RibbonGraph.isPlanar_deleteEdge_planarBouquet`,
  `PaperLib.RibbonGraph.isConnected_deleteEdge_torusBouquet`,
  `PaperLib.RibbonGraph.eulerChar_deleteEdge_torusBouquet`:
  nontrivial witnesses separating planar bridge splitting from non-planar same-face deletion.

## References

* Joren Brunekreef, Luca Lionni, Johannes Thürigen, *One-matrix differential reformulation of
  two-matrix models*, arXiv:2108.00540 (2021) (source licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm

universe u

namespace TauCeti


open PaperLib
/-! ### 1. Two-point cycle-skipping permutation -/

section SkipPerm

variable {α : Type*}

/-- Forward first-return step of `σ` skipping `{a, b}` (at most `3` steps outside `{a, b}`). -/
@[expose] def skipStep [DecidableEq α] (σ : Perm α) (a b x : α) : α :=
  if σ x ≠ a ∧ σ x ≠ b then σ x
  else if σ (σ x) ≠ a ∧ σ (σ x) ≠ b then σ (σ x)
  else σ (σ (σ x))

/-- Defining equation for `TauCeti.skipStep`. -/
theorem skipStep_def [DecidableEq α] (σ : Perm α) (a b x : α) :
    skipStep σ a b x =
      if σ x ≠ a ∧ σ x ≠ b then σ x
      else if σ (σ x) ≠ a ∧ σ (σ x) ≠ b then σ (σ x)
      else σ (σ (σ x)) := (rfl)

/-- `skipStep` is symmetric in the two skipped points `a` and `b`. -/
theorem skipStep_comm [DecidableEq α] (σ : Perm α) (a b x : α) :
    skipStep σ a b x = skipStep σ b a x := by
  simp only [skipStep_def, and_comm]

/-- If `x ∉ {a, b}`, then `skipStep σ a b x ∉ {a, b}`. -/
theorem skipStep_ne [DecidableEq α] (σ : Perm α) (a b : α) {x : α} (hx : x ≠ a ∧ x ≠ b) :
    skipStep σ a b x ≠ a ∧ skipStep σ a b x ≠ b := by
  rw [skipStep_def]; split_ifs with h1 h2
  · exact h1
  · exact h2
  · have h1' : σ x = a ∨ σ x = b := by tauto
    have h2' : σ (σ x) = a ∨ σ (σ x) = b := by tauto
    have h12 : σ (σ x) ≠ σ x := fun h ↦
      h1'.elim (fun h1a ↦ hx.1 ((σ.injective h).symm.trans h1a))
        (fun h1b ↦ hx.2 ((σ.injective h).symm.trans h1b))
    have h32 : σ (σ (σ x)) ≠ σ (σ x) := fun h ↦ h12 (σ.injective h)
    have h31 : σ (σ (σ x)) ≠ σ x := fun h ↦
      h2'.elim (fun h2a ↦ hx.1 ((σ.injective h).symm.trans h2a))
        (fun h2b ↦ hx.2 ((σ.injective h).symm.trans h2b))
    exact ⟨fun h3 ↦ h1'.elim (fun h1a ↦ h31 (h3.trans h1a.symm))
        (fun h1b ↦ h32 (h3.trans (h2'.resolve_right (h1b ▸ h12)).symm)),
      fun h3 ↦ h1'.elim (fun h1a ↦ h32 (h3.trans (h2'.resolve_left (h1a ▸ h12)).symm))
        (fun h1b ↦ h31 (h3.trans h1b.symm))⟩

/-- `skipStep σ⁻¹ a b` is left inverse to `skipStep σ a b` outside `{a, b}`. -/
theorem skipStep_inv_skipStep [DecidableEq α] (σ : Perm α) (a b : α) {x : α}
    (hx : x ≠ a ∧ x ≠ b) :
    skipStep σ⁻¹ a b (skipStep σ a b x) = x := by
  have hinv (y : α) : σ⁻¹ (σ y) = y := σ.symm_apply_apply y
  have h1 : skipStep σ a b x =
      if σ x ≠ a ∧ σ x ≠ b then σ x
      else if σ (σ x) ≠ a ∧ σ (σ x) ≠ b then σ (σ x)
      else σ (σ (σ x)) := rfl
  rw [h1]; split_ifs with ha hb
  · simp [skipStep_def, hinv, hx.1, hx.2]
  · simp [skipStep_def, hinv, ha, hx.1, hx.2]
  · simp [skipStep_def, hinv, hb, ha]

/-- The **two-point cycle-skipping permutation** (first-return map) of `σ` on
`{x : α // x ≠ a ∧ x ≠ b}`, skipping `a` and `b` along cycles of `σ`. -/
@[expose] def skipPerm [DecidableEq α] (σ : Perm α) (a b : α) : Perm {x : α // x ≠ a ∧ x ≠ b} where
  toFun x := ⟨skipStep σ a b x.val, skipStep_ne σ a b x.property⟩
  invFun x := ⟨skipStep σ⁻¹ a b x.val, skipStep_ne σ⁻¹ a b x.property⟩
  left_inv x := Subtype.ext (skipStep_inv_skipStep σ a b x.property)
  right_inv x := Subtype.ext (by simpa using skipStep_inv_skipStep σ⁻¹ a b x.property)

/-- Value of `skipPerm σ a b` on a subtype element. -/
@[simp, grind =]
theorem skipPerm_apply_val [DecidableEq α] (σ : Perm α) (a b : α) (x : {x : α // x ≠ a ∧ x ≠ b}) :
    (skipPerm σ a b x).val = skipStep σ a b x.val := (rfl)

/-- Skipping `{a, b}` along `σ⁻¹` is the inverse of skipping `{a, b}` along `σ`. -/
@[simp]
theorem skipPerm_inv [DecidableEq α] (σ : Perm α) (a b : α) :
    (skipPerm σ a b)⁻¹ = skipPerm σ⁻¹ a b := by
  ext x; rfl

/-- Applying `skipPerm σ a b` stays in the same cycle of `σ`. -/
theorem skipPerm_sameCycle [DecidableEq α] (σ : Perm α) (a b : α) (x : {x : α // x ≠ a ∧ x ≠ b}) :
    σ.SameCycle x.val (skipPerm σ a b x).val := by
  rw [skipPerm_apply_val, skipStep_def]; split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp [pow_two]⟩
  · exact ⟨3, by simp [pow_succ]⟩

/-- Two elements outside `{a, b}` lie in the same cycle of `skipPerm σ a b` if and only if they lie
in the same cycle of `σ`. -/
theorem sameCycle_skipPerm_iff [DecidableEq α] [Finite α] (σ : Perm α) (a b : α)
    (x y : {x : α // x ≠ a ∧ x ≠ b}) :
    (skipPerm σ a b).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact SameCycle.refl σ x.val
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact ih.trans (skipPerm_sameCycle σ a b _)
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
      have hback := skipPerm_sameCycle σ a b ((skipPerm σ a b)⁻¹ ((skipPerm σ a b ^ (-k : ℤ)) x))
      rw [Perm.inv_def, Equiv.apply_symm_apply] at hback
      exact ih.trans hback.symm
  · intro hxy
    obtain ⟨n, -, hn⟩ :=
        hxy.exists_pos_pow_eq_of_mem_periodicPts (σ.injective.mem_periodicPts x.val)
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      cases n with
      | zero => simp only [pow_zero, Perm.one_apply] at hn; rw [Subtype.ext hn]
      | succ m =>
        have hstep : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m + 1 ∧ (σ ^ k) x.val = (skipPerm σ a b x).val := by
          rw [skipPerm_apply_val, skipStep_def]; split_ifs with h1 h2
          · exact ⟨1, by omega, by omega, by simp⟩
          · have hm1 : 1 ≤ m := by
              by_contra hm0; have : m = 0 := by omega
              subst this; rw [pow_one] at hn; exact h1 (hn ▸ y.property)
            exact ⟨2, by omega, by omega, by simp [pow_two]⟩
          · have hm2 : 2 ≤ m := by
              by_contra hm1
              rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
              · rw [pow_one] at hn; exact h1 (hn ▸ y.property)
              · rw [pow_two, Perm.mul_apply] at hn; exact h2 (hn ▸ y.property)
            exact ⟨3, by omega, by omega, by simp [pow_succ]⟩
        obtain ⟨k, hk1, hkm, hsk⟩ := hstep
        have hrem : (σ ^ (m + 1 - k)) (skipPerm σ a b x).val = y.val := by
          rw [← hsk, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm]; exact hn
        have hrec := ih (m + 1 - k) (by omega) (skipPerm σ a b x)
          ((skipPerm_sameCycle σ a b x).symm.trans hxy) hrem
        exact (SameCycle.apply_right (SameCycle.refl (skipPerm σ a b) x)).trans hrec

/-- Number of cycles of `σ` contained entirely inside `{a, b}` (for `a ≠ b`): `2` if both `a` and
`b` are fixed, `1` if one is fixed or `{a, b}` is a `2`-cycle, and `0` otherwise. -/
@[expose] def droppedCycles [DecidableEq α] (σ : Perm α) (a b : α) : ℕ :=
  if σ a = a ∧ σ b = b then 2
  else if σ a = a ∨ σ b = b ∨ (σ a = b ∧ σ b = a) then 1
  else 0

/-- Defining equation for `TauCeti.droppedCycles`. -/
theorem droppedCycles_def [DecidableEq α] (σ : Perm α) (a b : α) :
    droppedCycles σ a b =
      if σ a = a ∧ σ b = b then 2
      else if σ a = a ∨ σ b = b ∨ (σ a = b ∧ σ b = a) then 1
      else 0 := (rfl)

private theorem pair_invariant_of_two_cycle (σ : Perm α) {a b : α}
    (hsab : σ a = b) (hsba : σ b = a) {u : α} (hu : u = a ∨ u = b) (m : ℤ) :
    (σ ^ m) u = a ∨ (σ ^ m) u = b := by
  induction m using Int.induction_on with
  | zero => simpa using hu
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
    rcases ih with h | h
    · exact Or.inr (by rw [h, hsab])
    · exact Or.inl (by rw [h, hsba])
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
    have hia : σ⁻¹ a = b := by rw [Perm.inv_def, Equiv.symm_apply_eq]; exact hsba.symm
    have hib : σ⁻¹ b = a := by rw [Perm.inv_def, Equiv.symm_apply_eq]; exact hsab.symm
    rcases ih with h | h
    · exact Or.inr (by rw [h, hia])
    · exact Or.inl (by rw [h, hib])

private theorem mem_compl_skip_range_iff (σ : Perm α) {u v : α} (huv : u ≠ v) :
    (¬ ∃ x : α, x ≠ u ∧ x ≠ v ∧ σ.SameCycle x u) ↔ σ u = u ∨ (σ u = v ∧ σ v = u) := by
  classical
  constructor
  · intro hno
    by_cases hsu : σ u = u
    · exact Or.inl hsu
    · have hsv : σ u = v := by
        by_contra hnev; exact hno ⟨σ u, hsu, hnev, SameCycle.apply_left (SameCycle.refl σ u)⟩
      refine Or.inr ⟨hsv, ?_⟩
      by_contra hnevu
      exact hno ⟨σ v, hnevu, fun h ↦ huv (σ.injective (hsv.trans h.symm)),
        (SameCycle.apply_left (SameCycle.refl σ v)).trans
          (hsv ▸ SameCycle.apply_left (SameCycle.refl σ u))⟩
  · rintro (hsu | ⟨hsuv, hsvu⟩) ⟨x, hxu, hxv, hsc⟩
    · exact hxu (hsc.symm.eq_of_left hsu).symm
    · obtain ⟨k, hk⟩ := hsc.symm
      rcases pair_invariant_of_two_cycle σ hsuv hsvu (Or.inl rfl) k with h | h
      · exact hxu (hk.symm.trans h)
      · exact hxv (hk.symm.trans h)

/-- **Exact orbit-count law for two-point cycle skipping.** For `a ≠ b` in a finite type,
`orbitCount (skipPerm σ a b) + droppedCycles σ a b = orbitCount σ`. -/
theorem orbitCount_skipPerm_add_dropped [DecidableEq α] [Finite α] (σ : Perm α) {a b : α}
    (hab : a ≠ b) :
    orbitCount (skipPerm σ a b) + droppedCycles σ a b = orbitCount σ := by
  classical
  let Qsub := Quotient (SameCycle.setoid (skipPerm σ a b))
  let Qall := Quotient (SameCycle.setoid σ)
  let _ : Fintype Qsub := Fintype.ofFinite _; let _ : Fintype Qall := Fintype.ofFinite _
  let incl : Qsub → Qall :=
    Quotient.map Subtype.val fun x y h ↦ (sameCycle_skipPerm_iff σ a b x y).mp h
  have hinj : Function.Injective incl := fun q₁ q₂ h ↦
    Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦
      Quotient.sound ((sameCycle_skipPerm_iff σ a b x y).mpr (Quotient.exact h))) h
  let R : Finset Qall := Finset.univ.image incl
  have hcardR : R.card = orbitCount (skipPerm σ a b) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, orbitCount_def,
      Nat.card_eq_fintype_card]
  have hmemR (q : Qall) :
      q ∈ R ↔ ∃ x : α, x ≠ a ∧ x ≠ b ∧ Quotient.mk (SameCycle.setoid σ) x = q := by
    simp only [R, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨qs, hqs⟩ ↦ Quotient.inductionOn qs
        (fun x h ↦ ⟨x.val, x.property.1, x.property.2, h⟩) hqs,
      fun ⟨x, hxa, hxb, hx⟩ ↦ ⟨Quotient.mk (SameCycle.setoid (skipPerm σ a b)) ⟨x, hxa, hxb⟩, hx⟩⟩
  have hcompl : Rᶜ.card + R.card = orbitCount σ := by
    rw [Finset.card_compl_add_card, orbitCount_def, Nat.card_eq_fintype_card]
  suffices hdrop : Rᶜ.card = droppedCycles σ a b by omega
  let qa : Qall := Quotient.mk (SameCycle.setoid σ) a
  let qb : Qall := Quotient.mk (SameCycle.setoid σ) b
  have hsub : Rᶜ ⊆ {qa, qb} := fun q hq ↦ by
    rw [Finset.mem_compl, hmemR] at hq
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    by_cases hza : z = a
    · subst hza; simp [qa]
    · by_cases hzb : z = b
      · subst hzb; simp [qb]
      · exact absurd ⟨z, hza, hzb, rfl⟩ hq
  have ha : qa ∈ Rᶜ ↔ σ a = a ∨ (σ a = b ∧ σ b = a) := by
    rw [Finset.mem_compl, hmemR, ← mem_compl_skip_range_iff σ hab]
    exact not_congr ⟨fun ⟨x, h1, h2, h3⟩ ↦ ⟨x, h1, h2, Quotient.exact h3⟩,
      fun ⟨x, h1, h2, h3⟩ ↦ ⟨x, h1, h2, Quotient.sound h3⟩⟩
  have hb : qb ∈ Rᶜ ↔ σ b = b ∨ (σ a = b ∧ σ b = a) := by
    rw [Finset.mem_compl, hmemR, and_comm (a := σ a = b), ← mem_compl_skip_range_iff σ hab.symm]
    exact not_congr ⟨fun ⟨x, h1, h2, h3⟩ ↦ ⟨x, h2, h1, Quotient.exact h3⟩,
      fun ⟨x, h1, h2, h3⟩ ↦ ⟨x, h2, h1, Quotient.sound h3⟩⟩
  rw [droppedCycles_def]; split_ifs with hboth hone
  · have hqne : qa ≠ qb := fun h ↦ hab ((Quotient.exact h).eq_of_left hboth.1)
    have hEq : Rᶜ = {qa, qb} := Finset.Subset.antisymm hsub fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact ha.mpr (Or.inl hboth.1)
      · exact (Finset.mem_singleton.mp hq') ▸ hb.mpr (Or.inl hboth.2)
    rw [hEq, Finset.card_pair hqne]
  · rcases hone with hsa | hsb | ⟨hsab, hsba⟩
    · have hnb : qb ∉ Rᶜ := fun h ↦
        (hb.mp h).elim (fun h1 ↦ hboth ⟨hsa, h1⟩) (fun h1 ↦ hab (hsa.symm.trans h1.1))
      have hEq : Rᶜ = {qa} := Finset.ext fun q ↦
        ⟨fun hq ↦ (Finset.mem_insert.mp (hsub hq)).elim (fun h ↦ h ▸ Finset.mem_singleton_self _)
          (fun hq' ↦ absurd (Finset.mem_singleton.mp hq' ▸ hq) hnb),
         fun hq ↦ Finset.mem_singleton.mp hq ▸ ha.mpr (Or.inl hsa)⟩
      rw [hEq, Finset.card_singleton]
    · have hna : qa ∉ Rᶜ := fun h ↦
        (ha.mp h).elim (fun h1 ↦ hboth ⟨h1, hsb⟩) (fun h2 ↦ hab (h2.2.symm.trans hsb))
      have hEq : Rᶜ = {qb} := Finset.ext fun q ↦
        ⟨fun hq ↦ (Finset.mem_insert.mp (hsub hq)).elim (fun h ↦ absurd (h ▸ hq) hna) id,
         fun hq ↦ Finset.mem_singleton.mp hq ▸ hb.mpr (Or.inl hsb)⟩
      rw [hEq, Finset.card_singleton]
    · have hqeq : qa = qb := Quotient.sound ⟨1, by simpa using hsab⟩
      have hEq : Rᶜ = {qa} := Finset.ext fun q ↦
        ⟨fun hq ↦ by
          simpa only [Finset.mem_insert, Finset.mem_singleton, ← hqeq, or_self] using hsub hq,
         fun hq ↦ Finset.mem_singleton.mp hq ▸ ha.mpr (Or.inr ⟨hsab, hsba⟩)⟩
      rw [hEq, Finset.card_singleton]
  · have hEq : Rᶜ = ∅ := Finset.eq_empty_of_forall_notMem fun q hq ↦
      (Finset.mem_insert.mp (hsub hq)).elim
        (fun h ↦ (ha.mp (h ▸ hq)).elim (fun h' ↦ hone (Or.inl h'))
          (fun h' ↦ hone (Or.inr (Or.inr h'))))
        (fun hq' ↦ (hb.mp (Finset.mem_singleton.mp hq' ▸ hq)).elim
          (fun h' ↦ hone (Or.inr (Or.inl h'))) (fun h' ↦ hone (Or.inr (Or.inr h'))))
    rw [hEq, Finset.card_empty]

end SkipPerm

/-! ### 2. Vertex and Face Degree Positivity and Cyclic Enumerations on `RibbonGraph` -/

end TauCeti
namespace PaperLib.RibbonGraph
open TauCeti

section Degrees

variable (M : RibbonGraph.{u})

/-- Every vertex has degree at least `1`. -/
theorem one_le_vertexDegree (v : M.Vertex) : 1 ≤ M.vertexDegree v :=
  Nat.one_le_of_lt (M.vertexDegree_pos v)

/-- Every vertex degree is nonzero. -/
instance instNeZeroVertexDegree (v : M.Vertex) : NeZero (M.vertexDegree v) :=
  ⟨(M.vertexDegree_pos v).ne'⟩

/-- Every face has degree at least `1`. -/
theorem one_le_faceDegree (f : M.Face) : 1 ≤ M.faceDegree f :=
  Nat.one_le_of_lt (M.faceDegree_pos f)

/-- Every face degree is nonzero. -/
instance instNeZeroFaceDegree (f : M.Face) : NeZero (M.faceDegree f) :=
  ⟨(M.faceDegree_pos f).ne'⟩

/-- Iterating `M.rot` `M.vertexDegree (M.vertexOf d)` times returns `d`. -/
@[simp]
theorem rot_pow_vertexDegree (d : M.D) :
    (M.rot ^ M.vertexDegree (M.vertexOf d)) d = d := by
  rw [Perm.coe_pow, M.vertexDegree_vertexOf_eq_minimalPeriod]; exact Function.iterate_minimalPeriod

/-- Iterating `M.facePerm` `M.faceDegree (M.faceOf d)` times returns `d`. -/
@[simp]
theorem facePerm_pow_faceDegree (d : M.D) :
    (M.facePerm ^ M.faceDegree (M.faceOf d)) d = d := by
  rw [Perm.coe_pow, M.faceDegree_faceOf_eq_minimalPeriod]; exact Function.iterate_minimalPeriod

private noncomputable def fiberCycleEquiv {α ι : Type*} [Fintype α] [DecidableEq ι]
    (p : α → ι) (σ : Perm α) (x₀ : α) (deg : ℕ)
    (hp : ∀ y, p y = p x₀ ↔ σ.SameCycle y x₀) (hdeg : deg = Function.minimalPeriod σ x₀) :
    Fin deg ≃ {y : α // p y = p x₀} :=
  have hcard : Fintype.card {y : α // p y = p x₀} = deg := by
    rw [hdeg, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (hp y).trans sameCycle_comm),
      ← Set.ncard_ofPred, σ.ncard_setOf_sameCycle x₀]
  Equiv.ofBijective
    (fun i ↦ ⟨(σ ^ i.val) x₀, (hp _).mpr ((SameCycle.refl _ x₀).trans ⟨(i.val : ℤ), by simp⟩).symm⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ by
        have hval : (σ^[i.val]) x₀ = (σ^[j.val]) x₀ := by
          simpa [Perm.coe_pow] using congrArg Subtype.val hij
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
          (hdeg ▸ i.isLt) (hdeg ▸ j.isLt) hval),
       by rw [Fintype.card_fin, hcard]⟩)

/-- Cyclic enumeration of the darts around the vertex of `d₀`, sending `i` to
`(M.rot ^ i.val) d₀`. -/
noncomputable def vertexCycleEquiv (d₀ : M.D) :
    Fin (M.vertexDegree (M.vertexOf d₀)) ≃ {d : M.D // M.vertexOf d = M.vertexOf d₀} :=
  fiberCycleEquiv M.vertexOf M.rot d₀ (M.vertexDegree (M.vertexOf d₀))
    (fun _ ↦ M.vertexOf_eq_vertexOf_iff) (M.vertexDegree_vertexOf_eq_minimalPeriod d₀)

/-- Evaluation of `vertexCycleEquiv` on an index `i`. -/
@[simp, grind =]
theorem vertexCycleEquiv_apply_val (d₀ : M.D) (i : Fin (M.vertexDegree (M.vertexOf d₀))) :
    (M.vertexCycleEquiv d₀ i).val = (M.rot ^ i.val) d₀ := (rfl)

/-- Advancing the cyclic index by `1` in `vertexCycleEquiv` applies `M.rot`. -/
theorem vertexCycleEquiv_add_one (d₀ : M.D) (i : Fin (M.vertexDegree (M.vertexOf d₀))) :
    (M.vertexCycleEquiv d₀ (i + 1)).val = M.rot (M.vertexCycleEquiv d₀ i).val := by
  simp only [vertexCycleEquiv_apply_val, Perm.coe_pow]
  have h1 : (i + 1).val = (i.val + 1) % Function.minimalPeriod M.rot d₀ := by
    rw [← M.vertexDegree_vertexOf_eq_minimalPeriod, Fin.val_add, Fin.val_one']; simp
  rw [h1, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

/-- Cyclic enumeration of the darts around the face of `d₀`, sending `i` to
`(M.facePerm ^ i.val) d₀`. -/
noncomputable def faceCycleEquiv (d₀ : M.D) :
    Fin (M.faceDegree (M.faceOf d₀)) ≃ {d : M.D // M.faceOf d = M.faceOf d₀} :=
  fiberCycleEquiv M.faceOf M.facePerm d₀ (M.faceDegree (M.faceOf d₀))
    (fun _ ↦ M.faceOf_eq_faceOf_iff) (M.faceDegree_faceOf_eq_minimalPeriod d₀)

/-- Evaluation of `faceCycleEquiv` on an index `i`. -/
@[simp, grind =]
theorem faceCycleEquiv_apply_val (d₀ : M.D) (i : Fin (M.faceDegree (M.faceOf d₀))) :
    (M.faceCycleEquiv d₀ i).val = (M.facePerm ^ i.val) d₀ := (rfl)

/-- Advancing the cyclic index by `1` in `faceCycleEquiv` applies `M.facePerm`. -/
theorem faceCycleEquiv_add_one (d₀ : M.D) (i : Fin (M.faceDegree (M.faceOf d₀))) :
    (M.faceCycleEquiv d₀ (i + 1)).val = M.facePerm (M.faceCycleEquiv d₀ i).val := by
  simp only [faceCycleEquiv_apply_val, Perm.coe_pow]
  have h1 : (i + 1).val = (i.val + 1) % Function.minimalPeriod M.facePerm d₀ := by
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, Fin.val_add, Fin.val_one']; simp
  rw [h1, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

end Degrees

/-! ### 3. Rooted Automorphism Rigidity -/

section RootedRigidity

/-- **Rooted isomorphism rigidity.** Two isomorphisms out of a connected ribbon graph that agree
on a single dart are equal. -/
theorem IsConnected.iso_eq_of_apply_eq {M N : RibbonGraph.{u}} (hM : M.IsConnected)
    {f g : M.Iso N} {d₀ : M.D} (hd₀ : f.dart d₀ = g.dart d₀) : f = g := by
  have hpre : _root_.MulAction.IsPretransitive M.monodromyGroup M.D := (M.isConnected_iff.mp hM).2
  let H : Subgroup (Perm M.D) :=
    { carrier := {τ | ∀ x, f.dart x = g.dart x ↔ f.dart (τ x) = g.dart (τ x)}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h₁ h₂ x ↦ (h₂ x).trans (h₁ _)
      inv_mem' := fun {τ} h x ↦ by
        have hx := (h (τ⁻¹ x)).symm
        rwa [Perm.inv_def, Equiv.apply_symm_apply] at hx }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ x
    rcases hρ with rfl | rfl
    · rw [f.map_rot, g.map_rot, N.rot.apply_eq_iff_eq]
    · rw [f.map_edgeRev, g.map_edgeRev, N.edgeRev.apply_eq_iff_eq]
  ext d
  obtain ⟨σ, hσ⟩ := hpre.exists_smul_eq d₀ d
  have hσ' : (σ : Perm M.D) d₀ = d := hσ
  exact hσ' ▸ (hle σ.property d₀).mp hd₀

/-- **Rooted automorphism rigidity.** An automorphism of a connected ribbon graph that fixes a
single dart is the identity isomorphism. -/
theorem IsConnected.aut_eq_refl_of_fix {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {f : M.Iso M} {d₀ : M.D} (hd₀ : f.dart d₀ = d₀) : f = Iso.refl M :=
  hM.iso_eq_of_apply_eq (hd₀.trans (Iso.refl_dart_apply d₀).symm)

end RootedRigidity

/-! ### 4. Connected Components, Invariant Restriction, and Component Euler Bounds -/

section Components

variable (M : RibbonGraph.{u})

/-- The connected components of a ribbon graph are the orbits of its monodromy group on darts. -/
@[expose] def ConnectedComponent : Type u :=
  _root_.MulAction.orbitRel.Quotient M.monodromyGroup M.D

/-- Finiteness of the set of connected components of a ribbon graph. -/
noncomputable instance instFintypeConnectedComponent : Fintype M.ConnectedComponent :=
  @Fintype.ofFinite M.ConnectedComponent (Quotient.finite _)

/-- Decidable equality on the connected components of a ribbon graph. -/
noncomputable instance instDecidableEqConnectedComponent : DecidableEq M.ConnectedComponent :=
  Classical.decEq _

/-- The connected component containing a dart `d`. -/
@[expose] def componentOf (d : M.D) : M.ConnectedComponent :=
  Quotient.mk (_root_.MulAction.orbitRel M.monodromyGroup M.D) d

/-- Defining equation for `RibbonGraph.componentOf`. -/
theorem componentOf_def (d : M.D) :
    M.componentOf d = Quotient.mk (_root_.MulAction.orbitRel M.monodromyGroup M.D) d := (rfl)

/-- Every connected component is represented by at least one dart. -/
theorem componentOf_surjective : Function.Surjective M.componentOf :=
  Quotient.mk_surjective

/-- Two darts lie in the same connected component iff some monodromy element carries one to the
other. -/
theorem componentOf_eq_componentOf_iff {d d' : M.D} :
    M.componentOf d = M.componentOf d' ↔ ∃ g : M.monodromyGroup, (g : Perm M.D) d' = d :=
  Quotient.eq

/-- Applying `M.rot` preserves the connected component of a dart. -/
@[simp, grind =]
theorem componentOf_rot (d : M.D) : M.componentOf (M.rot d) = M.componentOf d :=
  M.componentOf_eq_componentOf_iff.mpr ⟨⟨M.rot, M.rot_mem_monodromyGroup⟩, rfl⟩

/-- Applying `M.edgeRev` preserves the connected component of a dart. -/
@[simp, grind =]
theorem componentOf_edgeRev (d : M.D) : M.componentOf (M.edgeRev d) = M.componentOf d :=
  M.componentOf_eq_componentOf_iff.mpr ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩, rfl⟩

/-- Applying `M.facePerm` preserves the connected component of a dart. -/
@[simp, grind =]
theorem componentOf_facePerm (d : M.D) : M.componentOf (M.facePerm d) = M.componentOf d :=
  M.componentOf_eq_componentOf_iff.mpr ⟨⟨M.facePerm, M.facePerm_mem_monodromyGroup⟩, rfl⟩

/-- The number of connected components of a ribbon graph. -/
noncomputable def componentCount : ℕ :=
  Fintype.card M.ConnectedComponent

/-- Defining equation for `RibbonGraph.componentCount`. -/
theorem componentCount_def : M.componentCount = Fintype.card M.ConnectedComponent := (rfl)

/-- A ribbon graph is connected iff it has exactly one connected component. -/
theorem isConnected_iff_componentCount_eq_one : M.IsConnected ↔ M.componentCount = 1 := by
  rw [M.isConnected_iff, M.componentCount_def, ← Nat.card_eq_fintype_card,
    Nat.card_eq_one_iff_unique]
  exact ⟨fun ⟨hD, hpre⟩ ↦ ⟨(_root_.MulAction.pretransitive_iff_subsingleton_quotient _ _).mp hpre,
      (nonempty_quotient_iff _).mpr hD⟩,
    fun ⟨hsub, hne⟩ ↦ ⟨(nonempty_quotient_iff _).mp hne,
      (_root_.MulAction.pretransitive_iff_subsingleton_quotient _ _).mpr hsub⟩⟩

/-- **Component Euler bound.** For every finite ribbon graph `M`,
`M.eulerChar ≤ 2 * M.componentCount`. -/
theorem eulerChar_le_two_mul_componentCount :
    M.eulerChar ≤ 2 * (M.componentCount : ℤ) := by
  have hE : involutionEdgeCount M.edgeRev = M.edgeCount := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching M.isPerfectMatching_edgeRev
    have h2 := M.two_mul_edgeCount; omega
  have hd : dartEulerChar M.rot M.edgeRev = M.eulerChar := by
    rw [dartEulerChar_def, M.eulerChar_def, ← M.vertexCount_eq_orbitCount, hE,
      ← M.faceCount_eq_orbitCount_mul]
  have hcard : Nat.card (_root_.MulAction.orbitRel.Quotient
      (Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D))) M.D) = M.componentCount := by
    rw [M.componentCount_def, ← Nat.card_eq_fintype_card]
    change Nat.card (_root_.MulAction.orbitRel.Quotient
        (Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D))) M.D) =
      Nat.card (_root_.MulAction.orbitRel.Quotient M.monodromyGroup M.D)
    rw [← M.monodromyGroup_def]
  rw [← hd, ← hcard]
  exact dartEulerChar_le_two_mul_orbits M.rot M.edgeRev

/-- Restricting a ribbon graph `M` to a dart predicate `P` preserved by both `M.rot` and
`M.edgeRev`. -/
@[expose] def restrict (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d) : RibbonGraph.{u} where
  D := {d : M.D // P d}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := M.rot.subtypePerm hrot
  edgeRev := M.edgeRev.subtypePerm hedge
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun d ↦ Subtype.ext (M.edgeRev_apply_apply d.val),
      fun d h ↦ M.edgeRev_ne d.val (congrArg Subtype.val h)⟩

/-- Evaluation of `rot` on `M.restrict`. -/
@[simp, grind =]
theorem restrict_rot_apply (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d)
    (d : (M.restrict P hrot hedge).D) :
    ((M.restrict P hrot hedge).rot d).val = M.rot d.val := (rfl)

/-- Evaluation of `edgeRev` on `M.restrict`. -/
@[simp, grind =]
theorem restrict_edgeRev_apply (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d)
    (d : (M.restrict P hrot hedge).D) :
    ((M.restrict P hrot hedge).edgeRev d).val = M.edgeRev d.val := (rfl)

/-- Evaluation of `facePerm` on `M.restrict`. -/
@[simp, grind =]
theorem restrict_facePerm_apply (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d)
    (d : (M.restrict P hrot hedge).D) :
    ((M.restrict P hrot hedge).facePerm d).val = M.facePerm d.val := by
  have h1 : (M.restrict P hrot hedge).facePerm d =
      (M.restrict P hrot hedge).rot⁻¹ ((M.restrict P hrot hedge).edgeRev d) := by
    rw [(M.restrict P hrot hedge).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  rw [h1, M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]; rfl

/-- The connected-component ribbon graph obtained by restricting `M` to the darts of component
`c : M.ConnectedComponent`. -/
noncomputable def componentRibbonGraph (c : M.ConnectedComponent) : RibbonGraph.{u} :=
  M.restrict (fun d ↦ M.componentOf d = c)
    (fun d ↦ by rw [M.componentOf_rot]) (fun d ↦ by rw [M.componentOf_edgeRev])

/-- Every connected component of a ribbon graph is itself a connected ribbon graph. -/
theorem isConnected_componentRibbonGraph (c : M.ConnectedComponent) :
    (M.componentRibbonGraph c).IsConnected := by
  rw [(M.componentRibbonGraph c).isConnected_iff]
  obtain ⟨d₀, hd₀⟩ := M.componentOf_surjective c
  refine ⟨⟨⟨d₀, hd₀⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp (y.property.trans x.property.symm)
  have hgmem : (g : Perm M.D) ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)) := by
    rw [← M.monodromyGroup_def]; exact g.property
  have hreach : ∀ τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)),
      ∀ (a : (M.componentRibbonGraph c).D) (ha : M.componentOf (τ a.val) = c),
      ∃ h : (M.componentRibbonGraph c).monodromyGroup,
        (h : Perm (M.componentRibbonGraph c).D) a = ⟨τ a.val, ha⟩ := by
    intro τ hτ
    refine Subgroup.closure_induction
      (fun ρ hρ a ha ↦ ?_) (fun a ha ↦ ⟨1, Subtype.ext rfl⟩)
      (fun ρ₁ ρ₂ _ h₂mem ih₁ ih₂ a ha ↦ ?_)
      (fun ρ _ ih a ha ↦ ?_) hτ
    · rcases hρ with rfl | rfl
      · exact ⟨⟨(M.componentRibbonGraph c).rot,
          (M.componentRibbonGraph c).rot_mem_monodromyGroup⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(M.componentRibbonGraph c).edgeRev,
          (M.componentRibbonGraph c).edgeRev_mem_monodromyGroup⟩, Subtype.ext rfl⟩
    · have ha₂ : M.componentOf (ρ₂ a.val) = c :=
        (M.componentOf_eq_componentOf_iff.mpr ⟨⟨ρ₂, by rwa [M.monodromyGroup_def]⟩, rfl⟩).trans
            a.property
      obtain ⟨h₂, hh₂⟩ := ih₂ a ha₂
      obtain ⟨h₁, hh₁⟩ := ih₁ ⟨ρ₂ a.val, ha₂⟩ ha
      refine ⟨h₁ * h₂, ?_⟩
      change (h₁ : Perm _) ((h₂ : Perm _) a) = ⟨ρ₁ (ρ₂ a.val), ha⟩; rw [hh₂, hh₁]
    · have ha' : M.componentOf (ρ (ρ⁻¹ a.val)) = c := by simp [a.property]
      obtain ⟨h, hh⟩ := ih ⟨ρ⁻¹ a.val, ha⟩ ha'
      refine ⟨h⁻¹, ?_⟩
      let b : (M.componentRibbonGraph c).D := ⟨ρ⁻¹ a.val, ha⟩
      have hh' : (h : Perm _) b = a := hh.trans (Subtype.ext (by simp))
      have hinv : (h : Perm _)⁻¹ ((h : Perm _) b) = b := (h : Perm _).symm_apply_apply b
      exact (congrArg (⇑(h : Perm _)⁻¹) hh'.symm).trans hinv
  obtain ⟨h, hh⟩ := hreach g.val hgmem x (by rw [hg]; exact y.property)
  exact ⟨h, hh.trans (Subtype.ext hg)⟩

private theorem subtypePerm_zpow_val {α : Type*} (σ : Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) (x : {a : α // P a}) (m : ℤ) :
    ((σ.subtypePerm hP ^ m) x).val = (σ ^ m) x.val := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply, Perm.mul_apply]
    exact congrArg σ ih
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply]
    exact congrArg (⇑σ⁻¹) ih

private theorem orbitCount_eq_sum_fiber {α ι : Type*} [Finite α] [Fintype ι]
    (σ : Perm α) (p : α → ι) (hp : ∀ x, p (σ x) = p x) :
    orbitCount σ =
      ∑ i : ι, orbitCount (σ.subtypePerm (p := fun x ↦ p x = i) fun x ↦ by rw [hp x]) := by
  classical
  let τ (i : ι) : Perm {a : α // p a = i} :=
    σ.subtypePerm (p := fun a ↦ p a = i) fun a ↦ by rw [hp a]
  have hsc (i : ι) (x y : {a : α // p a = i}) : (τ i).SameCycle x y ↔ σ.SameCycle x.val y.val :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, (subtypePerm_zpow_val σ _ x k).symm.trans (congrArg Subtype.val hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ((subtypePerm_zpow_val σ _ x k).trans hk)⟩⟩
  let _ : ∀ i : ι, Fintype (Quotient (SameCycle.setoid (τ i))) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  let φ : (Σ i : ι, Quotient (SameCycle.setoid (τ i))) → Quotient (SameCycle.setoid σ) :=
    fun ⟨_, q⟩ ↦ Quotient.map Subtype.val (fun x y h ↦ (hsc _ x y).mp h) q
  have hinj : Function.Injective φ := by
    rintro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    induction q₁ using Quotient.inductionOn with | _ x =>
    induction q₂ using Quotient.inductionOn with | _ y =>
    have hxy : σ.SameCycle x.val y.val := Quotient.exact h
    have hi : i₁ = i₂ := x.property.symm.trans ((hxy.apply_eq_of_apply_eq hp).trans y.property)
    subst hi; exact congrArg (Sigma.mk i₁) (Quotient.sound ((hsc i₁ x y).mpr hxy))
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨⟨p x, Quotient.mk _ ⟨x, rfl⟩⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [Fintype.card_sigma] at hcard
  simp only [orbitCount_def, Nat.card_eq_fintype_card]; exact hcard.symm

/-- The vertex count of `M` is the sum of vertex counts of its connected components. -/
theorem vertexCount_eq_sum_componentRibbonGraph :
    M.vertexCount = ∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).vertexCount := by
  simp_rw [vertexCount_eq_orbitCount]
  exact orbitCount_eq_sum_fiber M.rot M.componentOf M.componentOf_rot

/-- The edge count of `M` is the sum of edge counts of its connected components. -/
theorem edgeCount_eq_sum_componentRibbonGraph :
    M.edgeCount = ∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).edgeCount := by
  simp_rw [edgeCount_eq_orbitCount]
  exact orbitCount_eq_sum_fiber M.edgeRev M.componentOf M.componentOf_edgeRev

/-- The face count of `M` is the sum of face counts of its connected components. -/
theorem faceCount_eq_sum_componentRibbonGraph :
    M.faceCount = ∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).faceCount := by
  have hface (c : M.ConnectedComponent) :
      (M.componentRibbonGraph c).facePerm =
        M.facePerm.subtypePerm (p := fun d ↦ M.componentOf d = c)
          (fun d ↦ by rw [M.componentOf_facePerm]) := by
    ext d; exact Subtype.ext (M.restrict_facePerm_apply _ _ _ d)
  simp_rw [faceCount_eq_orbitCount, hface]
  exact orbitCount_eq_sum_fiber M.facePerm M.componentOf M.componentOf_facePerm

/-- **Component additivity of Euler characteristic.** The Euler characteristic of any finite
ribbon graph equals the sum of the Euler characteristics of its connected components. -/
theorem eulerChar_eq_sum_componentRibbonGraph :
    M.eulerChar = ∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).eulerChar := by
  simp_rw [eulerChar_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum]
  rw [← M.vertexCount_eq_sum_componentRibbonGraph, ← M.edgeCount_eq_sum_componentRibbonGraph,
    ← M.faceCount_eq_sum_componentRibbonGraph]

end Components

/-! ### 5. Dart-Level Edge Deletion, Face-Permutation Splice Law, and Isomorphism Functoriality -/

section EdgeDeletion

variable (M : RibbonGraph.{u})

/-- The surviving dart subtype obtained by deleting the edge `{d, M.edgeRev d}` from `M`. -/
abbrev DeleteDart (d : M.D) : Type u :=
  {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}

/-- The cardinality of `DeleteDart M d` is `Fintype.card M.D - 2`. -/
theorem card_deleteDart_add_two (d : M.D) :
    Fintype.card (M.DeleteDart d) + 2 = Fintype.card M.D := by
  have hcomp :
      Fintype.card {x : M.D // x = d ∨ x = M.edgeRev d} +
        Fintype.card {x : M.D // ¬ (x = d ∨ x = M.edgeRev d)} = Fintype.card M.D := by
    simp only [Fintype.card_subtype]
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : M.D ↦ x = d ∨ x = M.edgeRev d)
  have hpair : Fintype.card {x : M.D // x = d ∨ x = M.edgeRev d} = 2 := by
    rw [Fintype.card_of_subtype ({d, M.edgeRev d} : Finset M.D) (by simp),
      Finset.card_pair (M.edgeRev_ne d).symm]
  have hdel : Fintype.card (M.DeleteDart d) =
      Fintype.card {x : M.D // ¬ (x = d ∨ x = M.edgeRev d)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_or.symm)
  omega

/-- **Dart-level edge deletion.** Deleting the edge `{d, M.edgeRev d}` removes its two darts from
`M.D`, skips `{d, M.edgeRev d}` in the vertex rotation `M.rot` via `skipPerm`, and restricts
`M.edgeRev` to the surviving darts. -/
@[expose] def deleteEdge (d : M.D) : RibbonGraph.{u} where
  D := M.DeleteDart d
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := skipPerm M.rot d (M.edgeRev d)
  edgeRev := M.edgeRev.subtypePerm fun x ↦ by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h2 (by rw [h]), fun h ↦ h1 (by rw [h, M.edgeRev_apply_apply])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h2 (by rw [← h, M.edgeRev_apply_apply]), fun h ↦ h1 (M.edgeRev.injective h)⟩
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun x ↦ Subtype.ext (M.edgeRev_apply_apply x.val),
      fun x h ↦ M.edgeRev_ne x.val (congrArg Subtype.val h)⟩

/-- Evaluation of `rot` on `M.deleteEdge d`. -/
@[simp, grind =]
theorem deleteEdge_rot_apply (d : M.D) (x : (M.deleteEdge d).D) :
    ((M.deleteEdge d).rot x).val = skipStep M.rot d (M.edgeRev d) x.val := (rfl)

/-- Evaluation of `edgeRev` on `M.deleteEdge d`. -/
@[simp, grind =]
theorem deleteEdge_edgeRev_apply (d : M.D) (x : (M.deleteEdge d).D) :
    ((M.deleteEdge d).edgeRev x).val = M.edgeRev x.val := (rfl)

/-- Deleting an edge decreases `edgeCount` by `1`. -/
theorem edgeCount_deleteEdge_add_one (d : M.D) :
    (M.deleteEdge d).edgeCount + 1 = M.edgeCount := by
  have h1 := (M.deleteEdge d).two_mul_edgeCount
  have h2 := M.two_mul_edgeCount
  have h3 := M.card_deleteDart_add_two d
  have hD : Fintype.card (M.deleteEdge d).D = Fintype.card (M.DeleteDart d) := rfl
  omega

/-- **Exact face-permutation splice law.** Deleting the edge `{d, M.edgeRev d}` transforms the
face permutation by right-multiplying `M.facePerm` by `Equiv.swap d (M.edgeRev d)` and skipping
`{d, M.edgeRev d}`:
`(M.deleteEdge d).facePerm = skipPerm (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d)`. -/
theorem facePerm_deleteEdge (d : M.D) :
    (M.deleteEdge d).facePerm =
      skipPerm (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) := by
  ext x
  let y : {z : M.D // z ≠ d ∧ z ≠ M.edgeRev d} :=
    ⟨M.edgeRev x.val, M.deleteEdge_edgeRev_apply d x ▸ ((M.deleteEdge d).edgeRev x).property⟩
  have hfp_def : ((M.deleteEdge d).facePerm x).val =
      (skipPerm M.rot⁻¹ d (M.edgeRev d) y).val := by
    rw [(M.deleteEdge d).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
    change ((skipPerm M.rot d (M.edgeRev d))⁻¹ ((M.deleteEdge d).edgeRev x)).val = _
    rw [skipPerm_inv]; rfl
  apply Subtype.ext; rw [hfp_def, skipPerm_apply_val]
  let φs : Perm M.D := M.facePerm * Equiv.swap d (M.edgeRev d)
  have hφ (z : M.D) : M.facePerm z = M.rot⁻¹ (M.edgeRev z) := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  have h1 : φs x.val = M.rot⁻¹ (M.edgeRev x.val) := by
    simp only [φs, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.property.1 x.property.2, hφ]
  have hφd : φs d = M.rot⁻¹ d := by
    simp only [φs, Perm.mul_apply, Equiv.swap_apply_left, hφ, M.edgeRev_apply_apply]
  have hφd' : φs (M.edgeRev d) = M.rot⁻¹ (M.edgeRev d) := by
    simp only [φs, Perm.mul_apply, Equiv.swap_apply_right, hφ]
  have h2 : ¬ (M.rot⁻¹ (M.edgeRev x.val) ≠ d ∧ M.rot⁻¹ (M.edgeRev x.val) ≠ M.edgeRev d) →
      φs (M.rot⁻¹ (M.edgeRev x.val)) = M.rot⁻¹ (M.rot⁻¹ (M.edgeRev x.val)) := fun h ↦ by
    rcases (by tauto : M.rot⁻¹ (M.edgeRev x.val) = d ∨ M.rot⁻¹ (M.edgeRev x.val) = M.edgeRev d) with
      h' | h'
    · rw [h', hφd]
    · rw [h', hφd']
  change skipStep M.rot⁻¹ d (M.edgeRev d) (M.edgeRev x.val) = skipStep φs d (M.edgeRev d) x.val
  simp only [skipStep_def, h1]; split_ifs with ha hb hc hd
  · rfl
  · exact (h2 ha).symm
  · exact absurd (h2 ha ▸ hb) hc
  · exact absurd (h2 ha ▸ hd) hb
  · rw [h2 ha]
    rcases (by tauto : M.rot⁻¹ (M.rot⁻¹ (M.edgeRev x.val)) = d ∨
        M.rot⁻¹ (M.rot⁻¹ (M.edgeRev x.val)) = M.edgeRev d) with h | h
    · rw [h, hφd]
    · rw [h, hφd']

/-- **Exact vertex-count law for edge deletion.**
`(M.deleteEdge d).vertexCount + droppedCycles M.rot d (M.edgeRev d) = M.vertexCount`. -/
theorem vertexCount_deleteEdge_add_dropped (d : M.D) :
    (M.deleteEdge d).vertexCount + droppedCycles M.rot d (M.edgeRev d) = M.vertexCount := by
  rw [(M.deleteEdge d).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
  exact orbitCount_skipPerm_add_dropped M.rot (M.edgeRev_ne d).symm

/-- **Exact face-count law for edge deletion.**
`(M.deleteEdge d).faceCount + droppedCycles (M.facePerm * Equiv.swap d (M.edgeRev d)) d
(M.edgeRev d) = orbitCount (M.facePerm * Equiv.swap d (M.edgeRev d))`. -/
theorem faceCount_deleteEdge_add_dropped (d : M.D) :
    (M.deleteEdge d).faceCount +
        droppedCycles (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) =
      orbitCount (M.facePerm * Equiv.swap d (M.edgeRev d)) := by
  rw [(M.deleteEdge d).faceCount_eq_orbitCount, M.facePerm_deleteEdge]
  exact orbitCount_skipPerm_add_dropped _ (M.edgeRev_ne d).symm

/-- The dropped-cycle count of the spliced face permutation equals
`droppedCycles M.rot d (M.edgeRev d)`. -/
theorem droppedCycles_facePerm_swap_eq (d : M.D) :
    droppedCycles (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) =
      droppedCycles M.rot d (M.edgeRev d) := by
  have hφd : (M.facePerm * Equiv.swap d (M.edgeRev d)) d = M.rot⁻¹ d := by
    simp only [Perm.mul_apply, Equiv.swap_apply_left, M.facePerm_eq_rot_inv_mul_edgeRev,
      M.edgeRev_apply_apply]
  have hφd' : (M.facePerm * Equiv.swap d (M.edgeRev d)) (M.edgeRev d) = M.rot⁻¹ (M.edgeRev d) := by
    simp only [Perm.mul_apply, Equiv.swap_apply_right, M.facePerm_eq_rot_inv_mul_edgeRev]
  have hfix_d : (M.facePerm * Equiv.swap d (M.edgeRev d)) d = d ↔ M.rot d = d := by
    rw [hφd, Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  have hfix_d' : (M.facePerm * Equiv.swap d (M.edgeRev d)) (M.edgeRev d) = M.edgeRev d ↔
      M.rot (M.edgeRev d) = M.edgeRev d := by
    rw [hφd', Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  have h2cyc : ((M.facePerm * Equiv.swap d (M.edgeRev d)) d = M.edgeRev d ∧
      (M.facePerm * Equiv.swap d (M.edgeRev d)) (M.edgeRev d) = d) ↔
      (M.rot d = M.edgeRev d ∧ M.rot (M.edgeRev d) = d) := by
    rw [hφd, hφd', Perm.inv_def, Equiv.symm_apply_eq, Equiv.symm_apply_eq, eq_comm,
      eq_comm (a := M.edgeRev d), and_comm]
  simp only [droppedCycles_def, hfix_d, hfix_d', h2cyc]

/-- **Universal Euler characteristic step law (distinct faces).** Deleting an edge
`{d, M.edgeRev d}` whose two darts lie on distinct faces satisfies
`(M.deleteEdge d).eulerChar + 2 * droppedCycles M.rot d (M.edgeRev d) = M.eulerChar`. -/
theorem eulerChar_deleteEdge_add_of_faceOf_ne {d : M.D}
    (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).eulerChar + 2 * (droppedCycles M.rot d (M.edgeRev d) : ℤ) = M.eulerChar := by
  have hmerge : orbitCount (M.facePerm * Equiv.swap d (M.edgeRev d)) + 1 = M.faceCount := by
    rw [M.faceCount_eq_orbitCount, orbitCount_mul_comm]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle fun h ↦ hface (M.faceOf_eq_faceOf_iff.mpr h)
  have hV := M.vertexCount_deleteEdge_add_dropped d
  have hE := M.edgeCount_deleteEdge_add_one d
  have hF := M.faceCount_deleteEdge_add_dropped d
  rw [M.droppedCycles_facePerm_swap_eq d] at hF
  rw [(M.deleteEdge d).eulerChar_def, M.eulerChar_def]; omega

/-- **Universal Euler characteristic step law (same face).** Deleting an edge `{d, M.edgeRev d}`
whose two darts lie on the same face satisfies
`(M.deleteEdge d).eulerChar + 2 * droppedCycles M.rot d (M.edgeRev d) = M.eulerChar + 2`. -/
theorem eulerChar_deleteEdge_add_of_faceOf_eq {d : M.D}
    (hface : M.faceOf d = M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).eulerChar + 2 * (droppedCycles M.rot d (M.edgeRev d) : ℤ) =
      M.eulerChar + 2 := by
  have hsplit : orbitCount (M.facePerm * Equiv.swap d (M.edgeRev d)) = M.faceCount + 1 := by
    rw [M.faceCount_eq_orbitCount, orbitCount_mul_comm]
    exact orbitCount_swap_mul_of_sameCycle (M.edgeRev_ne d).symm (M.faceOf_eq_faceOf_iff.mp hface)
  have hV := M.vertexCount_deleteEdge_add_dropped d
  have hE := M.edgeCount_deleteEdge_add_one d
  have hF := M.faceCount_deleteEdge_add_dropped d
  rw [M.droppedCycles_facePerm_swap_eq d] at hF
  rw [(M.deleteEdge d).eulerChar_def, M.eulerChar_def]; omega

/-- If neither `d` nor `M.edgeRev d` is a leaf and `{d, M.edgeRev d}` is not a `2`-cycle of `rot`,
then `droppedCycles M.rot d (M.edgeRev d) = 0`. -/
theorem droppedCycles_eq_zero_of_not_leaf {d : M.D}
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d)
    (h2 : ¬ (M.rot d = M.edgeRev d ∧ M.rot (M.edgeRev d) = d)) :
    droppedCycles M.rot d (M.edgeRev d) = 0 := by
  rw [droppedCycles_def]; simp [hd, hd', h2]

/-- If neither `d` nor `M.edgeRev d` is a leaf and `{d, M.edgeRev d}` is not a `2`-cycle of `rot`,
then deleting `{d, M.edgeRev d}` leaves `vertexCount` unchanged. -/
theorem vertexCount_deleteEdge_of_not_leaf {d : M.D}
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d)
    (h2 : ¬ (M.rot d = M.edgeRev d ∧ M.rot (M.edgeRev d) = d)) :
    (M.deleteEdge d).vertexCount = M.vertexCount := by
  have hV := M.vertexCount_deleteEdge_add_dropped d
  rw [M.droppedCycles_eq_zero_of_not_leaf hd hd' h2] at hV; omega

/-- Deleting a single leaf edge (`M.rot d = d` and `M.rot (M.edgeRev d) ≠ M.edgeRev d`) decreases
`vertexCount` by `1` and leaves `faceCount` unchanged. -/
theorem vertexCount_and_faceCount_deleteEdge_of_leaf {d : M.D}
    (hd : M.rot d = d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (M.deleteEdge d).vertexCount + 1 = M.vertexCount ∧
      (M.deleteEdge d).faceCount = M.faceCount := by
  have hdrop : droppedCycles M.rot d (M.edgeRev d) = 1 := by rw [droppedCycles_def]; simp [hd, hd']
  have hV := M.vertexCount_deleteEdge_add_dropped d
  have hF := M.faceCount_deleteEdge_add_dropped d
  rw [M.droppedCycles_facePerm_swap_eq d, hdrop] at hF
  have hface_eq : M.faceOf d = M.faceOf (M.edgeRev d) := by
    have hstep : M.facePerm (M.edgeRev d) = d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, Equiv.symm_apply_eq]; exact hd.symm
    exact (M.faceOf_eq_faceOf_iff.mpr ⟨1, by simpa using hstep⟩).symm
  have hsplit : orbitCount (M.facePerm * Equiv.swap d (M.edgeRev d)) = M.faceCount + 1 := by
    rw [M.faceCount_eq_orbitCount, orbitCount_mul_comm]
    exact orbitCount_swap_mul_of_sameCycle (M.edgeRev_ne d).symm
      (M.faceOf_eq_faceOf_iff.mp hface_eq)
  omega

/-- Functoriality of `deleteEdge` under ribbon-graph isomorphisms: any `e : M.Iso N` restricts to
an isomorphism `(M.deleteEdge d).Iso (N.deleteEdge (e.dart d))`. -/
def Iso.deleteEdge {M N : RibbonGraph.{u}} (e : M.Iso N) (d : M.D) :
    (M.deleteEdge d).Iso (N.deleteEdge (e.dart d)) where
  dart := Equiv.subtypeEquiv e.dart fun x ↦ by
    rw [← e.map_edgeRev d]
    exact and_congr e.dart.apply_eq_iff_eq.not.symm e.dart.apply_eq_iff_eq.not.symm
  map_rot x := Subtype.ext <| by
    change e.dart (skipStep M.rot d (M.edgeRev d) x.val) =
      skipStep N.rot (e.dart d) (N.edgeRev (e.dart d)) (e.dart x.val)
    rw [← e.map_edgeRev d, skipStep_def, skipStep_def]
    have hrot (z : M.D) : N.rot (e.dart z) = e.dart (M.rot z) := (e.map_rot z).symm
    rw [hrot, hrot, hrot]; simp only [ne_eq, e.dart.apply_eq_iff_eq]; split_ifs <;> rfl
  map_edgeRev x := Subtype.ext (e.map_edgeRev x.val)

/-- Action of `Iso.deleteEdge` on darts. -/
@[simp, grind =]
theorem Iso.deleteEdge_dart_apply {M N : RibbonGraph.{u}} (e : M.Iso N) (d : M.D)
    (x : (M.deleteEdge d).D) :
    ((e.deleteEdge d).dart x).val = e.dart x.val := (rfl)

end EdgeDeletion

/-! ### 6. Connectivity, Face-Merge Deletion, Leaf Deletion, and Planar Bridge Splitting -/

section ConnectivityAndBridges

private theorem card_deleteEdge_D_pos {M : RibbonGraph.{u}} {d : M.D} (hE : 2 ≤ M.edgeCount) :
    0 < Fintype.card (M.deleteEdge d).D := by
  have h1 := M.two_mul_edgeCount
  have h2 := M.card_deleteDart_add_two d
  have hD : Fintype.card (M.deleteEdge d).D = Fintype.card (M.DeleteDart d) := rfl
  omega

private theorem componentOf_deleteEdge_eq_of_sameCycle_rot (M : RibbonGraph.{u}) (d : M.D)
    {x y : (M.deleteEdge d).D} (h : M.rot.SameCycle x.val y.val) :
    (M.deleteEdge d).componentOf x = (M.deleteEdge d).componentOf y := by
  obtain ⟨k, hk⟩ := (sameCycle_skipPerm_iff M.rot d (M.edgeRev d) x y).mpr h
  exact ((M.deleteEdge d).componentOf_eq_componentOf_iff.mpr
    ⟨⟨(M.deleteEdge d).rot ^ k, zpow_mem (M.deleteEdge d).rot_mem_monodromyGroup k⟩, hk⟩).symm

private theorem exists_rot_neighbor_componentOf_eq {M : RibbonGraph.{u}} (hM : M.IsConnected)
    (d : M.D) (y : (M.deleteEdge d).D) :
    (∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.val d ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf a) ∨
      (∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.val (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf b) := by
  let P (z : (M.deleteEdge d).D) : Prop :=
    (∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.val d ∧
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf a) ∨
      (∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.val (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf b)
  have hstep_rot (k : ℤ) (z : (M.deleteEdge d).D) :
      (∃ h : (M.rot ^ k) z.val ≠ d ∧ (M.rot ^ k) z.val ≠ M.edgeRev d,
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf ⟨(M.rot ^ k) z.val, h⟩) ∨
      P z := by
    by_cases h1 : (M.rot ^ k) z.val = d
    · exact Or.inr (Or.inl ⟨z, ⟨k, h1⟩, rfl⟩)
    · by_cases h2 : (M.rot ^ k) z.val = M.edgeRev d
      · exact Or.inr (Or.inr ⟨z, ⟨k, h2⟩, rfl⟩)
      · exact Or.inl ⟨⟨h1, h2⟩, componentOf_deleteEdge_eq_of_sameCycle_rot M d ⟨k, rfl⟩⟩
  let Q (τ : Perm M.D) : Prop :=
    ∀ z : (M.deleteEdge d).D,
      (∃ h : τ z.val ≠ d ∧ τ z.val ≠ M.edgeRev d,
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf ⟨τ z.val, h⟩) ∨ P z
  have hQ_one : Q 1 := fun z ↦ Or.inl ⟨z.property, rfl⟩
  have hQ_mul : ∀ {τ₁ τ₂}, Q τ₁ → Q τ₂ → Q (τ₁ * τ₂) := fun {τ₁ τ₂} h₁ h₂ z ↦ by
    rcases h₂ z with ⟨h₂z, hcomp₂⟩ | hPz
    · rcases h₁ ⟨τ₂ z.val, h₂z⟩ with ⟨h₁z, hcomp₁⟩ | hP₂
      · exact Or.inl ⟨h₁z, hcomp₂.trans hcomp₁⟩
      · exact Or.inr (hP₂.elim (fun ⟨a, ha, h⟩ ↦ Or.inl ⟨a, ha, hcomp₂.trans h⟩)
          (fun ⟨b, hb, h⟩ ↦ Or.inr ⟨b, hb, hcomp₂.trans h⟩))
    · exact Or.inr hPz
  let H : Subgroup (Perm M.D) :=
    { carrier := {τ | Q τ ∧ Q τ⁻¹}
      one_mem' := ⟨hQ_one, by simpa using hQ_one⟩
      mul_mem' := fun ⟨h1, h1i⟩ ⟨h2, h2i⟩ ↦
        ⟨hQ_mul h1 h2, by rw [mul_inv_rev]; exact hQ_mul h2i h1i⟩
      inv_mem' := fun ⟨h, hi⟩ ↦ ⟨hi, by simpa using h⟩ }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ; rcases hρ with rfl | rfl
    · exact ⟨by simpa only [zpow_one] using hstep_rot 1,
        by simpa only [zpow_neg_one] using hstep_rot (-1)⟩
    · have hse : Q M.edgeRev := fun z ↦
        Or.inl ⟨((M.deleteEdge d).edgeRev z).property,
            ((M.deleteEdge d).componentOf_edgeRev z).symm⟩
      exact ⟨hse, by rw [M.edgeRev_inv]; exact hse⟩
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq y.val d
  exact ((hle g.property).1 y).elim (fun ⟨hgd, _⟩ ↦ absurd hg hgd.1) id

/-- Deleting an edge from a connected ribbon graph leaves at most `2` connected components. -/
theorem IsConnected.componentCount_deleteEdge_le_two {M : RibbonGraph.{u}} (hM : M.IsConnected)
    (d : M.D) : (M.deleteEdge d).componentCount ≤ 2 := by
  classical
  let pick (w : M.D) : Finset (M.deleteEdge d).ConnectedComponent :=
    if h : ∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.val w then
      {(M.deleteEdge d).componentOf h.choose}
    else ∅
  have hmem (w : M.D) (a : (M.deleteEdge d).D) (ha : M.rot.SameCycle a.val w) :
      (M.deleteEdge d).componentOf a ∈ pick w := by
    have hex : ∃ a' : (M.deleteEdge d).D, M.rot.SameCycle a'.val w := ⟨a, ha⟩
    have hEq : pick w = {(M.deleteEdge d).componentOf hex.choose} := by
      dsimp only [pick]; split_ifs; rfl
    rw [hEq, Finset.mem_singleton]
    exact componentOf_deleteEdge_eq_of_sameCycle_rot M d (ha.trans hex.choose_spec.symm)
  have hcov : (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent) ⊆
      pick d ∪ pick (M.edgeRev d) := fun c _ ↦ by
    obtain ⟨y, rfl⟩ := (M.deleteEdge d).componentOf_surjective c
    rw [Finset.mem_union]
    exact (exists_rot_neighbor_componentOf_eq hM d y).elim
      (fun ⟨a, ha, hya⟩ ↦ Or.inl (hya ▸ hmem d a ha))
      (fun ⟨b, hb, hyb⟩ ↦ Or.inr (hyb ▸ hmem (M.edgeRev d) b hb))
  have hcard_pick (w : M.D) : (pick w).card ≤ 1 := by dsimp only [pick]; split_ifs <;> simp
  rw [(M.deleteEdge d).componentCount_def, ← Finset.card_univ]
  exact (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hcard_pick d) (hcard_pick (M.edgeRev d))))

/-- Deleting a leaf edge (`M.rot d = d`) from a connected ribbon graph with at least `2` edges
leaves a connected ribbon graph. -/
theorem IsConnected.isConnected_deleteEdge_of_rot_eq {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hd : M.rot d = d) :
    (M.deleteEdge d).IsConnected := by
  obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (card_deleteEdge_D_pos (d := d) hE)
  have hall_b (y : (M.deleteEdge d).D) :
      ∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.val (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf b := by
    rcases exists_rot_neighbor_componentOf_eq hM d y with ⟨a, ha, _⟩ | hb
    · exact absurd (ha.symm.eq_of_left hd).symm a.property.1
    · exact hb
  obtain ⟨b₀, _, _⟩ := hall_b y₀
  rw [(M.deleteEdge d).isConnected_iff_componentCount_eq_one,
    (M.deleteEdge d).componentCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨(M.deleteEdge d).componentOf b₀⟩⟩
  obtain ⟨y₁, rfl⟩ := (M.deleteEdge d).componentOf_surjective c₁
  obtain ⟨y₂, rfl⟩ := (M.deleteEdge d).componentOf_surjective c₂
  obtain ⟨b₁, hb₁, h1⟩ := hall_b y₁
  obtain ⟨b₂, hb₂, h2⟩ := hall_b y₂
  exact h1.trans ((componentOf_deleteEdge_eq_of_sameCycle_rot M d
    (hb₁.trans hb₂.symm)).trans h2.symm)

/-- **Face-merging edge deletion preserves connectedness.** If `M` is connected with at least `2`
edges and `d` and `M.edgeRev d` lie on distinct faces, then `M.deleteEdge d` is connected. -/
theorem IsConnected.isConnected_deleteEdge_of_faceOf_ne {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).IsConnected := by
  obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (card_deleteEdge_D_pos (d := d) hE)
  have hnd : M.rot d ≠ d := fun hd ↦ by
    have hstep : M.facePerm (M.edgeRev d) = d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, Equiv.symm_apply_eq]; exact hd.symm
    exact hface (M.faceOf_eq_faceOf_iff.mpr ⟨1, by simpa using hstep⟩).symm
  have hnd' : M.rot (M.edgeRev d) ≠ M.edgeRev d := fun hd' ↦ by
    have hstep : M.facePerm d = M.edgeRev d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq]
      exact hd'.symm
    exact hface (M.faceOf_eq_faceOf_iff.mpr ⟨1, by simpa using hstep⟩)
  by_cases hsameV : M.rot.SameCycle d (M.edgeRev d)
  · rw [(M.deleteEdge d).isConnected_iff_componentCount_eq_one,
      (M.deleteEdge d).componentCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨(M.deleteEdge d).componentOf y₀⟩⟩
    obtain ⟨y₁, rfl⟩ := (M.deleteEdge d).componentOf_surjective c₁
    obtain ⟨y₂, rfl⟩ := (M.deleteEdge d).componentOf_surjective c₂
    have hto_d (y : (M.deleteEdge d).D) :
        ∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.val d ∧
          (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf a := by
      rcases exists_rot_neighbor_componentOf_eq hM d y with ha | ⟨b, hb, hyb⟩
      · exact ha
      · exact ⟨b, hb.trans hsameV.symm, hyb⟩
    obtain ⟨a₁, ha₁, h1⟩ := hto_d y₁; obtain ⟨a₂, ha₂, h2⟩ := hto_d y₂
    exact h1.trans
      ((componentOf_deleteEdge_eq_of_sameCycle_rot M d (ha₁.trans ha₂.symm)).trans h2.symm)
  · have ha_ne : M.rot⁻¹ d ≠ d ∧ M.rot⁻¹ d ≠ M.edgeRev d :=
      ⟨fun h ↦ hnd (by rw [Perm.inv_def, Equiv.symm_apply_eq] at h; exact h.symm),
       fun h ↦ hsameV ⟨-1, by simpa using h⟩⟩
    have hb_ne : M.rot⁻¹ (M.edgeRev d) ≠ d ∧ M.rot⁻¹ (M.edgeRev d) ≠ M.edgeRev d :=
      ⟨fun h ↦ hsameV ⟨1, by rw [Perm.inv_def, Equiv.symm_apply_eq] at h; simpa using h.symm⟩,
       fun h ↦ hnd' (by rw [Perm.inv_def, Equiv.symm_apply_eq] at h; exact h.symm)⟩
    let a : (M.deleteEdge d).D := ⟨M.rot⁻¹ d, ha_ne⟩
    let b : (M.deleteEdge d).D := ⟨M.rot⁻¹ (M.edgeRev d), hb_ne⟩
    by_contra hnotconn
    have hab_ne : (M.deleteEdge d).componentOf a ≠ (M.deleteEdge d).componentOf b := fun hab ↦ by
      apply hnotconn
      rw [(M.deleteEdge d).isConnected_iff_componentCount_eq_one,
        (M.deleteEdge d).componentCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨(M.deleteEdge d).componentOf a⟩⟩
      have hto_a (y : (M.deleteEdge d).D) :
          (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf a := by
        rcases exists_rot_neighbor_componentOf_eq hM d y with ⟨a', ha', hya⟩ | ⟨b', hb', hyb⟩
        · exact hya.trans (componentOf_deleteEdge_eq_of_sameCycle_rot M d (ha'.trans ⟨-1, rfl⟩))
        · exact hyb.trans ((componentOf_deleteEdge_eq_of_sameCycle_rot M d
            (hb'.trans ⟨-1, rfl⟩)).trans hab.symm)
      obtain ⟨y₁, rfl⟩ := (M.deleteEdge d).componentOf_surjective c₁
      obtain ⟨y₂, rfl⟩ := (M.deleteEdge d).componentOf_surjective c₂
      exact (hto_a y₁).trans (hto_a y₂).symm
    have hfb : M.facePerm d = b.val := by rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
    have hstep_face (x : (M.deleteEdge d).D)
        (hx : M.facePerm x.val ≠ d ∧ M.facePerm x.val ≠ M.edgeRev d) :
        (M.deleteEdge d).componentOf ⟨M.facePerm x.val, hx⟩ = (M.deleteEdge d).componentOf x := by
      have hfp : ((M.deleteEdge d).facePerm x).val = M.facePerm x.val := by
        have h1 : ((M.deleteEdge d).facePerm x).val =
            skipStep (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) x.val :=
          congrArg (fun σ : Perm (M.DeleteDart d) ↦ (σ x).val) (M.facePerm_deleteEdge d)
        have h2 : (M.facePerm * Equiv.swap d (M.edgeRev d)) x.val = M.facePerm x.val := by
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.property.1 x.property.2]
        rw [h1, skipStep_def]; simp [h2, hx.1, hx.2]
      rw [show (⟨M.facePerm x.val, hx⟩ : (M.deleteEdge d).D) = (M.deleteEdge d).facePerm x from
        Subtype.ext hfp.symm]
      exact (M.deleteEdge d).componentOf_facePerm x
    have hpred_comp (x : (M.deleteEdge d).D) (hxd : M.facePerm x.val = d) :
        (M.deleteEdge d).componentOf x = (M.deleteEdge d).componentOf a := by
      have hxval : x.val = M.edgeRev (M.rot d) := by
        have h1 := congrArg (⇑M.facePerm⁻¹) hxd
        rwa [Perm.inv_def, Equiv.symm_apply_apply, ← Perm.inv_def, M.facePerm_def, inv_inv,
          Perm.mul_apply] at h1
      let r : (M.deleteEdge d).D := ⟨M.rot d, hnd, fun h ↦ hsameV ⟨1, by simpa using h⟩⟩
      rw [show x = (M.deleteEdge d).edgeRev r from Subtype.ext hxval,
        (M.deleteEdge d).componentOf_edgeRev]
      exact componentOf_deleteEdge_eq_of_sameCycle_rot M d
        ((SameCycle.apply_left (SameCycle.refl M.rot d)).trans ⟨-1, rfl⟩)
    obtain ⟨n, hnpos, hn⟩ := (SameCycle.refl M.facePerm d).exists_pos_pow_eq_of_mem_periodicPts
      (M.facePerm.injective.mem_periodicPts d)
    have hret : (M.facePerm ^ (n - 1)) b.val = d := by
      rw [← hfb, ← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hnpos]; exact hn
    have himp : ∀ m : ℕ, (M.facePerm ^ m) b.val = d → False := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        have hstay : ∀ j < m,
            ∃ hj : (M.facePerm ^ j) b.val ≠ d ∧ (M.facePerm ^ j) b.val ≠ M.edgeRev d,
              (M.deleteEdge d).componentOf ⟨(M.facePerm ^ j) b.val, hj⟩ =
                (M.deleteEdge d).componentOf b := fun j hj ↦ by
          induction j with
          | zero => exact ⟨b.property, rfl⟩
          | succ r ihr =>
            obtain ⟨hr, hcomp_r⟩ := ihr (by omega)
            have hne_d : (M.facePerm ^ (r + 1)) b.val ≠ d := fun h ↦ ih (r + 1) hj h
            have hne_d' : (M.facePerm ^ (r + 1)) b.val ≠ M.edgeRev d := fun h ↦ by
              exact hface (M.faceOf_eq_faceOf_iff.mpr ⟨((r + 2 : ℕ) : ℤ), by
                rw [zpow_natCast, pow_succ, Perm.mul_apply, hfb]
                simpa [pow_succ, Perm.mul_apply] using h⟩)
            refine ⟨⟨hne_d, hne_d'⟩, ?_⟩
            have hstep' : (M.facePerm ^ (r + 1)) b.val = M.facePerm ((M.facePerm ^ r) b.val) := by
              rw [pow_succ', Perm.mul_apply]
            have hcomp_eq' := hstep_face ⟨(M.facePerm ^ r) b.val, hr⟩ (hstep' ▸ ⟨hne_d, hne_d'⟩)
            have hsub' : (⟨(M.facePerm ^ (r + 1)) b.val, ⟨hne_d, hne_d'⟩⟩ : (M.deleteEdge d).D) =
                ⟨M.facePerm (⟨(M.facePerm ^ r) b.val, hr⟩ : (M.deleteEdge d).D).val,
                  hstep' ▸ ⟨hne_d, hne_d'⟩⟩ := Subtype.ext hstep'
            rw [hsub', hcomp_eq', hcomp_r]
        cases m with
        | zero => exact b.property.1 (by simpa using hm)
        | succ r =>
          obtain ⟨hr, hcomp_r⟩ := hstay r (Nat.lt_succ_self r)
          have hfr : M.facePerm ((M.facePerm ^ r) b.val) = d := by
            simpa [pow_succ', Perm.mul_apply] using hm
          exact hab_ne ((hpred_comp ⟨(M.facePerm ^ r) b.val, hr⟩ hfr).symm.trans hcomp_r)
    exact himp (n - 1) hret

private theorem not_rot_stabilize_edge {M : RibbonGraph.{u}} (hM : M.IsConnected)
    (d : M.D) (hE : 2 ≤ M.edgeCount)
    (hstab : ∀ z, (z = d ∨ z = M.edgeRev d) ↔ (M.rot z = d ∨ M.rot z = M.edgeRev d)) : False := by
  obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (card_deleteEdge_D_pos (d := d) hE)
  let H : Subgroup (Perm M.D) :=
    { carrier := {σ | ∀ z, (z = d ∨ z = M.edgeRev d) ↔ (σ z = d ∨ σ z = M.edgeRev d)}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h₁ h₂ z ↦ (h₂ z).trans (h₁ _)
      inv_mem' := fun {σ} h z ↦ by
        have hz := (h (σ⁻¹ z)).symm; rwa [Perm.inv_def, Equiv.apply_symm_apply] at hz }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ z; rcases hρ with rfl | rfl
    · exact hstab z
    · exact ⟨fun hz ↦ hz.elim (fun h ↦ Or.inr (by rw [h]))
          (fun h ↦ Or.inl (by rw [h, M.edgeRev_apply_apply])),
        fun hz ↦ hz.elim
          (fun h ↦ Or.inr (M.edgeRev.injective (h.trans (M.edgeRev_apply_apply d).symm)))
          (fun h ↦ Or.inl (M.edgeRev.injective h))⟩
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq d y₀.val
  exact ((hle g.property d).mp (Or.inl rfl)).elim (fun h ↦ y₀.property.1 (hg.symm.trans h))
    (fun h ↦ y₀.property.2 (hg.symm.trans h))

/-- In a connected ribbon graph with at least `2` edges, if neither `d` nor `M.edgeRev d` is a
leaf then `droppedCycles M.rot d (M.edgeRev d) = 0`. -/
theorem IsConnected.droppedCycles_eq_zero_of_not_leaf {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hd : M.rot d ≠ d)
    (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    droppedCycles M.rot d (M.edgeRev d) = 0 :=
  M.droppedCycles_eq_zero_of_not_leaf hd hd' fun ⟨h1, h2⟩ ↦
    not_rot_stabilize_edge hM d hE fun _ ↦
      ⟨fun hz ↦ hz.elim (fun h ↦ Or.inr (h ▸ h1)) (fun h ↦ Or.inl (h ▸ h2)),
       fun hz ↦ hz.elim (fun h ↦ Or.inr (M.rot.injective (h.trans h2.symm)))
         (fun h ↦ Or.inl (M.rot.injective (h.trans h1.symm)))⟩

/-- In a connected ribbon graph with at least `2` edges, an edge with distinct incident faces has
`droppedCycles M.rot d (M.edgeRev d) = 0`. -/
theorem IsConnected.droppedCycles_eq_zero_of_faceOf_ne {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    droppedCycles M.rot d (M.edgeRev d) = 0 :=
  hM.droppedCycles_eq_zero_of_not_leaf hE
    (fun hd ↦ hface (M.faceOf_eq_faceOf_iff.mpr ⟨1, by
      rw [zpow_one, M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, Equiv.symm_apply_eq]; exact hd.symm⟩).symm)
    (fun hd' ↦ hface (M.faceOf_eq_faceOf_iff.mpr ⟨1, by
      rw [zpow_one, M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
        Equiv.symm_apply_eq]; exact hd'.symm⟩))

/-- **Face-merging edge deletion preserves Euler characteristic** (for connected `M` with `≥ 2`
edges). -/
theorem IsConnected.eulerChar_deleteEdge_of_faceOf_ne {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).eulerChar = M.eulerChar := by
  have h := M.eulerChar_deleteEdge_add_of_faceOf_ne hface
  rw [hM.droppedCycles_eq_zero_of_faceOf_ne hE hface] at h; omega

/-- **Face-merging edge deletion preserves genus** (for connected `M` with `≥ 2` edges). -/
theorem IsConnected.genus_deleteEdge_of_faceOf_ne {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).genus = M.genus := by
  rw [(M.deleteEdge d).genus_def, M.genus_def, hM.eulerChar_deleteEdge_of_faceOf_ne hE hface]

/-- **Face-merging edge deletion preserves planarity** (for connected `M` with `≥ 2` edges). -/
theorem IsConnected.isPlanar_deleteEdge_iff_of_faceOf_ne {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).IsPlanar ↔ M.IsPlanar := by
  have hconn := hM.isConnected_deleteEdge_of_faceOf_ne hE hface
  rw [(M.deleteEdge d).isPlanar_iff_eulerChar_eq_two, M.isPlanar_iff_eulerChar_eq_two,
    hM.eulerChar_deleteEdge_of_faceOf_ne hE hface]
  exact ⟨fun h ↦ ⟨hM, h.2⟩, fun h ↦ ⟨hconn, h.2⟩⟩

/-- **Leaf deletion preserves planarity.** Deleting a leaf edge (`M.rot d = d`) from a planar
ribbon graph with at least `2` edges leaves a planar ribbon graph. -/
theorem IsPlanar.isPlanar_deleteEdge_of_rot_eq {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hd : M.rot d = d) :
    (M.deleteEdge d).IsPlanar := by
  obtain ⟨hconn, hχ⟩ := M.isPlanar_iff_eulerChar_eq_two.mp hM
  have hconn' := hconn.isConnected_deleteEdge_of_rot_eq hE hd
  have hnd' : M.rot (M.edgeRev d) ≠ M.edgeRev d := fun hd' ↦
    not_rot_stabilize_edge hconn d hE fun z ↦
      ⟨fun hz ↦ hz.elim (fun h ↦ Or.inl (h ▸ hd)) (fun h ↦ Or.inr (h ▸ hd')),
       fun hz ↦ hz.elim (fun h ↦ Or.inl (M.rot.injective (h.trans hd.symm)))
         (fun h ↦ Or.inr (M.rot.injective (h.trans hd'.symm)))⟩
  have ⟨hV, hF⟩ := M.vertexCount_and_faceCount_deleteEdge_of_leaf hd hnd'
  have hEd := M.edgeCount_deleteEdge_add_one d
  rw [(M.deleteEdge d).isPlanar_iff_eulerChar_eq_two]
  refine ⟨hconn', ?_⟩
  rw [(M.deleteEdge d).eulerChar_def]; rw [M.eulerChar_def] at hχ; omega

/-- **Planar non-leaf bridge Euler characteristic.** Deleting a non-leaf same-face edge from a
planar ribbon graph with at least `2` edges gives Euler characteristic `4`. -/
theorem IsPlanar.eulerChar_deleteEdge_of_bridge {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d = M.faceOf (M.edgeRev d))
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (M.deleteEdge d).eulerChar = 4 := by
  obtain ⟨hconn, hχ⟩ := M.isPlanar_iff_eulerChar_eq_two.mp hM
  have h := M.eulerChar_deleteEdge_add_of_faceOf_eq hface
  rw [hconn.droppedCycles_eq_zero_of_not_leaf hE hd hd', hχ] at h; omega

/-- **Planar bridge splitting (component count).** Deleting a non-leaf same-face edge from a
planar ribbon graph with at least `2` edges splits it into **exactly `2` connected components**. -/
theorem IsPlanar.componentCount_deleteEdge_of_bridge {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    {d : M.D} (hE : 2 ≤ M.edgeCount) (hface : M.faceOf d = M.faceOf (M.edgeRev d))
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (M.deleteEdge d).componentCount = 2 := by
  have hle := (M.isPlanar_iff.mp hM).1.componentCount_deleteEdge_le_two d
  have hχ := hM.eulerChar_deleteEdge_of_bridge hE hface hd hd'
  have hbound := (M.deleteEdge d).eulerChar_le_two_mul_componentCount
  omega

/-- **Planar bridge splitting (both components are planar).** When a non-leaf same-face edge is
deleted from a planar ribbon graph with at least `2` edges, every connected component of
`M.deleteEdge d` is itself a planar ribbon graph. -/
theorem IsPlanar.isPlanar_componentRibbonGraph_deleteEdge_of_bridge {M : RibbonGraph.{u}}
    (hM : M.IsPlanar) {d : M.D} (hE : 2 ≤ M.edgeCount)
    (hface : M.faceOf d = M.faceOf (M.edgeRev d))
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d)
    (c : (M.deleteEdge d).ConnectedComponent) :
    ((M.deleteEdge d).componentRibbonGraph c).IsPlanar := by
  have hχ4 := hM.eulerChar_deleteEdge_of_bridge hE hface hd hd'
  have hcc2 := hM.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hsum := (M.deleteEdge d).eulerChar_eq_sum_componentRibbonGraph
  have hle_each (c' : (M.deleteEdge d).ConnectedComponent) :
      ((M.deleteEdge d).componentRibbonGraph c').eulerChar ≤ 2 :=
    ((M.deleteEdge d).isConnected_componentRibbonGraph c').eulerChar_le_two
  have hsum_le : ∑ c' ∈ (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent).erase c,
      ((M.deleteEdge d).componentRibbonGraph c').eulerChar ≤
      ∑ _c' ∈ (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent).erase c, (2 : ℤ) :=
    Finset.sum_le_sum fun c' _ ↦ hle_each c'
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent)
    (fun c' ↦ ((M.deleteEdge d).componentRibbonGraph c').eulerChar) (Finset.mem_univ c)
  have hcard_erase :
      ((Finset.univ : Finset (M.deleteEdge d).ConnectedComponent).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      ← (M.deleteEdge d).componentCount_def, hcc2]
  rw [Finset.sum_const, hcard_erase, one_smul] at hsum_le
  have hc_le := hle_each c
  have hc_eq : ((M.deleteEdge d).componentRibbonGraph c).eulerChar = 2 := by omega
  exact ((M.deleteEdge d).componentRibbonGraph c).isPlanar_iff_eulerChar_eq_two.mpr
    ⟨(M.deleteEdge d).isConnected_componentRibbonGraph c, hc_eq⟩

end ConnectivityAndBridges

/-! ### 7. Nontrivial Witnesses: Planar Bouquet vs. Torus Bouquet Edge Deletion -/

section Witnesses

/-- In `planarBouquet`, darts `0` and `planarBouquet.edgeRev 0 = 3` lie on distinct faces. -/
theorem faceOf_zero_ne_edgeRev_planarBouquet :
    planarBouquet.faceOf (0 : Fin 4) ≠
      planarBouquet.faceOf (planarBouquet.edgeRev (0 : Fin 4)) := fun h ↦ by
  let α : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  exact (by decide : ¬ (α * finRotate 4)⁻¹.SameCycle 0 (α 0))
    (planarBouquet.faceOf_eq_faceOf_iff.mp h)

/-- Deleting edge `0` from `planarBouquet` preserves planarity (and connectedness), witnessing
face-merging edge deletion on a nontrivial `[Nontrivial]` planar ribbon graph. -/
theorem isPlanar_deleteEdge_planarBouquet :
    (planarBouquet.deleteEdge (0 : Fin 4)).IsPlanar :=
  (isConnected_planarBouquet.isPlanar_deleteEdge_iff_of_faceOf_ne
    (by rw [edgeCount_planarBouquet]) faceOf_zero_ne_edgeRev_planarBouquet).mpr
    isPlanar_planarBouquet

/-- In `torusBouquet`, darts `0` and `torusBouquet.edgeRev 0 = 2` lie on the same face (its unique
face). -/
theorem faceOf_zero_eq_edgeRev_torusBouquet :
    torusBouquet.faceOf (0 : Fin 4) =
      torusBouquet.faceOf (torusBouquet.edgeRev (0 : Fin 4)) := by
  let α : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  exact torusBouquet.faceOf_eq_faceOf_iff.mpr (by decide : (α * finRotate 4)⁻¹.SameCycle 0 (α 0))

/-- Deleting the non-leaf same-face edge `0` from the non-planar `torusBouquet` raises Euler
characteristic from `0` to `2` (a single spherical loop). -/
theorem eulerChar_deleteEdge_torusBouquet :
    (torusBouquet.deleteEdge (0 : Fin 4)).eulerChar = 2 := by
  have h := torusBouquet.eulerChar_deleteEdge_add_of_faceOf_eq faceOf_zero_eq_edgeRev_torusBouquet
  let α : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hdrop :
      droppedCycles torusBouquet.rot (0 : Fin 4) (torusBouquet.edgeRev (0 : Fin 4)) = 0 :=
    isConnected_torusBouquet.droppedCycles_eq_zero_of_not_leaf (by rw [edgeCount_torusBouquet])
      (by change finRotate 4 (0 : Fin 4) ≠ 0; decide)
      (by change finRotate 4 (α 0) ≠ α 0; decide)
  rw [hdrop, eulerChar_torusBouquet] at h; omega

/-- Deleting the non-leaf same-face edge `0` from `torusBouquet` leaves a **connected** (and in
fact planar) ribbon graph, witnessing that the planarity hypothesis in planar bridge splitting
(`IsPlanar.componentCount_deleteEdge_of_bridge`) is sharp and cannot be dropped. -/
theorem isConnected_deleteEdge_torusBouquet :
    (torusBouquet.deleteEdge (0 : Fin 4)).IsConnected := by
  rw [(torusBouquet.deleteEdge (0 : Fin 4)).isConnected_iff]
  let α : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let d1 : (torusBouquet.deleteEdge (0 : Fin 4)).D :=
    ⟨(1 : Fin 4), by change (1 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ α 0; decide⟩
  let d3 : (torusBouquet.deleteEdge (0 : Fin 4)).D :=
    ⟨(3 : Fin 4), by change (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ α 0; decide⟩
  refine ⟨⟨d1⟩, ⟨fun x y ↦ ?_⟩⟩
  have hcases : ∀ z : (torusBouquet.deleteEdge (0 : Fin 4)).D, z = d1 ∨ z = d3 := by
    intro ⟨zval, hz1, hz2⟩
    have hz2' : zval ≠ (2 : Fin 4) := by
      rwa [show torusBouquet.edgeRev (0 : Fin 4) = (2 : Fin 4) from
        by change α 0 = 2; decide] at hz2
    fin_cases zval
    · exact absurd rfl hz1
    · exact Or.inl (Subtype.ext rfl)
    · exact absurd rfl hz2'
    · exact Or.inr (Subtype.ext rfl)
  rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨⟨(torusBouquet.deleteEdge (0 : Fin 4)).edgeRev,
      (torusBouquet.deleteEdge (0 : Fin 4)).edgeRev_mem_monodromyGroup⟩,
      Subtype.ext (by change α 1 = 3; decide)⟩
  · exact ⟨⟨(torusBouquet.deleteEdge (0 : Fin 4)).edgeRev,
      (torusBouquet.deleteEdge (0 : Fin 4)).edgeRev_mem_monodromyGroup⟩,
      Subtype.ext (by change α 3 = 1; decide)⟩
  · exact ⟨1, rfl⟩

/-- Deleting edge `0` from `torusBouquet` produces a planar ribbon graph (`componentCount = 1`,
not `2`). -/
theorem isPlanar_deleteEdge_torusBouquet :
    (torusBouquet.deleteEdge (0 : Fin 4)).IsPlanar :=
  (torusBouquet.deleteEdge (0 : Fin 4)).isPlanar_iff_eulerChar_eq_two.mpr
    ⟨isConnected_deleteEdge_torusBouquet, eulerChar_deleteEdge_torusBouquet⟩

end Witnesses

end PaperLib.RibbonGraph
