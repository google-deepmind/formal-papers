module

public import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Short Inversions, Root Cones, and Extreme-Ray Characterization

For an arbitrary Coxeter system `cs : CoxeterSystem M W` (without any finiteness assumptions on
the index set `B` or group `W`), this module develops the geometric cone and short-inversion theory
of `cs.rootInversions w`:

1. **Root cones (`CoxeterSystem.rootCone`)**: intersections `cs.posGeometricRoots ∩ span ℝ≥0 A`
   in `B →₀ ℝ`, with closure, monotonicity, idempotency, and inversion-set stability APIs.
2. **Short inversions (`CoxeterSystem.shortInversions`)**: positive roots `β ∈ cs.posGeometricRoots`
   whose reflection `s_β` decreases the length of `w` by exactly one, equivalently
   `cs.BruhatCovBy (s_β * w) w`.
3. **Left and right descent-roots (`CoxeterSystem.leftDescentRoots`,
   `CoxeterSystem.rightDescentRoots`)**: positive-root counterparts of `cs.IsLeftDescent w` and
   `cs.IsRightDescent w`, showing both lie in `cs.shortInversions w`, characterizing
   `cs.rightDescentRoots w` via single-root deletion
   `cs.rootInversions u = cs.rootInversions w \ {β}`, and establishing reduced-product and
   reduced-word decompositions of `cs.rootInversions`.
4. **Duality involution `β ↦ -w⁻¹(β)`**: matching `cs.rootInversions w` with
   `cs.rootInversions w⁻¹`, `cs.shortInversions w` with `cs.shortInversions w⁻¹`, and exchanging
   `cs.leftDescentRoots` with `cs.rightDescentRoots`.
5. **Dyer's extreme-ray characterization of short inversions**: a root `β ∈ cs.rootInversions w`
   is a short inversion if and only if `β ∉ cs.rootCone (cs.rootInversions w \ {β})`;
   consequently `cs.rootCone (cs.shortInversions w) = cs.rootInversions w`, and
   `cs.shortInversions w` is the unique minimal conical generating subset of
   `cs.rootInversions w`.
6. **Non-vacuity witnesses**: explicit witnesses on `TauCeti.permCoxeterSystem 3` (`A₂ = S₃`) and
   `CoxeterMatrix.infiniteDihedral` (`I₂(∞)`) exhibiting strict inclusion
   `cs.shortInversions w ⊂ cs.rootInversions w`.

## Main declarations

* `CoxeterSystem.rootCone`, `CoxeterSystem.rootCone_def`, `CoxeterSystem.mem_rootCone`,
  `CoxeterSystem.rootCone_rootInversions`.
* `CoxeterSystem.shortInversions`, `CoxeterSystem.shortInversions_def`,
  `CoxeterSystem.mem_shortInversions`, `CoxeterSystem.mem_shortInversions_iff_bruhatCovBy`,
  `CoxeterSystem.shortInversions_subset_rootInversions`, `CoxeterSystem.finite_shortInversions`,
  `CoxeterSystem.shortInversions_one`, `CoxeterSystem.shortInversions_simple`.
* `CoxeterSystem.leftDescentRoots`, `CoxeterSystem.rightDescentRoots`,
  `CoxeterSystem.mem_leftDescentRoots_iff_mem_rootInversions`,
  `CoxeterSystem.leftDescentRoots_subset_shortInversions`,
  `CoxeterSystem.rightDescentRoots_subset_shortInversions`,
  `CoxeterSystem.mem_rightDescentRoots_iff_exists_rootInversions_sdiff`.
* `CoxeterSystem.rootInversions_mul_of_length_add`,
  `CoxeterSystem.injective_rootInversions_word_of_isReduced`,
  `CoxeterSystem.rootInversions_wordProd_of_isReduced`.
* `CoxeterSystem.rootInversions_inv_eq`, `CoxeterSystem.mem_rootInversions_inv_iff`,
  `CoxeterSystem.shortInversions_inv_eq`, `CoxeterSystem.mem_shortInversions_inv_iff`,
  `CoxeterSystem.leftDescentRoots_inv_eq`, `CoxeterSystem.rightDescentRoots_inv_eq`.
* `CoxeterSystem.mem_rootCone_sdiff_of_mem_rootInversions_notMem_shortInversions`,
  `CoxeterSystem.notMem_rootCone_sdiff_of_mem_shortInversions`,
  `CoxeterSystem.rootCone_shortInversions_eq_rootInversions`,
  `CoxeterSystem.mem_shortInversions_iff_notMem_rootCone_sdiff`,
  `CoxeterSystem.rootInversions_eq_rootCone_inter_iff`,
  `CoxeterSystem.rootInversions_eq_rootCone_iff`.
* `CoxeterSystem.exists_shortInversions_ssubset_rootInversions_permThree`,
  `CoxeterSystem.exists_shortInversions_ssubset_rootInversions_infiniteDihedral`.

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal

namespace CoxeterSystem

section Helpers

private lemma span_nnreal_nonneg_of_forall {B : Type*} {A : Set (B →₀ ℝ)} (hA : ∀ γ ∈ A, 0 ≤ γ)
    {x : B →₀ ℝ} (hx : x ∈ Submodule.span ℝ≥0 A) : 0 ≤ x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hA y hy
  | zero => exact le_rfl
  | add _ _ _ _ hx hy => exact add_nonneg hx hy
  | smul r _ _ hx => exact smul_nonneg r.val_nonneg hx

private lemma span_nnreal_geometricRepresentation_nonpos_of_forall
    {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {A : Set (B →₀ ℝ)} (y : W) (hA : ∀ γ ∈ A, cs.geometricRepresentation y⁻¹ γ ≤ 0)
    {x : B →₀ ℝ} (hx : x ∈ Submodule.span ℝ≥0 A) :
    cs.geometricRepresentation y⁻¹ x ≤ 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact hA v hv
  | zero => simp
  | add _ _ _ _ hv₁ hv₂ => rw [map_add]; exact add_nonpos hv₁ hv₂
  | smul r v _ hv =>
    change cs.geometricRepresentation y⁻¹ ((r : ℝ) • v) ≤ 0
    rw [map_smul]
    exact smul_nonpos_of_nonneg_of_nonpos r.val_nonneg hv

private lemma reflectionOfPosRoot_conj_eq
    {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {u : W} (γ₀ δ₀ : cs.posGeometricRoots)
    (hδ : δ₀.val = -cs.geometricRepresentation u γ₀.val) :
    (cs.reflectionOfPosRoot δ₀ : W) = u * (cs.reflectionOfPosRoot γ₀ : W) * u⁻¹ := by
  apply cs.geometricRepresentation_injective
  refine LinearMap.ext fun x ↦ ?_
  have hform := (cs.geometricForm_geometricRepresentation u γ₀.val
    (cs.geometricRepresentation u⁻¹ x)).symm
  rw [Representation.self_inv_apply] at hform
  rw [cs.geometricRepresentation_reflectionOfPosRoot_apply δ₀, hδ, map_neg, LinearMap.neg_apply,
    mul_neg, neg_smul, smul_neg, neg_neg, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    cs.geometricRepresentation_reflectionOfPosRoot_apply γ₀, map_sub, map_smul,
    Representation.self_inv_apply, ← hform]

end Helpers

section RootConeAndShortInversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Root cones -/

/-- The root cone generated by `A : Set (B →₀ ℝ)`: positive geometric roots lying in the
nonnegative linear span of `A`. -/
noncomputable def rootCone (A : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  cs.posGeometricRoots ∩ (Submodule.span ℝ≥0 A : Set (B →₀ ℝ))

/-- Definitional unfolding of `CoxeterSystem.rootCone`. -/
theorem rootCone_def (A : Set (B →₀ ℝ)) :
    cs.rootCone A = cs.posGeometricRoots ∩ (Submodule.span ℝ≥0 A : Set (B →₀ ℝ)) := (rfl)

/-- Membership characterization of `cs.rootCone A`. -/
@[simp, grind =]
theorem mem_rootCone {A : Set (B →₀ ℝ)} {β : B →₀ ℝ} :
    β ∈ cs.rootCone A ↔ β ∈ cs.posGeometricRoots ∧ β ∈ Submodule.span ℝ≥0 A := Iff.rfl

/-- Every element of `cs.rootCone A` is a positive geometric root. -/
theorem rootCone_subset_posGeometricRoots (A : Set (B →₀ ℝ)) :
    cs.rootCone A ⊆ cs.posGeometricRoots := fun _ h ↦ h.1

/-- Every positive geometric root in `A` belongs to `cs.rootCone A`. -/
theorem subset_rootCone {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    A ⊆ cs.rootCone A := fun _ hβ ↦ ⟨hA hβ, Submodule.subset_span hβ⟩

/-- Monotonicity of `cs.rootCone` under set inclusion. -/
theorem rootCone_mono {A₁ A₂ : Set (B →₀ ℝ)} (h : A₁ ⊆ A₂) :
    cs.rootCone A₁ ⊆ cs.rootCone A₂ := fun _ ⟨hpos, hspan⟩ ↦ ⟨hpos, Submodule.span_mono h hspan⟩

/-- Idempotency of `cs.rootCone`. -/
@[simp]
theorem rootCone_rootCone (A : Set (B →₀ ℝ)) :
    cs.rootCone (cs.rootCone A) = cs.rootCone A := by
  refine Set.Subset.antisymm (fun β ⟨hpos, hspan⟩ ↦
    ⟨hpos, (Submodule.span_le (R := ℝ≥0)).mpr (fun _ hγ ↦ (cs.mem_rootCone.mp hγ).2) hspan⟩)
    (cs.subset_rootCone (cs.rootCone_subset_posGeometricRoots A))

/-- The root cone of the empty set is empty. -/
@[simp]
theorem rootCone_empty : cs.rootCone ∅ = ∅ := by
  ext β
  simp only [mem_rootCone, Submodule.span_empty, Submodule.mem_bot, Set.mem_empty_iff_false,
    iff_false, not_and]
  exact fun hpos h0 ↦ (ne_of_gt (cs.mem_posGeometricRoots.mp hpos).2) h0

/-- The root inversion set of any element `w : W` is equal to its own root cone. -/
@[simp]
theorem rootCone_rootInversions (w : W) :
    cs.rootCone (cs.rootInversions w) = cs.rootInversions w := by
  refine Set.Subset.antisymm (fun β ⟨hpos, hspan⟩ ↦ ?_)
    (cs.subset_rootCone (cs.rootInversions_subset_posGeometricRoots w))
  have hnonpos := cs.span_nnreal_geometricRepresentation_nonpos_of_forall w
    (fun _ hγ ↦ (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγ).2).2.le) hspan
  have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
    (cs.mem_posGeometricRoots.mp hpos).1
  exact cs.mem_rootInversions.mpr
    ⟨hpos, cs.mem_negGeometricRoots.mpr
      ⟨hroot, lt_of_le_of_ne hnonpos (cs.ne_zero_of_mem_geometricRoots hroot)⟩⟩

/-! ### Short inversions -/

/-- The set of short inversions of `w : W`: positive geometric roots `β` whose reflection
`s_β = cs.reflectionOfPosRoot ⟨β, h⟩` satisfies `cs.length (s_β * w) + 1 = cs.length w`. -/
noncomputable def shortInversions (w : W) : Set (B →₀ ℝ) :=
  {β | ∃ h : β ∈ cs.posGeometricRoots,
    cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) + 1 = cs.length w}

/-- Definitional unfolding of `CoxeterSystem.shortInversions`. -/
theorem shortInversions_def (w : W) :
    cs.shortInversions w =
      {β | ∃ h : β ∈ cs.posGeometricRoots,
        cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) + 1 = cs.length w} := (rfl)

/-- Membership characterization of `cs.shortInversions w`. -/
@[simp, grind =]
theorem mem_shortInversions {w : W} {β : B →₀ ℝ} :
    β ∈ cs.shortInversions w ↔
      ∃ h : β ∈ cs.posGeometricRoots,
        cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) + 1 = cs.length w := Iff.rfl

/-- Characterization of short inversions via Bruhat covering pairs `s_β * w ⋖ w`. -/
theorem mem_shortInversions_iff_bruhatCovBy {w : W} {β : B →₀ ℝ} :
    β ∈ cs.shortInversions w ↔
      ∃ h : β ∈ cs.posGeometricRoots,
        cs.BruhatCovBy ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) w := by
  refine ⟨fun ⟨h, hlen⟩ ↦ ⟨h, cs.bruhatCovBy_iff.mpr ⟨?_, hlen⟩⟩,
    fun ⟨h, hcov⟩ ↦ ⟨h, hcov.length_add_one_eq⟩⟩
  set t : W := (cs.reflectionOfPosRoot ⟨β, h⟩).val
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot ⟨β, h⟩).property
  exact (cs.bruhatStep_iff.mpr ⟨t, ht, by rw [← mul_assoc, ht.mul_self, one_mul],
    by change cs.length (t * w) + 1 = cs.length w at hlen; omega⟩).bruhatLE

/-- Every short inversion of `w` is a root inversion of `w`. -/
theorem shortInversions_subset_rootInversions (w : W) :
    cs.shortInversions w ⊆ cs.rootInversions w := by
  rintro β ⟨h, hlen⟩
  refine (cs.mem_leftInversions_reflectionOfPosRoot_iff w ⟨β, h⟩).mp ?_
  rw [cs.mem_leftInversions]
  exact ⟨(cs.reflectionOfPosRoot ⟨β, h⟩).property, by omega⟩

/-- Every element `w : W` has finitely many short inversions. -/
theorem finite_shortInversions (w : W) : (cs.shortInversions w).Finite :=
  (cs.finite_rootInversions w).subset (cs.shortInversions_subset_rootInversions w)

/-- The identity element `1` has no short inversions. -/
@[simp]
theorem shortInversions_one : cs.shortInversions 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hlen⟩ ↦ by rw [cs.length_one] at hlen; omega

/-- The only short inversion of a simple reflection `cs.simple i` is its simple root
`Finsupp.single i 1`. -/
@[simp]
theorem shortInversions_simple (i : B) :
    cs.shortInversions (cs.simple i) = {Finsupp.single i 1} := by
  ext β; refine ⟨fun ⟨h, hlen⟩ ↦ ?_, fun hβ ↦ ?_⟩
  · rw [cs.length_simple] at hlen
    have h0 := cs.length_eq_zero_iff.mp (by omega : cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val *
      cs.simple i) = 0)
    have ht : (cs.reflectionOfPosRoot ⟨β, h⟩).val = cs.simple i :=
      (mul_eq_one_iff_eq_inv.mp h0).trans (cs.inv_simple i)
    have hsingle : (cs.reflectionOfPosRoot ⟨Finsupp.single i 1,
        cs.single_mem_posGeometricRoots i⟩).val = cs.simple i := cs.reflectionOfPosRoot_single i
    exact congrArg (fun x : cs.posGeometricRoots ↦ x.val)
      (cs.reflectionOfPosRoot.injective (Subtype.ext (ht.trans hsingle.symm)))
  · rw [Set.mem_singleton_iff] at hβ; subst hβ
    refine ⟨cs.single_mem_posGeometricRoots i, ?_⟩
    rw [cs.reflectionOfPosRoot_single, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]

/-! ### Left and right descent-roots -/

/-- The set of left descent-roots of `w : W`: simple roots `αᵢ` such that `i` is a left descent
of `w`. -/
noncomputable def leftDescentRoots (w : W) : Set (B →₀ ℝ) :=
  {β | ∃ i : B, cs.IsLeftDescent w i ∧ β = Finsupp.single i 1}

/-- The set of right descent-roots of `w : W`: roots `-w(αᵢ)` where `i` is a right descent of
`w`. -/
noncomputable def rightDescentRoots (w : W) : Set (B →₀ ℝ) :=
  {β | ∃ i : B, cs.IsRightDescent w i ∧ β = -cs.geometricRepresentation w (Finsupp.single i 1)}

/-- Definitional unfolding of `CoxeterSystem.leftDescentRoots`. -/
theorem leftDescentRoots_def (w : W) :
    cs.leftDescentRoots w = {β | ∃ i : B, cs.IsLeftDescent w i ∧ β = Finsupp.single i 1} := (rfl)

/-- Definitional unfolding of `CoxeterSystem.rightDescentRoots`. -/
theorem rightDescentRoots_def (w : W) :
    cs.rightDescentRoots w =
      {β | ∃ i : B, cs.IsRightDescent w i ∧
        β = -cs.geometricRepresentation w (Finsupp.single i 1)} := (rfl)

/-- Membership characterization of `cs.leftDescentRoots w`. -/
@[simp, grind =]
theorem mem_leftDescentRoots {w : W} {β : B →₀ ℝ} :
    β ∈ cs.leftDescentRoots w ↔ ∃ i : B, cs.IsLeftDescent w i ∧ β = Finsupp.single i 1 :=
  Iff.rfl

/-- Membership characterization of `cs.rightDescentRoots w`. -/
@[simp, grind =]
theorem mem_rightDescentRoots {w : W} {β : B →₀ ℝ} :
    β ∈ cs.rightDescentRoots w ↔
      ∃ i : B, cs.IsRightDescent w i ∧ β = -cs.geometricRepresentation w (Finsupp.single i 1) :=
  Iff.rfl

/-- A simple root belongs to `cs.leftDescentRoots w` if and only if it belongs to
`cs.rootInversions w`. -/
theorem mem_leftDescentRoots_iff_mem_rootInversions {w : W} {β : B →₀ ℝ} :
    β ∈ cs.leftDescentRoots w ↔ β ∈ cs.rootInversions w ∧ ∃ i : B, β = Finsupp.single i 1 := by
  refine ⟨fun ⟨i, hi, h⟩ ↦ ?_, fun ⟨hβ, i, hβ_eq⟩ ↦ ?_⟩
  · subst h
    refine ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff w
      ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩).mp ?_, i, rfl⟩
    rwa [cs.reflectionOfPosRoot_single, cs.mem_leftInversions,
      cs.isLeftInversion_simple_iff_isLeftDescent]
  · subst hβ_eq
    refine ⟨i, ?_, rfl⟩
    have hleft := (cs.mem_leftInversions_reflectionOfPosRoot_iff w
      ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩).mpr hβ
    rwa [cs.reflectionOfPosRoot_single, cs.mem_leftInversions,
      cs.isLeftInversion_simple_iff_isLeftDescent] at hleft

/-- Every left descent-root is a short inversion. -/
theorem leftDescentRoots_subset_shortInversions (w : W) :
    cs.leftDescentRoots w ⊆ cs.shortInversions w := by
  rintro β ⟨i, hi, rfl⟩
  refine ⟨cs.single_mem_posGeometricRoots i, ?_⟩
  rw [cs.reflectionOfPosRoot_single]; exact cs.isLeftDescent_iff.mp hi

/-- Every right descent-root is a short inversion. -/
theorem rightDescentRoots_subset_shortInversions (w : W) :
    cs.rightDescentRoots w ⊆ cs.shortInversions w := by
  rintro β ⟨i, hi, rfl⟩
  set u := w * cs.simple i
  have hwu : w = u * cs.simple i := by
    dsimp [u]; rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hβ_eq : -cs.geometricRepresentation w (Finsupp.single i 1) =
      cs.geometricRepresentation u (Finsupp.single i 1) := by
    rw [hwu, cs.geometricRepresentation_mul_simple_single, neg_neg]
  have hnot := cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
  refine ⟨hβ_eq ▸ (cs.geometricRepresentation_single_mem_posGeometricRoots_iff u i).mpr hnot, ?_⟩
  rw [cs.reflectionOfPosRoot_coe_of_eq hβ_eq.symm]
  rw [show (u * cs.simple i * u⁻¹) * w = u by
    calc (u * cs.simple i * u⁻¹) * w = (u * cs.simple i * u⁻¹) * (u * cs.simple i) := by rw [hwu]
      _ = u * (cs.simple i * cs.simple i) := by group
      _ = u := by rw [cs.simple_mul_simple_self, mul_one]]
  exact cs.isRightDescent_iff.mp hi

/-! ### Reduced-product and reduced-word inversion decompositions -/

private lemma geometricRepresentation_mem_posGeometricRoots_of_length_add
    {u v : W} (hlen : cs.length (u * v) = cs.length u + cs.length v)
    {β : B →₀ ℝ} (hβ : β ∈ cs.rootInversions v) :
    cs.geometricRepresentation u β ∈ cs.posGeometricRoots := by
  have hle : cs.RightWeakLE u (u * v) := by
    rw [cs.rightWeakLE_iff, inv_mul_cancel_left]; exact hlen.symm
  let β₀ : cs.posGeometricRoots := ⟨β, cs.rootInversions_subset_posGeometricRoots v hβ⟩
  have hdisj := cs.disjoint_leftInversions_of_rightWeakLE hle
  rw [inv_mul_cancel_left] at hdisj
  have hconj_not : u * (cs.reflectionOfPosRoot β₀ : W) * u⁻¹ ∉ cs.leftInversions u :=
    fun hmem ↦ (Set.disjoint_left.mp hdisj) hmem
      ⟨_, (cs.mem_leftInversions_reflectionOfPosRoot_iff v β₀).mpr hβ, rfl⟩
  have hβ_mem := cs.mem_rootInversions.mp hβ
  have huβ_root := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
    (cs.mem_posGeometricRoots.mp hβ_mem.1).1
  rcases cs.pos_or_neg_of_mem_geometricRoots huβ_root with hu_pos | hu_neg
  · exact cs.mem_posGeometricRoots.mpr ⟨huβ_root, hu_pos⟩
  · exfalso
    let γ : cs.posGeometricRoots :=
      ⟨-cs.geometricRepresentation u β, cs.mem_posGeometricRoots.mpr
        ⟨cs.neg_mem_geometricRoots_iff.mpr huβ_root, neg_pos.mpr hu_neg⟩⟩
    have hγ_in_u : γ.val ∈ cs.rootInversions u := by
      refine cs.mem_rootInversions.mpr ⟨γ.property, ?_⟩
      change cs.geometricRepresentation u⁻¹ (-cs.geometricRepresentation u β) ∈
        cs.negGeometricRoots
      rw [map_neg, Representation.inv_self_apply]
      exact cs.neg_mem_negGeometricRoots_iff.mpr hβ_mem.1
    exact hconj_not ((cs.reflectionOfPosRoot_conj_eq β₀ γ rfl) ▸
      (cs.mem_leftInversions_reflectionOfPosRoot_iff u γ).mpr hγ_in_u)

/-- If `u * v` is length-additive (`cs.length (u * v) = cs.length u + cs.length v`), then
`cs.rootInversions (u * v)` is the disjoint union of `cs.rootInversions u` and
`cs.geometricRepresentation u '' cs.rootInversions v`. -/
theorem rootInversions_mul_of_length_add {u v : W}
    (hlen : cs.length (u * v) = cs.length u + cs.length v) :
    cs.rootInversions (u * v) =
        cs.rootInversions u ∪ cs.geometricRepresentation u '' cs.rootInversions v ∧
      Disjoint (cs.rootInversions u)
        (cs.geometricRepresentation u '' cs.rootInversions v) := by
  have hdisj :
      Disjoint (cs.rootInversions u) (cs.geometricRepresentation u '' cs.rootInversions v) := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨β, hβv, rfl⟩
    have hneg := (cs.mem_rootInversions.mp hmem).2
    rw [Representation.inv_self_apply] at hneg
    exact lt_asymm (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp hβv).1).2
      (cs.mem_negGeometricRoots.mp hneg).2
  have hsub_u : cs.rootInversions u ⊆ cs.rootInversions (u * v) := by
    rw [← cs.rightWeakLE_iff_rootInversions_subset, cs.rightWeakLE_iff, inv_mul_cancel_left]
    exact hlen.symm
  have hsub_v :
      cs.geometricRepresentation u '' cs.rootInversions v ⊆ cs.rootInversions (u * v) := by
    rintro _ ⟨β, hβv, rfl⟩
    refine cs.mem_rootInversions.mpr
      ⟨cs.geometricRepresentation_mem_posGeometricRoots_of_length_add hlen hβv, ?_⟩
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp, Representation.inv_self_apply]
    exact (cs.mem_rootInversions.mp hβv).2
  have hcard_union :
      (cs.rootInversions u ∪ cs.geometricRepresentation u '' cs.rootInversions v).ncard =
        cs.length (u * v) := by
    rw [Set.ncard_union_eq hdisj (cs.finite_rootInversions u)
        ((cs.finite_rootInversions v).image _),
      Set.ncard_image_of_injective _ (cs.geometricRepresentation.apply_bijective u).injective,
      cs.ncard_rootInversions, cs.ncard_rootInversions, hlen]
  exact ⟨(Set.eq_of_subset_of_ncard_le (Set.union_subset hsub_u hsub_v)
    (by rw [hcard_union, cs.ncard_rootInversions]) (cs.finite_rootInversions (u * v))).symm, hdisj⟩

private theorem rootInversions_wordProd_enumeration_aux {ω : List B} (hω : cs.IsReduced ω) :
    Function.Injective
        (fun i : Fin ω.length ↦
          cs.geometricRepresentation (cs.wordProd (ω.take i.val)) (Finsupp.single ω[i.val] 1)) ∧
      cs.rootInversions (cs.wordProd ω) =
        Set.range
          (fun i : Fin ω.length ↦
            cs.geometricRepresentation (cs.wordProd (ω.take i.val))
              (Finsupp.single ω[i.val] 1)) := by
  induction ω using List.reverseRecOn with
  | nil => exact ⟨fun i ↦ Fin.elim0 i, by ext β; simp⟩
  | append_singleton ω a ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    obtain ⟨hinj', hrange'⟩ := ih hω'
    have hlen_step : cs.length (cs.wordProd ω * cs.simple a) =
        cs.length (cs.wordProd ω) + 1 := by
      have h1 := hω.eq; have h2 := hω'.eq
      rw [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
        List.length_singleton] at h1
      omega
    have hstep : cs.rootInversions (cs.wordProd (ω ++ [a])) =
        insert (cs.geometricRepresentation (cs.wordProd ω) (Finsupp.single a 1))
          (cs.rootInversions (cs.wordProd ω)) := by
      rw [cs.wordProd_append, cs.wordProd_singleton]
      exact cs.rootInversions_mul_simple_of_not_isRightDescent
        (cs.not_isRightDescent_iff.mpr hlen_step)
    have hnotmem := cs.geometricRepresentation_single_notMem_rootInversions (cs.wordProd ω) a
    have hval_lt : ∀ (k : Fin (ω ++ [a]).length) (hk : k.val < ω.length),
        cs.geometricRepresentation (cs.wordProd ((ω ++ [a]).take k.val))
            (Finsupp.single (ω ++ [a])[k.val] 1) =
          cs.geometricRepresentation (cs.wordProd (ω.take k.val)) (Finsupp.single ω[k.val] 1) :=
      fun k hk ↦ by rw [List.take_append_of_le_length hk.le, List.getElem_append_left hk]
    have hval_eq : ∀ (k : Fin (ω ++ [a]).length), k.val = ω.length →
        cs.geometricRepresentation (cs.wordProd ((ω ++ [a]).take k.val))
            (Finsupp.single (ω ++ [a])[k.val] 1) =
          cs.geometricRepresentation (cs.wordProd ω) (Finsupp.single a 1) :=
      fun k hk ↦ by simp [hk]
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h12; dsimp only at h12
      have hk₁le : k₁.val ≤ ω.length := by have := k₁.isLt; simp at this; omega
      have hk₂le : k₂.val ≤ ω.length := by have := k₂.isLt; simp at this; omega
      rcases lt_or_eq_of_le hk₁le with hk₁ | hk₁ <;> rcases lt_or_eq_of_le hk₂le with hk₂ | hk₂
      · rw [hval_lt k₁ hk₁, hval_lt k₂ hk₂] at h12
        exact Fin.ext (congrArg (Fin.val : Fin ω.length → ℕ)
          (hinj' (a₁ := ⟨k₁.val, hk₁⟩) (a₂ := ⟨k₂.val, hk₂⟩) h12))
      · rw [hval_lt k₁ hk₁, hval_eq k₂ hk₂] at h12
        exact absurd (hrange' ▸ ⟨⟨k₁.val, hk₁⟩, h12⟩) hnotmem
      · rw [hval_eq k₁ hk₁, hval_lt k₂ hk₂] at h12
        exact absurd (hrange' ▸ ⟨⟨k₂.val, hk₂⟩, h12.symm⟩) hnotmem
      · exact Fin.ext (hk₁.trans hk₂.symm)
    · rw [hstep, hrange']; ext δ
      simp only [Set.mem_insert_iff, Set.mem_range]; refine ⟨?_, fun ⟨k, h⟩ ↦ ?_⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨⟨ω.length, by simp⟩, hval_eq ⟨ω.length, by simp⟩ rfl⟩
        · exact ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩,
            hval_lt ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩ k.isLt⟩
      · subst h; have hkle : k.val ≤ ω.length := by have := k.isLt; simp at this; omega
        rcases lt_or_eq_of_le hkle with hk | hk
        · exact Or.inr ⟨⟨k.val, hk⟩, (hval_lt k hk).symm⟩
        · exact Or.inl (hval_eq k hk)

/-- Along any reduced word `ω`, the root sequence `i ↦ (s₁ ⋯ s_{i-1})(α_i)` is injective. -/
theorem injective_rootInversions_word_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    Function.Injective
      (fun i : Fin ω.length ↦
        cs.geometricRepresentation (cs.wordProd (ω.take i.val)) (Finsupp.single ω[i.val] 1)) :=
  (rootInversions_wordProd_enumeration_aux cs hω).1

/-- Along any reduced word `ω`, `cs.rootInversions (cs.wordProd ω)` is the range of
`i ↦ (s₁ ⋯ s_{i-1})(α_i)`. -/
theorem rootInversions_wordProd_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    cs.rootInversions (cs.wordProd ω) =
      Set.range
        (fun i : Fin ω.length ↦
          cs.geometricRepresentation (cs.wordProd (ω.take i.val)) (Finsupp.single ω[i.val] 1)) :=
  (rootInversions_wordProd_enumeration_aux cs hω).2

/-- A root inversion `β ∈ cs.rootInversions w` is a right descent-root of `w` if and only if
`cs.rootInversions w \ {β}` is the root inversion set of some element `u : W`. -/
theorem mem_rightDescentRoots_iff_exists_rootInversions_sdiff {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.rootInversions w) :
    β ∈ cs.rightDescentRoots w ↔ ∃ u : W, cs.rootInversions u = cs.rootInversions w \ {β} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨w * cs.simple i, ?_⟩
    set u := w * cs.simple i
    have hwu : w = u * cs.simple i := by
      dsimp [u]; rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hnot : ¬ cs.IsRightDescent u i := cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    have hnotmem := cs.geometricRepresentation_single_notMem_rootInversions u i
    have hwu_sdiff :
        cs.rootInversions (u * cs.simple i) \
          {-cs.geometricRepresentation (u * cs.simple i) (Finsupp.single i 1)} =
          cs.rootInversions u := by
      rw [cs.rootInversions_mul_simple_of_not_isRightDescent hnot]
      have hneg : -cs.geometricRepresentation (u * cs.simple i) (Finsupp.single i 1) =
          cs.geometricRepresentation u (Finsupp.single i 1) := by
        rw [cs.geometricRepresentation_mul_simple_single, neg_neg]
      rw [hneg]; exact Set.insert_sdiff_self_of_notMem hnotmem
    rw [hwu]; exact hwu_sdiff.symm
  · rintro ⟨u, hu⟩
    have hle : cs.RightWeakLE u w :=
      cs.rightWeakLE_iff_rootInversions_subset.mpr (hu ▸ Set.sdiff_subset)
    have hcard_u : (cs.rootInversions u).ncard + 1 = (cs.rootInversions w).ncard := by
      rw [hu, Set.ncard_sdiff_singleton_of_mem hβ]
      have hpos : 0 < (cs.rootInversions w).ncard :=
        (Set.ncard_pos (cs.finite_rootInversions w)).mpr ⟨β, hβ⟩
      omega
    have hlen : cs.length (u⁻¹ * w) = 1 := by
      have hu_len := cs.ncard_rootInversions u; have hw_len := cs.ncard_rootInversions w
      have hle' := cs.rightWeakLE_iff.mp hle; omega
    obtain ⟨i, hi_eq⟩ := cs.length_eq_one_iff.mp hlen
    have hwu : w = u * cs.simple i := by rw [← hi_eq, mul_inv_cancel_left]
    have hnot : ¬ cs.IsRightDescent u i := by
      rw [cs.not_isRightDescent_iff, ← hwu, ← cs.rightWeakLE_iff.mp hle, hlen]
    have hi_right : cs.IsRightDescent w i := by
      rw [hwu]; exact cs.isRightDescent_iff_not_isRightDescent_mul.mpr (by simpa [hwu] using hnot)
    have hβ_eq : β = cs.geometricRepresentation u (Finsupp.single i 1) := by
      have h1 : insert (cs.geometricRepresentation u (Finsupp.single i 1)) (cs.rootInversions u) =
          cs.rootInversions w :=
        (cs.rootInversions_mul_simple_of_not_isRightDescent hnot).symm.trans
          (congrArg cs.rootInversions hwu.symm)
      have hnotmem := cs.geometricRepresentation_single_notMem_rootInversions u i
      have hdiff : insert (cs.geometricRepresentation u (Finsupp.single i 1))
          (cs.rootInversions u) \ cs.rootInversions u =
          {cs.geometricRepresentation u (Finsupp.single i 1)} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right fun hxu ↦ hnx hxu,
          fun h ↦ by subst h; exact ⟨Or.inl rfl, hnotmem⟩⟩
      have hdiff2 : cs.rootInversions w \ cs.rootInversions u = {β} := by
        ext x; simp only [hu, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hnx⟩ ↦ by_contra fun hne ↦ hnx ⟨hx, hne⟩,
          fun h ↦ by subst h; exact ⟨hβ, fun h' ↦ h'.2 rfl⟩⟩
      rw [← h1, hdiff] at hdiff2
      exact (Set.singleton_eq_singleton_iff.mp hdiff2).symm
    refine ⟨i, hi_right, ?_⟩
    rw [hβ_eq, hwu, cs.geometricRepresentation_mul_simple_single, neg_neg]

/-! ### Duality involution `β ↦ -w⁻¹(β)` on inversion and descent-root sets -/

/-- Membership in `cs.rootInversions w⁻¹` via the involution `β ↦ -w⁻¹(β)`. -/
theorem mem_rootInversions_inv_iff {w : W} {β : B →₀ ℝ} :
    β ∈ cs.rootInversions w⁻¹ ↔ -cs.geometricRepresentation w β ∈ cs.rootInversions w := by
  simp only [mem_rootInversions, inv_inv, map_neg, neg_mem_negGeometricRoots_iff,
    neg_mem_posGeometricRoots_iff, Representation.inv_self_apply]
  exact and_comm

/-- The root inversion set of `w⁻¹` is the image of `cs.rootInversions w` under `β ↦ -w⁻¹(β)`. -/
theorem rootInversions_inv_eq (w : W) :
    cs.rootInversions w⁻¹ = (fun β ↦ -cs.geometricRepresentation w⁻¹ β) '' cs.rootInversions w := by
  ext γ
  refine ⟨fun hγ ↦ ⟨-cs.geometricRepresentation w γ, cs.mem_rootInversions_inv_iff.mp hγ, by simp⟩,
    ?_⟩
  rintro ⟨β, hβ, rfl⟩
  rw [cs.mem_rootInversions_inv_iff]; simpa using hβ

private lemma mem_shortInversions_inv_mp {u : W} {γ : B →₀ ℝ}
    (hγ : γ ∈ cs.shortInversions u⁻¹) :
    -cs.geometricRepresentation u γ ∈ cs.shortInversions u := by
  obtain ⟨hpos, hlen⟩ := hγ
  have hδ_pos := cs.rootInversions_subset_posGeometricRoots u
    (cs.mem_rootInversions_inv_iff.mp (cs.shortInversions_subset_rootInversions u⁻¹ ⟨hpos, hlen⟩))
  refine ⟨hδ_pos, ?_⟩
  let γ₀ : cs.posGeometricRoots := ⟨γ, hpos⟩
  let δ₀ : cs.posGeometricRoots := ⟨-cs.geometricRepresentation u γ, hδ_pos⟩
  have hprod : (cs.reflectionOfPosRoot δ₀ : W) * u =
      ((cs.reflectionOfPosRoot γ₀ : W) * u⁻¹)⁻¹ := by
    rw [cs.reflectionOfPosRoot_conj_eq γ₀ δ₀ rfl, mul_inv_rev,
        (cs.reflectionOfPosRoot γ₀).property.inv]
    group
  change cs.length ((cs.reflectionOfPosRoot δ₀ : W) * u) + 1 = cs.length u
  rw [hprod, cs.length_inv, ← cs.length_inv u]; exact hlen

/-- Membership in `cs.shortInversions w⁻¹` via the involution `β ↦ -w⁻¹(β)`. -/
theorem mem_shortInversions_inv_iff {w : W} {β : B →₀ ℝ} :
    β ∈ cs.shortInversions w⁻¹ ↔ -cs.geometricRepresentation w β ∈ cs.shortInversions w := by
  refine ⟨cs.mem_shortInversions_inv_mp, fun h ↦ ?_⟩
  have h' := cs.mem_shortInversions_inv_mp (u := w⁻¹) (by simpa only [inv_inv] using h)
  simpa using h'

/-- The short inversion set of `w⁻¹` is the image of `cs.shortInversions w` under `β ↦ -w⁻¹(β)`. -/
theorem shortInversions_inv_eq (w : W) :
    cs.shortInversions w⁻¹ =
      (fun β ↦ -cs.geometricRepresentation w⁻¹ β) '' cs.shortInversions w := by
  ext γ
  refine ⟨fun hγ ↦ ⟨-cs.geometricRepresentation w γ, cs.mem_shortInversions_inv_iff.mp hγ, by simp⟩,
    ?_⟩
  rintro ⟨β, hβ, rfl⟩
  rw [cs.mem_shortInversions_inv_iff]; simpa using hβ

/-- The left descent-roots of `w⁻¹` coincide with the image of `cs.rightDescentRoots w` under
`β ↦ -w⁻¹(β)`. -/
theorem leftDescentRoots_inv_eq (w : W) :
    cs.leftDescentRoots w⁻¹ =
      (fun β ↦ -cs.geometricRepresentation w⁻¹ β) '' cs.rightDescentRoots w := by
  ext γ
  simp only [mem_leftDescentRoots, Set.mem_image, mem_rightDescentRoots, cs.isLeftDescent_inv_iff]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, by simp [h]⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, by simpa using h.symm⟩⟩

/-- The right descent-roots of `w⁻¹` coincide with the image of `cs.leftDescentRoots w` under
`β ↦ -w⁻¹(β)`. -/
theorem rightDescentRoots_inv_eq (w : W) :
    cs.rightDescentRoots w⁻¹ =
      (fun β ↦ -cs.geometricRepresentation w⁻¹ β) '' cs.leftDescentRoots w := by
  ext γ
  simp only [mem_rightDescentRoots, Set.mem_image, mem_leftDescentRoots, cs.isRightDescent_inv_iff]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, h.symm⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h.symm⟩⟩

/-! ### Dyer (1994) extreme-ray characterization of `shortInversions` -/

private lemma exists_eraseIdx_split_of_not_isReduced_append {ωL ωR : List B}
    (hL : cs.IsReduced ωL) (hR : cs.IsReduced ωR) (hnot : ¬ cs.IsReduced (ωL ++ ωR)) :
    ∃ (p : Fin ωL.length) (q : Fin ωR.length),
      cs.wordProd (ωL ++ ωR) = cs.wordProd (ωL.eraseIdx p.val ++ ωR.eraseIdx q.val) := by
  obtain ⟨j, k, hjk, hk, hprod⟩ := cs.deletionCondition hnot
  have hk' := hk; rw [List.length_append] at hk'
  have hnot_left : ¬ (k < ωL.length) := by
    intro hkL
    have hL_erase : (((ωL ++ ωR).eraseIdx k).eraseIdx j) =
        ((ωL.eraseIdx k).eraseIdx j) ++ ωR := by
      rw [List.eraseIdx_append_of_lt_length hkL,
        List.eraseIdx_append_of_lt_length (by rw [List.length_eraseIdx_of_lt hkL]; omega)]
    rw [hL_erase, cs.wordProd_append, cs.wordProd_append] at hprod
    have hL_le : cs.length (cs.wordProd ωL) ≤ ωL.length - 2 := by
      calc cs.length (cs.wordProd ωL)
          = cs.length (cs.wordProd ((ωL.eraseIdx k).eraseIdx j)) := by rw [mul_right_cancel hprod]
        _ ≤ ((ωL.eraseIdx k).eraseIdx j).length := cs.length_wordProd_le _
        _ = ωL.length - 2 := by
            have hjL : j < (ωL.eraseIdx k).length := by rw [List.length_eraseIdx_of_lt hkL]; omega
            rw [List.length_eraseIdx_of_lt hjL, List.length_eraseIdx_of_lt hkL]; omega
    rw [hL.eq] at hL_le; omega
  have hj_lt : j < ωL.length := by
    by_contra hjL
    have hj_ge : ωL.length ≤ j := Nat.le_of_not_lt hjL
    have hk_ge : ωL.length ≤ k := le_trans hj_ge hjk.le
    have hR_erase : (((ωL ++ ωR).eraseIdx k).eraseIdx j) =
        ωL ++ ((ωR.eraseIdx (k - ωL.length)).eraseIdx (j - ωL.length)) := by
      rw [List.eraseIdx_append_of_length_le hk_ge, List.eraseIdx_append_of_length_le hj_ge]
    rw [hR_erase, cs.wordProd_append, cs.wordProd_append] at hprod
    have hR_le : cs.length (cs.wordProd ωR) ≤ ωR.length - 2 := by
      calc cs.length (cs.wordProd ωR)
          = cs.length (cs.wordProd ((ωR.eraseIdx (k - ωL.length)).eraseIdx (j - ωL.length))) := by
            rw [mul_left_cancel hprod]
        _ ≤ ((ωR.eraseIdx (k - ωL.length)).eraseIdx (j - ωL.length)).length :=
            cs.length_wordProd_le _
        _ = ωR.length - 2 := by
            have hkR : k - ωL.length < ωR.length := by omega
            have hjR : j - ωL.length < (ωR.eraseIdx (k - ωL.length)).length := by
              rw [List.length_eraseIdx_of_lt hkR]; omega
            rw [List.length_eraseIdx_of_lt hjR, List.length_eraseIdx_of_lt hkR]; omega
    rw [hR.eq] at hR_le; omega
  refine ⟨⟨j, hj_lt⟩, ⟨k - ωL.length, by omega⟩, ?_⟩
  rw [hprod, List.eraseIdx_append_of_length_le (Nat.le_of_not_lt hnot_left),
    List.eraseIdx_append_of_lt_length (by simpa using hj_lt)]

private lemma wordProd_eraseIdx_eq_reflection_mul {ω : List B} (j : Fin ω.length) :
    cs.wordProd (ω.eraseIdx j.val) =
      (cs.wordProd (ω.take j.val) * cs.simple ω[j.val] * (cs.wordProd (ω.take j.val))⁻¹) *
        cs.wordProd ω := by
  have hw := eq_inv_mul_of_mul_eq (cs.wordProd_eq_conj_mul_wordProd_eraseIdx ω j).symm
  rwa [((cs.isReflection_simple ω[j.val]).conj _).inv] at hw

private lemma eq_or_eq_neg_of_reflectionOfPosRoot_conj_eq
    {β γ δ : cs.posGeometricRoots}
    (hconj : cs.geometricRepresentation (cs.reflectionOfPosRoot β : W) *
        cs.geometricRepresentation (cs.reflectionOfPosRoot γ : W) *
        cs.geometricRepresentation (cs.reflectionOfPosRoot β : W) =
      cs.geometricRepresentation (cs.reflectionOfPosRoot δ : W)) :
    cs.geometricRepresentation (cs.reflectionOfPosRoot β : W) γ.val = δ.val ∨
      cs.geometricRepresentation (cs.reflectionOfPosRoot β : W) γ.val = -δ.val := by
  set sβ := (cs.reflectionOfPosRoot β : W)
  set sγ := (cs.reflectionOfPosRoot γ : W)
  set sδ := (cs.reflectionOfPosRoot δ : W)
  set η : B →₀ ℝ := cs.geometricRepresentation sβ γ.val
  have hγ_pos := cs.mem_posGeometricRoots.mp γ.property
  have hδ_pos := cs.mem_posGeometricRoots.mp δ.property
  have hη_norm : M.geometricForm η η = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots
      ((cs.geometricRepresentation_apply_mem_geometricRoots_iff sβ).mpr hγ_pos.1)
  have hδ_norm : M.geometricForm δ.val δ.val = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots hδ_pos.1
  have hfix : cs.geometricRepresentation sδ η = -η := by
    have hsβ_η : cs.geometricRepresentation sβ η = γ.val := by
      rw [← mul_apply_eq_comp, ← map_mul, (cs.reflectionOfPosRoot β).property.mul_self, map_one,
        one_apply_eq_self]
    have hsγ_γ : cs.geometricRepresentation sγ γ.val = -γ.val := by
      rw [cs.geometricRepresentation_reflectionOfPosRoot_apply γ,
        cs.geometricForm_self_of_mem_geometricRoots hγ_pos.1]; module
    have h1 : cs.geometricRepresentation (sβ * sγ * sβ) η = -η := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hsβ_η, hsγ_γ, map_neg]
    have hmap : cs.geometricRepresentation (sβ * sγ * sβ) = cs.geometricRepresentation sδ := by
      simpa only [map_mul] using hconj
    rwa [hmap] at h1
  rw [cs.geometricRepresentation_reflectionOfPosRoot_apply δ] at hfix
  set c := M.geometricForm δ.val η
  have hlin : η = c • δ.val := by
    apply eq_of_sub_eq_zero
    have hsub : η - (-η) = (2 : ℝ) • (c • δ.val) := by rw [← hfix]; module
    have htwo : (2 : ℝ) • (η - c • δ.val) = 0 := by rw [smul_sub, ← hsub]; module
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hcsq : c * c = 1 := by
    have h1 := hη_norm
    rw [hlin, map_smul, map_smul, LinearMap.smul_apply, hδ_norm, smul_eq_mul, smul_eq_mul,
      mul_one] at h1
    exact h1
  rcases mul_self_eq_one_iff.mp hcsq with hc | hc
  · exact Or.inl (by rw [hlin, hc, one_smul])
  · exact Or.inr (by rw [hlin, hc, neg_one_smul])

/-- **Dyer (1994) extreme-ray characterization, non-short implication**: if
`β ∈ cs.rootInversions w` is not a short inversion of `w`, then `β` lies in the root cone of
`cs.rootInversions w \ {β}`. -/
theorem mem_rootCone_sdiff_of_mem_rootInversions_notMem_shortInversions {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.rootInversions w) (hnot : β ∉ cs.shortInversions w) :
    β ∈ cs.rootCone (cs.rootInversions w \ {β}) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨i, hi_eq⟩ := Set.mem_range.mp ((cs.rootInversions_wordProd_of_isReduced hω) ▸ hβ)
  subst hi_eq
  set ωL := ω.take i.val
  set ωR := ω.drop (i.val + 1)
  set v := cs.wordProd ωL
  set sI := cs.simple ω[i.val]
  set u := cs.wordProd ωR
  set β₀ : cs.posGeometricRoots :=
    ⟨cs.geometricRepresentation v (Finsupp.single ω[i.val] 1),
      cs.rootInversions_subset_posGeometricRoots (cs.wordProd ω) hβ⟩
  have hsβ : (cs.reflectionOfPosRoot β₀ : W) = v * sI * v⁻¹ := cs.reflectionOfPosRoot_coe_of_eq rfl
  have hw_split : cs.wordProd ω = v * sI * u := cs.wordProd_eq_take_mul_simple_mul_drop ω i
  have hprod_erase : (cs.reflectionOfPosRoot β₀ : W) * cs.wordProd ω = cs.wordProd (ωL ++ ωR) := by
    rw [hsβ, hw_split, cs.wordProd_append]
    calc (v * sI * v⁻¹) * (v * sI * u) = v * (sI * sI) * u := by group
      _ = v * u := by rw [cs.simple_mul_simple_self, mul_one]
  have hnot_red : ¬ cs.IsReduced (ωL ++ ωR) := by
    intro hred; apply hnot; refine ⟨β₀.property, ?_⟩
    change cs.length ((cs.reflectionOfPosRoot β₀ : W) * cs.wordProd ω) + 1 =
      cs.length (cs.wordProd ω)
    rw [hprod_erase, hred.eq, hω.eq, List.length_append]
    simp only [ωL, ωR, List.length_take, List.length_drop, Nat.min_eq_left i.isLt.le]; omega
  obtain ⟨p, q, hpq⟩ := cs.exists_eraseIdx_split_of_not_isReduced_append
    (hω.take i.val) (hω.drop (i.val + 1)) hnot_red
  set p' : Fin ω.length := ⟨p.val, by have hp := p.isLt; simp only [List.length_take] at hp; omega⟩
  set q' : Fin ω.length :=
    ⟨i.val + 1 + q.val, by have hq := q.isLt; simp only [List.length_drop] at hq; omega⟩
  set γ₁ : B →₀ ℝ :=
    cs.geometricRepresentation (cs.wordProd (ω.take p'.val)) (Finsupp.single ω[p'.val] 1)
  set γ₂ : B →₀ ℝ :=
    cs.geometricRepresentation (cs.wordProd (ω.take q'.val)) (Finsupp.single ω[q'.val] 1)
  have hγ₁_mem : γ₁ ∈ cs.rootInversions (cs.wordProd ω) :=
    (cs.rootInversions_wordProd_of_isReduced hω).symm ▸ ⟨p', rfl⟩
  have hγ₂_mem : γ₂ ∈ cs.rootInversions (cs.wordProd ω) :=
    (cs.rootInversions_wordProd_of_isReduced hω).symm ▸ ⟨q', rfl⟩
  have hγ₁_ne : γ₁ ≠ β₀.val :=
    fun h ↦ (by simpa [Fin.lt_def, p', ωL] using p.isLt : p' < i).ne
      (cs.injective_rootInversions_word_of_isReduced hω h)
  have hγ₂_ne : γ₂ ≠ β₀.val :=
    fun h ↦ (by simp [Fin.lt_def, q']; omega : i < q').ne'
      (cs.injective_rootInversions_word_of_isReduced hω h)
  have htake_p : ω.take p'.val = ωL.take p.val := by
    have hp_le : p.val ≤ i.val := by have hp := p.isLt; simp only [List.length_take] at hp; omega
    simp [ωL, p', List.take_take, Nat.min_eq_left hp_le]
  have hget_p : ω[p'.val] = ωL[p.val] := by simp [ωL, p', List.getElem_take]
  let γ₁₀ : cs.posGeometricRoots := ⟨γ₁, cs.rootInversions_subset_posGeometricRoots _ hγ₁_mem⟩
  let γ₂₀ : cs.posGeometricRoots := ⟨γ₂, cs.rootInversions_subset_posGeometricRoots _ hγ₂_mem⟩
  have hγ₁_refl : (cs.reflectionOfPosRoot γ₁₀ : W) =
      cs.wordProd (ωL.take p.val) * cs.simple ωL[p.val] * (cs.wordProd (ωL.take p.val))⁻¹ :=
    cs.reflectionOfPosRoot_coe_of_eq (by
      change cs.geometricRepresentation (cs.wordProd (ωL.take p.val))
        (Finsupp.single ωL[p.val] 1) = γ₁
      rw [← htake_p, ← hget_p])
  have htake_q : ω.take q'.val = (ωL ++ [ω[i.val]]) ++ (ωR.take q.val) := by
    have h1 : ωL ++ [ω[i.val]] = ω.take (i.val + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some]
    have h2 : ω.take q'.val = ω.take (i.val + 1) ++ (ω.drop (i.val + 1)).take q.val := by
      rw [← List.take_add, show i.val + 1 + q.val = q'.val from rfl]
    rw [h1, h2]
  have hget_q : ω[q'.val] = ωR[q.val] := by simp [ωR, q', List.getElem_drop]
  have hsplit_q : cs.wordProd (ω.take q'.val) =
      cs.wordProd (ωL ++ [ω[i.val]]) * cs.wordProd (ωR.take q.val) := by
    rw [htake_q, cs.wordProd_append]
  have hγ₂_drop :
      cs.geometricRepresentation (cs.wordProd (ωR.take q.val)) (Finsupp.single ωR[q.val] 1) =
        cs.geometricRepresentation (cs.wordProd (ωL ++ [ω[i.val]]))⁻¹ γ₂ := by
    change _ = cs.geometricRepresentation (cs.wordProd (ωL ++ [ω[i.val]]))⁻¹
      (cs.geometricRepresentation (cs.wordProd (ω.take q'.val)) (Finsupp.single ω[q'.val] 1))
    rw [hsplit_q, map_mul, mul_apply_eq_comp, Representation.inv_self_apply, hget_q]
  set δ₂ : B →₀ ℝ := cs.geometricRepresentation (cs.reflectionOfPosRoot β₀ : W) γ₂
  have hδ₂_eq : cs.geometricRepresentation v⁻¹ δ₂ =
      cs.geometricRepresentation (cs.wordProd (ωR.take q.val)) (Finsupp.single ωR[q.val] 1) := by
    have hprod_v : v⁻¹ * (cs.reflectionOfPosRoot β₀ : W) = (cs.wordProd (ωL ++ [ω[i.val]]))⁻¹ := by
      rw [hsβ, cs.wordProd_append, cs.wordProd_singleton]
      change v⁻¹ * (v * sI * v⁻¹) = (cs.wordProd ωL * cs.simple ω[i.val])⁻¹
      dsimp only [v, sI]; rw [mul_inv_rev, cs.inv_simple]; group
    change cs.geometricRepresentation v⁻¹
      (cs.geometricRepresentation (cs.reflectionOfPosRoot β₀ : W) γ₂) = _
    rw [← mul_apply_eq_comp, ← map_mul, hprod_v, hγ₂_drop]
  have hδ₂_pos_v : 0 < cs.geometricRepresentation v⁻¹ δ₂ := by
    rw [hδ₂_eq]
    have hq_mem : cs.geometricRepresentation (cs.wordProd (ωR.take q.val))
        (Finsupp.single ωR[q.val] 1) ∈ cs.rootInversions u :=
      (cs.rootInversions_wordProd_of_isReduced (hω.drop (i.val + 1))).symm ▸ ⟨q, rfl⟩
    exact (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp hq_mem).1).2
  have hγ₁_neg_v : cs.geometricRepresentation v⁻¹ γ₁ < 0 := by
    have hγ₁_in_v : γ₁ ∈ cs.rootInversions v := by
      refine (cs.rootInversions_wordProd_of_isReduced (hω.take i.val)).symm ▸ ⟨p, ?_⟩
      change cs.geometricRepresentation (cs.wordProd (ωL.take p.val))
        (Finsupp.single ωL[p.val] 1) = γ₁
      rw [← htake_p, ← hget_p]
    exact (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγ₁_in_v).2).2
  have hrefl_eq :
      cs.geometricRepresentation (cs.reflectionOfPosRoot β₀ : W) *
          cs.geometricRepresentation (cs.reflectionOfPosRoot γ₂₀ : W) *
          cs.geometricRepresentation (cs.reflectionOfPosRoot β₀ : W) =
        cs.geometricRepresentation (cs.reflectionOfPosRoot γ₁₀ : W) := by
    rw [← map_mul, ← map_mul]
    apply congrArg cs.geometricRepresentation
    set tR := cs.wordProd (ωR.take q.val) * cs.simple ωR[q.val] * (cs.wordProd (ωR.take q.val))⁻¹
    have hγ₂_refl : (cs.reflectionOfPosRoot γ₂₀ : W) =
        cs.wordProd (ωL ++ [ω[i.val]]) * tR * (cs.wordProd (ωL ++ [ω[i.val]]))⁻¹ := by
      have hconj := cs.reflectionOfPosRoot_coe_of_eq
        (u := cs.wordProd (ωL ++ [ω[i.val]]) * cs.wordProd (ωR.take q.val))
        (i := ωR[q.val]) (β := γ₂₀) (by
          change cs.geometricRepresentation
            (cs.wordProd (ωL ++ [ω[i.val]]) * cs.wordProd (ωR.take q.val))
            (Finsupp.single ωR[q.val] 1) = γ₂
          rw [map_mul, mul_apply_eq_comp, hγ₂_drop, Representation.self_inv_apply])
      rw [hconj]; dsimp only [tR]; group
    have hL_step := cs.wordProd_eraseIdx_eq_reflection_mul p
    have hR_conj := cs.wordProd_eq_conj_mul_wordProd_eraseIdx ωR q
    have hpq' : cs.wordProd ωL * cs.wordProd ωR =
        cs.wordProd (ωL.eraseIdx p.val) * cs.wordProd (ωR.eraseIdx q.val) := by
      simpa [cs.wordProd_append] using hpq
    have h_eq_L : (cs.reflectionOfPosRoot γ₁₀ : W) * cs.wordProd ωL = cs.wordProd ωL * tR := by
      apply mul_right_cancel (b := cs.wordProd (ωR.eraseIdx q.val))
      calc ((cs.reflectionOfPosRoot γ₁₀ : W) * cs.wordProd ωL) * cs.wordProd (ωR.eraseIdx q.val)
          = cs.wordProd (ωL.eraseIdx p.val) * cs.wordProd (ωR.eraseIdx q.val) := by
            rw [hγ₁_refl, ← hL_step]
        _ = cs.wordProd ωL * cs.wordProd ωR := hpq'.symm
        _ = (cs.wordProd ωL * tR) * cs.wordProd (ωR.eraseIdx q.val) := by
            rw [hR_conj]; dsimp only [tR]; group
    have h2 : (cs.reflectionOfPosRoot γ₁₀ : W) = cs.wordProd ωL * tR * (cs.wordProd ωL)⁻¹ := by
      calc (cs.reflectionOfPosRoot γ₁₀ : W)
          = ((cs.reflectionOfPosRoot γ₁₀ : W) * cs.wordProd ωL) * (cs.wordProd ωL)⁻¹ := by group
        _ = (cs.wordProd ωL * tR) * (cs.wordProd ωL)⁻¹ := by rw [h_eq_L]
    rw [h2, hγ₂_refl, hsβ, cs.wordProd_append, cs.wordProd_singleton]
    change (v * sI * v⁻¹) * ((v * sI) * tR * (v * sI)⁻¹) * (v * sI * v⁻¹) = v * tR * v⁻¹
    calc (v * sI * v⁻¹) * ((v * sI) * tR * (v * sI)⁻¹) * (v * sI * v⁻¹)
        = v * (sI * sI) * tR * v⁻¹ := by group
      _ = v * tR * v⁻¹ := by rw [cs.simple_mul_simple_self, mul_one]
  have hδ₂_eq_neg_γ₁ : δ₂ = -γ₁ := by
    rcases cs.eq_or_eq_neg_of_reflectionOfPosRoot_conj_eq hrefl_eq with hpos | hneg
    · exfalso
      have hv_eq := congrArg (cs.geometricRepresentation v⁻¹) hpos
      rw [hv_eq] at hδ₂_pos_v; exact lt_asymm hδ₂_pos_v hγ₁_neg_v
    · exact hneg
  have hform_rel : (2 * M.geometricForm β₀.val γ₂) • β₀.val = γ₁ + γ₂ := by
    have hrefl := cs.geometricRepresentation_reflectionOfPosRoot_apply β₀ γ₂
    change δ₂ = γ₂ - (2 * M.geometricForm β₀.val γ₂) • β₀.val at hrefl
    rw [hδ₂_eq_neg_γ₁] at hrefl
    calc (2 * M.geometricForm β₀.val γ₂) • β₀.val
        = γ₂ - (γ₂ - (2 * M.geometricForm β₀.val γ₂) • β₀.val) := by module
      _ = γ₂ - -γ₁ := by rw [← hrefl]
      _ = γ₁ + γ₂ := by module
  have hγ₁_pos : 0 < γ₁ := (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp hγ₁_mem).1).2
  have hγ₂_pos : 0 < γ₂ := (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp hγ₂_mem).1).2
  have hβ₀_pos : 0 < β₀.val := (cs.mem_posGeometricRoots.mp β₀.property).2
  have hcoeff_pos : 0 < 2 * M.geometricForm β₀.val γ₂ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0, zero_smul] at hform_rel; exact (add_pos hγ₁_pos hγ₂_pos).ne hform_rel
    · exact lt_asymm (add_pos hγ₁_pos hγ₂_pos) (hform_rel ▸ smul_neg_of_neg_of_pos hlt hβ₀_pos)
  set r : ℝ≥0 := ⟨(2 * M.geometricForm β₀.val γ₂)⁻¹, (inv_pos.mpr hcoeff_pos).le⟩
  refine cs.mem_rootCone.mpr ⟨(cs.mem_rootInversions.mp hβ).1, ?_⟩
  have hβ_eq : r • (γ₁ + γ₂) = β₀.val := by
    change ((2 * M.geometricForm β₀.val γ₂)⁻¹ : ℝ) • (γ₁ + γ₂) = β₀.val
    rw [← hform_rel, smul_smul, inv_mul_cancel₀ hcoeff_pos.ne', one_smul]
  have hmem_span : r • (γ₁ + γ₂) ∈
      Submodule.span ℝ≥0 (cs.rootInversions (cs.wordProd ω) \ {β₀.val}) :=
    Submodule.smul_mem _ r (Submodule.add_mem _
      (Submodule.subset_span ⟨hγ₁_mem, hγ₁_ne⟩) (Submodule.subset_span ⟨hγ₂_mem, hγ₂_ne⟩))
  rwa [hβ_eq] at hmem_span

/-- **Dyer (1994) extreme-ray characterization, short implication**: if `β ∈ cs.shortInversions w`,
then `β` does not lie in the root cone of `cs.rootInversions w \ {β}`. -/
theorem notMem_rootCone_sdiff_of_mem_shortInversions {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.shortInversions w) :
    β ∉ cs.rootCone (cs.rootInversions w \ {β}) := by
  classical
  intro hcone
  obtain ⟨hβ_pos, hspan⟩ := cs.mem_rootCone.mp hcone
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hβ_inv : β ∈ cs.rootInversions (cs.wordProd ω) :=
    cs.shortInversions_subset_rootInversions _ hβ
  obtain ⟨i, hi_eq⟩ := Set.mem_range.mp ((cs.rootInversions_wordProd_of_isReduced hω) ▸ hβ_inv)
  subst hi_eq
  set β₀ : cs.posGeometricRoots := ⟨_, hβ_pos⟩
  set sβ := (cs.reflectionOfPosRoot β₀ : W)
  set y := sβ * cs.wordProd ω
  have hsplit := cs.wordProd_eq_take_mul_simple_mul_drop ω i
  have hsβ_eq : sβ = cs.wordProd (ω.take i.val) * cs.simple ω[i.val] *
      (cs.wordProd (ω.take i.val))⁻¹ := cs.reflectionOfPosRoot_coe_of_eq rfl
  have hy_prod : y = cs.wordProd (ω.eraseIdx i.val) := by
    rw [cs.wordProd_eraseIdx_eq_take_mul_drop ω i]
    change sβ * cs.wordProd ω = _
    rw [hsβ_eq, hsplit]
    calc (cs.wordProd (ω.take i.val) * cs.simple ω[i.val] * (cs.wordProd (ω.take i.val))⁻¹) *
          (cs.wordProd (ω.take i.val) * cs.simple ω[i.val] * cs.wordProd (ω.drop (i.val + 1)))
        = cs.wordProd (ω.take i.val) * (cs.simple ω[i.val] * cs.simple ω[i.val]) *
            cs.wordProd (ω.drop (i.val + 1)) := by group
      _ = cs.wordProd (ω.take i.val) * cs.wordProd (ω.drop (i.val + 1)) := by
          rw [cs.simple_mul_simple_self, mul_one]
  have hy_red : cs.IsReduced (ω.eraseIdx i.val) := by
    have hy_len : cs.length y + 1 = cs.length (cs.wordProd ω) := hβ.2
    rw [IsReduced, ← hy_prod, List.length_eraseIdx_of_lt i.isLt, ← hω.eq]; omega
  set v := cs.wordProd (ω.take i.val)
  set sI := cs.simple ω[i.val]
  set u := cs.wordProd (ω.drop (i.val + 1))
  have hy_len_add : cs.length (v * u) = cs.length v + cs.length u := by
    rw [← cs.wordProd_eraseIdx_eq_take_mul_drop ω i, hy_red.eq, (hω.take i.val).eq,
      (hω.drop (i.val + 1)).eq, List.length_eraseIdx_of_lt i.isLt, List.length_take,
      List.length_drop, Nat.min_eq_left i.isLt.le]; omega
  have hvs : v * sI = cs.wordProd (ω.take (i.val + 1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
      cs.wordProd_append, cs.wordProd_singleton]
  have hw_len_add : cs.length ((v * sI) * u) = cs.length (v * sI) + cs.length u := by
    have hw_eq : (v * sI) * u = cs.wordProd ω := by
      rw [hvs, ← cs.wordProd_append, List.take_append_drop]
    rw [hw_eq, hω.eq, hvs, (hω.take (i.val + 1)).eq, (hω.drop (i.val + 1)).eq,
      List.length_take, List.length_drop, Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]; omega
  have hv_len_add : cs.length (v * sI) = cs.length v + 1 := by
    rw [hvs, (hω.take (i.val + 1)).eq, (hω.take i.val).eq, List.length_take, List.length_take,
      Nat.min_eq_left (Nat.succ_le_of_lt i.isLt), Nat.min_eq_left i.isLt.le]
  have hw_invs : cs.rootInversions (cs.wordProd ω) =
      insert β₀.val (cs.rootInversions v) ∪
        cs.geometricRepresentation (v * sI) '' cs.rootInversions u := by
    rw [show cs.wordProd ω = (v * sI) * u from hsplit,
      (cs.rootInversions_mul_of_length_add hw_len_add).1,
      cs.rootInversions_mul_simple_of_not_isRightDescent (cs.not_isRightDescent_iff.mpr hv_len_add)]
  have hy_invs : cs.rootInversions y =
      cs.rootInversions v ∪ cs.geometricRepresentation v '' cs.rootInversions u := by
    rw [hy_prod, cs.wordProd_eraseIdx_eq_take_mul_drop ω i]
    exact (cs.rootInversions_mul_of_length_add hy_len_add).1
  have hdiff_sub : cs.rootInversions (cs.wordProd ω) \ {β₀.val} ⊆
      cs.rootInversions v ∪ cs.geometricRepresentation (v * sI) '' cs.rootInversions u := by
    intro γ ⟨hγ, hne⟩; rw [hw_invs] at hγ
    rcases hγ with hL | hR
    · rcases Set.mem_insert_iff.mp hL with rfl | hLv
      · exact absurd rfl hne
      · exact Or.inl hLv
    · exact Or.inr hR
  have hspan' : β₀.val ∈ Submodule.span ℝ≥0
      (cs.rootInversions v ∪ cs.geometricRepresentation (v * sI) '' cs.rootInversions u) :=
    Submodule.span_mono hdiff_sub hspan
  rw [Submodule.span_union, Submodule.mem_sup] at hspan'
  obtain ⟨a, ha, b, hb, hab⟩ := hspan'
  have hsub_v_y : cs.rootInversions v ⊆ cs.rootInversions y := hy_invs ▸ Set.subset_union_left
  have ha_nonneg : 0 ≤ a := span_nnreal_nonneg_of_forall
    (fun _ hγ ↦ (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp hγ).1).2.le) ha
  have ha_y : cs.geometricRepresentation y⁻¹ a ≤ 0 :=
    cs.span_nnreal_geometricRepresentation_nonpos_of_forall y
      (fun _ hγ ↦ (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp (hsub_v_y hγ)).2).2.le) ha
  have hsβ_b_span : cs.geometricRepresentation sβ b ∈
      Submodule.span ℝ≥0 (cs.geometricRepresentation v '' cs.rootInversions u) := by
    have hmap : cs.geometricRepresentation sβ ''
        (cs.geometricRepresentation (v * sI) '' cs.rootInversions u) =
        cs.geometricRepresentation v '' cs.rootInversions u := by
      ext x; simp only [Set.mem_image, exists_exists_and_eq_and]
      refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
      rw [← mul_apply_eq_comp, ← map_mul, hsβ_eq]
      rw [show (v * sI * v⁻¹) * (v * sI) = v by
        calc (v * sI * v⁻¹) * (v * sI) = v * (sI * sI) := by group
          _ = v := by rw [cs.simple_mul_simple_self, mul_one]]
    have hmap_span : (Submodule.span ℝ≥0
        (cs.geometricRepresentation (v * sI) '' cs.rootInversions u)).map
          ((cs.geometricRepresentation sβ).restrictScalars ℝ≥0) =
        Submodule.span ℝ≥0 (cs.geometricRepresentation v '' cs.rootInversions u) := by
      rw [Submodule.map_span]; congr 1
    exact hmap_span ▸ Submodule.mem_map_of_mem hb
  have hsub_u_y : cs.geometricRepresentation v '' cs.rootInversions u ⊆ cs.rootInversions y :=
    hy_invs ▸ Set.subset_union_right
  have hsβ_b_nonneg : 0 ≤ cs.geometricRepresentation sβ b := span_nnreal_nonneg_of_forall
    (fun _ hγ ↦ (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp (hsub_u_y hγ)).1).2.le)
    hsβ_b_span
  have hsβ_b_y : cs.geometricRepresentation y⁻¹ (cs.geometricRepresentation sβ b) ≤ 0 :=
    cs.span_nnreal_geometricRepresentation_nonpos_of_forall y
      (fun _ hγ ↦ (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp (hsub_u_y hγ)).2).2.le)
      hsβ_b_span
  set vec : B →₀ ℝ := a + cs.geometricRepresentation sβ b
  have hvec_eq : vec = (1 - 2 * M.geometricForm β₀.val b) • β₀.val := by
    calc vec = a + (b - (2 * M.geometricForm β₀.val b) • β₀.val) := by
          dsimp [vec]; rw [cs.geometricRepresentation_reflectionOfPosRoot_apply β₀ b]
      _ = (a + b) - (2 * M.geometricForm β₀.val b) • β₀.val := by module
      _ = (1 - 2 * M.geometricForm β₀.val b) • β₀.val := by rw [hab]; module
  have hvec_nonneg : 0 ≤ vec := add_nonneg ha_nonneg hsβ_b_nonneg
  have hvec_y : cs.geometricRepresentation y⁻¹ vec ≤ 0 := by
    rw [show vec = a + cs.geometricRepresentation sβ b from rfl, map_add]
    exact add_nonpos ha_y hsβ_b_y
  have hβ₀_pos := cs.mem_posGeometricRoots.mp β₀.property
  have hy_β_pos : 0 < cs.geometricRepresentation y⁻¹ β₀.val := by
    have hy_inv : y⁻¹ = (cs.wordProd ω)⁻¹ * sβ := by
      rw [show y = sβ * cs.wordProd ω from rfl, mul_inv_rev,
          (cs.reflectionOfPosRoot β₀).property.inv]
    have hsβ_β : cs.geometricRepresentation sβ β₀.val = -β₀.val := by
      rw [cs.geometricRepresentation_reflectionOfPosRoot_apply β₀,
        cs.geometricForm_self_of_mem_geometricRoots hβ₀_pos.1]; module
    rw [hy_inv, map_mul, mul_apply_eq_comp, hsβ_β, map_neg, neg_pos]
    exact (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hβ_inv).2).2
  have hcoeff_nonneg : 0 ≤ 1 - 2 * M.geometricForm β₀.val b := by
    by_contra! hlt
    exact (lt_of_lt_of_le (hvec_eq ▸ smul_neg_of_neg_of_pos hlt hβ₀_pos.2) hvec_nonneg).false
  have hcoeff_nonpos : 1 - 2 * M.geometricForm β₀.val b ≤ 0 := by
    by_contra! hgt
    have hpos : 0 < cs.geometricRepresentation y⁻¹ vec := by
      rw [hvec_eq, map_smul]; exact smul_pos hgt hy_β_pos
    exact (lt_of_le_of_lt hvec_y hpos).false
  have hvec_zero : vec = 0 := by
    rw [hvec_eq, le_antisymm hcoeff_nonpos hcoeff_nonneg, zero_smul]
  have ha_zero : a = 0 :=
    le_antisymm (hvec_zero ▸ le_add_of_nonneg_right hsβ_b_nonneg : a ≤ 0) ha_nonneg
  have hb_zero : b = 0 := by
    have hsβ_b_zero : cs.geometricRepresentation sβ b = 0 := by
      have h1 : a + cs.geometricRepresentation sβ b = 0 := hvec_zero; rwa [ha_zero, zero_add] at h1
    have h1 := congrArg (cs.geometricRepresentation sβ) hsβ_b_zero
    rwa [← mul_apply_eq_comp, ← map_mul, (cs.reflectionOfPosRoot β₀).property.mul_self, map_one,
      one_apply_eq_self, map_zero] at h1
  exact (ne_of_gt hβ₀_pos.2) (by rw [← hab, ha_zero, hb_zero, add_zero])

private lemma eq_one_of_smul_eq_of_mem_posGeometricRoots {β γ : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) (hγ : γ ∈ cs.posGeometricRoots) {r : ℝ} (hr : 0 ≤ r)
    (heq : r • β = γ) : r = 1 := by
  have hnormβ : M.geometricForm β β = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hβ).1
  have hnormγ : M.geometricForm γ γ = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hγ).1
  have hsq : r * r = 1 := by
    have h1 := hnormγ
    rw [← heq, map_smul, map_smul, LinearMap.smul_apply, hnormβ, smul_eq_mul, smul_eq_mul,
      mul_one] at h1
    exact h1
  rcases mul_self_eq_one_iff.mp hsq with rfl | rfl
  · rfl
  · linarith

/-- **Dyer (1994) extreme-ray characterization, spanning theorem**: the root cone of the short
inversions of `w` is the full root inversion set `cs.rootInversions w`. -/
theorem rootCone_shortInversions_eq_rootInversions (w : W) :
    cs.rootCone (cs.shortInversions w) = cs.rootInversions w := by
  suffices h : ∀ n : ℕ, ∀ A : Set (B →₀ ℝ),
      cs.shortInversions w ⊆ A → A ⊆ cs.rootInversions w →
      cs.rootCone A = cs.rootInversions w → (A \ cs.shortInversions w).ncard = n →
      cs.rootCone (cs.shortInversions w) = cs.rootInversions w from
    h (cs.rootInversions w \ cs.shortInversions w).ncard (cs.rootInversions w)
      (cs.shortInversions_subset_rootInversions w) Set.Subset.rfl
      (cs.rootCone_rootInversions w) rfl
  intro n; induction n with
  | zero =>
    intro A hsubA hAinv _ hcard
    have hfin : (A \ cs.shortInversions w).Finite :=
      ((cs.finite_rootInversions w).subset hAinv).sdiff
    rwa [← Set.Subset.antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hfin).mp hcard)) hsubA]
  | succ n ih =>
    intro A hsubA hAinv hcone hcard
    have hfin : (A \ cs.shortInversions w).Finite :=
      ((cs.finite_rootInversions w).subset hAinv).sdiff
    obtain ⟨β, hβA, hβ_not_short⟩ := (Set.ncard_pos hfin).mp (by omega)
    have hβ_inv : β ∈ cs.rootInversions w := hAinv hβA
    have hβ_pos := cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp hβ_inv).1
    have hβ_cone_sdiff :=
      cs.mem_rootCone_sdiff_of_mem_rootInversions_notMem_shortInversions hβ_inv hβ_not_short
    have hβ_cone_A_sdiff : β ∈ cs.rootCone (A \ {β}) := by
      have hspan_insert : A ⊆ insert β (A \ {β}) := fun x hx ↦ by
        by_cases hxb : x = β
        · exact Or.inl hxb
        · exact Or.inr ⟨hx, hxb⟩
      obtain ⟨f, t, ht_sub, _, hsum⟩ :=
        Submodule.mem_span_iff_exists_finset_subset.mp (cs.mem_rootCone.mp hβ_cone_sdiff).2
      have hdecomp : ∀ γ : B →₀ ℝ, γ ∈ t →
          ∃ (c : ℝ≥0) (v : B →₀ ℝ), v ∈ Submodule.span ℝ≥0 (A \ {β}) ∧ c • β + v = γ := by
        intro γ hγt
        have hγ_cone : γ ∈ cs.rootCone A := by rw [hcone]; exact (ht_sub hγt).1
        have hγ_span : γ ∈ Submodule.span ℝ≥0 (insert β (A \ {β})) :=
          Submodule.span_mono hspan_insert (cs.mem_rootCone.mp hγ_cone).2
        rw [Submodule.mem_span_insert] at hγ_span
        obtain ⟨c, v, hv, rfl⟩ := hγ_span; exact ⟨c, v, hv, rfl⟩
      choose c v hv hcv using fun γ (hγ : γ ∈ t) ↦ hdecomp γ hγ
      set c_tot : ℝ≥0 := ∑ γ ∈ t.attach, f γ.val * c γ.val γ.property
      set v_tot : B →₀ ℝ := ∑ γ ∈ t.attach, f γ.val • v γ.val γ.property
      have hv_tot_mem : v_tot ∈ Submodule.span ℝ≥0 (A \ {β}) :=
        Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ (hv γ.val γ.property)
      have hA_sdiff_nonneg : ∀ x ∈ A \ {β}, (0 : B →₀ ℝ) ≤ x := fun x hx ↦
        (cs.mem_posGeometricRoots.mp (cs.mem_rootInversions.mp (hAinv hx.1)).1).2.le
      have hv_tot_nonneg : 0 ≤ v_tot := span_nnreal_nonneg_of_forall hA_sdiff_nonneg hv_tot_mem
      have htot_eq : c_tot • β + v_tot = β := by
        calc c_tot • β + v_tot
            = (∑ γ ∈ t.attach, (f γ.val * c γ.val γ.property) • β) +
                (∑ γ ∈ t.attach, f γ.val • v γ.val γ.property) := by rw [Finset.sum_smul]
          _ = ∑ γ ∈ t.attach, f γ.val • (c γ.val γ.property • β + v γ.val γ.property) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun γ _ ↦ by rw [smul_add, mul_smul]
          _ = ∑ γ ∈ t.attach, f γ.val • γ.val :=
              Finset.sum_congr rfl fun γ _ ↦ by rw [hcv γ.val γ.property]
          _ = β := (Finset.sum_attach t (fun γ ↦ f γ • γ)).trans hsum
      have hc_lt : c_tot < 1 := by
        by_contra! hge
        have hdiff_zero : ((c_tot : ℝ) - 1) • β + v_tot = 0 := by
          have h1 : (c_tot : ℝ) • β + v_tot = β := htot_eq
          calc ((c_tot : ℝ) - 1) • β + v_tot = ((c_tot : ℝ) • β + v_tot) - β := by module
            _ = 0 := by rw [h1, sub_self]
        have h1_zero : ((c_tot : ℝ) - 1) • β = 0 :=
          le_antisymm (hdiff_zero ▸ le_add_of_nonneg_right hv_tot_nonneg)
            (smul_nonneg (sub_nonneg.mpr (by exact_mod_cast hge)) hβ_pos.2.le)
        have hc_eq_one : (c_tot : ℝ) = 1 := by
          rcases smul_eq_zero.mp h1_zero with h0 | hβ0
          · linarith
          · exact absurd hβ0 (ne_of_gt hβ_pos.2)
        have hv_zero : v_tot = 0 := by
          rw [hc_eq_one, sub_self, zero_smul, zero_add] at hdiff_zero; exact hdiff_zero
        have hv_each_zero : ∀ γ ∈ t.attach, f γ.val • v γ.val γ.property = 0 := fun γ hγ ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ smul_nonneg (f x.val).val_nonneg
            (span_nnreal_nonneg_of_forall hA_sdiff_nonneg (hv x.val x.property))).mp hv_zero γ hγ
        have hpos_term : ∃ γ ∈ t.attach, f γ.val ≠ 0 := by
          by_contra! hall
          have hc0 : (c_tot : ℝ) = 0 := by
            simp only [c_tot, NNReal.coe_sum, NNReal.coe_mul]
            exact Finset.sum_eq_zero fun γ hγ ↦ by simp [hall γ hγ]
          linarith
        obtain ⟨⟨γ, hγt⟩, _, hfne⟩ := hpos_term
        have hv0 : v γ hγt = 0 :=
          (smul_eq_zero.mp (hv_each_zero ⟨γ, hγt⟩ (Finset.mem_attach _ _))).resolve_left hfne
        have hγ_eq : ((c γ hγt : ℝ)) • β = γ := by
          have := hcv γ hγt; rwa [hv0, add_zero] at this
        have hcγ_one : (c γ hγt : ℝ) = 1 :=
          cs.eq_one_of_smul_eq_of_mem_posGeometricRoots
            (cs.mem_rootInversions.mp hβ_inv).1 (cs.mem_rootInversions.mp (ht_sub hγt).1).1
            (c γ hγt).val_nonneg hγ_eq
        exact (ht_sub hγt).2 (Set.mem_singleton_iff.mpr (by rw [← hγ_eq, hcγ_one, one_smul]))
      set r_inv : ℝ≥0 :=
        ⟨(1 - (c_tot : ℝ))⁻¹, (inv_pos.mpr (sub_pos.mpr (by exact_mod_cast hc_lt))).le⟩
      refine cs.mem_rootCone.mpr ⟨(cs.mem_rootInversions.mp hβ_inv).1, ?_⟩
      have hβ_eq : r_inv • v_tot = β := by
        have hv_eq : v_tot = (1 - (c_tot : ℝ)) • β := by
          calc v_tot = β - (c_tot : ℝ) • β := eq_sub_of_add_eq' htot_eq
            _ = (1 - (c_tot : ℝ)) • β := by module
        change ((1 - (c_tot : ℝ))⁻¹ : ℝ) • v_tot = β
        rw [hv_eq, smul_smul,
          inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast hc_lt)).symm), one_smul]
      have hmem_span : r_inv • v_tot ∈ Submodule.span ℝ≥0 (A \ {β}) :=
        Submodule.smul_mem _ r_inv hv_tot_mem
      rwa [hβ_eq] at hmem_span
    have hcone_sdiff : cs.rootCone (A \ {β}) = cs.rootInversions w := by
      rw [← hcone]
      apply Set.Subset.antisymm (cs.rootCone_mono Set.sdiff_subset)
      rw [← cs.rootCone_rootCone (A \ {β})]
      refine cs.rootCone_mono fun γ hγA ↦ ?_
      by_cases hγβ : γ = β
      · exact hγβ ▸ hβ_cone_A_sdiff
      · exact cs.subset_rootCone
          (fun x (hx : x ∈ A \ {β}) ↦ (cs.mem_rootInversions.mp (hAinv hx.1)).1) ⟨hγA, hγβ⟩
    have hsub_sdiff : cs.shortInversions w ⊆ A \ {β} := fun γ hγ ↦
      ⟨hsubA hγ, fun heq ↦ hβ_not_short (heq ▸ hγ)⟩
    have hcard_sdiff : ((A \ {β}) \ cs.shortInversions w).ncard = n := by
      have heq_set : (A \ {β}) \ cs.shortInversions w = (A \ cs.shortInversions w) \ {β} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      have hβ_mem_sdiff : β ∈ A \ cs.shortInversions w := ⟨hβA, hβ_not_short⟩
      rw [heq_set, Set.ncard_sdiff_singleton_of_mem hβ_mem_sdiff, hcard]; omega
    exact ih (A \ {β}) hsub_sdiff (Set.sdiff_subset.trans hAinv) hcone_sdiff hcard_sdiff

/-- **Dyer (1994) extreme-ray characterization of short inversions**: a root inversion
`β ∈ cs.rootInversions w` is a short inversion if and only if it does not lie in the root cone of
`cs.rootInversions w \ {β}`. -/
theorem mem_shortInversions_iff_notMem_rootCone_sdiff {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.rootInversions w) :
    β ∈ cs.shortInversions w ↔ β ∉ cs.rootCone (cs.rootInversions w \ {β}) :=
  ⟨cs.notMem_rootCone_sdiff_of_mem_shortInversions,
    fun hnot ↦ by_contra fun hns ↦
      hnot (cs.mem_rootCone_sdiff_of_mem_rootInversions_notMem_shortInversions hβ hns)⟩

/-- Any subset `A : Set (B →₀ ℝ)` satisfies
`cs.rootInversions w = cs.rootCone (cs.rootInversions w ∩ A)` if and only if
`cs.shortInversions w ⊆ A`. -/
theorem rootInversions_eq_rootCone_inter_iff {w : W} {A : Set (B →₀ ℝ)} :
    cs.rootInversions w = cs.rootCone (cs.rootInversions w ∩ A) ↔ cs.shortInversions w ⊆ A := by
  refine ⟨fun heq β hβ ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnotA
    have hsub : cs.rootInversions w ∩ A ⊆ cs.rootInversions w \ {β} := fun _ ⟨hγ, hγA⟩ ↦
      ⟨hγ, fun hgb ↦ hnotA (hgb ▸ hγA)⟩
    have hβ_inv : β ∈ cs.rootInversions w := cs.shortInversions_subset_rootInversions w hβ
    have hβ_cone : β ∈ cs.rootCone (cs.rootInversions w \ {β}) :=
      cs.rootCone_mono hsub (heq ▸ hβ_inv)
    exact cs.notMem_rootCone_sdiff_of_mem_shortInversions hβ hβ_cone
  · apply Set.Subset.antisymm
    · conv_lhs => rw [← cs.rootCone_shortInversions_eq_rootInversions w]
      exact cs.rootCone_mono fun β hβ ↦ ⟨cs.shortInversions_subset_rootInversions w hβ, hsub hβ⟩
    · conv_rhs => rw [← cs.rootCone_rootInversions w]
      exact cs.rootCone_mono Set.inter_subset_left

/-- A subset `A ⊆ cs.rootInversions w` spans `cs.rootInversions w` via `cs.rootCone A` if and
only if `cs.shortInversions w ⊆ A`. -/
theorem rootInversions_eq_rootCone_iff {w : W} {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.rootInversions w) :
    cs.rootInversions w = cs.rootCone A ↔ cs.shortInversions w ⊆ A := by
  simpa [Set.inter_eq_self_of_subset_right hA] using
    cs.rootInversions_eq_rootCone_inter_iff (w := w) (A := A)

end RootConeAndShortInversions

/-! ### Non-vacuity witnesses on `A₂` (`S₃`) and `I₂(∞)` -/

section NonVacuity

private lemma not_isRightDescent_permThree_simple (a b : Fin (3 - 1)) (hab : a ≠ b) :
    ¬ (TauCeti.permCoxeterSystem 3).IsRightDescent ((TauCeti.permCoxeterSystem 3).simple a) b := by
  rw [TauCeti.isRightDescent_permCoxeterSystem_iff, TauCeti.permCoxeterSystem_simple,
    Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
    TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_strand,
    TauCeti.BraidGroup.val_strandSucc]
  fin_cases a <;> fin_cases b <;> simp_all

private lemma length_permThree_s010 :
    (TauCeti.permCoxeterSystem 3).length
      ((TauCeti.permCoxeterSystem 3).simple ⟨0, by decide⟩ *
        (TauCeti.permCoxeterSystem 3).simple ⟨1, by decide⟩ *
        (TauCeti.permCoxeterSystem 3).simple ⟨0, by decide⟩) = 3 := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := ⟨0, by decide⟩
  let i1 : Fin (3 - 1) := ⟨1, by decide⟩
  have hlen01 : cs.length (cs.simple i0 * cs.simple i1) = 2 := by
    rw [cs.not_isRightDescent_iff.mp (not_isRightDescent_permThree_simple i0 i1 (by decide)),
      cs.length_simple]
  have h010 : ¬ cs.IsRightDescent (cs.simple i0 * cs.simple i1) i0 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple, Fin.lt_def,
      TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    simp [i0, i1]
  rw [cs.not_isRightDescent_iff.mp h010, hlen01]

/-- Non-vacuity witness on `A₂ = S₃` (`TauCeti.permCoxeterSystem 3`): for `w = s₀ s₁ s₀`,
`cs.shortInversions w = {α₀, α₁}` is strictly contained in
`cs.rootInversions w = {α₀, α₁, α₀ + α₁}`. -/
theorem exists_shortInversions_ssubset_rootInversions_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ w : Equiv.Perm (Fin 3),
      cs.shortInversions w ⊂ cs.rootInversions w ∧
      (cs.rootInversions w).ncard = 3 ∧
      (cs.shortInversions w).ncard = 2 := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := 0; let i1 : Fin (3 - 1) := 1
  let w : Equiv.Perm (Fin 3) := cs.simple i0 * cs.simple i1 * cs.simple i0
  have hred : cs.IsReduced [i0, i1, i0] := by
    rw [IsReduced, List.length_cons, List.length_cons, List.length_singleton,
      cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, ← mul_assoc]
    exact length_permThree_s010
  have hw_eq : cs.wordProd [i0, i1, i0] = w := by
    rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, ← mul_assoc]
  have hcard3 : (cs.rootInversions w).ncard = 3 := by
    rw [cs.ncard_rootInversions]; exact length_permThree_s010
  have hcos : Real.cos (Real.pi / (CoxeterMatrix.A (3 - 1) i0 i1 : ℝ)) = 1 / 2 := by
    rw [show CoxeterMatrix.A (3 - 1) i0 i1 = 3 by decide, Nat.cast_ofNat, Real.cos_pi_div_three]
  have hr1 : cs.geometricRepresentation (cs.simple i0) (Finsupp.single i1 1) =
      Finsupp.single i0 1 + Finsupp.single i1 1 := by
    rw [cs.geometricRepresentation_simple]
    have hpair := (CoxeterMatrix.A (3 - 1)).geometricReflection_apply_pair i0 i1 0 1
    simp only [zero_smul, zero_add, one_smul, sub_zero, hcos] at hpair
    norm_num at hpair; simpa [one_smul] using hpair
  have hr2 : cs.geometricRepresentation (cs.simple i0 * cs.simple i1) (Finsupp.single i0 1) =
      Finsupp.single i1 1 := by
    rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
      cs.geometricRepresentation_simple]
    have h1 := (CoxeterMatrix.A (3 - 1)).geometricReflection_apply_pair i1 i0 0 1
    simp only [zero_smul, zero_add, one_smul, sub_zero,
      show CoxeterMatrix.A (3 - 1) i1 i0 = 3 by decide, Nat.cast_ofNat,
      Real.cos_pi_div_three] at h1
    norm_num at h1
    have h2 : (CoxeterMatrix.A (3 - 1)).geometricReflection i1 (Finsupp.single i0 1) =
        Finsupp.single i1 1 + Finsupp.single i0 1 := by simpa [one_smul] using h1
    have hs01 : (CoxeterMatrix.A (3 - 1)).geometricReflection i0 (Finsupp.single i1 1) =
        Finsupp.single i0 1 + Finsupp.single i1 1 := by
      simpa [cs.geometricRepresentation_simple] using hr1
    rw [h2, map_add, (CoxeterMatrix.A (3 - 1)).geometricReflection_apply_single_self, hs01]; abel
  have hr_sum_inv : Finsupp.single i0 1 + Finsupp.single i1 1 ∈ cs.rootInversions w := by
    rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred]
    exact ⟨⟨1, by decide⟩, by simpa [List.take] using hr1⟩
  have hr0_inv : Finsupp.single i0 1 ∈ cs.rootInversions w := by
    rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred]; exact ⟨⟨0, by decide⟩, by simp⟩
  have hr1_inv : Finsupp.single i1 1 ∈ cs.rootInversions w := by
    rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred]
    exact ⟨⟨2, by decide⟩, by simpa [List.take, cs.wordProd_cons, cs.wordProd_singleton] using hr2⟩
  have hr0_short : Finsupp.single i0 1 ∈ cs.shortInversions w := by
    refine cs.leftDescentRoots_subset_shortInversions w ⟨i0, ?_, rfl⟩
    rw [cs.isLeftDescent_iff, show cs.simple i0 * w = cs.simple i1 * cs.simple i0 by
      dsimp [w]; rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul],
      cs.not_isRightDescent_iff.mp (not_isRightDescent_permThree_simple i1 i0 (by decide)),
      cs.length_simple]
    exact length_permThree_s010.symm
  have hr1_short : Finsupp.single i1 1 ∈ cs.shortInversions w := by
    refine cs.leftDescentRoots_subset_shortInversions w ⟨i1, ?_, rfl⟩
    have hbraid : cs.simple i0 * cs.simple i1 * cs.simple i0 =
        cs.simple i1 * cs.simple i0 * cs.simple i1 := by
      dsimp only [cs]; rw [TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple]
      exact TauCeti.BraidGroup.transposition_braid (Or.inl rfl)
    rw [cs.isLeftDescent_iff, show cs.simple i1 * w = cs.simple i0 * cs.simple i1 by
      dsimp [w]; rw [hbraid, ← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul],
      cs.not_isRightDescent_iff.mp (not_isRightDescent_permThree_simple i0 i1 (by decide)),
      cs.length_simple]
    exact length_permThree_s010.symm
  have hr_sum_not_short : Finsupp.single i0 1 + Finsupp.single i1 1 ∉ cs.shortInversions w := by
    rw [cs.mem_shortInversions_iff_notMem_rootCone_sdiff hr_sum_inv, not_not]
    refine cs.mem_rootCone.mpr ⟨(cs.mem_rootInversions.mp hr_sum_inv).1, ?_⟩
    exact Submodule.add_mem _ (Submodule.subset_span ⟨hr0_inv, by simp⟩)
      (Submodule.subset_span ⟨hr1_inv, by simp⟩)
  have hshort_eq : cs.shortInversions w = {Finsupp.single i0 1, Finsupp.single i1 1} := by
    ext β; refine ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
    · have hβ_inv := cs.shortInversions_subset_rootInversions w hβ
      rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred] at hβ_inv
      obtain ⟨⟨k, hk_lt⟩, hk⟩ := Set.mem_range.mp hβ_inv; rw [← hk] at hβ ⊢
      rcases k with _ | _ | _ | k
      · exact Or.inl (by simp)
      · rw [show cs.geometricRepresentation (cs.wordProd ([i0, i1, i0].take 1))
            (Finsupp.single [i0, i1, i0][1] 1) = Finsupp.single i0 1 + Finsupp.single i1 1 by
          simpa [List.take] using hr1] at hβ
        exact absurd hβ hr_sum_not_short
      · exact Or.inr (by simpa [List.take, cs.wordProd_cons, cs.wordProd_singleton] using hr2)
      · simp only [List.length_cons, List.length_nil] at hk_lt; omega
    · rcases hβ with rfl | rfl <;> assumption
  refine ⟨w, ⟨cs.shortInversions_subset_rootInversions w, fun hsub ↦
    hr_sum_not_short (hsub hr_sum_inv)⟩, hcard3, ?_⟩
  rw [hshort_eq, Set.ncard_pair fun h ↦ by have := congrArg (· i0) h; simp [i0, i1] at this]

/-- Non-vacuity witness on `I₂(∞)` (`CoxeterMatrix.infiniteDihedral`): for `w = s₀ s₁ s₀`,
`cs.shortInversions w` has cardinality `2` while `cs.rootInversions w` has cardinality `3`, so
`cs.shortInversions w ⊂ cs.rootInversions w`. -/
theorem exists_shortInversions_ssubset_rootInversions_infiniteDihedral :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    ∃ w : CoxeterMatrix.infiniteDihedral.Group,
      cs.shortInversions w ⊂ cs.rootInversions w ∧
      (cs.rootInversions w).ncard = 3 ∧
      (cs.shortInversions w).ncard = 2 := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  let w : CoxeterMatrix.infiniteDihedral.Group := cs.simple 0 * cs.simple 1 * cs.simple 0
  have hM01 : CoxeterMatrix.infiniteDihedral 0 1 = 0 := by
    simp [CoxeterMatrix.infiniteDihedral_apply]
  have hM10 : CoxeterMatrix.infiniteDihedral 1 0 = 0 := by
    simp [CoxeterMatrix.infiniteDihedral_apply]
  have hred : cs.IsReduced ([0, 1, 0] : List (Fin 2)) := by
    simpa [alternatingWord] using
      cs.isReduced_alternatingWord (i := 1) (i' := 0) (m := 3) (.inr hM10)
  have hw_eq : cs.wordProd ([0, 1, 0] : List (Fin 2)) = w := by
    rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, ← mul_assoc]
  have hlen3 : cs.length w = 3 := by rw [← hw_eq, hred.eq]; decide
  have hcard3 : (cs.rootInversions w).ncard = 3 := by rw [cs.ncard_rootInversions, hlen3]
  have hcos : Real.cos (Real.pi / (CoxeterMatrix.infiniteDihedral 0 1 : ℝ)) = 1 := by
    rw [hM01, Nat.cast_zero, div_zero, Real.cos_zero]
  have hr1 : cs.geometricRepresentation (cs.simple 0) (Finsupp.single 1 1) =
      (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [cs.geometricRepresentation_simple]
    have hpair := CoxeterMatrix.infiniteDihedral.geometricReflection_apply_pair 0 1 0 1
    simp only [zero_smul, zero_add, one_smul, sub_zero, hcos] at hpair
    norm_num at hpair; simpa [one_smul] using hpair
  have hr2 : cs.geometricRepresentation (cs.simple 0 * cs.simple 1) (Finsupp.single 0 1) =
      (3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1 := by
    have hcos' : Real.cos (Real.pi / (CoxeterMatrix.infiniteDihedral 1 0 : ℝ)) = 1 := by
      rw [hM10, Nat.cast_zero, div_zero, Real.cos_zero]
    rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
      cs.geometricRepresentation_simple]
    have h1 := CoxeterMatrix.infiniteDihedral.geometricReflection_apply_pair 1 0 0 1
    simp only [zero_smul, zero_add, one_smul, sub_zero, hcos'] at h1; norm_num at h1
    have h2 : CoxeterMatrix.infiniteDihedral.geometricReflection 1 (Finsupp.single 0 1) =
        (2 : ℝ) • Finsupp.single 1 1 + Finsupp.single 0 1 := by simpa [one_smul] using h1
    have hs01 : CoxeterMatrix.infiniteDihedral.geometricReflection 0 (Finsupp.single 1 1) =
        (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
      simpa [cs.geometricRepresentation_simple] using hr1
    rw [h2, map_add, map_smul,
      CoxeterMatrix.infiniteDihedral.geometricReflection_apply_single_self 0, hs01]; module
  have hr0_inv : Finsupp.single (0 : Fin 2) (1 : ℝ) ∈ cs.rootInversions w := by
    rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred]; exact ⟨⟨0, by decide⟩, by simp⟩
  have hr1_inv : (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 ∈ cs.rootInversions w := by
    rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred]
    exact ⟨⟨1, by decide⟩, by simpa [List.take] using hr1⟩
  have hr2_inv : (3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1 ∈
      cs.rootInversions w := by
    rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred]
    exact ⟨⟨2, by decide⟩, by
      simpa [List.take, cs.wordProd_cons, cs.wordProd_singleton] using hr2⟩
  have hlen2_01 : cs.length (cs.simple 1 * cs.simple 0) = 2 := by
    have h := (cs.isReduced_alternatingWord (i := 1) (i' := 0) (m := 2) (.inr hM10)).eq
    simpa [alternatingWord, cs.wordProd_cons, cs.wordProd_singleton] using h
  have hlen2_10 : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    have h := (cs.isReduced_alternatingWord (i := 0) (i' := 1) (m := 2) (.inr hM01)).eq
    simpa [alternatingWord, cs.wordProd_cons, cs.wordProd_singleton] using h
  have hr0_short : Finsupp.single (0 : Fin 2) (1 : ℝ) ∈ cs.shortInversions w := by
    refine cs.leftDescentRoots_subset_shortInversions w ⟨0, ?_, rfl⟩
    rw [cs.isLeftDescent_iff, show cs.simple 0 * w = cs.simple 1 * cs.simple 0 by
      dsimp [w]; rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul],
      hlen3, hlen2_01]
  have hr2_short : (3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1 ∈
      cs.shortInversions w := by
    refine cs.rightDescentRoots_subset_shortInversions w ⟨0, ?_, ?_⟩
    · rw [cs.isRightDescent_iff, show w * cs.simple 0 = cs.simple 0 * cs.simple 1 by
        dsimp [w]; rw [mul_assoc, cs.simple_mul_simple_self, mul_one], hlen3, hlen2_10]
    · rw [show w = (cs.simple 0 * cs.simple 1) * cs.simple 0 from rfl,
        cs.geometricRepresentation_mul_simple_single, neg_neg]
      exact hr2.symm
  have hr1_not_short :
      (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 ∉ cs.shortInversions w := by
    rw [cs.mem_shortInversions_iff_notMem_rootCone_sdiff hr1_inv, not_not]
    refine cs.mem_rootCone.mpr ⟨(cs.mem_rootInversions.mp hr1_inv).1, ?_⟩
    have hr0_ne : Finsupp.single (0 : Fin 2) (1 : ℝ) ≠
        (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (· (1 : Fin 2)) h; simp at this
    have hr2_ne : (3 : ℝ) • Finsupp.single (0 : Fin 2) (1 : ℝ) + (2 : ℝ) • Finsupp.single 1 1 ≠
        (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (· (0 : Fin 2)) h; simp at this
    have hcomb : (1 / 2 : ℝ≥0) • Finsupp.single (0 : Fin 2) (1 : ℝ) +
        (1 / 2 : ℝ≥0) • ((3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1) =
        (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
      change (1 / 2 : ℝ) • Finsupp.single (0 : Fin 2) (1 : ℝ) +
        (1 / 2 : ℝ) • ((3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1) = _
      module
    have hmem : (1 / 2 : ℝ≥0) • Finsupp.single (0 : Fin 2) (1 : ℝ) +
        (1 / 2 : ℝ≥0) • ((3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1) ∈
        Submodule.span ℝ≥0 (cs.rootInversions w \
          {(2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1}) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hr0_inv,
          Set.mem_singleton_iff.not.mpr hr0_ne⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hr2_inv,
          Set.mem_singleton_iff.not.mpr hr2_ne⟩))
    rwa [hcomb] at hmem
  have hshort_eq : cs.shortInversions w =
      {Finsupp.single 0 1, (3 : ℝ) • Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1} := by
    ext β; refine ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
    · have hβ_inv := cs.shortInversions_subset_rootInversions w hβ
      rw [← hw_eq, cs.rootInversions_wordProd_of_isReduced hred] at hβ_inv
      obtain ⟨⟨k, hk_lt⟩, hk⟩ := Set.mem_range.mp hβ_inv; rw [← hk] at hβ ⊢
      rcases k with _ | _ | _ | k
      · exact Or.inl (by simp)
      · rw [show cs.geometricRepresentation (cs.wordProd (([0, 1, 0] : List (Fin 2)).take 1))
            (Finsupp.single ([0, 1, 0] : List (Fin 2))[1] 1) =
            (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 by simpa [List.take] using hr1]
          at hβ
        exact absurd hβ hr1_not_short
      · exact Or.inr (by simpa [List.take, cs.wordProd_cons, cs.wordProd_singleton] using hr2)
      · simp only [List.length_cons, List.length_nil] at hk_lt; omega
    · rcases hβ with rfl | rfl <;> assumption
  refine ⟨w, ⟨cs.shortInversions_subset_rootInversions w, fun hsub ↦
    hr1_not_short (hsub hr1_inv)⟩, hcard3, ?_⟩
  rw [hshort_eq, Set.ncard_pair fun h ↦ by have := congrArg (· (1 : Fin 2)) h; simp at this]

end NonVacuity

end CoxeterSystem

end
