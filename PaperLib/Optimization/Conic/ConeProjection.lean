module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.SemidefiniteCone

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Conic Carathéodory, Subspace Cone Projections, and Doubly Nonnegative Duality

This module develops finite-dimensional conic Carathéodory reduction, orthogonal subspace
projection duality for proper cones (including closedness criteria and non-closed sharpness
witnesses), sparsity subspaces on `Matrix.SymmFrobenius n`, and doubly nonnegative cone duality:

1. **Conic Carathéodory theorem**: any element of `PointedCone.hull ℝ S` is a strictly positive
   combination of a linearly independent finset `t ⊆ S`, yielding cardinality bounds
   `t.card ≤ Module.finrank ℝ E` and `ProperCone.fgSpan_caratheodory`.
2. **Subspace projection and support duality**: for a proper cone `K` in a finite-dimensional real
   inner product space `E` and a subspace `H : Submodule ℝ E`, `ProperCone.suppDual K H` equals
   the support projection `H.orthogonalProjectionOnto '' ((innerDual K) ∩ H)`, satisfies
   `innerDual (H.orthogonalProjectionOnto '' K) = K.suppDual H` and
   `innerDual (K.suppDual H) = K.map H.orthogonalProjectionOnto`, and yields exact equality
   `H.orthogonalProjectionOnto '' K = innerDual (K.suppDual H)` iff the projected cone is closed
   (in particular whenever `H ∩ interior (innerDual K)` is nonempty), alongside a `Fin 2`
   `psdCone` sharpness witness showing non-closedness when interior intersection fails.
3. **Sparsity subspaces and doubly nonnegative cones**: `Matrix.SymmFrobenius.sparsitySubspace`,
   `ProperCone.nonnegMatrixCone`, `ProperCone.dnnCone`, closedness of
   `psdCone n + nonnegMatrixCone n`, exact Minkowski-sum duality
   `innerDual (dnnCone n) = psdCone n + nonnegMatrixCone n`, and exactness of diagonal-containing
   sparse projections for both `psdCone n` and `dnnCone n`.

## Main declarations

- `PointedCone.exists_linearIndependent_mem_hull`,
  `PointedCone.exists_finset_card_le_finrank_of_mem_hull`, `ProperCone.fgSpan_caratheodory`.
- `ProperCone.suppDual`, `ProperCone.suppDual_eq_orthogonalProjectionOnto_image_inter`,
  `ProperCone.innerDual_orthogonalProjectionOnto_image`, `ProperCone.innerDual_suppDual_eq_map`,
  `ProperCone.orthogonalProjectionOnto_image_eq_innerDual_suppDual_iff`,
  `ProperCone.isClosed_orthogonalProjectionOnto_image_of_inter_interior`,
  `ProperCone.orthogonalProjectionOnto_image_eq_innerDual_suppDual_of_inter_interior`,
  `ProperCone.exists_not_isClosed_orthogonalProjectionOnto_psdCone_fin_two`.
- `ProperCone.coordSubspace`, `Matrix.SymmFrobenius.sparsitySubspace`,
  `ProperCone.nonnegMatrixCone`, `ProperCone.dnnCone`, `ProperCone.dualDnnCone`,
  `ProperCone.innerDual_dnnCone_eq`, `ProperCone.psdCone_proj_sparsitySubspace_eq`,
  `ProperCone.dnnCone_proj_sparsitySubspace_eq`.

## References

* Oktay Günlük, Paul Jünger, Jeff Linderoth, Andrea Lodi, James Luedtke, *Sparse Cuts for the
  Positive Semidefinite Cone*, arXiv:2603.09864 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### Conic Carathéodory theorem -/

namespace PointedCone

section Caratheodory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma exists_strict_pos_relation_of_not_linearIndependent
    {t : Finset E} (h : ¬ LinearIndependent ℝ ((↑) : t → E)) :
    ∃ g : E → ℝ, (∀ x ∉ t, g x = 0) ∧ ∑ x ∈ t, g x • x = 0 ∧ ∃ x ∈ t, 0 < g x := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨f, hf_sum, x₀, hx₀_ne⟩ := h
  by_cases hx₀_pos : 0 < f x₀
  · let g : E → ℝ := fun x ↦ if hx : x ∈ t then f ⟨x, hx⟩ else 0
    refine ⟨g, fun x hx ↦ dite_eq_right_iff.mpr fun hmem ↦
        (hx hmem).elim, ?_, x₀.val, x₀.property, ?_⟩
    · calc ∑ x ∈ t, g x • x
        _ = ∑ x : t, g (x : E) • (x : E) := (Finset.sum_coe_sort t (fun x ↦ g x • x)).symm
        _ = ∑ x : t, f x • (x : E) :=
            Finset.sum_congr rfl fun x _ ↦ by simp [g, x.property]
        _ = 0 := hf_sum
    · simpa [g, x₀.property] using hx₀_pos
  · have hx₀_neg : f x₀ < 0 := lt_of_le_of_ne (le_of_not_gt hx₀_pos) hx₀_ne
    let g : E → ℝ := fun x ↦ if hx : x ∈ t then -f ⟨x, hx⟩ else 0
    refine ⟨g, fun x hx ↦ dite_eq_right_iff.mpr fun hmem ↦
        (hx hmem).elim, ?_, x₀.val, x₀.property, ?_⟩
    · calc ∑ x ∈ t, g x • x
        _ = ∑ x : t, g (x : E) • (x : E) := (Finset.sum_coe_sort t (fun x ↦ g x • x)).symm
        _ = -(∑ x : t, f x • (x : E)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [g, x.property]
        _ = 0 := by rw [hf_sum, neg_zero]
    · simpa [g, x₀.property] using neg_pos.mpr hx₀_neg

private lemma mem_hull_erase_of_not_linearIndependent [DecidableEq E]
    {t : Finset E} (h : ¬ LinearIndependent ℝ ((↑) : t → E)) {z : E}
    {w : E → ℝ} (hw : ∀ x ∈ t, 0 < w x) (hz : ∑ x ∈ t, w x • x = z) :
    ∃ y ∈ t, ∃ w' : E → ℝ, (∀ x ∈ t.erase y, 0 ≤ w' x) ∧
      ∑ x ∈ t.erase y, w' x • x = z := by
  obtain ⟨g, _, hg_sum, xpos, hxpos_mem, hxpos⟩ :=
    exists_strict_pos_relation_of_not_linearIndependent h
  let s : Finset E := t.filter fun x ↦ 0 < g x
  have hs_ne : s.Nonempty := ⟨xpos, Finset.mem_filter.mpr ⟨hxpos_mem, hxpos⟩⟩
  obtain ⟨y, hy_mem, hy_min⟩ := s.exists_min_image (fun x ↦ w x / g x) hs_ne
  have hy_t : y ∈ t := (Finset.mem_filter.mp hy_mem).1
  have hgy : 0 < g y := (Finset.mem_filter.mp hy_mem).2
  let α : ℝ := w y / g y
  let w' : E → ℝ := fun x ↦ w x - α * g x
  have hw'_y : w' y = 0 := by
    dsimp [w', α]
    rw [div_mul_cancel₀ _ hgy.ne', sub_self]
  refine ⟨y, hy_t, w', fun x hx ↦ ?_, ?_⟩
  · have hxt : x ∈ t := Finset.mem_of_mem_erase hx
    by_cases hgx : 0 < g x
    · have hxs : x ∈ s := Finset.mem_filter.mpr ⟨hxt, hgx⟩
      have hα : α ≤ w x / g x := hy_min x hxs
      have hmul : α * g x ≤ w x := (le_div_iff₀ hgx).mp hα
      exact sub_nonneg.mpr hmul
    · have hα_nonneg : 0 ≤ α := div_nonneg (hw y hy_t).le hgy.le
      have hprod : α * g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_nonneg (le_of_not_gt hgx)
      linarith [hw x hxt]
  · calc ∑ x ∈ t.erase y, w' x • x
      _ = ∑ x ∈ t, w' x • x := Finset.sum_erase _ (by rw [hw'_y, zero_smul])
      _ = ∑ x ∈ t, (w x • x - (α * g x) • x) :=
          Finset.sum_congr rfl fun x _ ↦ sub_smul _ _ _
      _ = (∑ x ∈ t, w x • x) - α • ∑ x ∈ t, g x • x := by
          rw [Finset.sum_sub_distrib, Finset.smul_sum]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ mul_smul _ _ _
      _ = z := by rw [hz, hg_sum, smul_zero, sub_zero]

private lemma reduce_finset_linearIndependent {S : Set E} :
    ∀ (t : Finset E), (t : Set E) ⊆ S →
      ∀ {z : E} {w : E → ℝ}, (∀ x ∈ t, 0 ≤ w x) → ∑ x ∈ t, w x • x = z →
      ∃ t' : Finset E, (t' : Set E) ⊆ S ∧ LinearIndependent ℝ ((↑) : t' → E) ∧
        ∃ w' : E → ℝ, (∀ x ∈ t', 0 < w' x) ∧ ∑ x ∈ t', w' x • x = z := by
  classical
  intro t
  induction t using Finset.strongInduction with
  | H t ih =>
    intro htS z w hw hz
    let tPos : Finset E := t.filter fun x ↦ w x ≠ 0
    have htPos_sub : tPos ⊆ t := Finset.filter_subset _ _
    have htPos_S : (tPos : Set E) ⊆ S := Set.Subset.trans (Finset.coe_subset.mpr htPos_sub) htS
    have hwPos : ∀ x ∈ tPos, 0 < w x := fun x hx ↦
      lt_of_le_of_ne (hw x (htPos_sub hx)) (Finset.mem_filter.mp hx).2.symm
    have hzPos : ∑ x ∈ tPos, w x • x = z := by
      rw [← hz]
      refine Finset.sum_filter_of_ne fun x _ hne ↦ ?_
      intro hzero
      apply hne
      rw [hzero, zero_smul]
    by_cases hInd : LinearIndependent ℝ ((↑) : tPos → E)
    · exact ⟨tPos, htPos_S, hInd, w, hwPos, hzPos⟩
    · obtain ⟨y, hy, w', hw', hz'⟩ := mem_hull_erase_of_not_linearIndependent hInd hwPos hzPos
      have hssub : tPos.erase y ⊂ t :=
        Finset.ssubset_of_ssubset_of_subset (Finset.erase_ssubset hy) htPos_sub
      exact ih (tPos.erase y) hssub
        (Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset y tPos)) htPos_S) hw' hz'

/-- **Conic Carathéodory theorem**: every element `z` of `PointedCone.hull ℝ S`
is a strictly positive linear combination of a linearly independent finite subset `t ⊆ S`. -/
theorem exists_linearIndependent_mem_hull {S : Set E} {z : E}
    (hz : z ∈ PointedCone.hull ℝ S) :
    ∃ t : Finset E, (t : Set E) ⊆ S ∧ LinearIndependent ℝ ((↑) : t → E) ∧
      ∃ w : E → ℝ, (∀ x ∈ t, 0 < w x) ∧ ∑ x ∈ t, w x • x = z := by
  classical
  rw [PointedCone.hull, Submodule.mem_span_set] at hz
  obtain ⟨c, hcS, hcsum⟩ := hz
  let t : Finset E := c.support
  have htS : (t : Set E) ⊆ S := fun x hx ↦ hcS (Finset.mem_coe.mpr hx)
  have hc_sum : ∑ x ∈ t, (c x : ℝ) • x = z := by
    simpa [t, Finsupp.linearCombination_apply, Finsupp.sum] using hcsum
  exact reduce_finset_linearIndependent t htS (fun x _ ↦ (c x).val_nonneg) hc_sum

/-- Finite-dimensional **Conic Carathéodory theorem**: every `z ∈ PointedCone.hull ℝ S` in a
finite-dimensional real vector space is a strictly positive linear combination of at most
`Module.finrank ℝ E` elements of `S`. -/
theorem exists_finset_card_le_finrank_of_mem_hull [FiniteDimensional ℝ E]
    {S : Set E} {z : E} (hz : z ∈ PointedCone.hull ℝ S) :
    ∃ t : Finset E, (t : Set E) ⊆ S ∧ t.card ≤ Module.finrank ℝ E ∧
      ∃ w : E → ℝ, (∀ x ∈ t, 0 < w x) ∧ ∑ x ∈ t, w x • x = z := by
  obtain ⟨t, htS, hInd, w, hw, hsum⟩ := exists_linearIndependent_mem_hull hz
  have hcard : t.card ≤ Module.finrank ℝ E := by
    simpa using hInd.fintype_card_le_finrank
  exact ⟨t, htS, hcard, w, hw, hsum⟩

end Caratheodory

end PointedCone

namespace ProperCone

section FgSpanCaratheodory

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Conic Carathéodory for finitely generated proper cones**: every `z ∈ ProperCone.fgSpan g`
is a nonnegative linear combination of at most `Module.finrank ℝ E` generators from the family
`g : ι → E`. -/
theorem fgSpan_caratheodory [Fintype ι] {g : ι → E} {z : E} (hz : z ∈ fgSpan g) :
    ∃ (t : Finset ι) (lam : ι → ℝ), t.card ≤ Module.finrank ℝ E ∧
      (∀ j, 0 ≤ lam j) ∧ (∀ j ∉ t, lam j = 0) ∧ ∑ j ∈ t, lam j • g j = z := by
  classical
  have hz_hull : z ∈ PointedCone.hull ℝ (Set.range g) := hz
  obtain ⟨s, hs_range, hcard, w, hw_pos, hsum⟩ :=
    PointedCone.exists_finset_card_le_finrank_of_mem_hull hz_hull
  have hpick : ∀ x ∈ s, ∃ j : ι, g j = x := fun x hx ↦ hs_range hx
  choose pick hpick_eq using fun x : s ↦ hpick x.val x.property
  let t : Finset ι := s.attach.image pick
  have ht_card : t.card ≤ Module.finrank ℝ E :=
    (Finset.card_image_le.trans (by simp)).trans hcard
  have hinj : ∀ a b : s, pick a = pick b → a = b := fun a b hab ↦ Subtype.ext <| by
    rw [← hpick_eq a, ← hpick_eq b, hab]
  let lam : ι → ℝ := fun j ↦ if hj : ∃ a : s, pick a = j then w (g j) else 0
  refine ⟨t, lam, ht_card, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · dsimp [lam]
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      rw [← ha, hpick_eq a]
      exact (hw_pos a.val a.property).le
    · exact le_rfl
  · dsimp [lam]
    split_ifs with h
    · exfalso
      obtain ⟨a, ha⟩ := h
      exact hj (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ a, ha⟩)
    · rfl
  · rw [← hsum]
    calc ∑ j ∈ t, lam j • g j
      _ = ∑ a ∈ s.attach, lam (pick a) • g (pick a) :=
          Finset.sum_image fun a _ b _ hab ↦ hinj a b hab
      _ = ∑ a ∈ s.attach, w a.val • a.val := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hex : ∃ b : s, pick b = pick a := ⟨a, rfl⟩
          dsimp [lam]
          split_ifs
          rw [hpick_eq a]
      _ = ∑ x ∈ s, w x • x := Finset.sum_attach s (fun x ↦ w x • x)

end FgSpanCaratheodory

/-! ### Subspace projection duality for proper cones -/

section SubspaceProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The support dual cone of `K : ProperCone ℝ E` along a subspace `H : Submodule ℝ E`,
consisting of all `c ∈ H` whose ambient vector belongs to `ProperCone.innerDual (K : Set E)`. -/
noncomputable def suppDual (K : ProperCone ℝ E) (H : Submodule ℝ E) : ProperCone ℝ H :=
  (ProperCone.innerDual (K : Set E)).comap H.subtypeL

/-- Definitional formula for `ProperCone.suppDual`. -/
lemma suppDual_def (K : ProperCone ℝ E) (H : Submodule ℝ E) :
    K.suppDual H = (ProperCone.innerDual (K : Set E)).comap H.subtypeL := rfl

/-- Membership in `K.suppDual H` means the underlying vector lies in
`ProperCone.innerDual (K : Set E)`. -/
@[simp, grind =] lemma mem_suppDual_iff {K : ProperCone ℝ E} {H : Submodule ℝ E} {c : H} :
    c ∈ K.suppDual H ↔ (c : E) ∈ ProperCone.innerDual (K : Set E) := .rfl

/-- `K.suppDual H` coincides with the orthogonal projection of `(innerDual K) ∩ H` onto `H`. -/
theorem suppDual_eq_orthogonalProjectionOnto_image_inter (K : ProperCone ℝ E)
    (H : Submodule ℝ E) :
    (K.suppDual H : Set H) =
      H.orthogonalProjectionOnto '' ((ProperCone.innerDual (K : Set E) : Set E) ∩ H) := by
  ext c
  simp only [SetLike.mem_coe, mem_suppDual_iff, Set.mem_image, Set.mem_inter_iff]
  refine ⟨fun hc ↦ ⟨(c : E), ⟨hc, c.property⟩, H.orthogonalProjectionOnto_mem_subspace_eq_self c⟩,
      ?_⟩
  rintro ⟨x, ⟨hxK, hxH⟩, rfl⟩
  simpa [Submodule.coe_orthogonalProjectionOnto_apply, H.starProjection_eq_self_iff.mpr hxH]
    using hxK

/-- Unconditional dual of the projected cone:
`ProperCone.innerDual (H.orthogonalProjectionOnto '' K) = K.suppDual H`. -/
@[simp] theorem innerDual_orthogonalProjectionOnto_image (K : ProperCone ℝ E)
    (H : Submodule ℝ E) :
    ProperCone.innerDual (H.orthogonalProjectionOnto '' (K : Set E)) = K.suppDual H := by
  ext c
  simp only [mem_innerDual, Set.mem_image, SetLike.mem_coe, mem_suppDual_iff]
  refine ⟨fun h x hx ↦ ?_, fun hc y hy ↦ ?_⟩
  · have hinner : 0 ≤ inner ℝ (H.orthogonalProjectionOnto x) c := h ⟨x, hx, rfl⟩
    have hadj : inner ℝ (H.orthogonalProjectionOnto x) c = inner ℝ x (H.subtypeL c) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, Submodule.adjoint_orthogonalProjectionOnto]
    rwa [hadj] at hinner
  · obtain ⟨x, hxK, rfl⟩ := hy
    have hinner : 0 ≤ inner ℝ x (H.subtypeL c) := hc hxK
    rwa [← Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.adjoint_inner_right]
      at hinner

/-- The inner dual of `K.suppDual H` in `H` equals `K.map H.orthogonalProjectionOnto`, i.e.,
the topological closure of `H.orthogonalProjectionOnto '' K`. -/
@[simp] theorem innerDual_suppDual_eq_map (K : ProperCone ℝ E) (H : Submodule ℝ E) :
    ProperCone.innerDual (K.suppDual H : Set H) = K.map H.orthogonalProjectionOnto := by
  ext b
  change b ∈ ProperCone.innerDual (K.suppDual H : Set H) ↔ b ∈ K.map H.orthogonalProjectionOnto
  rw [K.relative_hyperplane_separation, mem_innerDual]
  refine forall_congr' fun c ↦ ?_
  rw [Submodule.adjoint_orthogonalProjectionOnto]
  exact imp_congr_right fun _ ↦ by rw [real_inner_comm]

/-- Exactness criterion: `H.orthogonalProjectionOnto '' K = innerDual (K.suppDual H)` if and only
if the linear projection `H.orthogonalProjectionOnto '' K` is topologically closed in `H`. -/
theorem orthogonalProjectionOnto_image_eq_innerDual_suppDual_iff (K : ProperCone ℝ E)
    (H : Submodule ℝ E) :
    H.orthogonalProjectionOnto '' (K : Set E) =
        (ProperCone.innerDual (K.suppDual H : Set H) : Set H) ↔
      IsClosed (H.orthogonalProjectionOnto '' (K : Set E)) := by
  rw [innerDual_suppDual_eq_map]
  change H.orthogonalProjectionOnto '' (K : Set E) =
      closure (H.orthogonalProjectionOnto '' (K : Set E)) ↔
    IsClosed (H.orthogonalProjectionOnto '' (K : Set E))
  exact ⟨fun h ↦ h ▸ isClosed_closure, fun h ↦ h.closure_eq.symm⟩

/-- Slater-type interior condition for closedness of a subspace cone projection: if `H` meets
`interior (ProperCone.innerDual K)`, then `H.orthogonalProjectionOnto '' K` is closed. -/
theorem isClosed_orthogonalProjectionOnto_image_of_inter_interior {K : ProperCone ℝ E}
    {H : Submodule ℝ E}
    (h : ∃ y ∈ (H : Set E), y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) :
    IsClosed (H.orthogonalProjectionOnto '' (K : Set E)) := by
  obtain ⟨y, hyH, hyInt⟩ := h
  refine ProperCone.isClosed_image_of_adjoint_mem_interior ⟨⟨y, hyH⟩, ?_⟩
  rwa [Submodule.adjoint_orthogonalProjectionOnto]

/-- Under the subspace interior intersection condition `H ∩ interior (innerDual K) ≠ ∅`,
the projected cone coincides with the inner dual of `K.suppDual H`. -/
theorem orthogonalProjectionOnto_image_eq_innerDual_suppDual_of_inter_interior
    {K : ProperCone ℝ E} {H : Submodule ℝ E}
    (h : ∃ y ∈ (H : Set E), y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) :
    H.orthogonalProjectionOnto '' (K : Set E) =
      (ProperCone.innerDual (K.suppDual H : Set H) : Set H) :=
  (orthogonalProjectionOnto_image_eq_innerDual_suppDual_iff K H).mpr
    (isClosed_orthogonalProjectionOnto_image_of_inter_interior h)

end SubspaceProjection

/-! ### Coordinate subspaces and matrix sparsity subspaces -/

section CoordSubspace

/-- The coordinate subspace `{x : EuclideanSpace ℝ ι | ∀ i ∉ E, x.ofLp i = 0}` supported on a
subset `E : Set ι`. -/
def coordSubspace {ι : Type*} (E : Set ι) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, i ∉ E → x.ofLp i = 0}
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := by simp
  smul_mem' c {a} ha i hi := by simp [ha i hi]

/-- Definitional carrier equality for `ProperCone.coordSubspace E`. -/
lemma coordSubspace_def {ι : Type*} (E : Set ι) :
    (coordSubspace E : Set (EuclideanSpace ℝ ι)) = {x | ∀ i, i ∉ E → x.ofLp i = 0} := rfl

/-- Membership in `ProperCone.coordSubspace E` means vanishing outside `E`. -/
@[simp, grind =] lemma mem_coordSubspace_iff {ι : Type*} {E : Set ι}
    {x : EuclideanSpace ℝ ι} :
    x ∈ coordSubspace E ↔ ∀ i, i ∉ E → x.ofLp i = 0 := .rfl

end CoordSubspace

end ProperCone

namespace Matrix.SymmFrobenius

section SparsitySubspace

variable {n : Type*}

/-- The subspace `H_E = {C : Matrix.SymmFrobenius n | ∀ i j, (i, j) ∉ E → C.toMatrix i j = 0}`
of symmetric matrices supported on an index relation `E : Set (n × n)`. -/
def sparsitySubspace (E : Set (n × n)) : Submodule ℝ (SymmFrobenius n) where
  carrier := {C | ∀ i j, (i, j) ∉ E → C.toMatrix i j = 0}
  add_mem' {a b} ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' i j _ := by simp
  smul_mem' c {a} ha i j hij := by simp [ha i j hij]

/-- Definitional carrier equality for `Matrix.SymmFrobenius.sparsitySubspace E`. -/
lemma sparsitySubspace_def (E : Set (n × n)) :
    (sparsitySubspace E : Set (SymmFrobenius n)) =
      {C | ∀ i j, (i, j) ∉ E → C.toMatrix i j = 0} := rfl

/-- Membership in `Matrix.SymmFrobenius.sparsitySubspace E` means vanishing outside `E`. -/
@[simp, grind =] lemma mem_sparsitySubspace_iff {E : Set (n × n)} {C : SymmFrobenius n} :
    C ∈ sparsitySubspace E ↔ ∀ i j, (i, j) ∉ E → C.toMatrix i j = 0 := .rfl

/-- When `E` contains the diagonal `∀ i, (i, i) ∈ E`, the identity matrix belongs to
`Matrix.SymmFrobenius.sparsitySubspace E`. -/
theorem one_mem_sparsitySubspace [DecidableEq n] {E : Set (n × n)} (hdiag : ∀ i, (i, i) ∈ E) :
    ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one ∈ sparsitySubspace E := by
  intro i j hij
  rw [toMatrix_ofIsSymm, Matrix.one_apply]
  split_ifs with heq
  · exfalso; subst heq; exact hij (hdiag i)
  · rfl

section ProjectionFormula

variable [Fintype n]

/-- Entrywise formula on `E` for the orthogonal projection onto
`Matrix.SymmFrobenius.sparsitySubspace E` when `E` is symmetric. -/
theorem toMatrix_starProjection_sparsitySubspace_of_mem {E : Set (n × n)}
    (hEsym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E) (Y : SymmFrobenius n) {i j : n} (hij : (i, j) ∈ E) :
    ((sparsitySubspace E).starProjection Y).toMatrix i j = Y.toMatrix i j := by
  classical
  let Zmat : Matrix n n ℝ := Matrix.of fun k l ↦ if (k, l) ∈ E then Y.toMatrix k l else 0
  have hZsym : Zmat.IsSymm := by
    ext k l
    simp only [Matrix.transpose_apply, Zmat, Matrix.of_apply]
    by_cases h : (l, k) ∈ E
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim),
        ite_eq_left_iff.mpr (fun h' ↦ (h' (hEsym l k h)).elim), Y.toMatrix_apply_comm]
    · have hkl : (k, l) ∉ E := fun h' ↦ h (hEsym k l h')
      rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        ite_eq_right_iff.mpr (fun h' ↦ (hkl h').elim)]
  let Z : SymmFrobenius n := ofIsSymm Zmat hZsym
  have hZmem : Z ∈ sparsitySubspace E := fun k l hkl ↦ by simp [Z, Zmat, hkl]
  have hZorth : ∀ W ∈ sparsitySubspace E, inner ℝ (Y - Z) W = 0 := by
    intro W hW
    rw [inner_eq_sum]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hkl : (k, l) ∈ E
    · simp [Z, Zmat, hkl]
    · simp [hW k l hkl]
  have hproj : (sparsitySubspace E).starProjection Y = Z :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hZmem hZorth
  rw [hproj]
  simp [Z, Zmat, hij]

/-- Off-`E` entries vanish under orthogonal projection onto
`Matrix.SymmFrobenius.sparsitySubspace E`. -/
theorem toMatrix_starProjection_sparsitySubspace_of_notMem {E : Set (n × n)}
    (Y : SymmFrobenius n) {i j : n} (hij : (i, j) ∉ E) :
    ((sparsitySubspace E).starProjection Y).toMatrix i j = 0 :=
  ((sparsitySubspace E).starProjection_apply_mem Y) i j hij

/-- Entrywise formula on `E` for `orthogonalProjectionOnto` onto `sparsitySubspace E` when `E` is
symmetric. -/
theorem toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem {E : Set (n × n)}
    (hEsym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E) (Y : SymmFrobenius n) {i j : n} (hij : (i, j) ∈ E) :
    (((sparsitySubspace E).orthogonalProjectionOnto Y : SymmFrobenius n)).toMatrix i j =
      Y.toMatrix i j := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact toMatrix_starProjection_sparsitySubspace_of_mem hEsym Y hij

/-- Off-`E` entries vanish under `orthogonalProjectionOnto` onto `sparsitySubspace E`. -/
theorem toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_notMem {E : Set (n × n)}
    (Y : SymmFrobenius n) {i j : n} (hij : (i, j) ∉ E) :
    (((sparsitySubspace E).orthogonalProjectionOnto Y : SymmFrobenius n)).toMatrix i j = 0 :=
  ((sparsitySubspace E).orthogonalProjectionOnto Y).property i j hij

/-- Two symmetric matrices have the same entries on a symmetric index set `E` if and only if
their orthogonal projections onto `sparsitySubspace E` coincide. -/
theorem orthogonalProjectionOnto_sparsitySubspace_eq_iff {E : Set (n × n)}
    (hEsym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E) {Y₁ Y₂ : SymmFrobenius n} :
    (sparsitySubspace E).orthogonalProjectionOnto Y₁ =
        (sparsitySubspace E).orthogonalProjectionOnto Y₂ ↔
      ∀ i j, (i, j) ∈ E → Y₁.toMatrix i j = Y₂.toMatrix i j := by
  classical
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ Subtype.ext <| ext fun i j ↦ ?_⟩
  · have h' := congrArg (fun Z : sparsitySubspace E ↦ (Z : SymmFrobenius n).toMatrix i j) h
    rwa [toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem hEsym Y₁ hij,
      toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem hEsym Y₂ hij] at h'
  · by_cases hij : (i, j) ∈ E
    · rw [toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem hEsym Y₁ hij,
        toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem hEsym Y₂ hij]
      exact h i j hij
    · rw [toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_notMem Y₁ hij,
        toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_notMem Y₂ hij]

/-- Inner product in `sparsitySubspace E` expressed explicitly as a sum over `E`. -/
theorem inner_sparsitySubspace_eq_sum {E : Finset (n × n)}
    (C Z : sparsitySubspace (E : Set (n × n))) :
    inner ℝ C Z = ∑ p ∈ E, (C : SymmFrobenius n).toMatrix p.1 p.2 *
      (Z : SymmFrobenius n).toMatrix p.1 p.2 := by
  change inner ℝ (C : SymmFrobenius n) (Z : SymmFrobenius n) = _
  rw [inner_eq_sum, ← Fintype.sum_prod_type']
  rw [← Finset.sum_subset (Finset.subset_univ E)]
  intro p _ hp
  have hp' : (p.1, p.2) ∉ (E : Set (n × n)) := by simpa using hp
  rw [C.property p.1 p.2 hp', zero_mul]

end ProjectionFormula

end SparsitySubspace

end Matrix.SymmFrobenius

/-! ### Doubly nonnegative cone and non-closed projection sharpness witness -/

namespace ProperCone

section DnnCone

/-- The proper cone of entrywise nonnegative symmetric matrices in `Matrix.SymmFrobenius n`. -/
def nonnegMatrixCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | ∀ i j, 0 ≤ X.toMatrix i j}
  add_mem' ha hb i j := add_nonneg (ha i j) (hb i j)
  zero_mem' _ _ := le_rfl
  smul_mem' c _ ha i j := mul_nonneg c.val_nonneg (ha i j)
  isClosed' := by
    rw [show {X : Matrix.SymmFrobenius n | ∀ i j, 0 ≤ X.toMatrix i j} =
      ⋂ i : n, ⋂ j : n, {X | 0 ≤ X.toMatrix i j} by ext X; simp]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    have hcont : Continuous fun X : Matrix.SymmFrobenius n ↦ X.toMatrix i j :=
      (continuous_apply_apply i j).comp Matrix.SymmFrobenius.continuous_toMatrix
    exact isClosed_Ici.preimage hcont

/-- Definitional carrier equality for `ProperCone.nonnegMatrixCone n`. -/
lemma nonnegMatrixCone_def (n : Type*) [Fintype n] :
    (nonnegMatrixCone n : Set (Matrix.SymmFrobenius n)) =
      {X | ∀ i j, 0 ≤ X.toMatrix i j} := rfl

/-- Membership in `ProperCone.nonnegMatrixCone n` means entrywise nonnegativity. -/
@[simp, grind =] lemma mem_nonnegMatrixCone_iff {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} :
    X ∈ nonnegMatrixCone n ↔ ∀ i j, 0 ≤ X.toMatrix i j := .rfl

/-- `ProperCone.nonnegMatrixCone n` is self-dual in `Matrix.SymmFrobenius n`. -/
@[simp] theorem innerDual_nonnegMatrixCone (n : Type*) [Fintype n] :
    ProperCone.innerDual (nonnegMatrixCone n : Set (Matrix.SymmFrobenius n)) =
      nonnegMatrixCone n := by
  classical
  ext Y
  rw [mem_innerDual]
  change (∀ ⦃x : Matrix.SymmFrobenius n⦄, x ∈ nonnegMatrixCone n → 0 ≤ inner ℝ x Y) ↔
    Y ∈ nonnegMatrixCone n
  rw [mem_nonnegMatrixCone_iff]
  refine ⟨fun h i j ↦ ?_, fun hY X hX ↦ ?_⟩
  · have hE : Matrix.SymmFrobenius.symmSingle i j ∈ nonnegMatrixCone n := fun k l ↦ by
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; split_ifs <;> norm_num
    have hinner := h hE
    rcases eq_or_ne i j with rfl | hij
    · rwa [Matrix.SymmFrobenius.inner_symmSingle_self_left] at hinner
    · rw [Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hij] at hinner
      linarith
  · rw [Matrix.SymmFrobenius.inner_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hX i j) (hY i j)

/-- `ProperCone.nonnegMatrixCone n` is self-dual. -/
theorem isSelfDual_nonnegMatrixCone (n : Type*) [Fintype n] : (nonnegMatrixCone n).IsSelfDual :=
  isSelfDual_iff.mpr (innerDual_nonnegMatrixCone n)

/-- The doubly nonnegative proper cone `D = S⁺ ∩ ℝ≥0^{(n)×(n)}` in `Matrix.SymmFrobenius n`. -/
noncomputable def dnnCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.SymmFrobenius n) :=
  psdCone n ⊓ nonnegMatrixCone n

/-- Definitional equality for `ProperCone.dnnCone n`. -/
lemma dnnCone_def (n : Type*) [Fintype n] :
    dnnCone n = psdCone n ⊓ nonnegMatrixCone n := rfl

/-- Membership in `ProperCone.dnnCone n` means being both PSD and entrywise nonnegative. -/
@[simp, grind =] lemma mem_dnnCone_iff {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n} :
    X ∈ dnnCone n ↔ X.toMatrix.PosSemidef ∧ ∀ i j, 0 ≤ X.toMatrix i j := by
  simp [dnnCone_def]

private lemma abs_entry_le_half_diag_sum_of_posSemidef {n : Type*} [Fintype n]
    {A : Matrix.SymmFrobenius n} (hA : A ∈ psdCone n) (i j : n) :
    |A.toMatrix i j| ≤ (A.toMatrix i i + A.toMatrix j j) / 2 := by
  classical
  let v₁ : n → ℝ := (Pi.single i (1 : ℝ) : n → ℝ) + Pi.single j (1 : ℝ)
  let v₂ : n → ℝ := (Pi.single i (1 : ℝ) : n → ℝ) - Pi.single j (1 : ℝ)
  have h1 : 0 ≤ star v₁ ⬝ᵥ A.toMatrix *ᵥ v₁ := hA.dotProduct_mulVec_nonneg v₁
  have h2 : 0 ≤ star v₂ ⬝ᵥ A.toMatrix *ᵥ v₂ := hA.dotProduct_mulVec_nonneg v₂
  have hsum1 : star v₁ ⬝ᵥ A.toMatrix *ᵥ v₁ =
      A.toMatrix i i + 2 * A.toMatrix i j + A.toMatrix j j := by
    simp only [v₁, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, star_trivial,
      add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, A.toMatrix_apply_comm j i]
    ring
  have hsum2 : star v₂ ⬝ᵥ A.toMatrix *ᵥ v₂ =
      A.toMatrix i i - 2 * A.toMatrix i j + A.toMatrix j j := by
    simp only [v₂, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.single_apply, star_trivial,
      sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, A.toMatrix_apply_comm j i]
    ring
  rw [hsum1] at h1
  rw [hsum2] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The Minkowski sum `psdCone n + nonnegMatrixCone n` is closed in `Matrix.SymmFrobenius n`. -/
theorem isClosed_psdCone_add_nonnegMatrixCone (n : Type*) [Fintype n] :
    IsClosed {Z : Matrix.SymmFrobenius n |
      ∃ A ∈ psdCone n, ∃ B ∈ nonnegMatrixCone n, Z = A + B} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u Z hu hlim
  choose A hA B hB hsum using hu
  let M : ℝ := ‖Z‖ + 1
  have hbound_diag : ∀ᶠ k in Filter.atTop, ∀ i : n, (A k).toMatrix i i ≤ M := by
    have hnorm : ∀ᶠ k in Filter.atTop, ‖u k‖ ≤ M := by
      have hconv := (continuous_norm.continuousAt.tendsto.comp hlim).eventually
        (Metric.ball_mem_nhds ‖Z‖ zero_lt_one)
      refine hconv.mono fun k hk ↦ ?_
      change dist ‖u k‖ ‖Z‖ < 1 at hk
      rw [Real.dist_eq, abs_lt] at hk
      linarith
    refine hnorm.mono fun k hk i ↦ ?_
    have hBi_nonneg : 0 ≤ (B k).toMatrix i i := hB k i i
    have hle_u : (A k).toMatrix i i ≤ (u k).toMatrix i i := by
      rw [hsum k, map_add, Matrix.add_apply]
      linarith
    have hsq : |(u k).toMatrix i i| ^ 2 ≤ ‖u k‖ ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, sq_abs]
      have hrow : (u k).toMatrix i i ^ 2 ≤ ∑ j : n, (u k).toMatrix i j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hrow.trans (Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have habs : |(u k).toMatrix i i| ≤ ‖u k‖ := by
      nlinarith [norm_nonneg (u k), abs_nonneg ((u k).toMatrix i i)]
    exact hle_u.trans ((le_abs_self _).trans (habs.trans hk))
  have hbound_A : ∀ᶠ k in Filter.atTop, ‖A k‖ ≤ Fintype.card n * max M 0 := by
    refine hbound_diag.mono fun k hk ↦ ?_
    have hsq : ‖A k‖ ^ 2 ≤ (Fintype.card n * max M 0) ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      calc ∑ i : n, ∑ j : n, (A k).toMatrix i j ^ 2
        _ ≤ ∑ i : n, ∑ j : n, (max M 0) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have habs : |(A k).toMatrix i j| ≤ max M 0 := by
              calc |(A k).toMatrix i j|
                _ ≤ ((A k).toMatrix i i + (A k).toMatrix j j) / 2 :=
                    abs_entry_le_half_diag_sum_of_posSemidef (hA k) i j
                _ ≤ (M + M) / 2 := by linarith [hk i, hk j]
                _ = M := by ring
                _ ≤ max M 0 := le_max_left _ _
            simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((A k).toMatrix i j)]) habs
        _ = (Fintype.card n * max M 0) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
            ring
    have hcard_nonneg : 0 ≤ (Fintype.card n : ℝ) * max M 0 := by positivity
    nlinarith [norm_nonneg (A k)]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hbound_A
  let R : ℝ := max (Fintype.card n * max M 0) (∑ k ∈ Finset.range K₀, ‖A k‖)
  have hA_ball : ∀ k, A k ∈ Metric.closedBall (0 : Matrix.SymmFrobenius n) R := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    by_cases hk : K₀ ≤ k
    · exact (hK₀ k hk).trans (le_max_left _ _)
    · have hlt : k ∈ Finset.range K₀ := Finset.mem_range.mpr (lt_of_not_ge hk)
      exact (Finset.single_le_sum (fun m _ ↦ norm_nonneg (A m)) hlt).trans (le_max_right _ _)
  have hcomp : IsCompact (Metric.closedBall (0 : Matrix.SymmFrobenius n) R) :=
    isCompact_closedBall _ _
  obtain ⟨A₀, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq hA_ball
  have hA₀_mem : A₀ ∈ psdCone n :=
    (psdCone n).isClosed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ hA (φ k))
  have hB_lim : Filter.Tendsto (fun k ↦ B (φ k)) Filter.atTop (nhds (Z - A₀)) := by
    have heq : (fun k ↦ B (φ k)) = fun k ↦ u (φ k) - A (φ k) :=
      funext fun k ↦ eq_sub_of_add_eq' (hsum (φ k)).symm
    rw [heq]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub hφ_lim
  have hB₀_mem : Z - A₀ ∈ nonnegMatrixCone n :=
    (nonnegMatrixCone n).isClosed.mem_of_tendsto hB_lim
      (Filter.Eventually.of_forall fun k ↦ hB (φ k))
  exact ⟨A₀, hA₀_mem, Z - A₀, hB₀_mem, (add_sub_cancel A₀ Z).symm⟩

/-- The Minkowski-sum dual cone `psdCone n + nonnegMatrixCone n` as a `ProperCone`. -/
noncomputable def dualDnnCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {Z | ∃ A ∈ psdCone n, ∃ B ∈ nonnegMatrixCone n, Z = A + B}
  add_mem' := by
    rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ + A₂, (psdCone n).add_mem hA₁ hA₂, B₁ + B₂,
      (nonnegMatrixCone n).add_mem hB₁ hB₂, by abel⟩
  zero_mem' := ⟨0, (psdCone n).zero_mem, 0, (nonnegMatrixCone n).zero_mem, by simp⟩
  smul_mem' c := by
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine ⟨(c : ℝ) • A, (psdCone n).smul_mem hA c.val_nonneg, (c : ℝ) • B,
      (nonnegMatrixCone n).smul_mem hB c.val_nonneg, ?_⟩
    change c • (A + B) = (c : ℝ) • A + (c : ℝ) • B
    rw [smul_add]; rfl
  isClosed' := isClosed_psdCone_add_nonnegMatrixCone n

/-- Definitional carrier equality for `ProperCone.dualDnnCone n`. -/
lemma dualDnnCone_def (n : Type*) [Fintype n] :
    (dualDnnCone n : Set (Matrix.SymmFrobenius n)) =
      {Z | ∃ A ∈ psdCone n, ∃ B ∈ nonnegMatrixCone n, Z = A + B} := rfl

/-- Membership in `ProperCone.dualDnnCone n` means decomposing as `A + B` with `A ∈ psdCone n`
and `B ∈ nonnegMatrixCone n`. -/
@[simp, grind =] lemma mem_dualDnnCone_iff {n : Type*} [Fintype n]
    {Z : Matrix.SymmFrobenius n} :
    Z ∈ dualDnnCone n ↔ ∃ A ∈ psdCone n, ∃ B ∈ nonnegMatrixCone n, Z = A + B := .rfl

/-- Exact duality between `ProperCone.dnnCone n` and `ProperCone.dualDnnCone n`:
`(dnnCone n)* = S⁺ + ℝ≥0`. -/
@[simp] theorem innerDual_dnnCone_eq (n : Type*) [Fintype n] :
    ProperCone.innerDual (dnnCone n : Set (Matrix.SymmFrobenius n)) = dualDnnCone n := by
  have hdual : ProperCone.innerDual (dualDnnCone n : Set (Matrix.SymmFrobenius n)) =
      dnnCone n := by
    ext X
    change X ∈ ProperCone.innerDual (dualDnnCone n : Set (Matrix.SymmFrobenius n)) ↔ X ∈ dnnCone n
    rw [mem_innerDual, mem_dnnCone_iff]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [← mem_psdCone_iff, ← innerDual_psdCone n, mem_innerDual]
      intro A hA
      exact h ⟨A, hA, 0, (nonnegMatrixCone n).zero_mem, by simp⟩
    · rw [← mem_nonnegMatrixCone_iff, ← innerDual_nonnegMatrixCone n, mem_innerDual]
      intro B hB
      exact h ⟨0, (psdCone n).zero_mem, B, hB, by simp⟩
    · rintro ⟨hXpsd, hXnn⟩ Z ⟨A, hA, B, hB, rfl⟩
      rw [inner_add_left]
      have h₁ : 0 ≤ inner ℝ A X := by
        rw [real_inner_comm]
        rw [← innerDual_psdCone n] at hA
        exact hA (mem_psdCone_iff.mpr hXpsd)
      have h₂ : 0 ≤ inner ℝ B X := by
        rw [real_inner_comm]
        rw [← innerDual_nonnegMatrixCone n] at hB
        exact hB (mem_nonnegMatrixCone_iff.mpr hXnn)
      exact add_nonneg h₁ h₂
  rw [← hdual, innerDual_innerDual]

/-- `psdCone n ≤ dualDnnCone n`. -/
theorem psdCone_le_dualDnnCone (n : Type*) [Fintype n] : psdCone n ≤ dualDnnCone n := by
  intro A hA
  exact ⟨A, hA, 0, (nonnegMatrixCone n).zero_mem, by simp⟩

/-- The identity matrix lies in `interior (psdCone n : Set _)`. -/
theorem one_mem_interior_psdCone (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one ∈
      interior (psdCone n : Set (Matrix.SymmFrobenius n)) := by
  rw [mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  exact Matrix.PosDef.one

/-- Exact projection duality for `psdCone n` onto `sparsitySubspace E` whenever `E` contains the
diagonal `∀ i, (i, i) ∈ E`. -/
theorem psdCone_proj_sparsitySubspace_eq {n : Type*} [Fintype n] {E : Set (n × n)}
    (hdiag : ∀ i, (i, i) ∈ E) :
    (Matrix.SymmFrobenius.sparsitySubspace E).orthogonalProjectionOnto ''
        (psdCone n : Set (Matrix.SymmFrobenius n)) =
      (ProperCone.innerDual
        ((psdCone n).suppDual (Matrix.SymmFrobenius.sparsitySubspace E) :
          Set (Matrix.SymmFrobenius.sparsitySubspace E)) :
        Set (Matrix.SymmFrobenius.sparsitySubspace E)) := by
  classical
  refine orthogonalProjectionOnto_image_eq_innerDual_suppDual_of_inter_interior
    ⟨Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one,
      Matrix.SymmFrobenius.one_mem_sparsitySubspace hdiag, ?_⟩
  rw [innerDual_psdCone]
  exact one_mem_interior_psdCone n

/-- Exact projection duality for `dnnCone n` onto `sparsitySubspace E` whenever `E` contains the
diagonal `∀ i, (i, i) ∈ E`. -/
theorem dnnCone_proj_sparsitySubspace_eq {n : Type*} [Fintype n] {E : Set (n × n)}
    (hdiag : ∀ i, (i, i) ∈ E) :
    (Matrix.SymmFrobenius.sparsitySubspace E).orthogonalProjectionOnto ''
        (dnnCone n : Set (Matrix.SymmFrobenius n)) =
      (ProperCone.innerDual
        ((dnnCone n).suppDual (Matrix.SymmFrobenius.sparsitySubspace E) :
          Set (Matrix.SymmFrobenius.sparsitySubspace E)) :
        Set (Matrix.SymmFrobenius.sparsitySubspace E)) := by
  classical
  refine orthogonalProjectionOnto_image_eq_innerDual_suppDual_of_inter_interior
    ⟨Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one,
      Matrix.SymmFrobenius.one_mem_sparsitySubspace hdiag, ?_⟩
  rw [innerDual_dnnCone_eq]
  exact interior_mono (psdCone_le_dualDnnCone n) (one_mem_interior_psdCone n)

end DnnCone

section NonClosedProjectionWitness

/-- Sharpness witness for subspace cone projection duality: for `psdCone (Fin 2)` and the
non-diagonal-containing subspace `H = sparsitySubspace {(0, 0), (0, 1), (1, 0)}`, the projected
cone `H.orthogonalProjectionOnto '' psdCone (Fin 2)` is not closed and is strictly contained in
`innerDual ((psdCone (Fin 2)).suppDual H)`. -/
theorem exists_not_isClosed_orthogonalProjectionOnto_psdCone_fin_two :
    let E : Set (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}
    let H := Matrix.SymmFrobenius.sparsitySubspace E
    ¬ IsClosed (H.orthogonalProjectionOnto '' (psdCone (Fin 2) : Set _)) ∧
      H.orthogonalProjectionOnto '' (psdCone (Fin 2) : Set _) ≠
        (ProperCone.innerDual ((psdCone (Fin 2)).suppDual H : Set H) : Set H) := by
  intro E H
  have hEsym : ∀ i j : Fin 2, (i, j) ∈ E → (j, i) ∈ E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [E]
  let Xmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hXsym : Xmat.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat]
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm Xmat hXsym
  have hXH : X ∈ H := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [E, X, Xmat]
  let c : H := ⟨X, hXH⟩
  have hc_dual : c ∈ ProperCone.innerDual ((psdCone (Fin 2)).suppDual H : Set H) := by
    rw [mem_innerDual]
    intro C hC
    simp only [SetLike.mem_coe, mem_suppDual_iff, innerDual_psdCone, mem_psdCone_iff] at hC
    have hC11 : (C : Matrix.SymmFrobenius (Fin 2)).toMatrix 1 1 = 0 :=
      C.property 1 1 (by simp [E])
    have hC01 : (C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 1 = 0 := by
      by_contra hne
      let t : ℝ := -(((C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 0 + 1) /
        (2 * (C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 1))
      let v : Fin 2 → ℝ := ![1, t]
      have hquad : 0 ≤ star v ⬝ᵥ (C : Matrix.SymmFrobenius (Fin 2)).toMatrix *ᵥ v :=
        hC.dotProduct_mulVec_nonneg v
      have hexp : star v ⬝ᵥ (C : Matrix.SymmFrobenius (Fin 2)).toMatrix *ᵥ v =
          (C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 0 +
            2 * t * (C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, hC11,
          (C : Matrix.SymmFrobenius (Fin 2)).toMatrix_apply_comm 1 0]
        ring
      rw [hexp] at hquad
      have hcancel : 2 * t * (C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 1 =
          -((C : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 0 + 1) := by
        dsimp [t]; field_simp
      linarith
    have hinner : inner ℝ C c = 0 := by
      change inner ℝ (C : Matrix.SymmFrobenius (Fin 2)) X = 0
      rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [X, Xmat, hC01, (C : Matrix.SymmFrobenius (Fin 2)).toMatrix_apply_comm 1 0]
    exact hinner.ge
  have hc_not_img : c ∉ H.orthogonalProjectionOnto '' (psdCone (Fin 2) : Set _) := by
    rintro ⟨Y, hY, hYc⟩
    have hY00 : Y.toMatrix 0 0 = 0 := by
      have h0 := congrArg (fun Z : H ↦ (Z : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 0) hYc
      rw [Matrix.SymmFrobenius.toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem hEsym Y
        (by simp [E])] at h0
      simpa [c, X, Xmat] using h0
    have hY01 : Y.toMatrix 0 1 = 1 := by
      have h1 := congrArg (fun Z : H ↦ (Z : Matrix.SymmFrobenius (Fin 2)).toMatrix 0 1) hYc
      rw [Matrix.SymmFrobenius.toMatrix_orthogonalProjectionOnto_sparsitySubspace_of_mem hEsym Y
        (by simp [E])] at h1
      simpa [c, X, Xmat] using h1
    let v : Fin 2 → ℝ := ![-(Y.toMatrix 1 1 + 1) / 2, 1]
    have hquad : 0 ≤ star v ⬝ᵥ Y.toMatrix *ᵥ v := hY.dotProduct_mulVec_nonneg v
    have hexp : star v ⬝ᵥ Y.toMatrix *ᵥ v = -1 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, hY00, hY01, Y.toMatrix_apply_comm 1 0]
      ring
    linarith
  have hne : H.orthogonalProjectionOnto '' (psdCone (Fin 2) : Set _) ≠
      (ProperCone.innerDual ((psdCone (Fin 2)).suppDual H : Set H) : Set H) :=
    fun heq ↦ hc_not_img (heq ▸ hc_dual)
  exact ⟨(orthogonalProjectionOnto_image_eq_innerDual_suppDual_iff (psdCone (Fin 2)) H).not.mp hne,
    hne⟩

end NonClosedProjectionWitness

end ProperCone
