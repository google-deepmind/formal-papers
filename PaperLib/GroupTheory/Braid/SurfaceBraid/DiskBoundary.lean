module

public import PaperLib.GroupTheory.Braid.SurfaceBraid.SurfaceConfigurationConnected

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.InnerProductSpace.Hemisphere

/-!
# Intrinsic Boundary of the Closed Disk and Collared Disk Embeddings

This module establishes, under standard Lean axioms, the intrinsic $2$-manifold boundary of the
compact closed $2$-disk `Topology.CompactClosedDisk2`, the closedness of `manifoldBoundary2`,
and collared interior open-ball embeddings for connected topological $2$-manifolds with boundary:

1. **Intrinsic boundary of $D^2$**:
   - `TopologicalSpace.IsSurfaceWithBoundary.isClosed_manifoldBoundary2`: `manifoldBoundary2 X` is
     closed in any topological $2$-manifold with boundary `X`.
   - `Topology.diskBoundaryUnitOrtho`, `Topology.diskBoundary_ortho_decomp`,
     `Topology.diskBoundary_norm_sq_ortho`: canonical orthonormal frame at unit boundary points of
     $D^2$.
   - `Topology.manifoldBoundary2_compactClosedDisk2`:
     `manifoldBoundary2 CompactClosedDisk2 = {z : CompactClosedDisk2 | ‖(z : ℝ²)‖ = 1}`.
   - `Topology.isConnected_manifoldBoundary2_compactClosedDisk2`: `manifoldBoundary2
     CompactClosedDisk2` is connected.
2. **Collared interior embeddings and complementary connectivity**:
   - `Topology.exists_collared_ball_two_interior`: existence of an open embedding
     `ψ : ball 0 2 → M` into the manifold interior `(manifoldBoundary2 M)ᶜ`.
   - `Topology.connected_annulus_collar`: connectedness of the outer collar `{1 ≤ ‖w‖ < 2}`.
   - `Topology.closure_compl_collared_disk`: `closure ((range e)ᶜ) = Uᶜ` for the unit subdisk.
   - `Topology.isOpen_connectedComponent_of_compl_open_ball`: connected components of `Uᶜ` are
     open in `Uᶜ`.

## Main declarations

- `TopologicalSpace.IsSurfaceWithBoundary.isClosed_manifoldBoundary2`
- `Topology.diskBoundaryUnitOrtho`, `Topology.diskBoundary_ortho_decomp`,
  `Topology.diskBoundary_norm_sq_ortho`
- `Topology.manifoldBoundary2_compactClosedDisk2`,
  `Topology.isConnected_manifoldBoundary2_compactClosedDisk2`
- `Topology.exists_collared_ball_two_interior`, `Topology.connected_annulus_collar`,
  `Topology.closure_compl_collared_disk`,
  `Topology.isOpen_connectedComponent_of_compl_open_ball`

## References

* R. M. de A. Cruz, *Intermediate subgroups of braid groups are not bi-orderable*,
  arXiv:2510.24947 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Metric Set TopologicalSpace
open scoped RealInnerProductSpace

/-! ### 1. Closedness of the Intrinsic Manifold Boundary and the Boundary of $D^2$ -/

namespace TopologicalSpace.IsSurfaceWithBoundary

/-- The intrinsic $2$-manifold boundary `manifoldBoundary2 X` of any topological $2$-manifold with
boundary `X` is a closed subset of `X`. -/
theorem isClosed_manifoldBoundary2 {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) : IsClosed (manifoldBoundary2 X) := by
  rw [← isOpen_compl_iff]
  exact hX.isOpen_compl_manifoldBoundary2

end TopologicalSpace.IsSurfaceWithBoundary

namespace Topology

private lemma compactClosedDisk2_plane_chart_at {z : CompactClosedDisk2}
    (hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1) :
    ∃ φ : OpenPartialHomeomorph CompactClosedDisk2 (ℝ × ℝ), z ∈ φ.source := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd) }
  let S : Set CompactClosedDisk2 :=
    {w : CompactClosedDisk2 | ‖(w : EuclideanSpace ℝ (Fin 2))‖ < 1}
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_norm.comp continuous_subtypeVal) continuous_const
  let T : Set (ℝ × ℝ) := e2 '' {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 1}
  have hT_open : IsOpen T :=
    e2.isOpenMap _ (isOpen_lt continuous_norm continuous_const)
  let fwd : CompactClosedDisk2 → ℝ × ℝ := fun w ↦ e2 w.val
  let inv : ℝ × ℝ → CompactClosedDisk2 := fun p ↦
    if hp : ‖e2.symm p‖ ≤ 1 then ⟨e2.symm p, mem_closedBall_zero_iff.mpr hp⟩
    else ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩
  refine ⟨{
    toFun := fwd
    invFun := inv
    source := S
    target := T
    map_source' := fun w hw ↦ ⟨w.val, hw, rfl⟩
    map_target' := fun p ⟨v, hv, hvp⟩ ↦ by
      have hv_lt : ‖v‖ < 1 := hv
      have hsymm : e2.symm p = v := by rw [← hvp]; exact e2.symm_apply_apply v
      change ‖(inv p : EuclideanSpace ℝ (Fin 2))‖ < 1
      dsimp only [inv]
      split_ifs with h
      · simpa [hsymm] using hv_lt
      · exact absurd (by rw [hsymm]; exact hv_lt.le) h
    left_inv' := fun w _ ↦ by
      have hwle : ‖e2.symm (fwd w)‖ ≤ 1 := by
        simpa [fwd] using mem_closedBall_zero_iff.mp w.property
      dsimp only [inv]
      split_ifs
      ext1
      exact e2.symm_apply_apply w.val
    right_inv' := fun p ⟨v, hv, hvp⟩ ↦ by
      have hv_lt : ‖v‖ < 1 := hv
      have hsymm : e2.symm p = v := by rw [← hvp]; exact e2.symm_apply_apply v
      have hp_le : ‖e2.symm p‖ ≤ 1 := by rw [hsymm]; exact hv_lt.le
      dsimp only [fwd, inv]
      split_ifs
      exact e2.apply_symm_apply p
    open_source := hS_open
    open_target := hT_open
    continuousOn_toFun := (e2.continuous.comp continuous_subtypeVal).continuousOn
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk ?_ _
      have hcont : Continuous fun p : T ↦ e2.symm p.val :=
        e2.symm.continuous.comp continuous_subtypeVal
      refine hcont.congr fun ⟨p, hp⟩ ↦ ?_
      obtain ⟨v, hv, hvp⟩ := hp
      have hv_lt : ‖v‖ < 1 := hv
      have hsymm : e2.symm p = v := by rw [← hvp]; exact e2.symm_apply_apply v
      have hp_le : ‖e2.symm p‖ ≤ 1 := by rw [hsymm]; exact hv_lt.le
      change e2.symm p = (inv p).val
      dsimp only [inv]
      split_ifs
      rfl
  }, hz⟩

/-- Unit vector orthogonal to a unit boundary point `z₀` of `CompactClosedDisk2`, obtained by a
quarter-turn rotation in `ℝ²`. -/
def diskBoundaryUnitOrtho (z₀ : CompactClosedDisk2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(z₀.val 1), z₀.val 0]

/-- `diskBoundaryUnitOrtho z₀` is orthogonal to `z₀`. -/
lemma diskBoundaryUnitOrtho_inner_self (z₀ : CompactClosedDisk2) :
    ⟪diskBoundaryUnitOrtho z₀, z₀.val⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [diskBoundaryUnitOrtho, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `diskBoundaryUnitOrtho z₀` has unit squared norm whenever `‖z₀‖ = 1`. -/
lemma diskBoundaryUnitOrtho_norm_sq {z₀ : CompactClosedDisk2} (hz : ‖z₀.val‖ = 1) :
    ‖diskBoundaryUnitOrtho z₀‖ ^ 2 = 1 := by
  have h1 : ‖z₀.val‖ ^ 2 = 1 := by rw [hz, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1 ⊢
  simp only [diskBoundaryUnitOrtho, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  linarith [h1]

/-- Orthogonal expansion of any vector `v : ℝ²` in the orthonormal frame
`(diskBoundaryUnitOrtho z₀, z₀)`. -/
lemma diskBoundary_ortho_decomp {z₀ : CompactClosedDisk2} (hz : ‖z₀.val‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, diskBoundaryUnitOrtho z₀⟫ • diskBoundaryUnitOrtho z₀ + ⟪v, z₀.val⟫ • z₀.val := by
  have h_sq : z₀.val 0 ^ 2 + z₀.val 1 ^ 2 = 1 := by
    have h1 : ‖z₀.val‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  ext i
  have hiu : ⟪v, diskBoundaryUnitOrtho z₀⟫ = -(v 0) * (z₀.val 1) + (v 1) * (z₀.val 0) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [diskBoundaryUnitOrtho, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hiz : ⟪v, z₀.val⟫ = (v 0) * (z₀.val 0) + (v 1) * (z₀.val 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  fin_cases i
  · change v 0 =
      ⟪v, diskBoundaryUnitOrtho z₀⟫ * (-(z₀.val 1)) + ⟪v, z₀.val⟫ * (z₀.val 0)
    rw [hiu, hiz]
    calc
      v 0 = v 0 * (z₀.val 0 ^ 2 + z₀.val 1 ^ 2) := by rw [h_sq, mul_one]
      _ = (-(v 0) * z₀.val 1 + v 1 * z₀.val 0) * (-z₀.val 1) +
          (v 0 * z₀.val 0 + v 1 * z₀.val 1) * z₀.val 0 := by ring
  · change v 1 =
      ⟪v, diskBoundaryUnitOrtho z₀⟫ * (z₀.val 0) + ⟪v, z₀.val⟫ * (z₀.val 1)
    rw [hiu, hiz]
    calc
      v 1 = v 1 * (z₀.val 0 ^ 2 + z₀.val 1 ^ 2) := by rw [h_sq, mul_one]
      _ = (-(v 0) * z₀.val 1 + v 1 * z₀.val 0) * z₀.val 0 +
          (v 0 * z₀.val 0 + v 1 * z₀.val 1) * z₀.val 1 := by ring

/-- Squared norm of a linear combination `a • diskBoundaryUnitOrtho z₀ + b • z₀`. -/
lemma diskBoundary_norm_sq_ortho {z₀ : CompactClosedDisk2} (hz : ‖z₀.val‖ = 1) (a b : ℝ) :
    ‖a • diskBoundaryUnitOrtho z₀ + b • z₀.val‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h_orth : ⟪a • diskBoundaryUnitOrtho z₀, b • z₀.val⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, diskBoundaryUnitOrtho_inner_self z₀,
      mul_zero, mul_zero]
  rw [norm_add_sq_real, h_orth, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, diskBoundaryUnitOrtho_norm_sq hz,
    show ‖z₀.val‖ ^ 2 = 1 by rw [hz, one_pow], mul_one, mul_one]

private lemma diskBoundary_mem_half_disk_chart {z₀ : CompactClosedDisk2}
    (hz : ‖z₀.val‖ = 1) (a : ℝ) (b : Set.Ici (0 : ℝ))
    (ha : |a| < 1 / 4) (hb : b.val < Real.sqrt (1 - a ^ 2) - 1 / 2) :
    a • diskBoundaryUnitOrtho z₀ + (Real.sqrt (1 - a ^ 2) - b.val) • z₀.val ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_one,
    diskBoundary_norm_sq_ortho hz]
  have ha_sq : a ^ 2 < 1 / 16 := by nlinarith [sq_abs a, abs_nonneg a]
  have hrt_sq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hb_nonneg : 0 ≤ b.val := b.property
  have hpos : 0 < Real.sqrt (1 - a ^ 2) - b.val := by linarith
  have hle : Real.sqrt (1 - a ^ 2) - b.val ≤ Real.sqrt (1 - a ^ 2) := by linarith
  nlinarith

private lemma diskBoundary_chart_at_sphere_pt {z₀ : CompactClosedDisk2}
    (hz : ‖(z₀ : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    z₀ ∈ TopologicalSpace.manifoldBoundary2 CompactClosedDisk2 := by
  let u₀ := diskBoundaryUnitOrtho z₀
  have hu₀_norm : ‖u₀‖ ^ 2 = 1 := diskBoundaryUnitOrtho_norm_sq hz
  have hz_norm : ‖z₀.val‖ ^ 2 = 1 := by rw [hz, one_pow]
  have hu₀_inner : ⟪u₀, z₀.val⟫ = 0 := diskBoundaryUnitOrtho_inner_self z₀
  let S : Set CompactClosedDisk2 :=
    {w | |⟪w.val, u₀⟫| < 1 / 4 ∧ 1 / 2 < ⟪w.val, z₀.val⟫}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {w : CompactClosedDisk2 | |⟪w.val, u₀⟫| < 1 / 4} :=
      isOpen_lt ((continuous_inner.comp (continuous_subtypeVal.prodMk continuous_const)).abs)
        continuous_const
    have h2 : IsOpen {w : CompactClosedDisk2 | 1 / 2 < ⟪w.val, z₀.val⟫} :=
      isOpen_lt continuous_const (continuous_inner.comp
        (continuous_subtypeVal.prodMk continuous_const))
    exact h1.inter h2
  let T : Set (ℝ × Set.Ici (0 : ℝ)) :=
    {p | |p.1| < 1 / 4 ∧ p.2.val < Real.sqrt (1 - p.1 ^ 2) - 1 / 2}
  have hT_open : IsOpen T :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt (continuous_subtypeVal.comp continuous_snd)
        ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).sub
          continuous_const))
  let fwd : CompactClosedDisk2 → ℝ × Set.Ici (0 : ℝ) := fun w ↦
    (⟪w.val, u₀⟫, ⟨max 0 (Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) - ⟪w.val, z₀.val⟫), le_max_left _ _⟩)
  let inv : ℝ × Set.Ici (0 : ℝ) → CompactClosedDisk2 := fun p ↦
    if hp : p ∈ T then
      ⟨p.1 • u₀ + (Real.sqrt (1 - p.1 ^ 2) - p.2.val) • z₀.val,
        diskBoundary_mem_half_disk_chart hz p.1 p.2 hp.1 hp.2⟩
    else z₀
  have h_rt_ge : ∀ w ∈ S, ⟪w.val, z₀.val⟫ ≤ Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) := fun w hw ↦ by
    have hnorm : ‖w.val‖ ^ 2 ≤ 1 := by
      have h := mem_closedBall_zero_iff.mp w.property
      nlinarith [norm_nonneg w.val]
    have hsum : ⟪w.val, u₀⟫ ^ 2 + ⟪w.val, z₀.val⟫ ^ 2 ≤ 1 := by
      have hdec := diskBoundary_ortho_decomp hz w.val
      rw [← diskBoundary_norm_sq_ortho hz ⟪w.val, u₀⟫ ⟪w.val, z₀.val⟫]
      exact hdec ▸ hnorm
    have h1 : ⟪w.val, u₀⟫ ^ 2 < 1 / 16 := by
      nlinarith [sq_abs ⟪w.val, u₀⟫, abs_nonneg ⟪w.val, u₀⟫, hw.1]
    have h0 : 0 ≤ 1 - ⟪w.val, u₀⟫ ^ 2 := by linarith
    have hsq : ⟪w.val, z₀.val⟫ ^ 2 ≤ Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt h0]; linarith
    nlinarith [Real.sqrt_nonneg (1 - ⟪w.val, u₀⟫ ^ 2), hw.2]
  have h_inv_val : ∀ p ∈ T, (inv p).val = p.1 • u₀ + (Real.sqrt (1 - p.1 ^ 2) - p.2.val) • z₀.val :=
    fun p hp ↦ by
      dsimp only [inv]
      split_ifs
      rfl
  let φ : OpenPartialHomeomorph CompactClosedDisk2 (ℝ × Set.Ici (0 : ℝ)) :=
    { toFun := fwd
      invFun := inv
      source := S
      target := T
      map_source' := fun w hw ↦ by
        refine ⟨hw.1, ?_⟩
        change max 0 (Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) - ⟪w.val, z₀.val⟫) <
          Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) - 1 / 2
        rw [max_eq_right (sub_nonneg.mpr (h_rt_ge w hw))]
        linarith [hw.2]
      map_target' := fun p hp ↦ by
        let v := p.1 • u₀ + (Real.sqrt (1 - p.1 ^ 2) - p.2.val) • z₀.val
        have h1 : ⟪v, u₀⟫ = p.1 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu₀_norm, real_inner_comm, hu₀_inner]
          ring
        have h2 : ⟪v, z₀.val⟫ = Real.sqrt (1 - p.1 ^ 2) - p.2.val := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hu₀_inner, real_inner_self_eq_norm_sq, hz_norm]
          ring
        have hv_eq : (inv p).val = v := h_inv_val p hp
        change |⟪(inv p).val, u₀⟫| < 1 / 4 ∧ 1 / 2 < ⟪(inv p).val, z₀.val⟫
        rw [hv_eq, h1, h2]
        exact ⟨hp.1, by linarith [hp.2]⟩
      left_inv' := fun w hw ↦ by
        have hmem : fwd w ∈ T := by
          refine ⟨hw.1, ?_⟩
          change max 0 (Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) - ⟪w.val, z₀.val⟫) <
            Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) - 1 / 2
          rw [max_eq_right (sub_nonneg.mpr (h_rt_ge w hw))]
          linarith [hw.2]
        ext1
        rw [h_inv_val _ hmem]
        change ⟪w.val, u₀⟫ • u₀ + (Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) -
          max 0 (Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2) - ⟪w.val, z₀.val⟫)) • z₀.val = w.val
        rw [max_eq_right (sub_nonneg.mpr (h_rt_ge w hw)), sub_sub_cancel]
        exact (diskBoundary_ortho_decomp hz w.val).symm
      right_inv' := fun p hp ↦ by
        let v := p.1 • u₀ + (Real.sqrt (1 - p.1 ^ 2) - p.2.val) • z₀.val
        have h1 : ⟪v, u₀⟫ = p.1 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu₀_norm, real_inner_comm, hu₀_inner]
          ring
        have h2 : ⟪v, z₀.val⟫ = Real.sqrt (1 - p.1 ^ 2) - p.2.val := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hu₀_inner, real_inner_self_eq_norm_sq, hz_norm]
          ring
        have hv_eq : (inv p).val = v := h_inv_val p hp
        apply Prod.ext
        · change ⟪(inv p).val, u₀⟫ = p.1
          rw [hv_eq, h1]
        · apply Subtype.ext
          change max 0 (Real.sqrt (1 - ⟪(inv p).val, u₀⟫ ^ 2) - ⟪(inv p).val, z₀.val⟫) = p.2.val
          rw [hv_eq, h1, h2, sub_sub_cancel, max_eq_right p.2.property]
      open_source := hS_open
      open_target := hT_open
      continuousOn_toFun := by
        refine Continuous.continuousOn ?_
        refine (continuous_inner.comp (continuous_subtypeVal.prodMk continuous_const)).prodMk ?_
        refine Continuous.subtype_mk (continuous_const.max ?_) _
        exact (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_inner.comp (continuous_subtypeVal.prodMk continuous_const)).pow 2))).sub
          (continuous_inner.comp (continuous_subtypeVal.prodMk continuous_const))
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        let inv0 : T → EuclideanSpace ℝ (Fin 2) := fun p ↦
          p.val.1 • u₀ + (Real.sqrt (1 - p.val.1 ^ 2) - p.val.2.val) • z₀.val
        have hcont0 : Continuous inv0 :=
          ((continuous_fst.comp continuous_subtypeVal).smul continuous_const).add
            (((Real.continuous_sqrt.comp (continuous_const.sub
              ((continuous_fst.comp continuous_subtypeVal).pow 2))).sub
              (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).smul
              continuous_const)
        exact hcont0.congr fun ⟨p, hp⟩ ↦ (h_inv_val p hp).symm }
  have hz₀_S : z₀ ∈ φ.source := by
    refine ⟨?_, ?_⟩
    · rw [real_inner_comm, hu₀_inner, abs_zero]; norm_num
    · rw [real_inner_self_eq_norm_sq, hz_norm]; norm_num
  have h0 : (φ z₀).2.val = 0 := by
    change max 0 (Real.sqrt (1 - ⟪z₀.val, u₀⟫ ^ 2) - ⟪z₀.val, z₀.val⟫) = 0
    rw [real_inner_comm, hu₀_inner, real_inner_self_eq_norm_sq, hz_norm]
    simp
  exact (TopologicalSpace.mem_manifoldBoundary2_iff z₀).mpr ⟨φ, hz₀_S, h0⟩

/-- The intrinsic $2$-manifold boundary `manifoldBoundary2 CompactClosedDisk2` is the unit
circle `{z : CompactClosedDisk2 | ‖(z : ℝ²)‖ = 1}`. -/
theorem manifoldBoundary2_compactClosedDisk2 :
    TopologicalSpace.manifoldBoundary2 CompactClosedDisk2 =
      {z : CompactClosedDisk2 | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ diskBoundary_chart_at_sphere_pt hz⟩
  have hle : ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨ψ, hψ⟩ := compactClosedDisk2_plane_chart_at hlt
    exact False.elim (TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart ψ hψ hz)
  · exact heq

/-- The intrinsic $2$-manifold boundary `manifoldBoundary2 CompactClosedDisk2` is connected. -/
theorem isConnected_manifoldBoundary2_compactClosedDisk2 :
    IsConnected (TopologicalSpace.manifoldBoundary2 CompactClosedDisk2) := by
  rw [manifoldBoundary2_compactClosedDisk2]
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → CompactClosedDisk2 := fun u ↦
    ⟨u.val, sphere_subset_closedBall u.property⟩
  have hf_cont : Continuous f :=
    continuous_subtypeVal.subtype_mk _
  have himg : Set.range f = {z : CompactClosedDisk2 | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_sphere_zero_iff_norm.mp u.property
    · intro hz
      exact ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩, Subtype.ext rfl⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  rw [← himg]
  exact isConnected_range hf_cont

/-! ### 2. Collared Interior Disk Embeddings and Complementary Connectivity -/

/-- Any connected topological $2$-manifold with boundary `M` admits an open embedding
`ψ : ball 0 2 → M` into the manifold interior `(manifoldBoundary2 M)ᶜ`. -/
lemma exists_collared_ball_two_interior {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M) :
    ∃ ψ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → M,
      IsOpenEmbedding ψ ∧ Set.range ψ ⊆ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
  let intM : Set M := (TopologicalSpace.manifoldBoundary2 M)ᶜ
  have hintM_open : IsOpen intM := hM.isOpen_compl_manifoldBoundary2
  have _ : IsTopologicalSurface ↥intM := hM.isTopologicalSurface_compl_manifoldBoundary2
  have _ : PathConnectedSpace ↥intM := hM.pathConnectedSpace_compl_manifoldBoundary2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥intM)
  obtain ⟨φ, hx₀⟩ := IsTopologicalSurface.exists_openPartialHomeomorph x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x₀) (φ.map_source hx₀)
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd) }
  let scale : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    e2.trans ((Homeomorph.smulOfNeZero (ε / 2) (half_pos hε).ne').trans
      (Homeomorph.addLeft (φ x₀)))
  have hscale_ball : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2, scale v ∈ φ.target := by
    intro v hv
    apply hball
    have hv_lt : ‖v‖ < 2 := mem_ball_zero_iff.mp hv
    have h0 : |v 0| ≤ ‖v‖ := by
      have h := PiLp.norm_apply_le v 0
      simpa [Real.norm_eq_abs] using h
    have h1 : |v 1| ≤ ‖v‖ := by
      have h := PiLp.norm_apply_le v 1
      simpa [Real.norm_eq_abs] using h
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hs0 : (scale v).1 = (φ x₀).1 + (ε / 2) * v 0 := by simp [scale, e2]
    have hs1 : (scale v).2 = (φ x₀).2 + (ε / 2) * v 1 := by simp [scale, e2]
    rw [hs0, hs1, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
      abs_of_pos (half_pos hε), max_lt_iff]
    exact ⟨by nlinarith, by nlinarith⟩
  let scaleEmb : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ := fun v ↦ scale v.val
  have hscaleEmb : IsOpenEmbedding scaleEmb :=
    scale.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal
  let g : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → ↥intM := fun v ↦ φ.symm (scale v.val)
  have hg_cont : Continuous g :=
    φ.continuousOn_symm.comp_continuous (scale.continuous.comp continuous_subtypeVal)
      (fun v ↦ hscale_ball v.val v.property)
  have hg_inj : Function.Injective g := fun v₁ v₂ h ↦ by
    have h1 := hscale_ball v₁.val v₁.property
    have h2 := hscale_ball v₂.val v₂.property
    have heq : scale v₁.val = scale v₂.val :=
      (φ.right_inv h1).symm.trans ((congrArg φ h).trans (φ.right_inv h2))
    exact Subtype.ext (scale.injective heq)
  have hg_open : IsOpenMap g := by
    intro U hU
    have hU' : IsOpen (scaleEmb '' U) := hscaleEmb.isOpenMap U hU
    have himg : g '' U = φ.symm '' (scaleEmb '' U) := by ext y; simp [g, scaleEmb]
    rw [himg]
    exact φ.symm.isOpen_image_of_subset_source hU' <| by
      rintro q ⟨v, _, rfl⟩
      exact hscale_ball v.val v.property
  have hg_emb : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap hg_cont hg_inj hg_open
  exact ⟨Subtype.val ∘ g, hintM_open.isOpenEmbedding_subtypeVal.comp hg_emb,
    fun y ⟨v, hv⟩ ↦ by rw [← hv]; exact (g v).property⟩

/-- The outer collar `ψ '' {1 ≤ ‖w‖ < 2}` is connected. -/
lemma connected_annulus_collar {M : Type*} [TopologicalSpace M]
    (ψ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → M) (hψ : IsOpenEmbedding ψ) :
    IsConnected (ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | 1 ≤ ‖w.val‖}) := by
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let _ : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hrank 0 zero_le_one)
  let I12 : Set ℝ := Set.Ico (1 : ℝ) 2
  let _ : ConnectedSpace I12 := isConnected_iff_connectedSpace.mp
    ((convex_Ico (1 : ℝ) 2).isConnected ⟨1, by norm_num⟩)
  let f : S1 × I12 → M := fun ⟨u, t⟩ ↦
    ψ ⟨t.val • u.val, mem_ball_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one t.property.1),
        mem_sphere_zero_iff_norm.mp u.property, mul_one]
      exact t.property.2⟩
  have hf_cont : Continuous f := by
    refine hψ.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)
  have himg : Set.range f =
      ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | 1 ≤ ‖w.val‖} := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, t⟩, rfl⟩
      refine ⟨⟨t.val • u.val, mem_ball_zero_iff.mpr ?_⟩, ?_, rfl⟩
      · rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one t.property.1),
          mem_sphere_zero_iff_norm.mp u.property, mul_one]
        exact t.property.2
      · rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one t.property.1),
          mem_sphere_zero_iff_norm.mp u.property, mul_one]
        exact t.property.1
    · rintro ⟨w, hw, rfl⟩
      have hwpos : 0 < ‖w.val‖ := lt_of_lt_of_le zero_lt_one hw
      let u : S1 := ⟨‖w.val‖⁻¹ • w.val, mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),
          inv_mul_cancel₀ hwpos.ne']⟩
      let t : I12 := ⟨‖w.val‖, hw, mem_ball_zero_iff.mp w.property⟩
      refine ⟨(u, t), congrArg ψ (Subtype.ext ?_)⟩
      simp [u, t, smul_smul, mul_inv_cancel₀ hwpos.ne']
  rw [← himg]
  exact isConnected_range hf_cont

/-- The open unit disk inside a collared `ball 0 2` embedding is open in `M`. -/
lemma isOpen_annulus_open_disk_subset {M : Type*} [TopologicalSpace M]
    (ψ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → M) (hψ : IsOpenEmbedding ψ) :
    IsOpen (ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1}) := by
  have hsub : IsOpen {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_subtypeVal) continuous_const
  exact hψ.isOpenMap _ hsub

/-- Closure of the complement of the closed unit disk `e(D²)` inside `M` equals the complement
of the open unit disk `U`. -/
lemma closure_compl_collared_disk {M : Type*} [TopologicalSpace M]
    (ψ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → M) (hψ : IsOpenEmbedding ψ) :
    let e : CompactClosedDisk2 → M := fun z ↦
      ψ ⟨z.val, mem_ball_zero_iff.mpr (lt_of_le_of_lt
          (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩
    closure ((Set.range e)ᶜ : Set M) =
      (ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1})ᶜ := by
  intro e
  let U : Set M := ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1}
  have hU_open : IsOpen U := isOpen_annulus_open_disk_subset ψ hψ
  have _ : CompactSpace CompactClosedDisk2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hsub : U ⊆ Set.range e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w.val, mem_closedBall_zero_iff.mpr (le_of_lt hw)⟩, rfl⟩
  have hcl_sub : closure ((Set.range e)ᶜ : Set M) ⊆ Uᶜ :=
    closure_minimal (Set.compl_subset_compl.mpr hsub) hU_open.isClosed_compl
  refine subset_antisymm hcl_sub ?_
  intro y hy
  by_cases hyA : y ∈ Set.range e
  · obtain ⟨z, rfl⟩ := hyA
    have hz_eq1 : ‖z.val‖ = 1 := by
      have hz_le : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      refine le_antisymm hz_le (le_of_not_gt fun hlt ↦ hy ?_)
      exact ⟨⟨z.val, mem_ball_zero_iff.mpr (lt_trans hlt one_lt_two)⟩, hlt, rfl⟩
    rw [_root_.mem_closure_iff]
    intro V hV hyV
    let W : Set (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := ψ ⁻¹' V
    have hW_open : IsOpen W := hV.preimage hψ.continuous
    let w₀ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
      ⟨z.val, mem_ball_zero_iff.mpr (by rw [hz_eq1]; norm_num)⟩
    have hw₀W : w₀.val ∈ (Subtype.val '' W : Set (EuclideanSpace ℝ (Fin 2))) := ⟨w₀, hyV, rfl⟩
    have hsubW_open : IsOpen (Subtype.val '' W : Set (EuclideanSpace ℝ (Fin 2))) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hW_open
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hsubW_open z.val hw₀W
    let t : ℝ := 1 + min (δ / 2) (1 / 2)
    have ht_gt : 1 < t := by
      have hmin : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
      linarith
    have ht_lt : t < 2 := by
      have hmin : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    have htz_norm : ‖t • z.val‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one ht_gt.le), hz_eq1, mul_one]
    have htz_ball : t • z.val ∈ ball z.val δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub_vec : t • z.val - z.val = (min (δ / 2) (1 / 2)) • z.val := by
        simp only [t, add_smul, one_smul, add_sub_cancel_left]
      rw [hsub_vec, norm_smul, Real.norm_of_nonneg (le_min (half_pos hδ).le (by norm_num)),
        hz_eq1, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have htz_ball2 : t • z.val ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
      mem_ball_zero_iff.mpr (by rw [htz_norm]; exact ht_lt)
    let w₁ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := ⟨t • z.val, htz_ball2⟩
    have hw₁W : w₁ ∈ W := by
      obtain ⟨w', hw'W, hw'eq⟩ := hball htz_ball
      have hww' : w₁ = w' := Subtype.ext hw'eq.symm
      rwa [hww']
    have hw₁_notA : ψ w₁ ∉ Set.range e := by
      rintro ⟨z', hz'⟩
      have heq := hψ.injective hz'
      have hnorm := congrArg (fun u : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ↦ ‖u.val‖) heq
      change ‖z'.val‖ = ‖w₁.val‖ at hnorm
      have hz'_le : ‖z'.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z'.property
      have hw₁_gt : 1 < ‖w₁.val‖ := by change 1 < ‖t • z.val‖; rw [htz_norm]; exact ht_gt
      linarith
    exact ⟨ψ w₁, hw₁W, hw₁_notA⟩
  · exact subset_closure hyA

/-- Connected components of the complement of an open collared unit ball in a $2$-manifold with
boundary are open in that complement. -/
lemma isOpen_connectedComponent_of_compl_open_ball
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    (ψ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → M) (hψ : IsOpenEmbedding ψ)
    (x : ↥((ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1})ᶜ : Set M)) :
    IsOpen (connectedComponent x) := by
  let U : Set M := ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1}
  let A : Set M := ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ ≤ 1}
  have _ : CompactSpace CompactClosedDisk2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hA_eq : A = Set.range fun z : CompactClosedDisk2 ↦
      ψ ⟨z.val, mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩ := by
    ext y
    simp only [A, Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.val, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z.val, mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩,
        mem_closedBall_zero_iff.mp z.property, rfl⟩
  have hA_closed : IsClosed A := by
    rw [hA_eq]
    exact (isCompact_range (hψ.continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal _))).isClosed
  have _ : LocallyPathConnectedSpace M := hM.locallyPathConnectedSpace
  have h_lpc : LocallyConnectedSpace ↥(Uᶜ : Set M) := by
    rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
    intro y V hV
    rw [_root_.mem_nhds_iff] at hV
    obtain ⟨V₀, hV₀_sub, hV₀_open, hyV₀⟩ := hV
    suffices ∃ W : Set ↥(Uᶜ : Set M), W ⊆ V₀ ∧ IsOpen W ∧ y ∈ W ∧ IsConnected W by
      obtain ⟨W, hWV₀, hW_open, hyW, hW_conn⟩ := this
      exact ⟨W, hWV₀.trans hV₀_sub, hW_open, hyW, hW_conn⟩
    by_cases hyA : y.val ∈ A
    · obtain ⟨w, hw_le, hwy⟩ := hyA
      have hw_ge1 : 1 ≤ ‖w.val‖ := by
        by_contra hlt
        push Not at hlt
        exact y.property ⟨w, hlt, hwy⟩
      have hw_eq1 : ‖w.val‖ = 1 := le_antisymm hw_le hw_ge1
      obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hV₀_open
      have hyO : y.val ∈ O := by
        have : y ∈ (Subtype.val ⁻¹' O : Set ↥(Uᶜ : Set M)) := hO_eq ▸ hyV₀
        exact this
      have hsubW_open : IsOpen (Subtype.val '' (ψ ⁻¹' O) : Set (EuclideanSpace ℝ (Fin 2))) :=
        isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (hO_open.preimage hψ.continuous)
      have hwO : w.val ∈ (Subtype.val '' (ψ ⁻¹' O) : Set (EuclideanSpace ℝ (Fin 2))) :=
        ⟨w, by change ψ w ∈ O; rwa [hwy], rfl⟩
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hsubW_open w.val hwO
      let ε : ℝ := min (δ / 4) (1 / 4)
      have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
      have hε_le : ε ≤ 1 / 4 := min_le_right _ _
      have hε_leδ : ε ≤ δ / 4 := min_le_left _ _
      let w0D : CompactClosedDisk2 := ⟨w.val, mem_closedBall_zero_iff.mpr hw_eq1.le⟩
      let u₀ := diskBoundaryUnitOrtho w0D
      have hu₀_norm : ‖u₀‖ ^ 2 = 1 := diskBoundaryUnitOrtho_norm_sq hw_eq1
      have hw_norm : ‖w.val‖ ^ 2 = 1 := by rw [hw_eq1, one_pow]
      have hu₀_inner : ⟪u₀, w.val⟫ = 0 := diskBoundaryUnitOrtho_inner_self w0D
      have hu₀_norm1 : ‖u₀‖ = 1 := by nlinarith [norm_nonneg u₀, hu₀_norm]
      let P : Set (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
        {v | 1 ≤ ‖v.val‖ ∧ |⟪v.val, u₀⟫| < ε ∧
          Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) ≤ ⟪v.val, w.val⟫ ∧
          ⟪v.val, w.val⟫ < 1 + ε}
      have hP_sub_ball : ∀ v ∈ P, dist v.val w.val < δ := fun v hv ↦ by
        have hdecomp := diskBoundary_ortho_decomp (z₀ := w0D) hw_eq1 v.val
        have h1 : |⟪v.val, u₀⟫| < ε := hv.2.1
        have h1_sq : ⟪v.val, u₀⟫ ^ 2 < 1 / 16 := by
          nlinarith [sq_abs ⟪v.val, u₀⟫, abs_nonneg ⟪v.val, u₀⟫]
        have hrt : 1 - ⟪v.val, u₀⟫ ^ 2 ≤ Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) := by
          have h01 : 0 ≤ 1 - ⟪v.val, u₀⟫ ^ 2 := by linarith
          have hle1 : 1 - ⟪v.val, u₀⟫ ^ 2 ≤ 1 := by linarith [sq_nonneg ⟪v.val, u₀⟫]
          calc
            1 - ⟪v.val, u₀⟫ ^ 2 =
                Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) * Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) :=
              (Real.mul_self_sqrt h01).symm
            _ ≤ Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hle1) (Real.sqrt_nonneg _)
            _ = Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) := mul_one _
        have hdiff_b_lo : -⟪v.val, u₀⟫ ^ 2 ≤ ⟪v.val, w.val⟫ - 1 := by linarith [hv.2.2.1, hrt]
        have hdiff_b_hi : ⟪v.val, w.val⟫ - 1 < ε := by linarith [hv.2.2.2]
        have h_abs_b : |⟪v.val, w.val⟫ - 1| < ε + ε ^ 2 := by
          rw [abs_lt]
          have h1sq' : ⟪v.val, u₀⟫ ^ 2 < ε ^ 2 := by
            have heps_sq : |⟪v.val, u₀⟫| ^ 2 < ε ^ 2 := by nlinarith [abs_nonneg ⟪v.val, u₀⟫]
            simpa [sq_abs] using heps_sq
          exact ⟨by linarith [sq_nonneg ε], by linarith [sq_nonneg ε]⟩
        have hsub : v.val - w.val = ⟪v.val, u₀⟫ • u₀ + (⟪v.val, w.val⟫ - 1) • w.val := by
          have hw0 : (w0D : EuclideanSpace ℝ (Fin 2)) = w.val := rfl
          have hu0 : diskBoundaryUnitOrtho w0D = u₀ := rfl
          rw [hw0, hu0] at hdecomp
          conv_lhs => rw [hdecomp]
          rw [sub_smul, one_smul, add_sub_assoc]
        rw [dist_eq_norm, hsub]
        have htri : ‖⟪v.val, u₀⟫ • u₀ + (⟪v.val, w.val⟫ - 1) • w.val‖ ≤
            ‖⟪v.val, u₀⟫ • u₀‖ + ‖(⟪v.val, w.val⟫ - 1) • w.val‖ := norm_add_le _ _
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀_norm1, hw_eq1,
          mul_one, mul_one] at htri
        nlinarith [sq_nonneg ε]
      let P0 : Set (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
        {v | |⟪v.val, u₀⟫| < ε ∧ 0 < ⟪v.val, w.val⟫ ∧ ⟪v.val, w.val⟫ < 1 + ε}
      have hP0_open : IsOpen P0 := by
        have h1 : IsOpen {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | |⟪v.val, u₀⟫| < ε} :=
          isOpen_lt ((continuous_inner.comp
            (continuous_subtypeVal.prodMk continuous_const)).abs) continuous_const
        have h2 : IsOpen {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | 0 < ⟪v.val, w.val⟫} :=
          isOpen_lt continuous_const (continuous_inner.comp
            (continuous_subtypeVal.prodMk continuous_const))
        have h3 : IsOpen {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ⟪v.val, w.val⟫ < 1 + ε} :=
          isOpen_lt (continuous_inner.comp
            (continuous_subtypeVal.prodMk continuous_const)) continuous_const
        exact h1.inter (h2.inter h3)
      let W : Set ↥(Uᶜ : Set M) := Subtype.val ⁻¹' (ψ '' P0)
      have hW_open : IsOpen W := (hψ.isOpenMap _ hP0_open).preimage continuous_subtypeVal
      have hW_eq_P : W = {z : ↥(Uᶜ : Set M) | ∃ v ∈ P, ψ v = z.val} := by
        ext z
        simp only [W, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨v, hvP0, hvz⟩
          have hv_ge : 1 ≤ ‖v.val‖ := by
            by_contra hlt
            push Not at hlt
            exact z.property ⟨v, hlt, hvz⟩
          have hv_sq : ⟪v.val, u₀⟫ ^ 2 + ⟪v.val, w.val⟫ ^ 2 ≥ 1 := by
            have hdec := diskBoundary_ortho_decomp (z₀ := w0D) hw_eq1 v.val
            rw [← diskBoundary_norm_sq_ortho (z₀ := w0D) hw_eq1, ← hdec]
            exact one_le_pow₀ hv_ge
          have hrt : Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) ≤ ⟪v.val, w.val⟫ := by
            rw [Real.sqrt_le_iff]
            exact ⟨hvP0.2.1.le, by linarith⟩
          exact ⟨v, ⟨hv_ge, hvP0.1, hrt, hvP0.2.2⟩, hvz⟩
        · rintro ⟨v, hvP, hvz⟩
          have h1sq : ⟪v.val, u₀⟫ ^ 2 < 1 / 16 := by
            nlinarith [sq_abs ⟪v.val, u₀⟫, abs_nonneg ⟪v.val, u₀⟫, hvP.2.1]
          have hpos : 0 < ⟪v.val, w.val⟫ :=
            lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hvP.2.2.1
          exact ⟨v, ⟨hvP.2.1, hpos, hvP.2.2.2⟩, hvz⟩
      have hyW : y ∈ W := by
        rw [hW_eq_P]
        refine ⟨w, ⟨hw_ge1, ?_, ?_, ?_⟩, hwy⟩
        · rw [real_inner_comm, hu₀_inner, abs_zero]
          exact hε_pos
        · rw [real_inner_comm, hu₀_inner, real_inner_self_eq_norm_sq, hw_norm]
          norm_num
        · rw [real_inner_self_eq_norm_sq, hw_norm]
          linarith
      have hWV : W ⊆ V₀ := by
        intro z hz
        rw [hW_eq_P] at hz
        obtain ⟨v, hvP, hvz⟩ := hz
        obtain ⟨v', hv'O, hv'eq⟩ := hδ_ball (hP_sub_ball v hvP)
        have hvO : ψ v ∈ O := by rwa [← Subtype.ext hv'eq]
        rw [hvz] at hvO
        have hz_pre : z ∈ (Subtype.val ⁻¹' O : Set ↥(Uᶜ : Set M)) := hvO
        rwa [hO_eq] at hz_pre
      have hW_conn : IsConnected W := by
        let S : Set (ℝ × ℝ) :=
          {q | |q.1| < ε ∧ 0 ≤ q.2 ∧ Real.sqrt (1 - q.1 ^ 2) + q.2 < 1 + ε}
        have hS_pc : IsPathConnected S := by
          refine ⟨(0, 0), ⟨by simpa using hε_pos, le_rfl, by norm_num; exact hε_pos⟩,
            fun q hq ↦ ?_⟩
          have h1' : |q.1| < ε := hq.1
          have hq1_sq : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1]
          let γ₁ : Path ((0 : ℝ), (0 : ℝ)) (q.1, (0 : ℝ)) :=
            { toFun := fun t ↦ ((t : ℝ) * q.1, (0 : ℝ))
              continuous_toFun :=
                (continuous_subtypeVal.mul continuous_const).prodMk continuous_const
              source' := by simp
              target' := by simp }
          let γ₂ : Path (q.1, (0 : ℝ)) q :=
            { toFun := fun t ↦ (q.1, (t : ℝ) * q.2)
              continuous_toFun :=
                continuous_const.prodMk (continuous_subtypeVal.mul continuous_const)
              source' := by simp
              target' := by simp }
          have hγ₁ : ∀ t : unitInterval, γ₁ t ∈ S := fun t ↦ by
            have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
            have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
            refine ⟨?_, le_rfl, ?_⟩
            · change |(t : ℝ) * q.1| < ε
              rw [abs_mul, abs_of_nonneg ht0]
              nlinarith [abs_nonneg q.1]
            · have hrt_le1 : Real.sqrt (1 - ((t : ℝ) * q.1) ^ 2) ≤ 1 :=
                Real.sqrt_le_one.mpr (by linarith [sq_nonneg ((t : ℝ) * q.1)])
              change Real.sqrt (1 - ((t : ℝ) * q.1) ^ 2) + (0 : ℝ) < 1 + ε
              linarith
          have hγ₂ : ∀ t : unitInterval, γ₂ t ∈ S := fun t ↦ by
            have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
            have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
            refine ⟨hq.1, mul_nonneg ht0 hq.2.1, ?_⟩
            have hmul : (t : ℝ) * q.2 ≤ q.2 := mul_le_of_le_one_left hq.2.1 ht1
            change Real.sqrt (1 - q.1 ^ 2) + (t : ℝ) * q.2 < 1 + ε
            linarith [hq.2.2]
          exact ⟨(γ₁.trans γ₂).cast rfl rfl, fun t ↦ by
            change (γ₁.trans γ₂) t ∈ S
            rw [Path.trans_apply]
            split_ifs
            · exact hγ₁ _
            · exact hγ₂ _⟩
        have hS_conn : IsConnected S := hS_pc.isConnected
        let _ : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS_conn
        let f : S → ↥(Uᶜ : Set M) := fun ⟨q, hq⟩ ↦
          let v_raw : EuclideanSpace ℝ (Fin 2) :=
            q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2) • w.val
          let hv_ball : v_raw ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
            rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by norm_num),
              diskBoundary_norm_sq_ortho (z₀ := w0D) hw_eq1]
            have hq1_sq : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
            have hsum_pos : 0 ≤ Real.sqrt (1 - q.1 ^ 2) + q.2 :=
              add_nonneg (Real.sqrt_nonneg _) hq.2.1
            have hsum_bd : (Real.sqrt (1 - q.1 ^ 2) + q.2) ^ 2 < (1 + ε) ^ 2 := by
              nlinarith [hq.2.2]
            nlinarith
          ⟨ψ ⟨v_raw, hv_ball⟩, by
            rintro ⟨v', hv', hvv'⟩
            have heq : v' = ⟨v_raw, hv_ball⟩ := hψ.injective hvv'
            have hv'_lt : ‖v'.val‖ < 1 := hv'
            have hnorm_lt : ‖v_raw‖ < 1 := by simpa [heq] using hv'_lt
            have hv_ge1 : 1 ≤ ‖v_raw‖ ^ 2 := by
              rw [diskBoundary_norm_sq_ortho (z₀ := w0D) hw_eq1]
              have hq1_sq : q.1 ^ 2 < 1 / 16 := by
                nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
              have hrt_sq : Real.sqrt (1 - q.1 ^ 2) ^ 2 = 1 - q.1 ^ 2 :=
                Real.sq_sqrt (by linarith)
              nlinarith [Real.sqrt_nonneg (1 - q.1 ^ 2), hq.2.1]
            have hv_lt1 : ‖v_raw‖ ^ 2 < 1 := by nlinarith [norm_nonneg v_raw, hnorm_lt]
            linarith⟩
        have hf_cont : Continuous f := by
          refine Continuous.subtype_mk (hψ.continuous.comp (Continuous.subtype_mk ?_ _)) _
          refine ((continuous_fst.comp continuous_subtypeVal).smul continuous_const).add ?_
          exact ((Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_fst.comp continuous_subtypeVal).pow 2))).add
            (continuous_snd.comp continuous_subtypeVal)).smul continuous_const
        have hf_range : Set.range f = W := by
          ext z
          rw [hW_eq_P]
          simp only [Set.mem_range, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨q, hq⟩, rfl⟩
            let v_raw : EuclideanSpace ℝ (Fin 2) :=
              q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2) • w.val
            have hv_ball : v_raw ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
              rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by norm_num),
                diskBoundary_norm_sq_ortho (z₀ := w0D) hw_eq1]
              have hq1_sq : q.1 ^ 2 < 1 / 16 := by
                nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
              have hsum_pos : 0 ≤ Real.sqrt (1 - q.1 ^ 2) + q.2 :=
                add_nonneg (Real.sqrt_nonneg _) hq.2.1
              have hsum_bd : (Real.sqrt (1 - q.1 ^ 2) + q.2) ^ 2 < (1 + ε) ^ 2 := by
                nlinarith [hq.2.2]
              nlinarith
            have hv_ge1 : 1 ≤ ‖v_raw‖ := by
              have hq1_sq : q.1 ^ 2 < 1 / 16 := by
                nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
              have hrt_sq : Real.sqrt (1 - q.1 ^ 2) ^ 2 = 1 - q.1 ^ 2 :=
                Real.sq_sqrt (by linarith)
              have hsq : 1 ≤ ‖v_raw‖ ^ 2 := by
                rw [diskBoundary_norm_sq_ortho (z₀ := w0D) hw_eq1]
                nlinarith [Real.sqrt_nonneg (1 - q.1 ^ 2), hq.2.1]
              nlinarith [norm_nonneg v_raw]
            have h1 : ⟪v_raw, u₀⟫ = q.1 := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_self_eq_norm_sq, hu₀_norm, real_inner_comm, hu₀_inner]
              ring
            have h2 : ⟪v_raw, w.val⟫ = Real.sqrt (1 - q.1 ^ 2) + q.2 := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                hu₀_inner, real_inner_self_eq_norm_sq, hw_norm]
              ring
            refine ⟨⟨v_raw, hv_ball⟩, ⟨hv_ge1, ?_, ?_, ?_⟩, rfl⟩
            · simpa [h1] using hq.1
            · change Real.sqrt (1 - ⟪v_raw, u₀⟫ ^ 2) ≤ ⟪v_raw, w.val⟫
              rw [h1, h2]
              linarith [hq.2.1]
            · change ⟪v_raw, w.val⟫ < 1 + ε
              rw [h2]
              exact hq.2.2
          · rintro ⟨v, hvP, hvz⟩
            let q : ℝ × ℝ := (⟪v.val, u₀⟫, ⟪v.val, w.val⟫ - Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2))
            have hq_mem : q ∈ S := by
              refine ⟨hvP.2.1, sub_nonneg.mpr hvP.2.2.1, by linarith [hvP.2.2.2]⟩
            refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
            rw [← hvz]
            refine congrArg ψ (Subtype.ext ?_)
            change q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2) • w.val = v.val
            dsimp only [q]
            rw [add_sub_cancel]
            exact (diskBoundary_ortho_decomp (z₀ := w0D) hw_eq1 v.val).symm
        rw [← hf_range]
        exact isConnected_range hf_cont
      exact ⟨W, hWV, hW_open, hyW, hW_conn⟩
    · have _ : LocallyConnectedSpace ↥(Aᶜ : Set M) :=
        hA_closed.isOpen_compl.locallyConnectedSpace
      let iAc : ↥(Aᶜ : Set M) → ↥(Uᶜ : Set M) := fun z ↦
        ⟨z.val, fun hzU ↦ z.property (by
          obtain ⟨w, hw, hwz⟩ := hzU
          rw [← hwz]
          have hwle : ‖w.val‖ ≤ 1 := (show ‖w.val‖ < 1 from hw).le
          exact ⟨w, hwle, rfl⟩)⟩
      have hiAc_open : IsOpenEmbedding iAc := by
        refine .of_continuous_injective_isOpenMap
          (Continuous.subtype_mk continuous_subtypeVal _)
          (fun a b h ↦ Subtype.ext (congrArg (fun z : ↥(Uᶜ : Set M) ↦ z.val) h)) ?_
        intro O hO
        obtain ⟨O', hO'_open, hO'_eq⟩ := isOpen_induced_iff.mp hO
        have himg : iAc '' O = Subtype.val ⁻¹' (O' ∩ Aᶜ) := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
          constructor
          · rintro ⟨a, ha, haO, rfl⟩
            have haO' : a ∈ O' := by
              have : (⟨a, ha⟩ : ↥(Aᶜ : Set M)) ∈ (Subtype.val ⁻¹' O' : Set ↥(Aᶜ : Set M)) :=
                hO'_eq ▸ haO
              exact this
            exact ⟨haO', ha⟩
          · rintro ⟨hzO', hzAc⟩
            refine ⟨z.val, hzAc, ?_, Subtype.ext rfl⟩
            rw [← hO'_eq]
            exact hzO'
        rw [himg]
        exact (hO'_open.inter hA_closed.isOpen_compl).preimage continuous_subtypeVal
      have hy_Ac : (⟨y.val, hyA⟩ : ↥(Aᶜ : Set M)) ∈ iAc ⁻¹' V₀ := hyV₀
      obtain ⟨W₀, hW₀_sub, hW₀_open, hyW₀, hW₀_conn⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace ↥(Aᶜ : Set M))
          ⟨y.val, hyA⟩ (iAc ⁻¹' V₀) ((hV₀_open.preimage hiAc_open.continuous).mem_nhds hy_Ac)
      refine ⟨iAc '' W₀, ?_, hiAc_open.isOpenMap _ hW₀_open, ⟨⟨y.val, hyA⟩, hyW₀, rfl⟩,
        hW₀_conn.image iAc hiAc_open.continuous.continuousOn⟩
      rintro z ⟨u, hu, rfl⟩
      exact hW₀_sub hu
  exact isOpen_connectedComponent

end Topology

end
