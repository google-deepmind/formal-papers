/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# M-Accretive Unbounded Operators on Real Hilbert Spaces

This module develops the foundational theory of m-accretive partial linear maps `T : H →ₗ.[ℝ] H`
on real inner-product and Hilbert spaces, linking `LinearPMap.IsAccretive` from
`PaperLib.Analysis.UnboundedOperator.Sectorial` with `TauCeti.Semigroups.IsMDissipative (-T)`.

## Main definitions

* `PaperLib.LinearPMap.IsMAccretive`: m-accretive partial linear maps on real inner-product spaces.
* `PaperLib.LinearPMap.invAddSmul`: the regularized resolvent `(1 + ε T)⁻¹` for `ε > 0`.
* `PaperLib.LinearPMap.rot2PMap`: skew-symmetric rotation witness on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.LinearPMap.isDissipative_neg_iff_isAccretive` and
  `PaperLib.LinearPMap.isMDissipative_neg_iff_isMAccretive`: duality between (m-)accretivity of `T`
  and (m-)dissipativity of `-T`.
* `PaperLib.LinearPMap.IsMAccretive.dense_domain`, `PaperLib.LinearPMap.IsMAccretive.isClosed`,
  `PaperLib.LinearPMap.IsMAccretive.surjective_add_smul`,
  `PaperLib.LinearPMap.isMAccretive_iff_forall_surjective`,
  `PaperLib.LinearPMap.IsMAccretive.neg_mem_resolventSet`, and
  `PaperLib.LinearPMap.IsMAccretive.norm_resolvent_neg_le`: automatic density, closedness,
  resolvent existence on `(-∞, 0)`, and the contraction bound `‖T.resolvent (-lam)‖ ≤ lam⁻¹`.
* `PaperLib.LinearPMap.IsAccretive.isClosable`: closability of densely defined accretive operators.
* `PaperLib.LinearPMap.IsMAccretive.isAccretive_adjoint`,
  `PaperLib.LinearPMap.isMAccretive_iff_adjoint_isAccretive`, and
  `PaperLib.LinearPMap.IsMAccretive.adjoint`: adjoint characterization and inheritance of
  m-accretivity by `T†`.
* `PaperLib.LinearPMap.zero_mem_resolventSet_of_subScalar_isMAccretive` and
  `PaperLib.LinearPMap.norm_resolvent_zero_le_of_subScalar_isMAccretive`: bounded invertibility
  when `T.subScalar c` is m-accretive for `c > 0`.
* `PaperLib.LinearPMap.invAddSmul_mem_domain`, `PaperLib.LinearPMap.invAddSmul_add_smul_apply`,
  `PaperLib.LinearPMap.invAddSmul_apply_add_smul`, `PaperLib.LinearPMap.norm_invAddSmul_le_one`,
  `PaperLib.LinearPMap.invAddSmul_comm_apply`, `PaperLib.LinearPMap.apply_invAddSmul_eq`, and
  `PaperLib.LinearPMap.IsMAccretive.tendsto_invAddSmul_apply`: Yosida-type resolvent identities,
  contraction bound, and strong convergence `(1 + ε T)⁻¹ x → x` as `ε → 0⁺`.
* `PaperLib.LinearPMap.IsMAccretive.eq_of_le_of_isAccretive`: maximality of m-accretive operators.

## References

* Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* Amnon Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983. DOI: `10.1007/978-1-4612-5561-1`.
* Rainer Picard, Sascha Trostorff, Marcus Waurick, *Adjoints of sums of m-accretive operators
  and applications to non-autonomous evolutionary equations*, arXiv:2312.14642 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace LinearPMap

namespace PaperLib.LinearPMap

open _root_.LinearPMap

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A partial linear map `T : H →ₗ.[ℝ] H` on a real inner-product space is **m-accretive** if it
is accretive (`0 ≤ ⟪x, T x⟫_ℝ` for all `x ∈ T.domain`) and `T + lam • I : T.domain → H` is
surjective for some `lam > 0`. -/
def IsMAccretive (T : H →ₗ.[ℝ] H) : Prop :=
  T.IsAccretive ∧
    ∃ lam : ℝ, 0 < lam ∧ Function.Surjective fun x : T.domain ↦ T x + lam • (x : H)

/-- Definitional unfolding of `PaperLib.LinearPMap.IsMAccretive`. -/
theorem isMAccretive_def (T : H →ₗ.[ℝ] H) :
    IsMAccretive T ↔ T.IsAccretive ∧
      ∃ lam : ℝ, 0 < lam ∧ Function.Surjective fun x : T.domain ↦ T x + lam • (x : H) :=
  Iff.rfl

/-- Characterization of `PaperLib.LinearPMap.IsMAccretive`. -/
theorem isMAccretive_iff (T : H →ₗ.[ℝ] H) :
    IsMAccretive T ↔ T.IsAccretive ∧
      ∃ lam : ℝ, 0 < lam ∧ Function.Surjective fun x : T.domain ↦ T x + lam • (x : H) :=
  Iff.rfl

/-- Every m-accretive operator is accretive. -/
theorem IsMAccretive.isAccretive {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) : T.IsAccretive :=
  hT.1

/-- An operator `T` on a real inner-product space is accretive iff `-T` is dissipative in the
sense of `TauCeti.Semigroups.IsDissipative`. -/
theorem isDissipative_neg_iff_isAccretive (T : H →ₗ.[ℝ] H) :
    TauCeti.Semigroups.IsDissipative (-T) ↔ T.IsAccretive := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos, isAccretive_iff]
  constructor
  · intro h x
    have hx := h x
    rw [_root_.LinearPMap.neg_apply, inner_neg_left, neg_nonpos, real_inner_comm] at hx
    rw [RCLike.re_to_real]
    exact hx
  · intro h x
    have hx := h x
    rw [RCLike.re_to_real] at hx
    rw [_root_.LinearPMap.neg_apply, inner_neg_left, neg_nonpos, real_inner_comm]
    exact hx

/-- An operator `T` on a real inner-product space is m-accretive iff `-T` is m-dissipative in the
sense of `TauCeti.Semigroups.IsMDissipative`. -/
theorem isMDissipative_neg_iff_isMAccretive (T : H →ₗ.[ℝ] H) :
    TauCeti.Semigroups.IsMDissipative (-T) ↔ IsMAccretive T := by
  rw [TauCeti.Semigroups.isMDissipative_iff, isDissipative_neg_iff_isAccretive, isMAccretive_iff]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  have hfun : (fun x : (-T).domain ↦ lam • (x : H) - (-T) x) =
      fun x : (-T).domain ↦ T ⟨x.val, x.property⟩ + lam • (x : H) := by
    ext1 x; simp only [_root_.LinearPMap.neg_apply, sub_neg_eq_add]; rw [add_comm]; rfl
  rw [hfun]
  constructor
  · intro h y; obtain ⟨x, hx⟩ := h y; exact ⟨⟨x.val, x.property⟩, hx⟩
  · intro h y; obtain ⟨x, hx⟩ := h y; exact ⟨⟨x.val, x.property⟩, hx⟩

/-- For any `T : H →ₗ.[ℝ] H` and `eps : ℝ`, `invAddSmul T eps := (-eps⁻¹) • T.resolvent (-eps⁻¹)`
is `(1 + eps T)⁻¹` when `eps > 0` and `(-eps⁻¹) ∈ T.continuousResolventSet`. -/
def invAddSmul (T : H →ₗ.[ℝ] H) (eps : ℝ) : H →L[ℝ] H :=
  (-eps⁻¹) • T.resolvent (-eps⁻¹)

/-- Definitional unfolding of `PaperLib.LinearPMap.invAddSmul`. -/
theorem invAddSmul_def (T : H →ₗ.[ℝ] H) (eps : ℝ) :
    invAddSmul T eps = (-eps⁻¹) • T.resolvent (-eps⁻¹) := (rfl)

/-- Pointwise evaluation of `PaperLib.LinearPMap.invAddSmul`. -/
theorem invAddSmul_apply (T : H →ₗ.[ℝ] H) (eps : ℝ) (y : H) :
    invAddSmul T eps y = (-eps⁻¹) • T.resolvent (-eps⁻¹) y := by
  rw [invAddSmul_def]
  rfl

end Definitions

section HilbertTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every m-accretive operator on a real Hilbert space has dense domain. -/
theorem IsMAccretive.dense_domain {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) :
    Dense (T.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨hTacc, lam, hlam, hsurj⟩ := hT
  obtain ⟨x, hx⟩ := hsurj y
  have horth : ⟪(x : H), y⟫_ℝ = 0 := (Submodule.mem_orthogonal _ y).mp hy (x : H) x.property
  have hge : lam * ‖(x : H)‖ ^ 2 ≤ 0 := by
    have hacc : 0 ≤ ⟪(x : H), T x⟫_ℝ := (isAccretive_iff T).mp hTacc x
    have heq : ⟪(x : H), T x + lam • (x : H)⟫_ℝ = ⟪(x : H), T x⟫_ℝ + lam * ‖(x : H)‖ ^ 2 := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    change T x + lam • (x : H) = y at hx
    rw [hx, horth] at heq
    linarith
  have hx0 : (x : H) = 0 := by
    rw [← norm_eq_zero]
    have hsq0 : ‖(x : H)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hge hlam
    nlinarith [norm_nonneg (x : H)]
  have hxsub : x = 0 := Subtype.ext hx0
  change T x + lam • (x : H) = y at hx
  rw [← hx, hxsub, _root_.LinearPMap.map_zero, ZeroMemClass.coe_zero, smul_zero, add_zero]

/-- An m-accretive operator `T` has surjective shift `T + lam • I` for every `lam > 0`. -/
theorem IsMAccretive.surjective_add_smul {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective fun x : T.domain ↦ T x + lam • (x : H) := by
  have hmd : TauCeti.Semigroups.IsMDissipative (-T) :=
    (isMDissipative_neg_iff_isMAccretive T).mpr hT
  have hsurj := hmd.smul_sub_surjective hlam
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨⟨x.val, x.property⟩, ?_⟩
  have hstep : T ⟨x.val, x.property⟩ + lam • (x : H) = lam • (x : H) - (-T) x := by
    simp only [_root_.LinearPMap.neg_apply, sub_neg_eq_add]; rw [add_comm]; rfl
  exact hstep.trans hx

/-- Equivalent characterization of m-accretivity requiring surjectivity of `T + lam • I` for all
`lam > 0`. -/
theorem isMAccretive_iff_forall_surjective (T : H →ₗ.[ℝ] H) :
    IsMAccretive T ↔ T.IsAccretive ∧
      ∀ lam : ℝ, 0 < lam → Function.Surjective fun x : T.domain ↦ T x + lam • (x : H) :=
  ⟨fun h ↦ ⟨h.1, fun _ hlam ↦ h.surjective_add_smul hlam⟩,
    fun ⟨hacc, hfor⟩ ↦ ⟨hacc, 1, one_pos, hfor 1 one_pos⟩⟩

/-- For an m-accretive operator `T`, every negative real `-lam` (`lam > 0`) lies in
`T.continuousResolventSet`. -/
theorem IsMAccretive.neg_mem_resolventSet {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T)
    {lam : ℝ} (hlam : 0 < lam) : (-lam) ∈ T.continuousResolventSet := by
  have hmd : TauCeti.Semigroups.IsMDissipative (-T) :=
    (isMDissipative_neg_iff_isMAccretive T).mpr hT
  have hres := hmd.mem_continuousResolventSet hlam
  have hR := isResolventAt_resolvent hres
  have hdom : ∀ y : H, (-(resolvent (-T) lam)) y ∈ T.domain := fun y ↦ by
    change -(((-T).resolvent lam) y) ∈ T.domain
    exact T.domain.neg_mem (hR.mem_domain y)
  refine IsResolventAt.mem_continuousResolventSet (R := -(resolvent (-T) lam))
    ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsm := hR.smul_sub_apply y
    have hneg : (-T) ⟨(-T).resolvent lam y, hR.mem_domain y⟩ =
        -T ⟨(-T).resolvent lam y, hR.mem_domain y⟩ := rfl
    rw [hneg, sub_neg_eq_add] at hsm
    have hRy : (-(resolvent (-T) lam)) y = -(((-T).resolvent lam) y) := rfl
    calc (-lam) • (-(resolvent (-T) lam)) y -
          T ⟨(-(resolvent (-T) lam)) y, hdom y⟩
        = (-lam) • (-(((-T).resolvent lam) y)) -
            (-T ⟨(-T).resolvent lam y, hR.mem_domain y⟩) := by
          have hsub : (⟨(-(resolvent (-T) lam)) y, hdom y⟩ : T.domain) =
              -⟨(-T).resolvent lam y, hR.mem_domain y⟩ := Subtype.ext hRy
          have hTneg : T ⟨(-(resolvent (-T) lam)) y, hdom y⟩ =
              -T ⟨(-T).resolvent lam y, hR.mem_domain y⟩ :=
            (congrArg T hsub).trans (T.map_neg _)
          rw [hTneg, hRy]
      _ = lam • ((-T).resolvent lam) y + T ⟨(-T).resolvent lam y, hR.mem_domain y⟩ := by module
      _ = y := hsm
  · have hleft := hR.apply_smul_sub ⟨x.val, x.property⟩
    have heq : lam • (x : H) - (-T) ⟨x.val, x.property⟩ = -((-lam) • (x : H) - T x) := by
      have hneg : (-T) ⟨x.val, x.property⟩ = -T x := rfl
      rw [hneg]; module
    rw [heq, ContinuousLinearMap.map_neg] at hleft
    have hRapp : (-(resolvent (-T) lam)) ((-lam) • (x : H) - T x) =
        -(((-T).resolvent lam) ((-lam) • (x : H) - T x)) := rfl
    rw [hRapp]
    exact hleft

/-- Resolvent contraction bound `‖T.resolvent (-lam)‖ ≤ lam⁻¹` for m-accretive `T` and
`lam > 0`. -/
theorem IsMAccretive.norm_resolvent_neg_le {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T)
    {lam : ℝ} (hlam : 0 < lam) : ‖T.resolvent (-lam)‖ ≤ lam⁻¹ := by
  have hnorm : ∀ x : T.domain, lam * ‖(x : H)‖ ≤ ‖(-lam) • (x : H) - T x‖ := by
    intro x
    have hacc : 0 ≤ ⟪(x : H), T x⟫_ℝ := (isAccretive_iff T).mp hT.isAccretive x
    have hsq : (lam * ‖(x : H)‖) ^ 2 ≤ ‖(-lam) • (x : H) - T x‖ ^ 2 := by
      have hsub : (-lam) • (x : H) - T x = -(T x + lam • (x : H)) := by module
      rw [hsub, norm_neg, norm_add_sq_real, real_inner_smul_right, real_inner_comm,
        norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      nlinarith [sq_nonneg ‖T x‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hR := isResolventAt_resolvent (hT.neg_mem_resolventSet hlam)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun y ↦ ?_
  have h1 := hnorm ⟨T.resolvent (-lam) y, hR.mem_domain y⟩
  rw [hR.smul_sub_apply y] at h1
  rw [inv_mul_eq_div, le_div_iff₀' hlam]
  exact h1

/-- Every m-accretive operator on a real Hilbert space is closed. -/
theorem IsMAccretive.isClosed {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) : T.IsClosed :=
  isClosed_of_mem_continuousResolventSet (hT.neg_mem_resolventSet one_pos)

omit [CompleteSpace H] in
/-- Every densely defined accretive operator on a real Hilbert space is closable. -/
theorem IsAccretive.isClosable {T : H →ₗ.[ℝ] H} (hT : T.IsAccretive)
    (hd : Dense (T.domain : Set H)) : T.IsClosable := by
  refine ⟨T.graph.topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq]
  rintro ⟨a, b⟩ hab ha0
  dsimp only at ha0
  subst ha0
  have hmem_graph : ((0 : H), b) ∈ _root_.closure (T.graph : Set (H × H)) := by
    rwa [← Submodule.topologicalClosure_coe]
  have horth : ∀ z : T.domain, ⟪(z : H), b⟫_ℝ = 0 := by
    intro z
    have hzacc : 0 ≤ ⟪(z : H), T z⟫_ℝ := (isAccretive_iff T).mp hT z
    have hquad : ∀ t : ℝ, 0 ≤ t * ⟪(z : H), b⟫_ℝ + t ^ 2 * ⟪(z : H), T z⟫_ℝ := by
      intro t
      let f : H × H → ℝ := fun p ↦ ⟪p.1 + t • (z : H), p.2 + t • T z⟫_ℝ
      have hfcont : Continuous f :=
        (continuous_fst.add continuous_const).inner (continuous_snd.add continuous_const)
      have hsub : (T.graph : Set (H × H)) ⊆ f ⁻¹' Set.Ici 0 := by
        rintro ⟨c, d⟩ hcd
        obtain ⟨u, rfl, rfl⟩ := T.mem_graph_iff.mp hcd
        change 0 ≤ ⟪(u : H) + t • (z : H), T u + t • T z⟫_ℝ
        have hval : T (u + t • z) = T u + t • T z := by
          rw [_root_.LinearPMap.map_add, _root_.LinearPMap.map_smul]
        have huacc : 0 ≤ ⟪((u + t • z : T.domain) : H), T (u + t • z)⟫_ℝ :=
          (isAccretive_iff T).mp hT (u + t • z)
        have hmem_f : 0 ≤ ⟪(u : H) + t • (z : H), T u + t • T z⟫_ℝ := by
          simpa only [Submodule.coe_add, Submodule.coe_smul, hval] using huacc
        exact hmem_f
      have hcl : _root_.closure (T.graph : Set (H × H)) ⊆ f ⁻¹' Set.Ici 0 :=
        closure_minimal hsub (isClosed_Ici.preimage hfcont)
      have h0y := hcl hmem_graph
      simp only [f, Set.mem_preimage, Set.mem_Ici, zero_add, inner_smul_left, inner_add_right,
        inner_smul_right, starRingEnd_apply, star_trivial] at h0y
      nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let t := (⟪(z : H), b⟫_ℝ) / (-2 * (⟪(z : H), T z⟫_ℝ + 1))
      have hpos : 0 < ⟪(z : H), T z⟫_ℝ + 1 := by linarith
      have ht : 0 < t := div_pos_of_neg_of_neg hlt (by linarith [hpos])
      have hq := hquad t
      have hle : t * (⟪(z : H), b⟫_ℝ + t * (⟪(z : H), T z⟫_ℝ + 1)) ≤ 0 := by
        have hid : ⟪(z : H), b⟫_ℝ + t * (⟪(z : H), T z⟫_ℝ + 1) = (1 / 2 : ℝ) * ⟪(z : H), b⟫_ℝ := by
          dsimp only [t]; field_simp; ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
      have hsqt : 0 < t ^ 2 := sq_pos_of_pos ht
      nlinarith
    · let t := -(⟪(z : H), b⟫_ℝ) / (2 * (⟪(z : H), T z⟫_ℝ + 1))
      have hpos : 0 < ⟪(z : H), T z⟫_ℝ + 1 := by linarith
      have ht : t < 0 := div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos hpos)
      have hq := hquad t
      have hle : t * (⟪(z : H), b⟫_ℝ + t * (⟪(z : H), T z⟫_ℝ + 1)) ≤ 0 := by
        have hid : ⟪(z : H), b⟫_ℝ + t * (⟪(z : H), T z⟫_ℝ + 1) = (1 / 2 : ℝ) * ⟪(z : H), b⟫_ℝ := by
          dsimp only [t]; field_simp; ring
        rw [hid]
        exact mul_nonpos_of_nonpos_of_nonneg ht.le (by linarith)
      have hsqt : 0 < t ^ 2 := sq_pos_of_neg ht
      nlinarith
  exact hd.eq_zero_of_inner_left ℝ fun z hz ↦ by
    dsimp only; rw [real_inner_comm]; exact horth ⟨z, hz⟩

/-- For m-accretive `T` and `eps > 0`, `invAddSmul T eps y` lies in `T.domain`. -/
@[simp]
theorem invAddSmul_mem_domain {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) {eps : ℝ}
    (heps : 0 < eps) (y : H) : invAddSmul T eps y ∈ T.domain := by
  rw [invAddSmul_apply]
  exact T.domain.smul_mem _ (resolvent_mem_domain (hT.neg_mem_resolventSet (inv_pos.mpr heps)) y)

/-- Right-inverse identity `(1 + eps T) (invAddSmul T eps y) = y`. -/
theorem invAddSmul_add_smul_apply {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) {eps : ℝ}
    (heps : 0 < eps) (y : H) :
    invAddSmul T eps y +
      eps • T ⟨invAddSmul T eps y, invAddSmul_mem_domain hT heps y⟩ = y := by
  have hres := hT.neg_mem_resolventSet (inv_pos.mpr heps)
  have happly := apply_resolvent hres y
  have hcoe : (⟨invAddSmul T eps y, invAddSmul_mem_domain hT heps y⟩ : T.domain) =
      (-eps⁻¹) • ⟨T.resolvent (-eps⁻¹) y, resolvent_mem_domain hres y⟩ := rfl
  rw [hcoe, _root_.LinearPMap.map_smul, happly, invAddSmul_apply]
  have hne : eps ≠ 0 := heps.ne'
  rw [smul_smul, show eps * -eps⁻¹ = -1 by field_simp]
  module

/-- Left-inverse identity `invAddSmul T eps (x + eps • T x) = x` for `x ∈ T.domain`. -/
theorem invAddSmul_apply_add_smul {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) {eps : ℝ}
    (heps : 0 < eps) (x : T.domain) :
    invAddSmul T eps ((x : H) + eps • T x) = (x : H) := by
  have hres := hT.neg_mem_resolventSet (inv_pos.mpr heps)
  have hsplit : (x : H) + eps • T x = (-eps) • ((-eps⁻¹) • (x : H) - T x) := by
    have hne : eps ≠ 0 := heps.ne'
    rw [smul_sub, smul_smul, show (-eps) * (-eps⁻¹) = 1 by field_simp, one_smul]
    module
  rw [hsplit, ContinuousLinearMap.map_smul, invAddSmul_apply,
    resolvent_smul_sub_apply hres x, smul_smul]
  have hne : eps ≠ 0 := heps.ne'
  rw [show (-eps) * (-eps⁻¹) = 1 by field_simp, one_smul]

/-- `(1 + eps T)⁻¹` is a contraction for m-accretive `T` and `eps > 0`. -/
theorem norm_invAddSmul_le_one {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) {eps : ℝ}
    (heps : 0 < eps) : ‖invAddSmul T eps‖ ≤ 1 := by
  rw [invAddSmul_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr heps)]
  have hbd := hT.norm_resolvent_neg_le (inv_pos.mpr heps)
  rw [inv_inv] at hbd
  calc eps⁻¹ * ‖T.resolvent (-eps⁻¹)‖ ≤ eps⁻¹ * eps :=
        mul_le_mul_of_nonneg_left hbd (inv_pos.mpr heps).le
    _ = 1 := inv_mul_cancel₀ heps.ne'

/-- For m-accretive `T` and `eps > 0`, `invAddSmul T eps` maps `T.domain` into `T.domain` and
commutes with `T` (`(1 + eps T)⁻¹ T ⊆ T (1 + eps T)⁻¹`). -/
theorem invAddSmul_comm_apply {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) {eps : ℝ}
    (heps : 0 < eps) (x : T.domain) :
    invAddSmul T eps (T x) = T ⟨invAddSmul T eps (x : H), invAddSmul_mem_domain hT heps x⟩ := by
  have h1 := invAddSmul_add_smul_apply hT heps (x : H)
  have h2 := invAddSmul_apply_add_smul hT heps x
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul] at h2
  have hdiff : eps • T ⟨invAddSmul T eps (x : H), invAddSmul_mem_domain hT heps x⟩ =
      eps • invAddSmul T eps (T x) := by
    have hsub1 : eps • T ⟨invAddSmul T eps (x : H), invAddSmul_mem_domain hT heps x⟩ =
        (x : H) - invAddSmul T eps (x : H) := eq_sub_of_add_eq' h1
    have hsub2 : eps • invAddSmul T eps (T x) = (x : H) - invAddSmul T eps (x : H) :=
      eq_sub_of_add_eq' h2
    exact hsub1.trans hsub2.symm
  exact (smul_right_injective H heps.ne' hdiff).symm

/-- `T ∘ (1 + eps T)⁻¹` equals `eps⁻¹ (I - (1 + eps T)⁻¹)` and is bounded on `H` with norm at most
`2 / eps`. -/
theorem apply_invAddSmul_eq {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) {eps : ℝ}
    (heps : 0 < eps) (y : H) :
    T ⟨invAddSmul T eps y, invAddSmul_mem_domain hT heps y⟩ = eps⁻¹ • (y - invAddSmul T eps y) := by
  have h := invAddSmul_add_smul_apply hT heps y
  have hsub : eps • T ⟨invAddSmul T eps y, invAddSmul_mem_domain hT heps y⟩ =
      y - invAddSmul T eps y := eq_sub_of_add_eq' h
  rw [← hsub, smul_smul, inv_mul_cancel₀ heps.ne', one_smul]

/-- Strong convergence `(1 + eps T)⁻¹ x → x` as `eps → 0⁺` for every `x : H`. -/
theorem IsMAccretive.tendsto_invAddSmul_apply {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) (x : H) :
    Tendsto (fun eps ↦ invAddSmul T eps x) (𝓝[>] 0) (𝓝 x) := by
  have hdom : ∀ u : T.domain,
      Tendsto (fun eps ↦ invAddSmul T eps (u : H)) (𝓝[>] 0) (𝓝 (u : H)) := by
    intro u
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hsmall : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps < δ / (‖T u‖ + 1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with eps heps hlt
    have hepspos : 0 < eps := heps
    rw [dist_eq_norm]
    have hdiff : invAddSmul T eps (u : H) - (u : H) = -eps • invAddSmul T eps (T u) := by
      have hadd := invAddSmul_apply_add_smul hT hepspos u
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul] at hadd
      calc invAddSmul T eps (u : H) - (u : H)
          = invAddSmul T eps (u : H) -
              (invAddSmul T eps (u : H) + eps • invAddSmul T eps (T u)) := by rw [hadd]
        _ = -eps • invAddSmul T eps (T u) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hepspos]
    calc eps * ‖invAddSmul T eps (T u)‖
        ≤ eps * (‖invAddSmul T eps‖ * ‖T u‖) :=
          mul_le_mul_of_nonneg_left ((invAddSmul T eps).le_opNorm _) hepspos.le
      _ ≤ eps * (1 * ‖T u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_invAddSmul_le_one hT hepspos) (norm_nonneg _))
            hepspos.le
      _ = eps * ‖T u‖ := by rw [one_mul]
      _ ≤ eps * (‖T u‖ + 1) := by gcongr; linarith
      _ < (δ / (‖T u‖ + 1)) * (‖T u‖ + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨u, hu_mem, hu_dist⟩ :=
    Metric.mem_closure_iff.mp (hT.dense_domain.closure_eq ▸ Set.mem_univ x) (δ / 3) (by positivity)
  have hdu_ev := (Metric.tendsto_nhds.mp (hdom ⟨u, hu_mem⟩)) (δ / 3) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hdu_ev] with eps heps hdu
  have hepspos : 0 < eps := heps
  rw [dist_eq_norm] at hu_dist hdu ⊢
  have hnorm : ‖invAddSmul T eps x - invAddSmul T eps u‖ ≤ ‖x - u‖ := by
    rw [← ContinuousLinearMap.map_sub]
    calc ‖invAddSmul T eps (x - u)‖ ≤ ‖invAddSmul T eps‖ * ‖x - u‖ :=
          (invAddSmul T eps).le_opNorm _
      _ ≤ 1 * ‖x - u‖ :=
          mul_le_mul_of_nonneg_right (norm_invAddSmul_le_one hT hepspos) (norm_nonneg _)
      _ = ‖x - u‖ := one_mul _
  calc ‖invAddSmul T eps x - x‖
      = ‖(invAddSmul T eps x - invAddSmul T eps u) + (invAddSmul T eps u - u) + (u - x)‖ := by
        abel_nf
    _ ≤ ‖invAddSmul T eps x - invAddSmul T eps u‖ + ‖invAddSmul T eps u - u‖ + ‖u - x‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖x - u‖ + ‖invAddSmul T eps u - u‖ + ‖x - u‖ := by
        rw [norm_sub_rev u x]; gcongr
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring

/-- **The adjoint of an m-accretive operator is accretive.** -/
theorem IsMAccretive.isAccretive_adjoint {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) :
    T†.IsAccretive := by
  rw [isAccretive_iff]
  intro y
  have hnorm : ∀ eps : ℝ, 0 < eps → ‖(y : H)‖ ≤ ‖(y : H) + eps • T† y‖ := by
    intro eps heps
    let z : H := (y : H) + eps • T† y
    have heq : (y : H) = (invAddSmul T eps).adjoint z := by
      apply ext_inner_right ℝ
      intro u
      rw [ContinuousLinearMap.adjoint_inner_left]
      let x : T.domain := ⟨invAddSmul T eps u, invAddSmul_mem_domain hT heps u⟩
      have hadj := adjoint_isFormalAdjoint hT.dense_domain y x
      have hr : (x : H) + eps • T x = u := invAddSmul_add_smul_apply hT heps u
      calc ⟪(y : H), u⟫_ℝ = ⟪(y : H), (x : H) + eps • T x⟫_ℝ := by rw [hr]
        _ = ⟪(y : H), (x : H)⟫_ℝ + eps * ⟪(y : H), T x⟫_ℝ := by
            rw [inner_add_right, real_inner_smul_right]
        _ = ⟪(y : H), (x : H)⟫_ℝ + eps * ⟪T† y, (x : H)⟫_ℝ := by rw [← hadj]
        _ = ⟪z, invAddSmul T eps u⟫_ℝ := by
            dsimp only [z, x]; rw [inner_add_left, real_inner_smul_left]
    calc ‖(y : H)‖ = ‖(invAddSmul T eps).adjoint z‖ := by rw [heq]
      _ ≤ ‖(invAddSmul T eps).adjoint‖ * ‖z‖ := (invAddSmul T eps).adjoint.le_opNorm z
      _ = ‖invAddSmul T eps‖ * ‖z‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (norm_invAddSmul_le_one hT heps) (norm_nonneg _)
      _ = ‖z‖ := one_mul _
  rw [RCLike.re_to_real]
  by_contra hneg
  rw [not_le] at hneg
  have hquad : ∀ eps : ℝ, 0 < eps → 2 * (-⟪(y : H), T† y⟫_ℝ) ≤ eps * ‖T† y‖ ^ 2 := by
    intro eps heps
    have hsq : ‖(y : H)‖ ^ 2 ≤ ‖(y : H) + eps • T† y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm eps heps) 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos heps] at hsq
    have hmul : eps * (2 * (-⟪(y : H), T† y⟫_ℝ)) ≤ eps * (eps * ‖T† y‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul heps
  let eps₀ := (-⟪(y : H), T† y⟫_ℝ) / (‖T† y‖ ^ 2 + 1)
  have heps₀ : 0 < eps₀ := div_pos (by linarith) (by positivity)
  have hbad := hquad eps₀ heps₀
  have hlt : eps₀ * ‖T† y‖ ^ 2 < 2 * (-⟪(y : H), T† y⟫_ℝ) := by
    calc eps₀ * ‖T† y‖ ^ 2
        ≤ eps₀ * (‖T† y‖ ^ 2 + 1) := by gcongr; linarith
      _ = -⟪(y : H), T† y⟫_ℝ := div_mul_cancel₀ _ (by positivity)
      _ < 2 * (-⟪(y : H), T† y⟫_ℝ) := by linarith
  linarith

/-- **Hu–Papageorgiou characterization of m-accretive operators.** A densely defined closed linear
operator `T : H →ₗ.[ℝ] H` on a real Hilbert space is m-accretive if and only if both `T` and
`T†` are accretive. -/
theorem isMAccretive_iff_adjoint_isAccretive {T : H →ₗ.[ℝ] H} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H)) : IsMAccretive T ↔ T.IsAccretive ∧ T†.IsAccretive := by
  refine ⟨fun h ↦ ⟨h.isAccretive, h.isAccretive_adjoint⟩, fun ⟨hT, hTadj⟩ ↦ ⟨hT, 1, one_pos, ?_⟩⟩
  have hlower : ∀ x : T.domain, ‖(x : H)‖ ≤ ‖T x + (1 : ℝ) • (x : H)‖ := by
    intro x
    have hacc : 0 ≤ ⟪(x : H), T x⟫_ℝ := (isAccretive_iff T).mp hT x
    have hsq : ‖(x : H)‖ ^ 2 ≤ ‖T x + (1 : ℝ) • (x : H)‖ ^ 2 := by
      rw [one_smul, norm_add_sq_real, real_inner_comm]
      nlinarith [sq_nonneg ‖T x‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hsub_closed : _root_.IsClosed (Set.range fun x : T.domain ↦ T x + (1 : ℝ) • (x : H)) := by
    rw [isClosed_iff_clusterPt]
    intro y hy
    have hc : ∀ ε > 0, ∃ x : T.domain, ‖(T x + (1 : ℝ) • (x : H)) - y‖ < ε := by
      intro ε hε
      rw [clusterPt_principal_iff] at hy
      obtain ⟨z, ⟨hz_ball, x, rfl⟩⟩ := hy (Metric.ball y ε) (Metric.ball_mem_nhds y hε)
      exact ⟨x, by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball⟩
    choose x hx using hc
    let seq : ℕ → T.domain := fun n ↦ x (1 / ((n : ℝ) + 1)) (by positivity)
    have hseq_tendsto : Tendsto (fun n ↦ T (seq n) + (1 : ℝ) • (seq n : H)) atTop (𝓝 y) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact (hx (1 / ((n : ℝ) + 1)) (by positivity)).trans_le (h1.trans hN.le)
    have hca_x : CauchySeq (fun n ↦ (seq n : H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tendsto.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hle := hlower (seq m - seq n)
      have heq : T (seq m - seq n) + (1 : ℝ) • ((seq m - seq n : T.domain) : H) =
          (T (seq m) + (1 : ℝ) • (seq m : H)) - (T (seq n) + (1 : ℝ) • (seq n : H)) := by
        rw [_root_.LinearPMap.map_sub, Submodule.coe_sub]; module
      rw [heq, Submodule.coe_sub] at hle
      exact hle.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hca_x
    have hTu : Tendsto (fun n ↦ T (seq n)) atTop (𝓝 (y - u)) := by
      have hdiff := hseq_tendsto.sub hu
      simpa only [one_smul, add_sub_cancel_right] using hdiff
    have hgraph : (u, y - u) ∈ (T.graph : Set (H × H)) :=
      hcl.mem_of_tendsto (hu.prodMk_nhds hTu) (.of_forall fun n ↦ T.mem_graph (seq n))
    obtain ⟨u', hu', hTu'⟩ := T.mem_graph_iff.mp hgraph
    refine ⟨u', ?_⟩
    dsimp only at hu' hTu' ⊢
    rw [hu', hTu', one_smul]
    abel
  rw [← Set.range_eq_univ]
  let V : Submodule ℝ H := (T.smulSub (-1)).range
  have hV : (V : Set H) = Set.range (fun x : T.domain ↦ T x + (1 : ℝ) • (x : H)) := by
    change ((T.smulSub (-1)).range : Set H) = _
    rw [coe_range_smulSub]
    ext y
    constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨-x, ?_⟩ <;>
      simp only [_root_.LinearPMap.map_neg, Submodule.coe_neg, _root_.neg_smul, one_smul] <;> module
  have hVcl : _root_.IsClosed (V : Set H) := hV ▸ hsub_closed
  have hVperp : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_range : ∀ z ∈ Set.range (fun x : T.domain ↦ T x + (1 : ℝ) • (x : H)), ⟪z, w⟫_ℝ = 0 := by
      intro z hz
      rw [← hV] at hz
      exact (Submodule.mem_orthogonal _ w).mp hw z hz
    have hpair : ∀ x : T.domain, ⟪-w, (x : H)⟫_ℝ = ⟪w, T x⟫_ℝ := fun x ↦ by
      have h0 := hw_range (T x + (1 : ℝ) • (x : H)) ⟨x, rfl⟩
      rw [inner_add_left, one_smul] at h0
      have h1 : ⟪w, T x⟫_ℝ = ⟪T x, w⟫_ℝ := real_inner_comm (T x) w
      have h2 : ⟪w, (x : H)⟫_ℝ = ⟪(x : H), w⟫_ℝ := real_inner_comm (x : H) w
      rw [inner_neg_left]
      linarith
    have hwdom : w ∈ T†.domain := mem_adjoint_domain_of_exists w ⟨-w, hpair⟩
    have hwadj : T† ⟨w, hwdom⟩ = -w := adjoint_apply_eq hd ⟨w, hwdom⟩ hpair
    have hacc : 0 ≤ ⟪(⟨w, hwdom⟩ : T†.domain).val, T† ⟨w, hwdom⟩⟫_ℝ :=
      (isAccretive_iff T†).mp hTadj ⟨w, hwdom⟩
    rw [hwadj, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hacc
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hVtop : V = ⊤ := by
    have : CompleteSpace V := hVcl.completeSpace_coe
    rw [← V.orthogonal_orthogonal, hVperp, Submodule.bot_orthogonal_eq_top]
  rw [← hV, hVtop, Submodule.top_coe]

/-- The Hilbert-space adjoint `T†` of an m-accretive operator `T` is m-accretive. -/
theorem IsMAccretive.adjoint {T : H →ₗ.[ℝ] H} (hT : IsMAccretive T) : IsMAccretive T† := by
  have hcl : T†.IsClosed := adjoint_isClosed hT.dense_domain
  have hd : Dense (T†.domain : Set H) :=
    dense_adjoint_domain (IsAccretive.isClosable hT.isAccretive hT.dense_domain)
  rw [isMAccretive_iff_adjoint_isAccretive hcl hd]
  refine ⟨hT.isAccretive_adjoint, ?_⟩
  rw [_root_.LinearPMap.adjoint_adjoint hT.isClosed hT.dense_domain]
  exact hT.isAccretive

/-- If `T - c I` (`T.subScalar c`) is m-accretive for some `c > 0`, then
`0 ∈ T.continuousResolventSet` (i.e. `T` is boundedly invertible on `H`). -/
theorem zero_mem_resolventSet_of_subScalar_isMAccretive {T : H →ₗ.[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hTc : IsMAccretive (T.subScalar c)) : (0 : ℝ) ∈ T.continuousResolventSet := by
  have hres := hTc.neg_mem_resolventSet hc
  have hR := isResolventAt_resolvent hres
  have hdom : ∀ y : H, (T.subScalar c).resolvent (-c) y ∈ T.domain := fun y ↦ by
    simpa only [subScalar_domain] using hR.mem_domain y
  refine IsResolventAt.mem_continuousResolventSet (R := (T.subScalar c).resolvent (-c))
    ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsm := hR.smul_sub_apply y
    have heval : T.subScalar c ⟨(T.subScalar c).resolvent (-c) y, hR.mem_domain y⟩ =
        T ⟨(T.subScalar c).resolvent (-c) y, hdom y⟩ - c • (T.subScalar c).resolvent (-c) y :=
      subScalar_apply T c _
    rw [heval] at hsm
    rw [zero_smul, zero_sub]
    linear_combination (norm := module) hsm
  · have hleft := hR.apply_smul_sub ⟨x.val, (subScalar_domain T c).symm ▸ x.property⟩
    have heval : T.subScalar c ⟨x.val, (subScalar_domain T c).symm ▸ x.property⟩ =
        T x - c • (x : H) := subScalar_apply T c _
    rw [heval] at hleft
    rw [zero_smul, zero_sub]
    have hsub : (-c) • (x : H) - (T x - c • (x : H)) = -T x := by module
    rwa [hsub] at hleft

/-- Norm bound `‖T.resolvent 0‖ ≤ c⁻¹` when `T.subScalar c` is m-accretive with `c > 0`. -/
theorem norm_resolvent_zero_le_of_subScalar_isMAccretive {T : H →ₗ.[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hTc : IsMAccretive (T.subScalar c)) : ‖T.resolvent 0‖ ≤ c⁻¹ := by
  have hres := hTc.neg_mem_resolventSet hc
  have hR := isResolventAt_resolvent hres
  have hdom : ∀ y : H, (T.subScalar c).resolvent (-c) y ∈ T.domain := fun y ↦ by
    simpa only [subScalar_domain] using hR.mem_domain y
  have hR0 : IsResolventAt T 0 ((T.subScalar c).resolvent (-c)) := by
    refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hsm := hR.smul_sub_apply y
      rw [subScalar_apply] at hsm
      rw [zero_smul, zero_sub]
      have hsub : (-c) • (T.subScalar c).resolvent (-c) y -
          (T ⟨(T.subScalar c).resolvent (-c) y, hdom y⟩ - c • (T.subScalar c).resolvent (-c) y) =
          -T ⟨(T.subScalar c).resolvent (-c) y, hdom y⟩ := by module
      rwa [hsub] at hsm
    · have hleft := hR.apply_smul_sub ⟨x.val, (subScalar_domain T c).symm ▸ x.property⟩
      rw [subScalar_apply] at hleft
      rw [zero_smul, zero_sub]
      have hsub : (-c) • (x : H) - (T x - c • (x : H)) = -T x := by module
      rwa [hsub] at hleft
  rw [resolvent_eq_of_isResolventAt hR0]
  exact hTc.norm_resolvent_neg_le hc

/-- An m-accretive operator admits no proper accretive extension: if `S ≤ T`, `S` is m-accretive,
and `T` is accretive, then `S = T`. -/
theorem IsMAccretive.eq_of_le_of_isAccretive {S T : H →ₗ.[ℝ] H} (hS : IsMAccretive S)
    (hT : T.IsAccretive) (hST : S ≤ T) : S = T := by
  refine eq_of_le_of_domain_eq hST (le_antisymm hST.1 fun x hxT ↦ ?_)
  obtain ⟨y, hy⟩ := hS.surjective_add_smul one_pos (T ⟨x, hxT⟩ + (1 : ℝ) • x)
  have hyT : (y : H) ∈ T.domain := hST.1 y.property
  have hTy : T ⟨(y : H), hyT⟩ = S y := (hST.2 (x := y) (y := ⟨(y : H), hyT⟩) rfl).symm
  have hdiff : T (⟨x, hxT⟩ - ⟨(y : H), hyT⟩) + (1 : ℝ) • (x - (y : H)) = 0 := by
    have heq : T ⟨(y : H), hyT⟩ + (1 : ℝ) • (y : H) = T ⟨x, hxT⟩ + (1 : ℝ) • x := by
      rw [hTy]
      exact hy
    rw [_root_.LinearPMap.map_sub]
    change T ⟨x, hxT⟩ - T ⟨(y : H), hyT⟩ + (1 : ℝ) • (x - (y : H)) = 0
    rw [smul_sub]
    linear_combination (norm := module) -heq
  have hacc := (isAccretive_iff T).mp hT (⟨x, hxT⟩ - ⟨(y : H), hyT⟩)
  rw [RCLike.re_to_real] at hacc
  have hnorm_sq : ⟪((⟨x, hxT⟩ - ⟨(y : H), hyT⟩ : T.domain) : H),
      T (⟨x, hxT⟩ - ⟨(y : H), hyT⟩)⟫_ℝ + ‖x - (y : H)‖ ^ 2 = 0 := by
    have h0 := congrArg (fun z : H ↦ ⟪x - (y : H), z⟫_ℝ) hdiff
    rw [inner_add_right, one_smul, real_inner_self_eq_norm_sq, inner_zero_right] at h0
    exact h0
  have hxy : x = (y : H) :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - (y : H))]))
  exact hxy ▸ y.property

end HilbertTheory

section Witnesses

/-- Skew-symmetric rotation `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)` as a partial linear
map. -/
@[expose]
def rot2PMap : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![(-v 1), v 0]
     map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
     map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toPMap ⊤

/-- The planar rotation `rot2PMap` is m-accretive. -/
theorem isMAccretive_rot2PMap : IsMAccretive rot2PMap := by
  refine ⟨(isAccretive_iff rot2PMap).mpr fun x ↦ ?_, 1, one_pos, fun y ↦ ?_⟩
  · have h : ⟪(x : EuclideanSpace ℝ (Fin 2)), rot2PMap x⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have h0 : (rot2PMap x) 0 = -(x : EuclideanSpace ℝ (Fin 2)) 1 := rfl
      have h1 : (rot2PMap x) 1 = (x : EuclideanSpace ℝ (Fin 2)) 0 := rfl
      change (rot2PMap x) 0 * star ((x : EuclideanSpace ℝ (Fin 2)) 0) +
        (rot2PMap x) 1 * star ((x : EuclideanSpace ℝ (Fin 2)) 1) = 0
      rw [h0, h1, star_trivial, star_trivial]
      ring
    rw [RCLike.re_to_real, h]
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(y 0 + y 1) / 2, (y 1 - y 0) / 2]
    refine ⟨⟨x₀, Submodule.mem_top⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [rot2PMap, x₀, LinearMap.toPMap_apply] <;> ring

/-- Negated identity `-id` on `EuclideanSpace ℝ (Fin 2)` is not accretive. -/
theorem not_isAccretive_neg_id_r2 :
    ¬ (-((LinearMap.id :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toPMap ⊤)).IsAccretive := by
  intro h
  let T0 : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toPMap ⊤)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he : e₀ ∈ T0.domain := Submodule.mem_top
  have h1 := (isAccretive_iff T0).mp h ⟨e₀, he⟩
  have hval : T0 ⟨e₀, he⟩ = -e₀ := rfl
  have hnorm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  have heq : ⟪e₀, T0 ⟨e₀, he⟩⟫_ℝ = -1 := by
    rw [hval, inner_neg_right, real_inner_self_eq_norm_sq, hnorm]
  rw [RCLike.re_to_real, heq] at h1
  linarith

/-- The zero operator restricted to `⊥` on `EuclideanSpace ℝ (Fin 2)` is accretive but not
m-accretive. -/
theorem isAccretive_bot_r2 :
    (⊥ : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2)).IsAccretive := by
  rw [isAccretive_iff]
  intro x
  have hx : (x : EuclideanSpace ℝ (Fin 2)) = 0 := (Submodule.mem_bot ℝ).mp x.property
  simp [hx]

/-- The zero operator restricted to `⊥` on `EuclideanSpace ℝ (Fin 2)` is not m-accretive. -/
theorem not_isMAccretive_bot_r2 :
    ¬ IsMAccretive (⊥ : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hd := h.dense_domain
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hne : e₀ ∈
      _root_.closure ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    hd.closure_eq ▸ Set.mem_univ _
  rw [Submodule.bot_coe, closure_singleton] at hne
  have h0 : e₀ = 0 := Set.mem_singleton_iff.mp hne
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp [e₀] at h00

end Witnesses

end PaperLib.LinearPMap

end
