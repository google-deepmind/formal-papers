module

public import PaperLib.Analysis.Semigroups.Ergodic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Eberlein's Abstract Mean Ergodic Theorem

This module formalizes Eberlein's abstract mean ergodic theorem for bounded commutative convex
semigroups of continuous linear operators on a real Banach space, together with its discrete-time
Cesàro corollary for power-bounded operators, its continuous-time corollary for `C₀`-semigroups,
and concrete positive and negative witnesses.

## Main declarations

* `OperatorSemigroups.opSemigroupDivLe`, `OperatorSemigroups.OpSemigroupElem`,
  `OperatorSemigroups.OpSemigroupElem.preorder`,
  `OperatorSemigroups.OpSemigroupElem.isDirectedOrder`: left-divisibility preorder on an operator
  semigroup `𝒮` and directedness when `𝒮` is closed under composition and commutative.
* `OperatorSemigroups.IsBoundedCommConvexOpSemigroup`,
  `OperatorSemigroups.isBoundedCommConvexOpSemigroup_convexHull`: predicate for nonempty, convex,
  commutative, composition-closed, uniformly norm-bounded operator sets, and preservation under
  taking the real convex hull of a bounded commutative multiplicative semigroup.
* `OperatorSemigroups.exists_tendsto_eberlein`, `OperatorSemigroups.eberleinProj`,
  `OperatorSemigroups.tendsto_eberleinProj`, `OperatorSemigroups.norm_eberleinProj_le`,
  `OperatorSemigroups.apply_eberleinProj_eq_self`,
  `OperatorSemigroups.eberleinProj_comp_eberleinProj`,
  `OperatorSemigroups.range_eberleinProj_eq`,
  `OperatorSemigroups.forall_apply_eq_self_iff_of_subset_closure_pointwise`: Eberlein's mean
  ergodic theorem, the bounded linear ergodic projection onto common fixed points, and
  characterization of fixed points via dense generating subsets in the strong operator topology.
* `OperatorSemigroups.tendsto_cesaro_eberleinProj`: discrete-time Cesàro mean ergodic corollary
  for power-bounded operators with relatively weakly compact convex-hull orbits.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_cesaroAverage_eberleinProj`:
  continuous-time mean ergodic corollary for `C₀`-semigroups with uniformly bounded convex hull
  and relatively weakly compact convex-hull orbits.
* `OperatorSemigroups.exists_eberleinProj_id_real`,
  `OperatorSemigroups.exists_rightShift_lpOne_not_relWeakCompact_and_not_tendsto`:
  positive witness on `ℝ` and negative witness via the right shift on `ℓ¹(ℕ)`.

## References

* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Collective order boundedness of
  sets of operators between ordered vector spaces*, arXiv:2410.17030 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology TauCeti.Semigroups
open scoped NNReal ENNReal

namespace OperatorSemigroups

section DivisibilityAndSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Left-divisibility relation relative to a subset `𝒮 : Set (X →L[ℝ] X)`:
`S₁ ≤ S₂` holds when `S₁ = S₂` or `S₂ = R.comp S₁` for some `R ∈ 𝒮`. -/
def opSemigroupDivLe (𝒮 : Set (X →L[ℝ] X)) (S₁ S₂ : X →L[ℝ] X) : Prop :=
  S₁ = S₂ ∨ ∃ R ∈ 𝒮, S₂ = R.comp S₁

/-- Unfolding equation for `opSemigroupDivLe`. -/
theorem opSemigroupDivLe_def (𝒮 : Set (X →L[ℝ] X)) (S₁ S₂ : X →L[ℝ] X) :
    opSemigroupDivLe 𝒮 S₁ S₂ ↔ S₁ = S₂ ∨ ∃ R ∈ 𝒮, S₂ = R.comp S₁ := Iff.rfl

/-- Reflexivity of `opSemigroupDivLe`. -/
@[simp]
theorem opSemigroupDivLe_refl (𝒮 : Set (X →L[ℝ] X)) (S : X →L[ℝ] X) :
    opSemigroupDivLe 𝒮 S S := Or.inl rfl

/-- Transitivity of `opSemigroupDivLe` when `𝒮` is closed under operator composition. -/
theorem opSemigroupDivLe_trans {𝒮 : Set (X →L[ℝ] X)}
    (hmul : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T ∈ 𝒮) {S₁ S₂ S₃ : X →L[ℝ] X}
    (h12 : opSemigroupDivLe 𝒮 S₁ S₂) (h23 : opSemigroupDivLe 𝒮 S₂ S₃) :
    opSemigroupDivLe 𝒮 S₁ S₃ := by
  rcases h12 with rfl | ⟨R₁, hR₁, rfl⟩
  · exact h23
  · rcases h23 with rfl | ⟨R₂, hR₂, rfl⟩
    · exact Or.inr ⟨R₁, hR₁, rfl⟩
    · exact Or.inr ⟨R₂.comp R₁, hmul R₂ hR₂ R₁ hR₁, ContinuousLinearMap.comp_assoc R₂ R₁ S₁⟩

/-- Elements of a subset `𝒮 : Set (X →L[ℝ] X)` indexed as a net under left divisibility. -/
@[ext]
structure OpSemigroupElem (𝒮 : Set (X →L[ℝ] X)) where
  /-- The underlying bounded linear operator. -/
  val : X →L[ℝ] X
  /-- Membership of the operator in `𝒮`. -/
  prop : val ∈ 𝒮

instance (𝒮 : Set (X →L[ℝ] X)) : CoeOut (OpSemigroupElem 𝒮) (X →L[ℝ] X) where
  coe := OpSemigroupElem.val

/-- Preorder on `OpSemigroupElem 𝒮` induced by left divisibility in `𝒮` whenever `𝒮` is closed
under operator composition. -/
@[instance_reducible]
def OpSemigroupElem.preorder (𝒮 : Set (X →L[ℝ] X))
    (hmul : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T ∈ 𝒮) : Preorder (OpSemigroupElem 𝒮) where
  le S₁ S₂ := opSemigroupDivLe 𝒮 S₁.val S₂.val
  le_refl S := opSemigroupDivLe_refl 𝒮 S.val
  le_trans _ _ _ h12 h23 := opSemigroupDivLe_trans hmul h12 h23

/-- When `𝒮` is closed under composition and commutative, `OpSemigroupElem 𝒮` is upward-directed:
`S₁.comp S₂ = S₂.comp S₁` is a common upper bound for `S₁` and `S₂`. -/
theorem OpSemigroupElem.isDirectedOrder (𝒮 : Set (X →L[ℝ] X))
    (hmul : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T ∈ 𝒮)
    (hcomm : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T = T.comp S) :
    @IsDirectedOrder (OpSemigroupElem 𝒮) (OpSemigroupElem.preorder 𝒮 hmul).toLE where
  directed S₁ S₂ := by
    let _ := OpSemigroupElem.preorder 𝒮 hmul
    exact ⟨⟨S₁.val.comp S₂.val, hmul S₁.val S₁.prop S₂.val S₂.prop⟩,
      Or.inr ⟨S₂.val, S₂.prop, hcomm S₁.val S₁.prop S₂.val S₂.prop⟩,
      Or.inr ⟨S₁.val, S₁.prop, rfl⟩⟩

/-- A subset `𝒮 : Set (X →L[ℝ] X)` is a bounded commutative convex operator semigroup if it is
nonempty, real-convex, closed under composition, pairwise commuting, and uniformly norm-bounded. -/
def IsBoundedCommConvexOpSemigroup (𝒮 : Set (X →L[ℝ] X)) : Prop :=
  𝒮.Nonempty ∧ Convex ℝ 𝒮 ∧ (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T ∈ 𝒮) ∧
  (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T = T.comp S) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ S ∈ 𝒮, ‖S‖ ≤ M

/-- Definitional unfolding of `IsBoundedCommConvexOpSemigroup`. -/
theorem isBoundedCommConvexOpSemigroup_def (𝒮 : Set (X →L[ℝ] X)) :
    IsBoundedCommConvexOpSemigroup 𝒮 ↔
      𝒮.Nonempty ∧ Convex ℝ 𝒮 ∧ (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T ∈ 𝒮) ∧
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S.comp T = T.comp S) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ S ∈ 𝒮, ‖S‖ ≤ M := Iff.rfl

namespace IsBoundedCommConvexOpSemigroup

variable {𝒮 : Set (X →L[ℝ] X)}

theorem nonempty (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) : 𝒮.Nonempty := h𝒮.1

theorem convex (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) : Convex ℝ 𝒮 := h𝒮.2.1

theorem mul_mem (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) {S T : X →L[ℝ] X}
    (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) : S.comp T ∈ 𝒮 := h𝒮.2.2.1 S hS T hT

theorem comm (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) {S T : X →L[ℝ] X}
    (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) : S.comp T = T.comp S := h𝒮.2.2.2.1 S hS T hT

theorem bounded (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ S ∈ 𝒮, ‖S‖ ≤ M := h𝒮.2.2.2.2

theorem nonempty_elem (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) : Nonempty (OpSemigroupElem 𝒮) :=
  let ⟨S, hS⟩ := h𝒮.nonempty; ⟨⟨S, hS⟩⟩

/-- Left-divisibility preorder on `OpSemigroupElem 𝒮` for a bounded commutative convex operator
semigroup `𝒮`. -/
@[instance_reducible]
def preorder (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) : Preorder (OpSemigroupElem 𝒮) :=
  OpSemigroupElem.preorder 𝒮 h𝒮.2.2.1

theorem isDirectedOrder (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) :
    @IsDirectedOrder (OpSemigroupElem 𝒮) h𝒮.preorder.toLE :=
  OpSemigroupElem.isDirectedOrder 𝒮 h𝒮.2.2.1 h𝒮.2.2.2.1

theorem pow_succ_mem (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) {R : X →L[ℝ] X}
    (hR : R ∈ 𝒮) (k : ℕ) : R ^ (k + 1) ∈ 𝒮 := by
  induction k with
  | zero => simpa only [zero_add, pow_one] using hR
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def]; exact h𝒮.mul_mem hR ih

end IsBoundedCommConvexOpSemigroup

/-- The real convex hull of any nonempty, composition-closed, commutative, uniformly norm-bounded
set `𝒢 : Set (X →L[ℝ] X)` is a bounded commutative convex operator semigroup. -/
theorem isBoundedCommConvexOpSemigroup_convexHull {𝒢 : Set (X →L[ℝ] X)}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_mul : ∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T ∈ 𝒢)
    (h𝒢_comm : ∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T = T.comp S)
    {M : ℝ} (hM : 0 ≤ M) (h𝒢_bdd : ∀ S ∈ 𝒢, ‖S‖ ≤ M) :
    IsBoundedCommConvexOpSemigroup (convexHull ℝ 𝒢) := by
  have hleft : ∀ G ∈ 𝒢, ∀ T ∈ convexHull ℝ 𝒢, G.comp T ∈ convexHull ℝ 𝒢 := fun G hG T hT ↦
    convexHull_min (fun U hU ↦ Set.mem_preimage.mpr (subset_convexHull ℝ 𝒢 (h𝒢_mul G hG U hU)))
      ((convex_convexHull ℝ 𝒢).linear_preimage
        { toFun := fun U ↦ G.comp U, map_add' := ContinuousLinearMap.comp_add G,
          map_smul' := ContinuousLinearMap.comp_smul G }) hT
  have hmul : ∀ S ∈ convexHull ℝ 𝒢, ∀ T ∈ convexHull ℝ 𝒢, S.comp T ∈ convexHull ℝ 𝒢 :=
    fun S hS T hT ↦ convexHull_min (fun U hU ↦ Set.mem_preimage.mpr (hleft U hU T hT))
      ((convex_convexHull ℝ 𝒢).linear_preimage
        { toFun := fun U ↦ U.comp T, map_add' := fun U V ↦ ContinuousLinearMap.add_comp U V T,
          map_smul' := fun c U ↦ ContinuousLinearMap.smul_comp c U T }) hS
  have hcomm_left : ∀ G ∈ 𝒢, ∀ T ∈ convexHull ℝ 𝒢, G.comp T = T.comp G := fun G hG T hT ↦
    convexHull_min (fun U hU ↦ Set.mem_ofPred_eq.mpr (h𝒢_comm G hG U hU))
      (fun U hU V hV a b _ _ _ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] at hU hV ⊢; rw [hU, hV]) hT
  have hcomm : ∀ S ∈ convexHull ℝ 𝒢, ∀ T ∈ convexHull ℝ 𝒢, S.comp T = T.comp S :=
    fun S hS T hT ↦ convexHull_min (fun U hU ↦ Set.mem_ofPred_eq.mpr (hcomm_left U hU T hT))
      (fun U hU V hV a b _ _ _ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] at hU hV ⊢; rw [hU, hV]) hS
  have hbdd : ∀ S ∈ convexHull ℝ 𝒢, ‖S‖ ≤ M := fun S hS ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using convexHull_min
      (fun U hU ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using h𝒢_bdd U hU)
      (convex_closedBall (0 : X →L[ℝ] X) M) hS
  exact ⟨h𝒢_ne.mono (subset_convexHull ℝ 𝒢), convex_convexHull ℝ 𝒢, hmul, hcomm, M, hM, hbdd⟩

/-- The real convex hull of `{T ^ n | n : ℕ}` for a power-bounded operator `T` is a bounded
commutative convex operator semigroup. -/
theorem isBoundedCommConvexOpSemigroup_pow_convexHull {T : X →L[ℝ] X}
    {M : ℝ} (hM : 0 ≤ M) (hT : ∀ n : ℕ, ‖T ^ n‖ ≤ M) :
    IsBoundedCommConvexOpSemigroup (convexHull ℝ (Set.range (fun n : ℕ ↦ T ^ n))) :=
  isBoundedCommConvexOpSemigroup_convexHull ⟨T ^ 0, 0, rfl⟩
    (by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        exact ⟨m + n, by dsimp only; rw [pow_add, ContinuousLinearMap.mul_def]⟩)
    (by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        dsimp only; rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← pow_add,
          ← pow_add, add_comm])
    hM (by rintro _ ⟨n, rfl⟩; exact hT n)

/-- The real convex hull of `{S t | t : ℝ≥0}` for a uniformly norm-bounded `C₀`-semigroup `S` is
a bounded commutative convex operator semigroup. -/
theorem isBoundedCommConvexOpSemigroup_semigroup_convexHull
    (S : StronglyContinuousSemigroup X) {M : ℝ} (hM : 0 ≤ M) (hS : ∀ t : ℝ≥0, ‖S t‖ ≤ M) :
    IsBoundedCommConvexOpSemigroup (convexHull ℝ (Set.range (fun t : ℝ≥0 ↦ S t))) :=
  isBoundedCommConvexOpSemigroup_convexHull ⟨S 0, 0, rfl⟩
    (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s + t, by dsimp only; rw [S.map_add]⟩)
    (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; dsimp only; rw [← S.map_add, ← S.map_add, add_comm])
    hM (by rintro _ ⟨t, rfl⟩; exact hS t)

/-- If `𝒢 ⊆ 𝒮` is dense in `𝒮` in the strong operator topology (`X →Lₚₜ[ℝ] X`), then a vector `y`
is fixed by every `S ∈ 𝒮` if and only if it is fixed by every `G ∈ 𝒢`. -/
theorem forall_apply_eq_self_iff_of_subset_closure_pointwise {𝒢 𝒮 : Set (X →L[ℝ] X)}
    (h𝒢𝒮 : 𝒢 ⊆ 𝒮)
    (hdense : ∀ S ∈ 𝒮, S ∈ @closure (X →Lₚₜ[ℝ] X) inferInstance 𝒢) (y : X) :
    (∀ S ∈ 𝒮, S y = y) ↔ (∀ G ∈ 𝒢, G y = y) := by
  refine ⟨fun hS G hG ↦ hS G (h𝒢𝒮 hG), fun hG S hS ↦ ?_⟩
  let 𝒢pt : Set (X →Lₚₜ[ℝ] X) := 𝒢
  exact closure_minimal (s := 𝒢pt) (fun G hG' ↦ Set.mem_ofPred_eq.mpr (hG G hG'))
    (isClosed_eq (continuous_eval_const y) continuous_const) (hdense S hS)

private lemma orbit_convex {𝒮 : Set (X →L[ℝ] X)} (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (x : X) : Convex ℝ {y : X | ∃ S ∈ 𝒮, S x = y} := by
  rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ a b ha hb hab
  exact ⟨a • S₁ + b • S₂, h𝒮.convex hS₁ hS₂ ha hb hab, by simp only [add_apply, smul_apply]⟩

private lemma image_eval_convexHull_range_eq {ι : Type*} (f : ι → X →L[ℝ] X) (x : X) :
    {y : X | ∃ S ∈ convexHull ℝ (Set.range f), S x = y} =
      convexHull ℝ {y : X | ∃ i : ι, f i x = y} := by
  let ev : (X →L[ℝ] X) →ₗ[ℝ] X :=
    { toFun := fun S ↦ S x, map_add' := fun S₁ S₂ ↦ add_apply S₁ S₂ x,
      map_smul' := fun c S ↦ by change (c • S) x = c • S x; rw [smul_apply] }
  have himg2 : ev '' Set.range f = {y : X | ∃ i : ι, f i x = y} := by ext y; simp [ev]
  change ev '' convexHull ℝ (Set.range f) = convexHull ℝ {y : X | ∃ i : ι, f i x = y}
  rw [LinearMap.image_convexHull, himg2]

private lemma cesaroPow_mem_and_sub_norm {𝒮 : Set (X →L[ℝ] X)}
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) {M : ℝ}
    (h𝒮_bdd : ∀ S ∈ 𝒮, ‖S‖ ≤ M) {R : X →L[ℝ] X} (hR : R ∈ 𝒮) {N : ℕ} (hN : 1 ≤ N) :
    let C := ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, R ^ (k + 1)
    C ∈ 𝒮 ∧ ‖C - R.comp C‖ ≤ 2 * M / (N : ℝ) := by
  intro C
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hC_mem : C ∈ 𝒮 := by
    have hsum : C = ∑ k ∈ Finset.range N, ((N : ℝ)⁻¹) • (R ^ (k + 1)) := by
      simp only [C, Finset.smul_sum]
    rw [hsum]
    exact h𝒮.convex.sum_mem (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_inv_cancel₀ hN_pos.ne'])
      (fun k _ ↦ h𝒮.pow_succ_mem hR k)
  have htele : C - R.comp C = ((N : ℝ)⁻¹) • (R - R ^ (N + 1)) := by
    have hcomp : R.comp C = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, R ^ (k + 2) := by
      ext z; simp only [C, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
        _root_.map_smul, _root_.map_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
    rw [hcomp, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
    simpa only [zero_add, pow_one] using Finset.sum_range_sub' (fun k : ℕ ↦ R ^ (k + 1)) N
  have hnorm : ‖C - R.comp C‖ ≤ 2 * M / (N : ℝ) := by
    rw [htele, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_pos]
    have hdiff : ‖R - R ^ (N + 1)‖ ≤ 2 * M := (norm_sub_le _ _).trans
      ((add_le_add (h𝒮_bdd R hR) (h𝒮_bdd (R ^ (N + 1)) (h𝒮.pow_succ_mem hR N))).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
  exact ⟨hC_mem, hnorm⟩

private lemma fixed_of_clusterPt_weak {𝒮 : Set (X →L[ℝ] X)}
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) {x y : X}
    (hcl : let _ := h𝒮.preorder
      ClusterPt (toWeakSpace ℝ X y)
        (Filter.map (fun S : OpSemigroupElem 𝒮 ↦ toWeakSpace ℝ X (S.val x)) Filter.atTop)) :
    ∀ R ∈ 𝒮, R y = y := by
  let _ := h𝒮.preorder; let _ := h𝒮.isDirectedOrder
  have _ : Nonempty (OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
  obtain ⟨M, hM, h𝒮_bdd⟩ := h𝒮.bounded
  let M₁ : ℝ := max 1 M
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le (le_max_left 1 M)
  intro R hR
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun f ↦
    eq_of_forall_dist_le fun δ hδ ↦ ?_
  rw [Real.dist_eq]; have hδ3 : 0 < δ / 3 := by linarith
  let B : ℝ := ‖f‖ * M₁ * (2 * M) * ‖x‖
  let N : ℕ := Nat.floor (B / (δ / 3)) + 1
  have hN_ge : 1 ≤ N := Nat.le_add_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN_ge)
  have hN_bound : ‖f‖ * (M₁ * (2 * M / (N : ℝ)) * ‖x‖) < δ / 3 := by
    have hB_lt : B / (δ / 3) < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    have hB_lt' : B < (N : ℝ) * (δ / 3) := (div_lt_iff₀ hδ3).mp hB_lt
    have hrew : ‖f‖ * (M₁ * (2 * M / (N : ℝ)) * ‖x‖) = B / (N : ℝ) := by dsimp only [B]; ring
    rw [hrew, div_lt_iff₀ hN_pos]; linarith [mul_comm (N : ℝ) (δ / 3)]
  let CN : X →L[ℝ] X := ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, R ^ (k + 1)
  obtain ⟨hCN_mem, hCN_norm⟩ := cesaroPow_mem_and_sub_norm h𝒮 h𝒮_bdd hR hN_ge
  let C : OpSemigroupElem 𝒮 := ⟨CN, hCN_mem⟩
  let u : OpSemigroupElem 𝒮 → WeakSpace ℝ X := fun S ↦ toWeakSpace ℝ X (S.val x)
  have heval1 : Continuous (fun z : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm z)) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) f
  have heval2 : Continuous (fun z : WeakSpace ℝ X ↦ f (R ((toWeakSpace ℝ X).symm z))) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) (f.comp R)
  let V : Set (WeakSpace ℝ X) :=
    {z | |f ((toWeakSpace ℝ X).symm z) - f y| < δ / 3 ∧
      |f (R ((toWeakSpace ℝ X).symm z)) - f (R y)| < δ / 3}
  have hV_nhds : V ∈ 𝓝 (toWeakSpace ℝ X y) := Filter.inter_mem
    (Metric.tendsto_nhds.mp (heval1.tendsto (toWeakSpace ℝ X y)) (δ / 3) hδ3)
    (Metric.tendsto_nhds.mp (heval2.tendsto (toWeakSpace ℝ X y)) (δ / 3) hδ3)
  have hfreq : ∃ᶠ S in Filter.atTop, u S ∈ V := clusterPt_iff_frequently.mp hcl V hV_nhds
  obtain ⟨S, hSV, hCS⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop C)).exists
  have hSV1 : |f (S.val x) - f y| < δ / 3 := by
    simpa only [u, LinearEquiv.symm_apply_apply] using hSV.1
  have hSV2 : |f (R (S.val x)) - f (R y)| < δ / 3 := by
    simpa only [u, LinearEquiv.symm_apply_apply] using hSV.2
  have hSR_norm : ‖S.val x - R (S.val x)‖ ≤ M₁ * (2 * M / (N : ℝ)) * ‖x‖ := by
    rcases hCS with hEq | ⟨U, hU, hComp⟩
    · have hS_eq : S.val = CN := hEq.symm; rw [hS_eq]
      calc ‖(CN - R.comp CN) x‖ ≤ ‖CN - R.comp CN‖ * ‖x‖ := (CN - R.comp CN).le_opNorm x
        _ ≤ (2 * M / (N : ℝ)) * ‖x‖ := mul_le_mul_of_nonneg_right hCN_norm (norm_nonneg x)
        _ ≤ M₁ * ((2 * M / (N : ℝ)) * ‖x‖) :=
          le_mul_of_one_le_left (mul_nonneg (div_nonneg (by linarith) hN_pos.le) (norm_nonneg x))
            (le_max_left 1 M)
        _ = M₁ * (2 * M / (N : ℝ)) * ‖x‖ := by ring
    · have hdiff_eq : S.val x - R (S.val x) = U ((CN - R.comp CN) x) := by
        rw [hComp]; simp only [ContinuousLinearMap.comp_apply, sub_apply, _root_.map_sub]
        have hUR : U (R (CN x)) = R (U (CN x)) := by
          change (U.comp R) (CN x) = (R.comp U) (CN x); rw [h𝒮.comm hU hR]
        rw [hUR]
      rw [hdiff_eq]
      calc ‖U ((CN - R.comp CN) x)‖ ≤ ‖U‖ * ‖(CN - R.comp CN) x‖ := U.le_opNorm _
        _ ≤ M * (‖CN - R.comp CN‖ * ‖x‖) :=
          mul_le_mul (h𝒮_bdd U hU) ((CN - R.comp CN).le_opNorm x) (norm_nonneg _) hM
        _ ≤ M₁ * ((2 * M / (N : ℝ)) * ‖x‖) :=
          mul_le_mul (le_max_right 1 M) (mul_le_mul_of_nonneg_right hCN_norm (norm_nonneg x))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM₁_pos.le
        _ = M₁ * (2 * M / (N : ℝ)) * ‖x‖ := by ring
  have hf_mid : |f (R (S.val x)) - f (S.val x)| ≤ δ / 3 := by
    rw [← _root_.map_sub, ← Real.norm_eq_abs]
    calc ‖f (R (S.val x) - S.val x)‖ ≤ ‖f‖ * ‖R (S.val x) - S.val x‖ := f.le_opNorm _
      _ = ‖f‖ * ‖S.val x - R (S.val x)‖ := by rw [norm_sub_rev]
      _ ≤ ‖f‖ * (M₁ * (2 * M / (N : ℝ)) * ‖x‖) := mul_le_mul_of_nonneg_left hSR_norm (norm_nonneg f)
      _ ≤ δ / 3 := hN_bound.le
  have h1 := abs_add_le (f (R y) - f (R (S.val x))) (f (R (S.val x)) - f (S.val x))
  have h2 := abs_add_le (f (R y) - f (S.val x)) (f (S.val x) - f y)
  have heq1 : f (R y) - f (R (S.val x)) + (f (R (S.val x)) - f (S.val x)) =
      f (R y) - f (S.val x) := by ring
  have heq2 : f (R y) - f (S.val x) + (f (S.val x) - f y) = f (R y) - f y := by ring
  rw [heq1] at h1; rw [heq2] at h2; rw [abs_sub_comm (f (R y)) (f (R (S.val x)))] at h1; linarith

end DivisibilityAndSemigroup

section EberleinTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Eberlein's Abstract Mean Ergodic Theorem (pointwise convergence)**: if `𝒮` is a bounded
commutative convex operator semigroup on a real normed space `X` and the orbit `{S x | S ∈ 𝒮}` of
`x` is relatively weakly compact, then the net `S ↦ S x` (directed by left divisibility in `𝒮`)
converges in norm to a common fixed point of `𝒮` lying in the norm closure of the orbit. -/
theorem exists_tendsto_eberlein {𝒮 : Set (X →L[ℝ] X)}
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮) {x : X}
    (horb : IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y}))) :
    ∃ y : X,
      (∀ S ∈ 𝒮, S y = y) ∧
      y ∈ closure {y : X | ∃ S ∈ 𝒮, S x = y} ∧
      let _ := h𝒮.preorder
      Tendsto (fun S : OpSemigroupElem 𝒮 ↦ S.val x) Filter.atTop (𝓝 y) := by
  let _ := h𝒮.preorder; let _ := h𝒮.isDirectedOrder
  have _ : Nonempty (OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
  let K : Set X := {y : X | ∃ S ∈ 𝒮, S x = y}
  let u : OpSemigroupElem 𝒮 → WeakSpace ℝ X := fun S ↦ toWeakSpace ℝ X (S.val x)
  have hF_le : Filter.map u Filter.atTop ≤ 𝓟 (closure (toWeakSpace ℝ X '' K)) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun (S : OpSemigroupElem 𝒮) ↦
      subset_closure (Set.mem_image_of_mem (toWeakSpace ℝ X) ⟨S.val, S.prop, rfl⟩))
  obtain ⟨w, hwW, hcl⟩ := horb.exists_clusterPt hF_le
  let y : X := (toWeakSpace ℝ X).symm w
  have hy_eq : toWeakSpace ℝ X y = w := LinearEquiv.apply_symm_apply _ w
  have hy_cl : y ∈ closure K := (toWeakSpace ℝ X).injective.mem_set_image.mp (by
    rw [(orbit_convex h𝒮 x).toWeakSpace_closure ℝ, hy_eq]; exact hwW)
  have hfix : ∀ R ∈ 𝒮, R y = y := fixed_of_clusterPt_weak h𝒮 (hy_eq ▸ hcl)
  obtain ⟨M, _, h𝒮_bdd⟩ := h𝒮.bounded
  let M₁ : ℝ := max 1 M
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le (le_max_left 1 M)
  refine ⟨y, hfix, hy_cl, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨z, ⟨C₀, hC₀_mem, rfl⟩, hyz⟩ :=
    Metric.mem_closure_iff.mp hy_cl (ε / M₁) (div_pos hε hM₁_pos)
  rw [dist_comm, dist_eq_norm] at hyz
  let C : OpSemigroupElem 𝒮 := ⟨C₀, hC₀_mem⟩
  filter_upwards [Filter.eventually_ge_atTop C] with S hCS
  rw [dist_eq_norm]
  rcases hCS with hEq | ⟨U, hU, hComp⟩
  · have hS_eq : S.val = C₀ := hEq.symm
    rw [hS_eq]; exact hyz.trans_le (div_le_self hε.le (le_max_left 1 M))
  · rw [hComp, ContinuousLinearMap.comp_apply, ← hfix U hU, ← _root_.map_sub]
    calc ‖U (C₀ x - y)‖ ≤ ‖U‖ * ‖C₀ x - y‖ := U.le_opNorm _
      _ ≤ M₁ * ‖C₀ x - y‖ :=
        mul_le_mul_of_nonneg_right ((h𝒮_bdd U hU).trans (le_max_right 1 M)) (norm_nonneg _)
      _ < M₁ * (ε / M₁) := mul_lt_mul_of_pos_left hyz hM₁_pos
      _ = ε := mul_div_cancel₀ ε hM₁_pos.ne'

/-- The **Eberlein ergodic projection** `P : X →L[ℝ] X` associated to a bounded commutative convex
operator semigroup `𝒮` on a real normed space `X` with relatively weakly compact orbits. -/
def eberleinProj (𝒮 : Set (X →L[ℝ] X)) (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y}))) :
    X →L[ℝ] X :=
  let _ := h𝒮.preorder; let _ := h𝒮.isDirectedOrder
  have _ : Nonempty (OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
  let M : ℝ := h𝒮.bounded.choose
  have h𝒮_bdd : ∀ S ∈ 𝒮, ‖S‖ ≤ M := h𝒮.bounded.choose_spec.2
  let f : X → X := fun x ↦ (exists_tendsto_eberlein h𝒮 (horb x)).choose
  have hf_lim : ∀ x : X,
      Tendsto (fun S : OpSemigroupElem 𝒮 ↦ S.val x) Filter.atTop (𝓝 (f x)) :=
    fun x ↦ (exists_tendsto_eberlein h𝒮 (horb x)).choose_spec.2.2
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (hf_lim (x + y))
        (by simpa only [_root_.map_add] using (hf_lim x).add (hf_lim y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hf_lim (c • x))
        (by simpa only [_root_.map_smul, RingHom.id_apply] using (hf_lim x).const_smul c) }
    M (fun x ↦ le_of_tendsto (hf_lim x).norm (Filter.Eventually.of_forall fun S ↦
      (S.val.le_opNorm x).trans (mul_le_mul_of_nonneg_right (h𝒮_bdd S.val S.prop) (norm_nonneg x))))

/-- Norm convergence of the net `S ↦ S x` to `eberleinProj 𝒮 h𝒮 horb x`. -/
theorem tendsto_eberleinProj (𝒮 : Set (X →L[ℝ] X)) (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y})))
    (x : X) :
    let _ := h𝒮.preorder
    Tendsto (fun S : OpSemigroupElem 𝒮 ↦ S.val x) Filter.atTop
      (𝓝 (eberleinProj 𝒮 h𝒮 horb x)) :=
  (exists_tendsto_eberlein h𝒮 (horb x)).choose_spec.2.2

/-- Every `eberleinProj 𝒮 h𝒮 horb x` lies in the norm closure of the orbit `{S x | S ∈ 𝒮}`. -/
theorem eberleinProj_apply_mem_closure_orbit (𝒮 : Set (X →L[ℝ] X))
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y})))
    (x : X) :
    eberleinProj 𝒮 h𝒮 horb x ∈ closure {y : X | ∃ S ∈ 𝒮, S x = y} :=
  (exists_tendsto_eberlein h𝒮 (horb x)).choose_spec.2.1

/-- Operator-norm bound `‖eberleinProj 𝒮 h𝒮 horb‖ ≤ M` whenever `M ≥ 0` bounds `𝒮`. -/
theorem norm_eberleinProj_le (𝒮 : Set (X →L[ℝ] X)) (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y})))
    {M : ℝ} (hM : 0 ≤ M) (h𝒮_bdd : ∀ S ∈ 𝒮, ‖S‖ ≤ M) :
    ‖eberleinProj 𝒮 h𝒮 horb‖ ≤ M := by
  let _ := h𝒮.preorder; let _ := h𝒮.isDirectedOrder
  have _ : Nonempty (OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
  exact ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦
    le_of_tendsto (tendsto_eberleinProj 𝒮 h𝒮 horb x).norm
      (Filter.Eventually.of_forall fun S ↦ (S.val.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (h𝒮_bdd S.val S.prop) (norm_nonneg x)))

/-- Every operator `S ∈ 𝒮` fixes `eberleinProj 𝒮 h𝒮 horb x`. -/
theorem apply_eberleinProj_eq_self (𝒮 : Set (X →L[ℝ] X))
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y})))
    {S : X →L[ℝ] X} (hS : S ∈ 𝒮) (x : X) :
    S (eberleinProj 𝒮 h𝒮 horb x) = eberleinProj 𝒮 h𝒮 horb x :=
  (exists_tendsto_eberlein h𝒮 (horb x)).choose_spec.1 S hS

/-- Conversely, every common fixed point of `𝒮` is fixed by `eberleinProj 𝒮 h𝒮 horb`. -/
theorem eberleinProj_apply_of_forall_eq_self (𝒮 : Set (X →L[ℝ] X))
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y})))
    {x : X} (hx : ∀ S ∈ 𝒮, S x = x) :
    eberleinProj 𝒮 h𝒮 horb x = x := by
  let _ := h𝒮.preorder; let _ := h𝒮.isDirectedOrder
  have _ : Nonempty (OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
  exact tendsto_nhds_unique (tendsto_eberleinProj 𝒮 h𝒮 horb x)
    (tendsto_const_nhds.congr fun S ↦ (hx S.val S.prop).symm)

/-- Idempotence of the Eberlein ergodic projection: `P.comp P = P`. -/
@[simp]
theorem eberleinProj_comp_eberleinProj (𝒮 : Set (X →L[ℝ] X))
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y}))) :
    (eberleinProj 𝒮 h𝒮 horb).comp (eberleinProj 𝒮 h𝒮 horb) = eberleinProj 𝒮 h𝒮 horb := by
  ext x; exact eberleinProj_apply_of_forall_eq_self 𝒮 h𝒮 horb
    (fun S hS ↦ apply_eberleinProj_eq_self 𝒮 h𝒮 horb hS x)

/-- Invariance of the Eberlein projection under precomposition by any `R ∈ 𝒮`: `P.comp R = P`. -/
theorem eberleinProj_comp_of_mem (𝒮 : Set (X →L[ℝ] X))
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y})))
    {R : X →L[ℝ] X} (hR : R ∈ 𝒮) :
    (eberleinProj 𝒮 h𝒮 horb).comp R = eberleinProj 𝒮 h𝒮 horb := by
  let _ := h𝒮.preorder; let _ := h𝒮.isDirectedOrder
  have _ : Nonempty (OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
  ext x
  let shift : OpSemigroupElem 𝒮 → OpSemigroupElem 𝒮 := fun S ↦ ⟨S.val.comp R, h𝒮.mul_mem S.prop hR⟩
  have hshift_tendsto : Tendsto shift Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun S₀ ↦ ⟨S₀, fun S hSS₀ ↦ ?_⟩
    have hS₀_le : S₀ ≤ shift S₀ := Or.inr ⟨R, hR, h𝒮.comm S₀.prop hR⟩
    refine hS₀_le.trans ?_
    rcases hSS₀ with hEq | ⟨U, hU, hComp⟩
    · have hS_eq : S₀ = S := OpSemigroupElem.ext hEq; rw [hS_eq]
    · exact Or.inr ⟨U, hU, by
        change S.val.comp R = U.comp (S₀.val.comp R); rw [hComp, ContinuousLinearMap.comp_assoc]⟩
  exact tendsto_nhds_unique (tendsto_eberleinProj 𝒮 h𝒮 horb (R x))
    ((tendsto_eberleinProj 𝒮 h𝒮 horb x).comp hshift_tendsto)

/-- The range of `eberleinProj 𝒮 h𝒮 horb` equals the common fixed-point set
`{x | ∀ S ∈ 𝒮, S x = x}`. -/
theorem range_eberleinProj_eq (𝒮 : Set (X →L[ℝ] X))
    (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S x = y}))) :
    Set.range (eberleinProj 𝒮 h𝒮 horb) = {x : X | ∀ S ∈ 𝒮, S x = x} := by
  ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨x, rfl⟩ S hS; exact apply_eberleinProj_eq_self 𝒮 h𝒮 horb hS x,
    fun hy ↦ ⟨y, eberleinProj_apply_of_forall_eq_self 𝒮 h𝒮 horb hy⟩⟩

/-- **Discrete Cesàro Mean Ergodic Corollary**: if `T : X →L[ℝ] X` is power-bounded on a real
normed space `X` and for every `x : X` the convex hull of the orbit `{(T ^ n) x | n : ℕ}` is
relatively weakly compact, then the discrete Cesàro averages
`((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) x` converge in norm as `n → ∞` to `P x`. -/
theorem tendsto_cesaro_eberleinProj {T : X →L[ℝ] X}
    (hpbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ M)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X ''
      convexHull ℝ {y : X | ∃ n : ℕ, (T ^ n) x = y})))
    (x : X) :
    let 𝒮 := convexHull ℝ (Set.range (fun n : ℕ ↦ T ^ n))
    let h𝒮 := isBoundedCommConvexOpSemigroup_pow_convexHull hpbd.choose_spec.1 hpbd.choose_spec.2
    let horb' : ∀ z : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮, S z = y})) :=
      fun z ↦ by rw [image_eval_convexHull_range_eq]; exact horb z
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) x) Filter.atTop
      (𝓝 (eberleinProj 𝒮 h𝒮 horb' x)) := by
  intro 𝒮 h𝒮 horb'
  obtain ⟨M, hM, hT_bdd⟩ := hpbd
  let P := eberleinProj 𝒮 h𝒮 horb'
  have hTP : T (P x) = P x :=
    apply_eberleinProj_eq_self 𝒮 h𝒮 horb' (subset_convexHull ℝ _ ⟨1, pow_one T⟩) x
  have hTjP : ∀ j : ℕ, (T ^ j) (P x) = P x := fun j ↦ by
    induction j with
    | zero => simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    | succ j ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, hTP]
  let A : ℕ → X →L[ℝ] X := fun n ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T ^ j
  have hA_norm : ∀ n : ℕ, ‖A n‖ ≤ M := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [A, Nat.cast_zero, inv_zero, zero_smul, norm_zero, hM]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only [A]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
      calc (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, T ^ j‖
          ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖T ^ j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, M := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ hT_bdd j) (inv_nonneg.mpr hn_pos.le)
        _ = M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  let Rng : Submodule ℝ X := LinearMap.range ((1 : X →L[ℝ] X) - T).toLinearMap
  have hsub_mem_Rng : ∀ k : ℕ, x - (T ^ k) x ∈ Rng := fun k ↦ by
    refine ⟨∑ i ∈ Finset.range k, (T ^ i) x, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, _root_.map_sum]
    have hshift : ∑ i ∈ Finset.range k, ((T ^ i) x - (T ^ (i + 1)) x) =
        ∑ i ∈ Finset.range k, ((T ^ i) x - T ((T ^ i) x)) := Finset.sum_congr rfl fun i _ ↦ by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [← hshift, Finset.sum_range_sub' (fun i : ℕ ↦ (T ^ i) x) k, pow_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have horb_sub_Rng : ∀ S ∈ 𝒮, x - S x ∈ Rng := fun S hS ↦ by
    have hconv : Convex ℝ {U : X →L[ℝ] X | x - U x ∈ Rng} := by
      intro U hU V hV a b ha hb hab
      simp only [Set.mem_ofPred_eq, add_apply, smul_apply] at hU hV ⊢
      have hdecomp : x - (a • U x + b • V x) = a • (x - U x) + b • (x - V x) := by
        calc x - (a • U x + b • V x) = (a + b) • x - (a • U x + b • V x) := by rw [hab, one_smul]
          _ = a • (x - U x) + b • (x - V x) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hdecomp]; exact Rng.add_mem (Rng.smul_mem a hU) (Rng.smul_mem b hV)
    exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact hsub_mem_Rng k) hconv hS
  have hxP_cl : x - P x ∈ closure (Rng : Set X) := by
    have himg : (fun y : X ↦ x - y) '' {y : X | ∃ S ∈ 𝒮, S x = y} ⊆ (Rng : Set X) := by
      rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩; exact horb_sub_Rng S hS
    exact closure_mono himg (image_closure_subset_closure_image (continuous_const.sub continuous_id)
      ⟨P x, eberleinProj_apply_mem_closure_orbit 𝒮 h𝒮 horb' x, rfl⟩)
  have hRng_zero : ∀ z ∈ (Rng : Set X), Tendsto (fun n : ℕ ↦ A n z) Filter.atTop (𝓝 0) := by
    rintro _ ⟨u, rfl⟩; rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ ↦ ((M + 1) * ‖u‖) / (n : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hAn : A n (((1 : X →L[ℝ] X) - T).toLinearMap u) = ((n : ℝ)⁻¹) • (u - (T ^ n) u) := by
      dsimp only [A]
      simp only [smul_apply, sum_apply, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
      congr 1
      have hshift : ∑ j ∈ Finset.range n, ((T ^ j) u - (T ^ (j + 1)) u) =
          ∑ j ∈ Finset.range n, (T ^ j) (u - T u) := Finset.sum_congr rfl fun j _ ↦ by
        rw [_root_.map_sub, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [← hshift, Finset.sum_range_sub' (fun j : ℕ ↦ (T ^ j) u) n, pow_zero,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    rw [hAn, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl
      (((T ^ n).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hT_bdd n) (norm_nonneg u)))))
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  have hAxP_zero : Tendsto (fun n : ℕ ↦ A n (x - P x)) Filter.atTop (𝓝 0) := by
    let M₁ : ℝ := max 1 M
    have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le (le_max_left 1 M)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨z, hzR, hxz⟩ := Metric.mem_closure_iff.mp hxP_cl (ε / (2 * M₁))
      (div_pos hε (mul_pos zero_lt_two hM₁_pos))
    rw [dist_eq_norm] at hxz
    filter_upwards [(Metric.tendsto_nhds.mp (hRng_zero z hzR)) (ε / 2) (half_pos hε)] with n hn
    rw [dist_zero_right] at hn ⊢
    calc ‖A n (x - P x)‖ = ‖A n ((x - P x) - z) + A n z‖ := by rw [← _root_.map_add, sub_add_cancel]
      _ ≤ ‖A n ((x - P x) - z)‖ + ‖A n z‖ := norm_add_le _ _
      _ ≤ M₁ * ‖(x - P x) - z‖ + ‖A n z‖ := add_le_add (((A n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hA_norm n).trans (le_max_right 1 M)) (norm_nonneg _)))
          le_rfl
      _ < M₁ * (ε / (2 * M₁)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hxz hM₁_pos) hn
      _ = ε := by have := hM₁_pos.ne'; field_simp; ring
  have hlim := tendsto_const_nhds (x := P x).add hAxP_zero; rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAPx : A n (P x) = P x := by
    dsimp only [A]; simp only [smul_apply, sum_apply, hTjP, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ n (P x), smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [show ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) x = A n (P x) + A n (x - P x) by
    rw [← _root_.map_add, add_sub_cancel]; dsimp only [A]; simp only [smul_apply, sum_apply], hAPx]

end EberleinTheorem

end OperatorSemigroups

namespace TauCeti.Semigroups

open OperatorSemigroups

section ContinuousTimeEberlein

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Continuous-time `C₀`-Semigroup Mean Ergodic Corollary**: if a strongly continuous semigroup
`S` on a real Banach space `X` has uniformly norm-bounded convex hull
`convexHull ℝ (Set.range (fun t : ℝ≥0 ↦ S t))` and relatively weakly compact convex-hull orbits,
then for every `x : X` the Cesàro orbit averages `S.cesaroAverage t x` converge in norm as
`t → ∞` to the Eberlein projection `P x`. -/
theorem StronglyContinuousSemigroup.tendsto_cesaroAverage_eberleinProj
    (S : StronglyContinuousSemigroup X)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ convexHull ℝ (Set.range (fun t : ℝ≥0 ↦ S t)), ‖T‖ ≤ M)
    (horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X ''
      convexHull ℝ {y : X | ∃ t : ℝ≥0, S t x = y})))
    (x : X) :
    let 𝒮 := convexHull ℝ (Set.range (fun t : ℝ≥0 ↦ S t))
    let h𝒮 := isBoundedCommConvexOpSemigroup_semigroup_convexHull S
      hbdd.choose_spec.1 (fun t ↦ hbdd.choose_spec.2 (S t) (subset_convexHull ℝ _ ⟨t, rfl⟩))
    let horb' : ∀ z : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ T ∈ 𝒮, T z = y})) :=
      fun z ↦ by
        have hEq : {y : X | ∃ T ∈ 𝒮, T z = y} =
            convexHull ℝ {y : X | ∃ t : ℝ≥0, S t z = y} := by
          have hlin : (fun T : X →L[ℝ] X ↦ T z) '' 𝒮 =
              convexHull ℝ ((fun T : X →L[ℝ] X ↦ T z) '' Set.range (fun t : ℝ≥0 ↦ S t)) :=
            LinearMap.image_convexHull
              { toFun := fun T : X →L[ℝ] X ↦ T z
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl } _
          have h1 : (fun T : X →L[ℝ] X ↦ T z) '' 𝒮 = {y : X | ∃ T ∈ 𝒮, T z = y} := rfl
          have h2 : (fun T : X →L[ℝ] X ↦ T z) '' Set.range (fun t : ℝ≥0 ↦ S t) =
              {y : X | ∃ t : ℝ≥0, S t z = y} := by
            ext y; simp [Set.mem_image, Set.mem_range]
          rw [← h1, hlin, h2]
        rw [hEq]; exact horb z
    Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) Filter.atTop
      (𝓝 (eberleinProj 𝒮 h𝒮 horb' x)) := by
  intro 𝒮 h𝒮 horb'
  obtain ⟨M, _, h𝒮_bdd⟩ := hbdd
  let P := eberleinProj 𝒮 h𝒮 horb'
  have hb : S.HasGrowthBound 0 (max M 1) :=
    S.hasGrowthBound_of_bound (le_max_right M 1) fun t _ ↦ by
    rw [zero_mul, Real.exp_zero, mul_one, S.realOperator_def]
    exact (h𝒮_bdd (S t.toNNReal) (subset_convexHull ℝ _ ⟨t.toNNReal, rfl⟩)).trans (le_max_left M 1)
  have hP_fix : P x ∈ S.fixedSubmodule := StronglyContinuousSemigroup.mem_fixedSubmodule_iff.mpr
    fun t ↦ apply_eberleinProj_eq_self 𝒮 h𝒮 horb' (subset_convexHull ℝ _ ⟨t, rfl⟩) x
  let ClRng : Submodule ℝ X := (PaperLib.LinearPMap.range S.generator).topologicalClosure
  have horb_sub_ClRng : ∀ T ∈ 𝒮, x - T x ∈ ClRng := fun T hT ↦ by
    have hconv : Convex ℝ {U : X →L[ℝ] X | x - U x ∈ ClRng} := by
      intro U hU V hV a b ha hb hab
      simp only [Set.mem_ofPred_eq, add_apply, smul_apply] at hU hV ⊢
      have hdecomp : x - (a • U x + b • V x) = a • (x - U x) + b • (x - V x) := by
        calc x - (a • U x + b • V x) = (a + b) • x - (a • U x + b • V x) := by rw [hab, one_smul]
          _ = a • (x - U x) + b • (x - V x) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hdecomp]; exact ClRng.add_mem (ClRng.smul_mem a hU) (ClRng.smul_mem b hV)
    refine convexHull_min ?_ hconv hT
    rintro _ ⟨t, rfl⟩; have hmem := S.sub_realOperator_mem_range_generator (t : ℝ) x
    rw [S.realOperator_coe] at hmem; exact Submodule.le_topologicalClosure _ hmem
  have hP_cl : x - P x ∈ ClRng := by
    have himg : (fun y : X ↦ x - y) '' {y : X | ∃ T ∈ 𝒮, T x = y} ⊆ (ClRng : Set X) := by
      rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩; exact horb_sub_ClRng T hT
    have hcl_mem : x - P x ∈ closure (ClRng : Set X) :=
      closure_mono himg (image_closure_subset_closure_image (continuous_const.sub continuous_id)
        ⟨P x, eberleinProj_apply_mem_closure_orbit 𝒮 h𝒮 horb' x, rfl⟩)
    rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]; exact hcl_mem
  exact (S.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem hb).mpr ⟨hP_fix, hP_cl⟩

end ContinuousTimeEberlein

end TauCeti.Semigroups

namespace OperatorSemigroups

section Witnesses

/-- Positive non-vacuity witness on `ℝ`: the singleton semigroup `{ContinuousLinearMap.id ℝ ℝ}` is a
bounded commutative convex operator semigroup with compact orbits whose Eberlein projection is the
identity operator. -/
theorem exists_eberleinProj_id_real :
    ∃ (𝒮 : Set (ℝ →L[ℝ] ℝ)) (h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮)
      (horb : ∀ x : ℝ, IsCompact (closure (toWeakSpace ℝ ℝ '' {y : ℝ | ∃ S ∈ 𝒮, S x = y}))),
      eberleinProj 𝒮 h𝒮 horb = ContinuousLinearMap.id ℝ ℝ := by
  let 𝒮 : Set (ℝ →L[ℝ] ℝ) := {ContinuousLinearMap.id ℝ ℝ}
  have h𝒮 : IsBoundedCommConvexOpSemigroup 𝒮 :=
    ⟨⟨_, rfl⟩, convex_singleton _, by rintro _ rfl _ rfl; exact ContinuousLinearMap.id_comp _,
      by rintro _ rfl _ rfl; rfl, 1, zero_le_one,
      by rintro _ rfl; exact ContinuousLinearMap.norm_id_le⟩
  have horb : ∀ x : ℝ, IsCompact (closure (toWeakSpace ℝ ℝ '' {y : ℝ | ∃ S ∈ 𝒮, S x = y})) :=
    fun x ↦ by
      rw [show {y : ℝ | ∃ S ∈ 𝒮, S x = y} = {x} by ext y; simp [𝒮, eq_comm],
        Set.image_singleton, closure_singleton]; exact isCompact_singleton
  exact ⟨𝒮, h𝒮, horb, ContinuousLinearMap.ext fun x ↦
    eberleinProj_apply_of_forall_eq_self 𝒮 h𝒮 horb (by rintro _ rfl; rfl)⟩

private def lpOneRightShiftFun (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) : ℝ :=
  Nat.casesOn n 0 (fun k ↦ x k)

private lemma lpOneRightShift_mem (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Memℓp (lpOneRightShiftFun x) 1 := by
  rw [memℓp_gen_iff (by norm_num), ← summable_nat_add_iff 1]
  simpa only [lpOneRightShiftFun, ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp x).summable (p := 1) (by norm_num)

private lemma norm_lpOneRightShift_mk (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖(⟨lpOneRightShiftFun x, lpOneRightShift_mem x⟩ : lp (fun _ : ℕ ↦ ℝ) 1)‖ = ‖x‖ := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have hy_sum : Summable (fun i : ℕ ↦ ‖lpOneRightShiftFun x i‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (lpOneRightShift_mem x).summable hp
  have h1 : ‖(⟨lpOneRightShiftFun x, lpOneRightShift_mem x⟩ : lp (fun _ : ℕ ↦ ℝ) 1)‖ =
      ∑' i : ℕ, ‖lpOneRightShiftFun x i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, lp.coe_mk] using
      lp.norm_rpow_eq_tsum hp (⟨lpOneRightShiftFun x, lpOneRightShift_mem x⟩ : lp (fun _ : ℕ ↦ ℝ) 1)
  have h2 : ‖x‖ = ∑' i : ℕ, ‖x i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.norm_rpow_eq_tsum hp x
  rw [h1, h2, hy_sum.tsum_eq_zero_add]; simp [lpOneRightShiftFun]

private def lpOneRightShift : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨lpOneRightShiftFun x, lpOneRightShift_mem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        rcases n with _ | n <;> simp [lpOneRightShiftFun])
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        rcases n with _ | n <;> simp [lpOneRightShiftFun]) }
    1 (fun x ↦ by rw [one_mul]; exact (norm_lpOneRightShift_mk x).le)

private lemma lpOneRightShift_pow_single_zero (k : ℕ) :
    (lpOneRightShift ^ k) (lp.single (1 : ℝ≥0∞) (0 : ℕ) (1 : ℝ)) =
      lp.single (1 : ℝ≥0∞) k (1 : ℝ) := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
    refine lp.ext (funext fun n ↦ ?_)
    rcases n with _ | n <;>
      simp [lpOneRightShift, lpOneRightShiftFun, lp.single_apply, Pi.single_apply]

private def lpOneSumFunctional : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n : ℕ, x n
      map_add' := fun x y ↦ (lp.memℓp x).summable_of_one.tsum_add (lp.memℓp y).summable_of_one
      map_smul' := fun c x ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
    1 (fun x ↦ by
      rw [one_mul]; have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
      have h1 : ‖x‖ = ∑' i : ℕ, ‖x i‖ := by
        simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.norm_rpow_eq_tsum hp x
      rw [h1]; exact norm_tsum_le_tsum_norm (lp.memℓp x).summable_of_one.norm)

/-- Negative witness showing necessity of relative weak compactness in Eberlein's theorem: for the
right shift `R` on `ℓ¹(ℕ)`, `R` is a linear isometry (`‖R ^ k‖ ≤ 1`), yet for `e₀ = δ₀`, the
convex-hull orbit is not relatively weakly compact and the Cesàro averages
`((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (R ^ j) e₀` do not converge in norm. -/
theorem exists_rightShift_lpOne_not_relWeakCompact_and_not_tendsto :
    ∃ (R : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)
      (e₀ : lp (fun _ : ℕ ↦ ℝ) 1),
      (∀ k : ℕ, ‖R ^ k‖ ≤ 1) ∧
      ¬ IsCompact (closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ''
        convexHull ℝ {y | ∃ k : ℕ, (R ^ k) e₀ = y})) ∧
      ¬ ∃ p, Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (R ^ j) e₀)
        Filter.atTop (𝓝 p) := by
  let E₁ := lp (fun _ : ℕ ↦ ℝ) 1
  let e₀ : E₁ := lp.single (1 : ℝ≥0∞) (0 : ℕ) (1 : ℝ)
  have hR_norm : ‖lpOneRightShift‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ by rw [one_mul]; exact (norm_lpOneRightShift_mk x).le
  have hR_pow : ∀ k : ℕ, ‖lpOneRightShift ^ k‖ ≤ 1 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id_le]
    · exact (norm_pow_le' lpOneRightShift hk).trans (pow_le_one₀ (norm_nonneg _) hR_norm)
  let c : ℕ → E₁ := fun n ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (lpOneRightShift ^ j) e₀
  have hc_apply : ∀ n i : ℕ, c n i = if i < n then (n : ℝ)⁻¹ else 0 := fun n i ↦ by
    have h1 : c n i = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ((lpOneRightShift ^ j) e₀) i := by
      dsimp only [c]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum,
        Finset.sum_apply]
    rw [h1]; split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · dsimp only [e₀]; simp [lpOneRightShift_pow_single_zero, lp.single_apply]
      · intro j _ hji; dsimp only [e₀]; simp [lpOneRightShift_pow_single_zero, lp.single_apply, hji]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    · rw [Finset.sum_eq_zero, mul_zero]; intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_range.mp hj)
      dsimp only [e₀]; simp [lpOneRightShift_pow_single_zero, lp.single_apply, hji]
  have hc_sum : ∀ n : ℕ, 1 ≤ n → lpOneSumFunctional (c n) = 1 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    change ∑' i : ℕ, c n i = 1
    rw [tsum_eq_sum (s := Finset.range n) fun i hi ↦ by
      rw [hc_apply, ite_eq_right (fun h ↦ hi (Finset.mem_range.mpr h))]]
    have hsum : ∑ i ∈ Finset.range n, c n i = ∑ _i ∈ Finset.range n, (n : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hc_apply, ite_eq_left (Finset.mem_range.mp hi)]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hc_coord_zero : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ c n i) Filter.atTop (𝓝 0) := fun i ↦
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' (by
      filter_upwards [Filter.eventually_gt_atTop i] with n hn
      dsimp only [Function.comp_def]; rw [hc_apply, ite_eq_left hn])
  have hnot_compact : ¬ IsCompact (closure (toWeakSpace ℝ E₁ ''
      convexHull ℝ {y | ∃ k : ℕ, (lpOneRightShift ^ k) e₀ = y})) := by
    intro hcomp
    let K : Set E₁ := convexHull ℝ {y | ∃ k : ℕ, (lpOneRightShift ^ k) e₀ = y}
    have hc_mem : ∀ n : ℕ, c (n + 1) ∈ K := fun n ↦ by
      have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [show c (n + 1) =
        ∑ j ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹) • ((lpOneRightShift ^ j) e₀) by
        simp only [c, Finset.smul_sum]]
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_
        (fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
    have hF_le : Filter.map (fun n : ℕ ↦ toWeakSpace ℝ E₁ (c (n + 1))) Filter.atTop ≤
        𝓟 (closure (toWeakSpace ℝ E₁ '' K)) :=
      Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun (n : ℕ) ↦
        subset_closure (Set.mem_image_of_mem (toWeakSpace ℝ E₁) (hc_mem n)))
    obtain ⟨w, _, hcl⟩ := hcomp.exists_clusterPt hF_le
    let p : E₁ := (toWeakSpace ℝ E₁).symm w
    have hp_eq : toWeakSpace ℝ E₁ p = w := LinearEquiv.apply_symm_apply _ w
    have hp_zero : p = 0 := by
      refine lp.ext (funext fun i ↦ ?_)
      let evi : StrongDual ℝ E₁ := LinearMap.mkContinuous
        { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x i)
      have hevi_cont : Continuous (fun z : WeakSpace ℝ E₁ ↦ evi ((toWeakSpace ℝ E₁).symm z)) :=
        LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E₁) evi
      have hcl_i : ClusterPt (p i) (Filter.map (fun n : ℕ ↦ c (n + 1) i) Filter.atTop) := by
        have hmap := (hp_eq ▸ hcl).map (hevi_cont.continuousAt (x := toWeakSpace ℝ E₁ p))
          Filter.tendsto_map
        change ClusterPt (evi p) (Filter.map (fun n : ℕ ↦ evi (c (n + 1))) Filter.atTop)
        simpa only [Filter.map_map, Function.comp_def, LinearEquiv.symm_apply_apply] using hmap
      exact eq_of_nhds_neBot (hcl_i.mono ((hc_coord_zero i).comp (tendsto_add_atTop_nat 1)))
    have hphi_cont : Continuous (fun z : WeakSpace ℝ E₁ ↦
        lpOneSumFunctional ((toWeakSpace ℝ E₁).symm z)) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E₁) lpOneSumFunctional
    have hcl_sum : ClusterPt (lpOneSumFunctional p)
        (Filter.map (fun n : ℕ ↦ lpOneSumFunctional (c (n + 1))) Filter.atTop) := by
      have hmap := (hp_eq ▸ hcl).map (hphi_cont.continuousAt (x := toWeakSpace ℝ E₁ p))
        Filter.tendsto_map
      simpa only [Filter.map_map, Function.comp_def, LinearEquiv.symm_apply_apply] using hmap
    have h01 : lpOneSumFunctional p = 1 := eq_of_nhds_neBot (hcl_sum.mono
      (tendsto_const_nhds.congr fun n ↦ (hc_sum (n + 1) (Nat.le_add_left 1 n)).symm))
    rw [hp_zero, _root_.map_zero] at h01; exact zero_ne_one h01
  have hnot_tendsto : ¬ ∃ p, Tendsto c Filter.atTop (𝓝 p) := by
    rintro ⟨p, hp⟩
    have hp_zero : p = 0 := lp.ext (funext fun i ↦ tendsto_nhds_unique
      (((lp.lipschitzWith_one_eval (1 : ℝ≥0∞) i).continuous.tendsto p).comp hp) (hc_coord_zero i))
    rw [hp_zero] at hp
    have hsum_lim : Tendsto (fun n : ℕ ↦ lpOneSumFunctional (c n)) Filter.atTop (𝓝 0) := by
      have hcomp := (lpOneSumFunctional.continuous.tendsto 0).comp hp
      dsimp only [Function.comp_def] at hcomp; simpa only [_root_.map_zero] using hcomp
    have hsum_one : Tendsto (fun n : ℕ ↦ lpOneSumFunctional (c n)) Filter.atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hc_sum n hn).symm)
    exact zero_ne_one (tendsto_nhds_unique hsum_lim hsum_one)
  exact ⟨lpOneRightShift, e₀, hR_pow, hnot_compact, hnot_tendsto⟩

end Witnesses

end OperatorSemigroups

end
