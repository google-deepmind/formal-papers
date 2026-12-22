module

public import PaperLib.Topology.Hyperspace.Fuzzy.SupMetric
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.VietorisTopology

import Mathlib.Algebra.BigOperators.Fin

/-!
# Skorokhod Metric on Normal Fuzzy Sets

This module equips `FuzzySet.NormalFuzzySet X` on a metric space $X$ with the Skorokhod metric
$d_0(u, v) = \inf_{\xi} \max(\sup_\alpha |\xi(\alpha) - \alpha|, d_\infty(u, \xi \circ v))$ over
order-preserving homeomorphisms $\xi : [0, 1] \to [0, 1]$, packaged via the wrapper space
`FuzzySet.FuzzySkorokhodSpace X`, together with piecewise-linear interpolation on $[0, 1]$,
isometric embedding of `TopologicalSpace.NonemptyCompacts X`, continuity of Zadeh's extension and
its singleton converse, separability of `FuzzySkorokhodSpace X` when $X$ is separable, and
concrete `[Nontrivial]` witnesses on $\mathbb{R}$.

## Main declarations

- `FuzzySet.orderIsoContinuous`, `FuzzySet.orderIsoToHomeomorph`: continuity of order
  automorphisms of `unitInterval` and equivalence with
  `{ξ : unitInterval ≃ₜ unitInterval // StrictMono ξ}`.
- `FuzzySet.NormalFuzzySet.compIso`: post-composition of a normal fuzzy set by
  `ξ : unitInterval ≃o unitInterval`, with `compIso_def`, `compIso_apply`, `levelCut_compIso`,
  `levelCompact_compIso`, `compIso_refl`, `compIso_trans`, `compIso_ofCompact`, `compIso_zadehMap`,
  and `supDist_compIso`.
- `FuzzySet.timeIsoDist`, `FuzzySet.skorokhodCost`, `FuzzySet.skorokhodDist`: uniform deviation of
  order isomorphisms, Skorokhod transport cost, and Skorokhod metric $d_0$ on `NormalFuzzySet X`,
  with `skorokhodDist_eq_sInf`, `skorokhodDist_eq_sInf_homeomorph`, `skorokhodDist_le_supDist`,
  `skorokhodDist_ofCompact_right`, `skorokhodDist_ofCompact_left`,
  `dist_levelCompact_one_le_skorokhodDist`, and metric axioms.
- `FuzzySet.FuzzySkorokhodSpace`: wrapper type over `NormalFuzzySet X` with `MetricSpace`,
  `ofCompact`, `isometry_ofCompact`, `zadehMap`, `continuous_supToSkorokhod`,
  `continuous_zadehMap`, `continuous_of_continuous_ofCompact_singleton`, and `instSeparableSpace`.
- `FuzzySet.pwLinearOrderIso`, `FuzzySet.pwLinearOrderIso_apply_node`,
  `FuzzySet.pwLinearOrderIso_sub_bds`, `FuzzySet.timeIsoDist_pwLinearOrderIso_le`: piecewise-linear
  order-isomorphism interpolation on `unitInterval`.
- `FuzzySet.exists_nontrivial_skorokhodDist_lt_supDist`,
  `FuzzySet.exists_nontrivial_continuous_zadehMap_fuzzySkorokhodSpace`: `[Nontrivial]` witnesses on
  $\mathbb{R}$.

## References

* Illych Alvarez, Antoni López-Martínez, Alfred Peris, *Recurrence in collective dynamics: From
  the hyperspace to fuzzy dynamical systems*, arXiv:2406.15826 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Topology TopologicalSpace Filter Metric

open scoped Topology unitInterval

namespace FuzzySet

/-! ### Part 1: Order Automorphisms of `unitInterval` and Composition -/

@[simp]
private lemma orderIso_map_zero (ξ : unitInterval ≃o unitInterval) : ξ 0 = 0 :=
  le_antisymm (by simpa using ξ.le_iff_le.mpr (unitInterval.nonneg' (t := ξ.symm 0)))
    unitInterval.nonneg'

@[simp]
private lemma orderIso_map_one (ξ : unitInterval ≃o unitInterval) : ξ 1 = 1 :=
  le_antisymm unitInterval.le_one'
    (by simpa using ξ.le_iff_le.mpr (unitInterval.le_one' (t := ξ.symm 1)))

private lemma orderIso_pos_iff (ξ : unitInterval ≃o unitInterval) {α : unitInterval} :
    0 < ξ α ↔ 0 < α := by
  conv_lhs => rw [← orderIso_map_zero ξ]
  exact ξ.lt_iff_lt

private lemma orderIso_eq_one_iff (ξ : unitInterval ≃o unitInterval) {α : unitInterval} :
    ξ α = 1 ↔ α = 1 := by
  conv_lhs => rw [← orderIso_map_one ξ]
  exact ξ.apply_eq_iff_eq

/-- Every order automorphism of `unitInterval` is continuous. -/
theorem orderIsoContinuous (ξ : unitInterval ≃o unitInterval) : Continuous ξ := by
  refine continuous_def.mpr fun s hs ↦ ?_
  have hval : Continuous (fun α : unitInterval ↦ (ξ α : ℝ)) := by
    refine OrderTopology.continuous_iff.mpr fun a ↦ ⟨?_, ?_⟩
    · by_cases ha0 : a < 0
      · have h_eq : (fun α ↦ (ξ α : ℝ)) ⁻¹' Ioi a = univ :=
          eq_univ_of_forall fun α ↦ ha0.trans_le (unitInterval.nonneg (ξ α))
        rw [h_eq]; exact isOpen_univ
      · by_cases ha1 : 1 ≤ a
        · have h_eq : (fun α ↦ (ξ α : ℝ)) ⁻¹' Ioi a = ∅ :=
            eq_empty_of_forall_notMem fun α hα ↦
              not_lt_of_ge (le_trans (unitInterval.le_one (ξ α)) ha1) hα
          rw [h_eq]; exact isOpen_empty
        · let y : unitInterval := ⟨a, not_lt.mp ha0, (not_le.mp ha1).le⟩
          have h_eq : (fun α ↦ (ξ α : ℝ)) ⁻¹' Ioi a =
              Subtype.val ⁻¹' Ioi (ξ.symm y : ℝ) := by
            ext α
            simp only [mem_preimage, mem_Ioi, Subtype.coe_lt_coe]
            change y < ξ α ↔ ξ.symm y < α
            exact ξ.symm_apply_lt.symm
          rw [h_eq]; exact isOpen_Ioi.preimage continuous_subtypeVal
    · by_cases ha1 : 1 < a
      · have h_eq : (fun α ↦ (ξ α : ℝ)) ⁻¹' Iio a = univ :=
          eq_univ_of_forall fun α ↦ (unitInterval.le_one (ξ α)).trans_lt ha1
        rw [h_eq]; exact isOpen_univ
      · by_cases ha0 : a ≤ 0
        · have h_eq : (fun α ↦ (ξ α : ℝ)) ⁻¹' Iio a = ∅ :=
            eq_empty_of_forall_notMem fun α hα ↦
              not_lt_of_ge (ha0.trans (unitInterval.nonneg (ξ α))) hα
          rw [h_eq]; exact isOpen_empty
        · let y : unitInterval := ⟨a, (not_le.mp ha0).le, not_lt.mp ha1⟩
          have h_eq : (fun α ↦ (ξ α : ℝ)) ⁻¹' Iio a =
              Subtype.val ⁻¹' Iio (ξ.symm y : ℝ) := by
            ext α
            simp only [mem_preimage, mem_Iio, Subtype.coe_lt_coe]
            change ξ α < y ↔ α < ξ.symm y
            exact ξ.lt_symm_apply.symm
          rw [h_eq]; exact isOpen_Iio.preimage continuous_subtypeVal
  exact continuous_def.mp (hval.subtype_mk _) s hs

/-- Equivalence between order automorphisms `unitInterval ≃o unitInterval` and strictly increasing
self-homeomorphisms `{ξ : unitInterval ≃ₜ unitInterval // StrictMono ξ}`. -/
def orderIsoToHomeomorph :
    (unitInterval ≃o unitInterval) ≃ {ξ : unitInterval ≃ₜ unitInterval // StrictMono ξ} where
  toFun ξ :=
    ⟨{ toFun := ξ
       invFun := ξ.symm
       left_inv := ξ.left_inv
       right_inv := ξ.right_inv
       continuous_toFun := orderIsoContinuous ξ
       continuous_invFun := orderIsoContinuous ξ.symm },
     ξ.strictMono⟩
  invFun η :=
    { toFun := η.val
      invFun := η.val.symm
      left_inv := η.val.left_inv
      right_inv := η.val.right_inv
      map_rel_iff' := η.property.le_iff_le }
  left_inv _ := OrderIso.ext rfl
  right_inv _ := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)

/-- Forward evaluation of `orderIsoToHomeomorph`. -/
@[simp, grind =] lemma orderIsoToHomeomorph_apply (ξ : unitInterval ≃o unitInterval)
    (α : unitInterval) : (orderIsoToHomeomorph ξ).val α = ξ α := rfl

/-- Inverse evaluation of `orderIsoToHomeomorph`. -/
@[simp, grind =] lemma orderIsoToHomeomorph_symm_apply
    (ξ : {ξ : unitInterval ≃ₜ unitInterval // StrictMono ξ}) (α : unitInterval) :
    (orderIsoToHomeomorph.symm ξ) α = ξ.val α := rfl

namespace NormalFuzzySet

section CompIso
variable {X : Type*} [TopologicalSpace X]

/-- Post-composition $\xi \circ u$ of a normal fuzzy set `u : NormalFuzzySet X` by an order
automorphism `ξ : unitInterval ≃o unitInterval`. -/
def compIso (ξ : unitInterval ≃o unitInterval) (u : NormalFuzzySet X) : NormalFuzzySet X where
  toFun x := ξ (u x)
  upperSemicontinuous' := by
    refine upperSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_
    have h_pre : (fun x ↦ ξ (u x)) ⁻¹' Ici α = u ⁻¹' Ici (ξ.symm α) := by
      ext x; simp only [mem_preimage, mem_Ici, OrderIso.symm_apply_le]
    rw [h_pre]; exact u.upperSemicontinuous.isClosed_preimage (ξ.symm α)
  isCompact_zeroCut' := by
    have h_eq : {x : X | 0 < ξ (u x)} = {x : X | 0 < u x} := by
      ext x; simp only [mem_ofPred_eq, orderIso_pos_iff]
    rw [h_eq]; exact u.isCompact_zeroCut
  nonempty_oneCut' := by
    have h_eq : {x : X | ξ (u x) = 1} = {x : X | u x = 1} := by
      ext x; simp only [mem_ofPred_eq, orderIso_eq_one_iff]
    rw [h_eq]; exact u.nonempty_oneCut

/-- Definitional unfolding of `NormalFuzzySet.compIso`. -/
lemma compIso_def (ξ : unitInterval ≃o unitInterval) (u : NormalFuzzySet X) :
    (u.compIso ξ : X → unitInterval) = fun x ↦ ξ (u x) := rfl

/-- Pointwise evaluation of `NormalFuzzySet.compIso`. -/
@[simp, grind =] lemma compIso_apply (ξ : unitInterval ≃o unitInterval) (u : NormalFuzzySet X)
    (x : X) : u.compIso ξ x = ξ (u x) := rfl

/-- Level cuts of `u.compIso ξ` satisfy `(u.compIso ξ).levelCut α = u.levelCut (ξ.symm α)` for
every `α : unitInterval`, including `α = 0`. -/
@[simp, grind =] theorem levelCut_compIso (ξ : unitInterval ≃o unitInterval) (u : NormalFuzzySet X)
    (α : unitInterval) : (u.compIso ξ).levelCut α = u.levelCut (ξ.symm α) := by
  by_cases hα : α = 0
  · subst hα
    rw [levelCut_zero, orderIso_map_zero, levelCut_zero, zeroCut_def, zeroCut_def]
    congr 1; ext x; simp only [mem_ofPred_eq, compIso_apply, orderIso_pos_iff]
  · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
    have hsymm : 0 < ξ.symm α := (orderIso_pos_iff ξ.symm).mpr hαpos
    rw [levelCut_of_pos _ hαpos, levelCut_of_pos _ hsymm]
    ext x; simp only [mem_ofPred_eq, compIso_apply, OrderIso.symm_apply_le]

/-- Compact level cuts of `u.compIso ξ` satisfy
`(u.compIso ξ).levelCompact α = u.levelCompact (ξ.symm α)`. -/
@[simp, grind =] theorem levelCompact_compIso (ξ : unitInterval ≃o unitInterval)
    (u : NormalFuzzySet X) (α : unitInterval) :
    (u.compIso ξ).levelCompact α = u.levelCompact (ξ.symm α) :=
  TopologicalSpace.NonemptyCompacts.ext (levelCut_compIso ξ u α)

/-- Identity order automorphism acts trivially via `compIso`. -/
@[simp, grind =] theorem compIso_refl (u : NormalFuzzySet X) :
    u.compIso (OrderIso.refl unitInterval) = u :=
  ext fun _ ↦ rfl

/-- Composition law for `compIso`: `(u.compIso ξ₁).compIso ξ₂ = u.compIso (ξ₁.trans ξ₂)`. -/
theorem compIso_trans (ξ₁ ξ₂ : unitInterval ≃o unitInterval) (u : NormalFuzzySet X) :
    (u.compIso ξ₁).compIso ξ₂ = u.compIso (ξ₁.trans ξ₂) :=
  ext fun _ ↦ rfl

/-- Post-composition by any `ξ : unitInterval ≃o unitInterval` fixes characteristic sets
`ofCompact K`. -/
@[simp, grind =] theorem compIso_ofCompact [T2Space X] (ξ : unitInterval ≃o unitInterval)
    (K : TopologicalSpace.NonemptyCompacts X) : (ofCompact K).compIso ξ = ofCompact K :=
  ext_levelCut_iff.mpr fun α _ ↦ by simp

/-- Post-composition `compIso` commutes with Zadeh's extension `zadehMap`. -/
theorem compIso_zadehMap [T2Space X] (ξ : unitInterval ≃o unitInterval) (f : X → X)
    (hf : Continuous f) (u : NormalFuzzySet X) :
    (u.zadehMap f hf).compIso ξ = (u.compIso ξ).zadehMap f hf :=
  ext_levelCut_iff.mpr fun α _ ↦ by simp

end CompIso

end NormalFuzzySet

/-- Invariance of `supDist` under simultaneous post-composition by
`ξ : unitInterval ≃o unitInterval`. -/
theorem supDist_compIso {X : Type*} [MetricSpace X] (ξ : unitInterval ≃o unitInterval)
    (u v : NormalFuzzySet X) : supDist (u.compIso ξ) (v.compIso ξ) = supDist u v := by
  simp only [supDist_def, NormalFuzzySet.levelCompact_compIso]
  congr 1
  exact ξ.symm.surjective.range_comp (fun α ↦ dist (u.levelCompact α) (v.levelCompact α))

private lemma supDist_compIso_left {X : Type*} [MetricSpace X] (ξ : unitInterval ≃o unitInterval)
    (u v : NormalFuzzySet X) : supDist (u.compIso ξ) v = supDist u (v.compIso ξ.symm) := by
  calc supDist (u.compIso ξ) v = supDist ((u.compIso ξ).compIso ξ.symm) (v.compIso ξ.symm) :=
        (supDist_compIso ξ.symm (u.compIso ξ) v).symm
    _ = supDist u (v.compIso ξ.symm) := by
        rw [NormalFuzzySet.compIso_trans, OrderIso.self_trans_symm, NormalFuzzySet.compIso_refl]

/-! ### Part 2: Skorokhod Distance on `NormalFuzzySet X` -/

/-- Uniform deviation $\sup_{\alpha \in [0, 1]} |\xi(\alpha) - \alpha|$ of an order automorphism
`ξ : unitInterval ≃o unitInterval`. -/
noncomputable def timeIsoDist (ξ : unitInterval ≃o unitInterval) : ℝ :=
  ⨆ α : unitInterval, |(ξ α : ℝ) - (α : ℝ)|

/-- Definitional unfolding of `timeIsoDist`. -/
lemma timeIsoDist_def (ξ : unitInterval ≃o unitInterval) :
    timeIsoDist ξ = ⨆ α : unitInterval, |(ξ α : ℝ) - (α : ℝ)| := rfl

private lemma bddAbove_range_timeIsoDist (ξ : unitInterval ≃o unitInterval) :
    BddAbove (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨α, rfl⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [unitInterval.le_one (ξ α), unitInterval.nonneg α]
  · linarith [unitInterval.nonneg (ξ α), unitInterval.le_one α]

/-- `timeIsoDist ξ` is nonnegative. -/
lemma timeIsoDist_nonneg (ξ : unitInterval ≃o unitInterval) : 0 ≤ timeIsoDist ξ :=
  le_ciSup_of_le (bddAbove_range_timeIsoDist ξ) 0 (abs_nonneg _)

/-- The identity order automorphism has zero uniform deviation. -/
@[simp] lemma timeIsoDist_refl : timeIsoDist (OrderIso.refl unitInterval) = 0 :=
  le_antisymm (ciSup_le fun α ↦ by simp) (timeIsoDist_nonneg _)

/-- Pointwise bound `|(ξ α : ℝ) - (α : ℝ)| ≤ timeIsoDist ξ`. -/
lemma abs_sub_le_timeIsoDist (ξ : unitInterval ≃o unitInterval) (α : unitInterval) :
    |(ξ α : ℝ) - (α : ℝ)| ≤ timeIsoDist ξ :=
  le_ciSup (bddAbove_range_timeIsoDist ξ) α

/-- Upper bound criterion for `timeIsoDist`. -/
lemma timeIsoDist_le {ξ : unitInterval ≃o unitInterval} {r : ℝ}
    (h : ∀ α : unitInterval, |(ξ α : ℝ) - (α : ℝ)| ≤ r) : timeIsoDist ξ ≤ r :=
  ciSup_le h

/-- Inverse symmetry of `timeIsoDist`. -/
@[simp] lemma timeIsoDist_symm (ξ : unitInterval ≃o unitInterval) :
    timeIsoDist ξ.symm = timeIsoDist ξ := by
  refine le_antisymm (timeIsoDist_le fun α ↦ ?_) (timeIsoDist_le fun α ↦ ?_)
  · have h := abs_sub_le_timeIsoDist ξ (ξ.symm α)
    rwa [ξ.apply_symm_apply, abs_sub_comm] at h
  · have h := abs_sub_le_timeIsoDist ξ.symm (ξ α)
    rwa [ξ.symm_apply_apply, abs_sub_comm] at h

/-- Subadditivity of `timeIsoDist` under composition. -/
lemma timeIsoDist_trans_le (ξ₁ ξ₂ : unitInterval ≃o unitInterval) :
    timeIsoDist (ξ₁.trans ξ₂) ≤ timeIsoDist ξ₁ + timeIsoDist ξ₂ :=
  timeIsoDist_le fun α ↦ calc
    |((ξ₁.trans ξ₂) α : ℝ) - (α : ℝ)|
      ≤ |(ξ₂ (ξ₁ α) : ℝ) - (ξ₁ α : ℝ)| + |(ξ₁ α : ℝ) - (α : ℝ)| := abs_sub_le _ _ _
    _ ≤ timeIsoDist ξ₂ + timeIsoDist ξ₁ :=
      add_le_add (abs_sub_le_timeIsoDist ξ₂ (ξ₁ α)) (abs_sub_le_timeIsoDist ξ₁ α)
    _ = timeIsoDist ξ₁ + timeIsoDist ξ₂ := add_comm _ _

section SkorokhodDist
variable {X : Type*} [MetricSpace X]

/-- Skorokhod transport cost `max (timeIsoDist ξ) (supDist u (v.compIso ξ))` between `u` and `v`
with respect to `ξ : unitInterval ≃o unitInterval`. -/
noncomputable def skorokhodCost (u v : NormalFuzzySet X) (ξ : unitInterval ≃o unitInterval) : ℝ :=
  max (timeIsoDist ξ) (supDist u (v.compIso ξ))

/-- Definitional unfolding of `skorokhodCost`. -/
lemma skorokhodCost_def (u v : NormalFuzzySet X) (ξ : unitInterval ≃o unitInterval) :
    skorokhodCost u v ξ = max (timeIsoDist ξ) (supDist u (v.compIso ξ)) := rfl

/-- `skorokhodCost` is nonnegative. -/
lemma skorokhodCost_nonneg (u v : NormalFuzzySet X) (ξ : unitInterval ≃o unitInterval) :
    0 ≤ skorokhodCost u v ξ :=
  le_max_of_le_left (timeIsoDist_nonneg ξ)

/-- `skorokhodCost` at the identity automorphism equals `supDist u v`. -/
lemma skorokhodCost_refl (u v : NormalFuzzySet X) :
    skorokhodCost u v (OrderIso.refl unitInterval) = supDist u v := by
  simp [skorokhodCost_def, max_eq_right (supDist_nonneg u v)]

/-- Symmetry of `skorokhodCost` under swapping `u`, `v` and inverting `ξ`. -/
lemma skorokhodCost_symm (u v : NormalFuzzySet X) (ξ : unitInterval ≃o unitInterval) :
    skorokhodCost u v ξ = skorokhodCost v u ξ.symm := by
  simp only [skorokhodCost_def, timeIsoDist_symm]
  rw [supDist_comm u (v.compIso ξ), supDist_compIso_left]

/-- Triangle inequality for `skorokhodCost` under composition of order automorphisms. -/
lemma skorokhodCost_trans_le (u v w : NormalFuzzySet X) (ξ₁ ξ₂ : unitInterval ≃o unitInterval) :
    skorokhodCost u w (ξ₂.trans ξ₁) ≤ skorokhodCost u v ξ₁ + skorokhodCost v w ξ₂ := by
  refine max_le ?_ ?_
  · calc timeIsoDist (ξ₂.trans ξ₁) ≤ timeIsoDist ξ₂ + timeIsoDist ξ₁ := timeIsoDist_trans_le ξ₂ ξ₁
      _ = timeIsoDist ξ₁ + timeIsoDist ξ₂ := add_comm _ _
      _ ≤ skorokhodCost u v ξ₁ + skorokhodCost v w ξ₂ :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc supDist u (w.compIso (ξ₂.trans ξ₁))
        = supDist u ((w.compIso ξ₂).compIso ξ₁) := by rw [NormalFuzzySet.compIso_trans]
      _ ≤ supDist u (v.compIso ξ₁) + supDist (v.compIso ξ₁) ((w.compIso ξ₂).compIso ξ₁) :=
        supDist_triangle _ _ _
      _ = supDist u (v.compIso ξ₁) + supDist v (w.compIso ξ₂) := by rw [supDist_compIso]
      _ ≤ skorokhodCost u v ξ₁ + skorokhodCost v w ξ₂ :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Skorokhod metric $d_0(u, v) = \inf_{\xi} \max(\sup_\alpha |\xi(\alpha) - \alpha|,
d_\infty(u, \xi \circ v))$ on `NormalFuzzySet X`. -/
noncomputable def skorokhodDist (u v : NormalFuzzySet X) : ℝ :=
  ⨅ ξ : unitInterval ≃o unitInterval, skorokhodCost u v ξ

/-- Definitional unfolding of `skorokhodDist`. -/
lemma skorokhodDist_def (u v : NormalFuzzySet X) :
    skorokhodDist u v = ⨅ ξ : unitInterval ≃o unitInterval, skorokhodCost u v ξ := rfl

private lemma bddBelow_skorokhodCost (u v : NormalFuzzySet X) :
    BddBelow (Set.range fun ξ : unitInterval ≃o unitInterval ↦ skorokhodCost u v ξ) :=
  ⟨0, Set.forall_mem_range.mpr fun ξ ↦ skorokhodCost_nonneg u v ξ⟩

/-- Set-infimum characterization of `skorokhodDist` over `unitInterval ≃o unitInterval`. -/
theorem skorokhodDist_eq_sInf (u v : NormalFuzzySet X) :
    skorokhodDist u v = sInf {ε : ℝ | ∃ ξ : unitInterval ≃o unitInterval,
      (∀ α : unitInterval, |(ξ α : ℝ) - (α : ℝ)| ≤ ε) ∧ supDist u (v.compIso ξ) ≤ ε} := by
  let S : Set ℝ := {ε : ℝ | ∃ ξ : unitInterval ≃o unitInterval,
    (∀ α : unitInterval, |(ξ α : ℝ) - (α : ℝ)| ≤ ε) ∧ supDist u (v.compIso ξ) ≤ ε}
  have hSne : S.Nonempty :=
    ⟨skorokhodCost u v (OrderIso.refl _), OrderIso.refl _,
      fun α ↦ (abs_sub_le_timeIsoDist _ α).trans (le_max_left _ _), le_max_right _ _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro ε ⟨ξ, hξ_time, hξ_sup⟩
    exact (ciInf_le (bddBelow_skorokhodCost u v) ξ).trans
      (max_le (timeIsoDist_le hξ_time) hξ_sup)
  · refine le_ciInf fun ξ ↦ csInf_le ⟨0, ?_⟩ ?_
    · rintro ε ⟨_, _, hsup⟩; exact (supDist_nonneg _ _).trans hsup
    · exact ⟨ξ, fun α ↦ (abs_sub_le_timeIsoDist ξ α).trans (le_max_left _ _), le_max_right _ _⟩

/-- Set-infimum characterization of `skorokhodDist` over strictly increasing homeomorphisms
`{ξ : unitInterval ≃ₜ unitInterval // StrictMono ξ}`. -/
theorem skorokhodDist_eq_sInf_homeomorph (u v : NormalFuzzySet X) :
    skorokhodDist u v = sInf {ε : ℝ | ∃ ξ : {ξ : unitInterval ≃ₜ unitInterval // StrictMono ξ},
      (∀ α : unitInterval, |(ξ.val α : ℝ) - (α : ℝ)| ≤ ε) ∧
        supDist u (v.compIso (orderIsoToHomeomorph.symm ξ)) ≤ ε} := by
  rw [skorokhodDist_eq_sInf]
  congr 1; ext ε
  refine ⟨fun ⟨ξ, h1, h2⟩ ↦ ⟨orderIsoToHomeomorph ξ, h1, ?_⟩,
    fun ⟨ξ, h1, h2⟩ ↦ ⟨orderIsoToHomeomorph.symm ξ, h1, h2⟩⟩
  simpa using h2

/-- The Skorokhod metric is bounded above by the supremum metric. -/
lemma skorokhodDist_le_supDist (u v : NormalFuzzySet X) : skorokhodDist u v ≤ supDist u v :=
  (ciInf_le (bddBelow_skorokhodCost u v) (OrderIso.refl _)).trans_eq (skorokhodCost_refl u v)

/-- On characteristic sets `NormalFuzzySet.ofCompact K` on the right, `skorokhodDist` agrees with
`supDist`. -/
@[simp] theorem skorokhodDist_ofCompact_right (u : NormalFuzzySet X)
    (K : TopologicalSpace.NonemptyCompacts X) :
    skorokhodDist u (NormalFuzzySet.ofCompact K) = supDist u (NormalFuzzySet.ofCompact K) :=
  le_antisymm (skorokhodDist_le_supDist _ _) <|
    le_ciInf fun ξ ↦ by
      rw [skorokhodCost_def, NormalFuzzySet.compIso_ofCompact]
      exact le_max_right _ _

/-- `skorokhodDist` is nonnegative. -/
lemma skorokhodDist_nonneg (u v : NormalFuzzySet X) : 0 ≤ skorokhodDist u v :=
  le_ciInf fun ξ ↦ skorokhodCost_nonneg u v ξ

/-- The Skorokhod distance from `u` to itself vanishes. -/
@[simp] lemma skorokhodDist_self (u : NormalFuzzySet X) : skorokhodDist u u = 0 :=
  le_antisymm ((skorokhodDist_le_supDist u u).trans_eq (supDist_self u)) (skorokhodDist_nonneg u u)

/-- Symmetry of `skorokhodDist`. -/
lemma skorokhodDist_comm (u v : NormalFuzzySet X) : skorokhodDist u v = skorokhodDist v u := by
  simp only [skorokhodDist_def]
  have h_eq : (fun ξ ↦ skorokhodCost u v ξ) = fun ξ ↦ skorokhodCost v u ξ.symm :=
    funext (skorokhodCost_symm u v)
  rw [h_eq]
  exact Equiv.iInf_congr ⟨OrderIso.symm, OrderIso.symm, OrderIso.symm_symm, OrderIso.symm_symm⟩
    fun _ ↦ rfl

/-- On characteristic sets `NormalFuzzySet.ofCompact K` on the left, `skorokhodDist` agrees with
`supDist`. -/
@[simp] theorem skorokhodDist_ofCompact_left (K : TopologicalSpace.NonemptyCompacts X)
    (v : NormalFuzzySet X) :
    skorokhodDist (NormalFuzzySet.ofCompact K) v = supDist (NormalFuzzySet.ofCompact K) v := by
  rw [skorokhodDist_comm, skorokhodDist_ofCompact_right, supDist_comm]

/-- The Hausdorff distance between $1$-cores is bounded above by `skorokhodDist`. -/
theorem dist_levelCompact_one_le_skorokhodDist (u v : NormalFuzzySet X) :
    dist (u.levelCompact 1) (v.levelCompact 1) ≤ skorokhodDist u v := by
  refine le_ciInf fun ξ ↦ ?_
  have h1 : (v.compIso ξ).levelCompact 1 = v.levelCompact 1 := by
    rw [NormalFuzzySet.levelCompact_compIso, orderIso_map_one]
  exact (h1 ▸ dist_levelCompact_le_supDist u (v.compIso ξ) 1).trans (le_max_right _ _)

/-- Triangle inequality for `skorokhodDist`. -/
lemma skorokhodDist_triangle (u v w : NormalFuzzySet X) :
    skorokhodDist u w ≤ skorokhodDist u v + skorokhodDist v w := by
  have h1 (ξ₂ : unitInterval ≃o unitInterval) :
      skorokhodDist u w - skorokhodCost v w ξ₂ ≤ skorokhodDist u v :=
    le_ciInf fun ξ₁ ↦ sub_le_iff_le_add.mpr <|
      (ciInf_le (bddBelow_skorokhodCost u w) (ξ₂.trans ξ₁)).trans
        (skorokhodCost_trans_le u v w ξ₁ ξ₂)
  have h2 : skorokhodDist u w - skorokhodDist u v ≤ skorokhodDist v w :=
    le_ciInf fun ξ₂ ↦ by linarith [h1 ξ₂]
  linarith

private lemma le_of_forall_Ioo_lt_le {α v : unitInterval} (hα : 0 < α)
    (h : ∀ β : unitInterval, 0 < β → β < α → β ≤ v) : α ≤ v := by
  by_contra! hv
  let β : unitInterval := ⟨((v : ℝ) + (α : ℝ)) / 2,
    ⟨by linarith [unitInterval.nonneg v, unitInterval.nonneg α],
      by linarith [unitInterval.le_one v, unitInterval.le_one α]⟩⟩
  have hβ0 : 0 < β := by
    rw [← unitInterval.coe_pos]; dsimp [β]
    linarith [unitInterval.nonneg v, unitInterval.coe_pos.mpr hα]
  have hβα : β < α := by
    rw [← Subtype.coe_lt_coe]; dsimp [β]; linarith [Subtype.coe_lt_coe.mpr hv]
  have hle := Subtype.coe_le_coe.mpr (h β hβ0 hβα)
  dsimp [β] at hle; linarith [Subtype.coe_lt_coe.mpr hv]

private lemma levelCut_subset_of_skorokhodDist_eq_zero {u v : NormalFuzzySet X}
    (h : skorokhodDist u v = 0) {α : unitInterval} (hα : 0 < α) :
    u.levelCut α ⊆ v.levelCut α := by
  intro x hx
  rw [NormalFuzzySet.levelCut_of_pos v hα]
  refine le_of_forall_Ioo_lt_le hα fun β hβ0 hβα ↦ ?_
  rw [← NormalFuzzySet.mem_levelCut_of_pos hβ0,
    (v.isClosed_levelCut β).mem_iff_infDist_zero (v.levelCut_nonempty β)]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  let δ : ℝ := min ((α : ℝ) - (β : ℝ)) η
  have hδ : 0 < δ := lt_min (sub_pos.mpr hβα) hη
  obtain ⟨ξ, hξ⟩ := exists_lt_of_ciInf_lt (h.symm ▸ hδ)
  have h_time : |(ξ β : ℝ) - (β : ℝ)| < (α : ℝ) - (β : ℝ) :=
    (abs_sub_le_timeIsoDist ξ β).trans_lt
      ((le_max_left _ _).trans_lt (hξ.trans_le (min_le_left _ _)))
  have hβ_lt_symm : β < ξ.symm α := by
    refine ξ.lt_symm_apply.mpr ?_
    rw [← Subtype.coe_lt_coe]; linarith [(abs_lt.mp h_time).2]
  have h_haus : dist (u.levelCompact α) ((v.compIso ξ).levelCompact α) < η :=
    (dist_levelCompact_le_supDist u (v.compIso ξ) α).trans_lt
      ((le_max_right _ _).trans_lt (hξ.trans_le (min_le_right _ _)))
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.coe_levelCompact] at h_haus
  obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx h_haus
    (edist_ne_top (u.levelCompact α) ((v.compIso ξ).levelCompact α))
  rw [NormalFuzzySet.levelCut_compIso] at hy
  exact (Metric.infDist_le_dist_of_mem (v.levelCut_antitone hβ_lt_symm.le hy)).trans hxy.le

/-- Definiteness of `skorokhodDist`: if `skorokhodDist u v = 0`, then `u = v`. -/
lemma eq_of_skorokhodDist_eq_zero {u v : NormalFuzzySet X} (h : skorokhodDist u v = 0) :
    u = v :=
  NormalFuzzySet.ext_levelCut_iff.mpr fun _ hα ↦ Subset.antisymm
    (levelCut_subset_of_skorokhodDist_eq_zero h hα)
    (levelCut_subset_of_skorokhodDist_eq_zero (skorokhodDist_comm u v ▸ h) hα)

end SkorokhodDist

/-! ### Part 3: Wrapper Space `FuzzySkorokhodSpace` -/

/-- Wrapper type over `NormalFuzzySet X` carrying the Skorokhod metric $d_0$. -/
structure FuzzySkorokhodSpace (X : Type*) [TopologicalSpace X] where
  /-- Construct a `FuzzySkorokhodSpace X` element from a `NormalFuzzySet X`. -/
  ofNormal ::
  /-- Underlying `NormalFuzzySet X`. -/
  toNormal : NormalFuzzySet X

namespace FuzzySkorokhodSpace

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` instance coercing `u : FuzzySkorokhodSpace X` to `X → unitInterval`. -/
instance : FunLike (FuzzySkorokhodSpace X) X unitInterval where
  coe u := u.toNormal
  coe_injective u v h := by
    cases u; cases v
    exact congrArg ofNormal (DFunLike.coe_injective h)

/-- Extensionality for `FuzzySkorokhodSpace X`: pointwise equal fuzzy sets are equal. -/
@[ext] lemma ext {u v : FuzzySkorokhodSpace X} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Extracting `toNormal` from `ofNormal u` returns `u`. -/
@[simp] lemma toNormal_ofNormal (u : NormalFuzzySet X) : (ofNormal u).toNormal = u := rfl

/-- Wrapping `u.toNormal` in `ofNormal` returns `u`. -/
@[simp, grind =] lemma ofNormal_toNormal (u : FuzzySkorokhodSpace X) :
    ofNormal u.toNormal = u := rfl

/-- Coercion of `ofNormal u` to `X → unitInterval` equals `⇑u`. -/
lemma coe_ofNormal (u : NormalFuzzySet X) : ⇑(ofNormal u) = u := rfl

/-- Pointwise evaluation of `ofNormal u` equals `u x`. -/
@[simp, grind =] lemma ofNormal_apply (u : NormalFuzzySet X) (x : X) : ofNormal u x = u x := rfl

/-- `FuzzySkorokhodSpace.ofNormal` is injective. -/
lemma ofNormal_injective :
    Function.Injective (ofNormal : NormalFuzzySet X → FuzzySkorokhodSpace X) :=
  fun _ _ h ↦ congrArg toNormal h

/-- `FuzzySkorokhodSpace.toNormal` is injective. -/
lemma toNormal_injective :
    Function.Injective (toNormal : FuzzySkorokhodSpace X → NormalFuzzySet X) :=
  fun u v h ↦ by rw [← ofNormal_toNormal u, ← ofNormal_toNormal v, h]

/-- Equivalence between `FuzzySkorokhodSpace X` and `NormalFuzzySet X`. -/
def equivNormalFuzzySet : FuzzySkorokhodSpace X ≃ NormalFuzzySet X where
  toFun := toNormal
  invFun := ofNormal
  left_inv := ofNormal_toNormal
  right_inv := toNormal_ofNormal

/-- Forward evaluation of `equivNormalFuzzySet`. -/
@[simp, grind =] lemma equivNormalFuzzySet_apply (u : FuzzySkorokhodSpace X) :
    equivNormalFuzzySet u = u.toNormal := rfl

/-- Inverse evaluation of `equivNormalFuzzySet`. -/
@[simp, grind =] lemma equivNormalFuzzySet_symm_apply (u : NormalFuzzySet X) :
    equivNormalFuzzySet.symm u = ofNormal u := rfl

/-- Equivalence between `FuzzySkorokhodSpace X` and `FuzzySupSpace X`. -/
def equivFuzzySupSpace : FuzzySkorokhodSpace X ≃ FuzzySupSpace X where
  toFun u := FuzzySupSpace.ofNormal u.toNormal
  invFun u := ofNormal u.toNormal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `equivFuzzySupSpace`. -/
@[simp, grind =] lemma equivFuzzySupSpace_apply (u : FuzzySkorokhodSpace X) :
    equivFuzzySupSpace u = FuzzySupSpace.ofNormal u.toNormal := rfl

/-- Inverse evaluation of `equivFuzzySupSpace`. -/
@[simp, grind =] lemma equivFuzzySupSpace_symm_apply (u : FuzzySupSpace X) :
    equivFuzzySupSpace.symm u = ofNormal u.toNormal := rfl

end Basic

section Hausdorff
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Characteristic normal fuzzy set $\chi_K$ embedded into `FuzzySkorokhodSpace X`. -/
noncomputable def ofCompact (K : TopologicalSpace.NonemptyCompacts X) : FuzzySkorokhodSpace X :=
  ofNormal (NormalFuzzySet.ofCompact K)

/-- Underlying normal fuzzy set of `FuzzySkorokhodSpace.ofCompact K`. -/
@[simp, grind =] lemma toNormal_ofCompact (K : TopologicalSpace.NonemptyCompacts X) :
    (ofCompact K).toNormal = NormalFuzzySet.ofCompact K := rfl

/-- The characteristic embedding `ofCompact` into `FuzzySkorokhodSpace X` is injective. -/
lemma ofCompact_injective :
    Function.Injective (ofCompact : TopologicalSpace.NonemptyCompacts X → FuzzySkorokhodSpace X) :=
  fun _ _ h ↦ NormalFuzzySet.ofCompact_injective (congrArg toNormal h)

/-- Zadeh extension of a continuous self-map `f : X → X` on `FuzzySkorokhodSpace X`. -/
noncomputable def zadehMap (f : X → X) (hf : Continuous f) (u : FuzzySkorokhodSpace X) :
    FuzzySkorokhodSpace X :=
  ofNormal (u.toNormal.zadehMap f hf)

/-- Definitional unfolding of `FuzzySkorokhodSpace.zadehMap`. -/
lemma zadehMap_def (f : X → X) (hf : Continuous f) (u : FuzzySkorokhodSpace X) :
    zadehMap f hf u = ofNormal (u.toNormal.zadehMap f hf) := rfl

/-- Pointwise evaluation of `FuzzySkorokhodSpace.zadehMap`. -/
lemma zadehMap_apply (f : X → X) (hf : Continuous f) (u : FuzzySkorokhodSpace X) (y : X) :
    zadehMap f hf u y = u.toNormal.zadehMap f hf y := rfl

/-- Underlying normal fuzzy set of `zadehMap f hf u`. -/
@[simp, grind =] lemma toNormal_zadehMap (f : X → X) (hf : Continuous f)
    (u : FuzzySkorokhodSpace X) : (zadehMap f hf u).toNormal = u.toNormal.zadehMap f hf := rfl

/-- Zadeh's extension on `FuzzySkorokhodSpace X` maps characteristic sets to image
characteristic sets. -/
@[simp, grind =] theorem zadehMap_ofCompact {f : X → X} {hf : Continuous f}
    (K : TopologicalSpace.NonemptyCompacts X) :
    zadehMap f hf (ofCompact K) = ofCompact (TopologicalSpace.NonemptyCompacts.map f hf K) :=
  toNormal_injective (NormalFuzzySet.zadehMap_ofCompact K)

/-- Identity law for Zadeh's extension on `FuzzySkorokhodSpace X`. -/
@[simp, grind =] theorem zadehMap_id (u : FuzzySkorokhodSpace X) :
    zadehMap id continuous_id u = u :=
  toNormal_injective (NormalFuzzySet.zadehMap_id u.toNormal)

/-- Composition law for Zadeh's extension on `FuzzySkorokhodSpace X`. -/
theorem zadehMap_comp (g f : X → X) (hg : Continuous g) (hf : Continuous f)
    (u : FuzzySkorokhodSpace X) :
    zadehMap (g ∘ f) (hg.comp hf) u = zadehMap g hg (zadehMap f hf u) :=
  toNormal_injective (NormalFuzzySet.zadehMap_comp g f hg hf u.toNormal)

/-- Iteration law for Zadeh's extension on `FuzzySkorokhodSpace X`. -/
@[simp, grind =] theorem zadehMap_iterate (f : X → X) (hf : Continuous f) (n : ℕ)
    (u : FuzzySkorokhodSpace X) :
    (zadehMap f hf)^[n] u = zadehMap (f^[n]) (hf.iterate n) u := by
  have h_it : ∀ k : ℕ, ((zadehMap f hf)^[k] u).toNormal =
      (NormalFuzzySet.zadehMap f hf)^[k] u.toNormal := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toNormal_zadehMap, ih]
  exact toNormal_injective ((h_it n).trans (NormalFuzzySet.zadehMap_iterate f hf n u.toNormal))

end Hausdorff

section Metric
variable {X : Type*} [MetricSpace X]

/-- `MetricSpace` instance on `FuzzySkorokhodSpace X` induced by `skorokhodDist`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzySkorokhodSpace X) where
  dist u v := skorokhodDist u.toNormal v.toNormal
  dist_self u := skorokhodDist_self u.toNormal
  dist_comm u v := skorokhodDist_comm u.toNormal v.toNormal
  dist_triangle u v w := skorokhodDist_triangle u.toNormal v.toNormal w.toNormal
  eq_of_dist_eq_zero h := toNormal_injective (eq_of_skorokhodDist_eq_zero h)

/-- The distance on `FuzzySkorokhodSpace X` equals `skorokhodDist u.toNormal v.toNormal`. -/
@[simp, grind =] lemma dist_eq (u v : FuzzySkorokhodSpace X) :
    dist u v = skorokhodDist u.toNormal v.toNormal := rfl

/-- Skorokhod distance is bounded above by supremum distance. -/
lemma dist_le_supDist (u v : FuzzySkorokhodSpace X) :
    dist u v ≤ supDist u.toNormal v.toNormal :=
  skorokhodDist_le_supDist u.toNormal v.toNormal

/-- Distance to a characteristic set `ofCompact K` on the right agrees with `supDist`. -/
lemma dist_ofCompact_right (u : FuzzySkorokhodSpace X)
    (K : TopologicalSpace.NonemptyCompacts X) :
    dist u (ofCompact K) = supDist u.toNormal (NormalFuzzySet.ofCompact K) :=
  skorokhodDist_ofCompact_right u.toNormal K

/-- Distance from a characteristic set `ofCompact K` on the left agrees with `supDist`. -/
lemma dist_ofCompact_left (K : TopologicalSpace.NonemptyCompacts X)
    (v : FuzzySkorokhodSpace X) :
    dist (ofCompact K) v = supDist (NormalFuzzySet.ofCompact K) v.toNormal :=
  skorokhodDist_ofCompact_left K v.toNormal

/-- Hausdorff distance between $1$-cores is bounded above by `dist` in `FuzzySkorokhodSpace X`. -/
lemma dist_levelCompact_one_le_dist (u v : FuzzySkorokhodSpace X) :
    dist (u.toNormal.levelCompact 1) (v.toNormal.levelCompact 1) ≤ dist u v :=
  dist_levelCompact_one_le_skorokhodDist u.toNormal v.toNormal

/-- The characteristic embedding `FuzzySkorokhodSpace.ofCompact` is an isometry from
`TopologicalSpace.NonemptyCompacts X` into `FuzzySkorokhodSpace X`. -/
theorem isometry_ofCompact :
    Isometry (ofCompact : TopologicalSpace.NonemptyCompacts X → FuzzySkorokhodSpace X) := by
  refine Isometry.of_dist_eq fun K L ↦ ?_
  rw [dist_ofCompact_right, toNormal_ofCompact]
  exact FuzzySupSpace.isometry_ofCompact.dist_eq K L

/-- The canonical identity map `FuzzySupSpace X → FuzzySkorokhodSpace X` is `1`-Lipschitz. -/
lemma lipschitzWith_supToSkorokhod :
    LipschitzWith 1 (equivFuzzySupSpace.symm : FuzzySupSpace X → FuzzySkorokhodSpace X) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq, equivFuzzySupSpace_symm_apply, toNormal_ofNormal,
      FuzzySupSpace.dist_eq] using skorokhodDist_le_supDist u.toNormal v.toNormal

/-- Continuity of the canonical map `FuzzySupSpace X → FuzzySkorokhodSpace X`. -/
@[continuity, fun_prop]
theorem continuous_supToSkorokhod :
    Continuous (equivFuzzySupSpace.symm : FuzzySupSpace X → FuzzySkorokhodSpace X) :=
  lipschitzWith_supToSkorokhod.continuous

/-- Continuity of Zadeh's extension `FuzzySkorokhodSpace.zadehMap f hf` in the Skorokhod metric
on any metric space `X`. -/
theorem continuous_zadehMap {f : X → X} (hf : Continuous f) :
    Continuous (zadehMap f hf) := by
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
  obtain ⟨δ', hδ', h_sup⟩ :=
    Metric.continuous_iff.mp (FuzzySupSpace.continuous_zadehMap hf)
      (FuzzySupSpace.ofNormal u.toNormal) ε hε
  refine ⟨min δ' ε, lt_min hδ' hε, fun v hvu ↦ ?_⟩
  rw [dist_comm, dist_eq] at hvu
  obtain ⟨ξ, hξ⟩ := exists_lt_of_ciInf_lt hvu
  have hξ_time : timeIsoDist ξ < ε :=
    (le_max_left _ _).trans_lt (hξ.trans_le (min_le_right _ _))
  have hξ_sup : supDist u.toNormal (v.toNormal.compIso ξ) < δ' :=
    (le_max_right _ _).trans_lt (hξ.trans_le (min_le_left _ _))
  have hz_sup : supDist (u.toNormal.zadehMap f hf)
      ((v.toNormal.zadehMap f hf).compIso ξ) < ε := by
    rw [NormalFuzzySet.compIso_zadehMap]
    have h_dist := h_sup (FuzzySupSpace.ofNormal (v.toNormal.compIso ξ))
      (by simpa only [FuzzySupSpace.dist_eq, supDist_comm] using hξ_sup)
    simpa only [FuzzySupSpace.dist_eq, supDist_comm, FuzzySupSpace.toNormal_zadehMap,
      FuzzySupSpace.toNormal_ofNormal] using h_dist
  rw [dist_comm, dist_eq]
  exact (ciInf_le (bddBelow_skorokhodCost _ _) ξ).trans_lt (max_lt hξ_time hz_sup)

/-- Converse continuity principle on `FuzzySkorokhodSpace X`: if a continuous map
`g : FuzzySkorokhodSpace X → FuzzySkorokhodSpace X` extends `f : X → X` on characteristic
singletons, then `f` is continuous. -/
theorem continuous_of_continuous_ofCompact_singleton {f : X → X}
    {g : FuzzySkorokhodSpace X → FuzzySkorokhodSpace X} (hg : Continuous g)
    (hfg : ∀ x : X, g (ofCompact {x}) = ofCompact {f x}) : Continuous f := by
  let ι : X → FuzzySkorokhodSpace X := fun x ↦ ofCompact {x}
  have h_iso : Isometry ι :=
    isometry_ofCompact.comp TopologicalSpace.NonemptyCompacts.isometry_singleton
  have h_eq : ι ∘ f = g ∘ ι := funext fun x ↦ (hfg x).symm
  exact h_iso.isUniformInducing.isInducing.continuous_iff.mpr (h_eq.symm ▸ hg.comp h_iso.continuous)

end Metric

end FuzzySkorokhodSpace

/-! ### Part 4: Piecewise-Linear Order-Isomorphism Interpolation -/

section PwLinear

/-- Piecewise-linear interpolation on `ℝ` mapping partition nodes `t` to `s`. -/
noncomputable def pwLinearFun {k : ℕ} (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (k + 1), ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)) *
    (min (t j.succ) x - min (t j.castSucc) x)

private lemma fin_sum_telescope {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private lemma pwLinearFun_sub_bds {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a ≤ b) :
    let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
    (Finset.univ.inf' Finset.univ_nonempty m) * (b - a) ≤
        pwLinearFun t s b - pwLinearFun t s a ∧
      pwLinearFun t s b - pwLinearFun t s a ≤
        (Finset.univ.sup' Finset.univ_nonempty m) * (b - a) := by
  intro m
  have hterm (j : Fin (k + 1)) : 0 ≤ min (t j.succ) b - min (t j.castSucc) b -
      (min (t j.succ) a - min (t j.castSucc) a) := by
    have h1 := ht.monotone (Fin.castSucc_le_succ j)
    rcases le_total a (t j.castSucc) with _ | _ <;> rcases le_total b (t j.castSucc) with _ | _ <;>
      rcases le_total a (t j.succ) with _ | _ <;> rcases le_total b (t j.succ) with _ | _ <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have hid {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      ∑ j : Fin (k + 1), (min (t j.succ) x - min (t j.castSucc) x) = x := by
    rw [fin_sum_telescope (fun i ↦ min (t i) x), ht0, ht1, min_eq_right hx1, min_eq_left hx0,
      sub_zero]
  have hsum : ∑ j : Fin (k + 1), (min (t j.succ) b - min (t j.castSucc) b -
      (min (t j.succ) a - min (t j.castSucc) a)) = b - a := by
    rw [Finset.sum_sub_distrib, hid (ha0.trans hab) hb1, hid ha0 (hab.trans hb1)]
  have heq : pwLinearFun t s b - pwLinearFun t s a = ∑ j : Fin (k + 1), m j *
      (min (t j.succ) b - min (t j.castSucc) b - (min (t j.succ) a - min (t j.castSucc) a)) := by
    simp only [pwLinearFun, ← Finset.sum_sub_distrib, ← mul_sub]; rfl
  rw [← hsum, heq, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le m (Finset.mem_univ j)) (hterm j),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' m (Finset.mem_univ j)) (hterm j)⟩

private lemma pwLinearFun_zero {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) :
    pwLinearFun t s 0 = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [min_eq_right (ht0 ▸ ht.monotone (Fin.zero_le _)),
      min_eq_right (ht0 ▸ ht.monotone (Fin.zero_le _)), sub_self, mul_zero]

private lemma pwLinearFun_one {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht1 : t (Fin.last (k + 1)) = 1)
    (ht : StrictMono t) (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) :
    pwLinearFun t s 1 = 1 := by
  have hterm (j : Fin (k + 1)) :
      ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)) *
        (min (t j.succ) 1 - min (t j.castSucc) 1) = s j.succ - s j.castSucc := by
    rw [min_eq_left (ht1 ▸ ht.monotone (Fin.le_last _)),
      min_eq_left (ht1 ▸ ht.monotone (Fin.le_last _)),
      div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
  rw [pwLinearFun, Finset.sum_congr rfl fun j _ ↦ hterm j, fin_sum_telescope s, hs0, hs1, sub_zero]

private lemma continuous_pwLinearFun {k : ℕ} (t s : Fin (k + 2) → ℝ) :
    Continuous (pwLinearFun t s) := by
  unfold pwLinearFun
  fun_prop

private lemma pwLinearFun_mem_unitInterval {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s)
    (x : unitInterval) : pwLinearFun t s x ∈ unitInterval := by
  let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
  have hm_pos (j : Fin (k + 1)) : 0 < m j :=
    div_pos (sub_pos.mpr (hs j.castSucc_lt_succ)) (sub_pos.mpr (ht j.castSucc_lt_succ))
  have hm_lo : 0 < Finset.univ.inf' Finset.univ_nonempty m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hm_pos j
  exact ⟨by linarith [(pwLinearFun_sub_bds (s := s) ht0 ht1 ht le_rfl x.property.2 x.property.1).1,
      pwLinearFun_zero (s := s) ht0 ht, mul_nonneg hm_lo.le x.property.1],
    by linarith [(pwLinearFun_sub_bds (s := s) ht0 ht1 ht x.property.1 le_rfl x.property.2).1,
      pwLinearFun_one ht1 ht hs0 hs1, mul_nonneg hm_lo.le (sub_nonneg.mpr x.property.2)]⟩

private lemma pwLinearFun_strictMono {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs : StrictMono s) :
    StrictMono (fun x : unitInterval ↦ pwLinearFun t s x) := fun a b hab ↦ by
  let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
  have hm_pos (j : Fin (k + 1)) : 0 < m j :=
    div_pos (sub_pos.mpr (hs j.castSucc_lt_succ)) (sub_pos.mpr (ht j.castSucc_lt_succ))
  have hm_lo : 0 < Finset.univ.inf' Finset.univ_nonempty m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hm_pos j
  linarith [(pwLinearFun_sub_bds (s := s) ht0 ht1 ht a.property.1 b.property.2 hab.le).1,
    mul_pos hm_lo (sub_pos.mpr hab)]

private lemma pwLinearFun_bijective {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) :
    Function.Bijective (fun x : unitInterval ↦
      (⟨pwLinearFun t s x, pwLinearFun_mem_unitInterval ht0 ht1 ht hs0 hs1 hs x⟩ :
        unitInterval)) := by
  refine ⟨fun a b h ↦ (pwLinearFun_strictMono ht0 ht1 ht hs).injective (congrArg Subtype.val h),
    fun y ↦ ?_⟩
  have h0 := pwLinearFun_zero (s := s) ht0 ht
  have h1 := pwLinearFun_one ht1 ht hs0 hs1
  have hiv : (y : ℝ) ∈ Set.Icc (pwLinearFun t s ((0 : unitInterval) : ℝ))
      (pwLinearFun t s ((1 : unitInterval) : ℝ)) := by simp [h0, h1]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
    ((continuous_pwLinearFun t s).comp continuous_subtypeVal).continuousOn hiv
  exact ⟨x, Subtype.ext hx⟩

/-- Piecewise-linear order automorphism of `unitInterval` mapping strictly increasing knots
`0 = t 0 < ... < t (Fin.last (k + 1)) = 1` to `0 = s 0 < ... < s (Fin.last (k + 1)) = 1`. -/
noncomputable def pwLinearOrderIso {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) :
    unitInterval ≃o unitInterval :=
  { toEquiv := Equiv.ofBijective
      (fun x : unitInterval ↦
        ⟨pwLinearFun t s x, by exact pwLinearFun_mem_unitInterval ht0 ht1 ht hs0 hs1 hs x⟩)
      (by exact pwLinearFun_bijective ht0 ht1 ht hs0 hs1 hs)
    map_rel_iff' := by
      intro a b
      exact (pwLinearFun_strictMono ht0 ht1 ht hs).le_iff_le }

/-- Pointwise coercion of `pwLinearOrderIso` to `ℝ` equals `pwLinearFun`. -/
@[simp, grind =] lemma pwLinearOrderIso_coe {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) (x : unitInterval) :
    (pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs x : ℝ) = pwLinearFun t s x := rfl

/-- Node evaluation for `pwLinearOrderIso`: the knot `t i` is mapped to `s i`. -/
theorem pwLinearOrderIso_apply_node {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) (i : Fin (k + 2)) :
    (pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs
      ⟨t i, ht0 ▸ ht.monotone (Fin.zero_le i), ht1 ▸ ht.monotone (Fin.le_last i)⟩ : ℝ) = s i := by
  rw [pwLinearOrderIso_coe]
  let F : Fin (k + 2) → ℝ := fun r ↦ if r ≤ i then s r else s i
  have hterm (j : Fin (k + 1)) : ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)) *
      (min (t j.succ) (t i) - min (t j.castSucc) (t i)) = F j.succ - F j.castSucc := by
    dsimp only [F]; split_ifs with hj h1 h2
    · rw [min_eq_left (ht.monotone hj),
        min_eq_left (ht.monotone ((Fin.castSucc_le_succ j).trans hj)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    · exact absurd ((Fin.castSucc_le_succ j).trans hj) h1
    · have hij := Fin.le_castSucc_iff.mpr (lt_of_not_ge hj)
      rw [min_eq_right (ht.monotone (hij.trans (Fin.castSucc_le_succ j))),
        min_eq_right (ht.monotone hij), sub_self, mul_zero, le_antisymm hij h2, sub_self]
    · have hij := Fin.le_castSucc_iff.mpr (lt_of_not_ge hj)
      rw [min_eq_right (ht.monotone (hij.trans (Fin.castSucc_le_succ j))),
        min_eq_right (ht.monotone hij), sub_self, mul_zero, sub_self]
  rw [pwLinearFun, Finset.sum_congr rfl fun j _ ↦ hterm j, fin_sum_telescope F]
  simp only [F, Fin.zero_le, ↓reduceIte, hs0, sub_zero]; split_ifs with h
  · rw [le_antisymm (Fin.le_last i) h]
  · rfl

/-- Interval-slope bounds for `pwLinearOrderIso` on `a ≤ b` in `unitInterval`. -/
theorem pwLinearOrderIso_sub_bds {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s)
    {a b : unitInterval} (hab : a ≤ b) :
    let ξ := pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs
    let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
    (Finset.univ.inf' Finset.univ_nonempty m) * ((b : ℝ) - (a : ℝ)) ≤ (ξ b : ℝ) - (ξ a : ℝ) ∧
      (ξ b : ℝ) - (ξ a : ℝ) ≤ (Finset.univ.sup' Finset.univ_nonempty m) * ((b : ℝ) - (a : ℝ)) := by
  simpa only [pwLinearOrderIso_coe] using pwLinearFun_sub_bds ht0 ht1 ht a.property.1 b.property.2
      hab

private lemma exists_mem_Icc_node {k : ℕ} {t : Fin (k + 2) → ℝ} (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ i : Fin (k + 1), x ∈ Set.Icc (t i.castSucc) (t i.succ) := by
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun j ↦ t j ≤ x
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0 ▸ hx0⟩⟩
  let j₀ : Fin (k + 2) := S.max' hS_ne
  have hj₀ : t j₀ ≤ x := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  rcases eq_or_lt_of_le (Fin.le_last j₀) with hlast | hlt
  · refine ⟨Fin.last k, ?_, ?_⟩
    · have hcast : (Fin.last k).castSucc ≤ j₀ := by
        rw [hlast]; exact Fin.le_last _
      exact (ht.monotone hcast).trans hj₀
    · rw [Fin.succ_last, ht1]; exact hx1
  · refine ⟨⟨j₀.val, hlt⟩, hj₀, ?_⟩
    by_contra! hgt
    have hmem : (⟨j₀.val + 1, Nat.succ_lt_succ hlt⟩ : Fin (k + 2)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have hle := Finset.le_max' S _ hmem
    exact Nat.not_succ_le_self j₀.val (Fin.le_iff_val_le_val.mp hle)

/-- Uniform deviation `timeIsoDist` of `pwLinearOrderIso` is bounded by the maximum knot
displacement `|s i - t i|`. -/
theorem timeIsoDist_pwLinearOrderIso_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) {r : ℝ}
    (hr : ∀ i : Fin (k + 2), |s i - t i| ≤ r) :
    timeIsoDist (pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs) ≤ r := by
  refine timeIsoDist_le fun x ↦ ?_
  rw [pwLinearOrderIso_coe]
  obtain ⟨i, hxi1, hxi2⟩ := exists_mem_Icc_node ht0 ht1 ht x.property.1 x.property.2
  let m : ℝ := (s i.succ - s i.castSucc) / (t i.succ - t i.castSucc)
  let F : Fin (k + 2) → ℝ := fun q ↦
    if q ≤ i.castSucc then s q else s i.castSucc + m * ((x : ℝ) - t i.castSucc)
  have hterm (j : Fin (k + 1)) : ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)) *
      (min (t j.succ) (x : ℝ) - min (t j.castSucc) (x : ℝ)) = F j.succ - F j.castSucc := by
    dsimp only [F]; split_ifs with hj h1 h2
    · rw [min_eq_left ((ht.monotone hj).trans hxi1),
        min_eq_left ((ht.monotone ((Fin.castSucc_le_succ j).trans hj)).trans hxi1),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    · exact absurd ((Fin.castSucc_le_succ j).trans hj) h1
    · have hji : j = i := by
        apply Fin.ext
        have h_lt : i.castSucc.val < j.succ.val := not_le.mp hj
        have h_le : j.castSucc.val ≤ i.castSucc.val := h2
        rw [Fin.val_castSucc, Fin.val_succ] at h_lt
        rw [Fin.val_castSucc, Fin.val_castSucc] at h_le
        omega
      subst hji
      rw [min_eq_right hxi2, min_eq_left hxi1]; dsimp only [m]; ring
    · have hij' : i.succ ≤ j.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        have h_lt : i.castSucc.val < j.succ.val := not_le.mp hj
        have h_gt : i.castSucc.val < j.castSucc.val := not_le.mp h2
        rw [Fin.val_castSucc, Fin.val_castSucc] at h_gt
        rw [Fin.val_succ, Fin.val_castSucc]; omega
      rw [min_eq_right (hxi2.trans (ht.monotone (hij'.trans (Fin.castSucc_le_succ j)))),
        min_eq_right (hxi2.trans (ht.monotone hij')), sub_self, mul_zero, sub_self]
  have hval : pwLinearFun t s x = s i.castSucc + m * ((x : ℝ) - t i.castSucc) := by
    rw [pwLinearFun, Finset.sum_congr rfl fun j _ ↦ hterm j, fin_sum_telescope F]
    simp only [F, Fin.zero_le, ↓reduceIte, hs0, sub_zero]
    split_ifs with h
    · have heq : i.castSucc = Fin.last (k + 1) := le_antisymm (Fin.le_last _) h
      have : i.castSucc.val = k + 1 := Fin.val_eq_of_eq heq
      rw [Fin.val_castSucc] at this; omega
    · rfl
  have hdt : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht i.castSucc_lt_succ)
  let θ : ℝ := ((x : ℝ) - t i.castSucc) / (t i.succ - t i.castSucc)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxi1) hdt.le
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hxi2 _) hdt.le
  have hdiff : pwLinearFun t s x - (x : ℝ) =
      (1 - θ) * (s i.castSucc - t i.castSucc) + θ * (s i.succ - t i.succ) := by
    rw [hval]
    have hx_eq : (x : ℝ) = (1 - θ) * t i.castSucc + θ * t i.succ := by
      dsimp only [θ]; field_simp [hdt.ne']; ring
    have hm_eq : m * ((x : ℝ) - t i.castSucc) = θ * (s i.succ - s i.castSucc) := by
      dsimp only [m, θ]; field_simp [hdt.ne']
    rw [hm_eq]; conv_lhs => rw [hx_eq]
    ring
  rw [hdiff]
  calc |(1 - θ) * (s i.castSucc - t i.castSucc) + θ * (s i.succ - t i.succ)|
      ≤ |(1 - θ) * (s i.castSucc - t i.castSucc)| + |θ * (s i.succ - t i.succ)| :=
        abs_add_le _ _
    _ = (1 - θ) * |s i.castSucc - t i.castSucc| + θ * |s i.succ - t i.succ| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_mul, abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * r + θ * r :=
        add_le_add (mul_le_mul_of_nonneg_left (hr i.castSucc) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (hr i.succ) hθ0)
    _ = r := by ring

end PwLinear

/-! ### Part 5: Separability of `FuzzySkorokhodSpace X` -/

section Separable

private lemma dist_sup'_le_sup'_dist {X ι : Type*} [MetricSpace X] (s : Finset ι)
    (hs : s.Nonempty) (A B : ι → TopologicalSpace.NonemptyCompacts X) :
    dist (s.sup' hs A) (s.sup' hs B) ≤ s.sup' hs fun i ↦ dist (A i) (B i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, Finset.sup'_cons ht]
    have h2 := TopologicalSpace.NonemptyCompacts.lipschitz_sup.dist_le_mul (A a, t.sup' ht A)
      (B a, t.sup' ht B)
    rw [NNReal.coe_one, one_mul] at h2
    exact h2.trans (max_le (le_sup_left) (ih.trans le_sup_right))

private lemma exists_mem_Ioc_unitInterval {k : ℕ} {α : Fin (k + 2) → unitInterval}
    (hα0 : α 0 = 0) (hα1 : α (Fin.last (k + 1)) = 1)
    {β : unitInterval} (hβ : 0 < β) :
    ∃ i : Fin (k + 1), β ∈ Set.Ioc (α i.castSucc) (α i.succ) := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ α i.castSucc < β
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hα0] using hβ⟩⟩
  let i₀ : Fin (k + 1) := S.max' hS_ne
  refine ⟨i₀, (Finset.mem_filter.mp (S.max'_mem hS_ne)).2, ?_⟩
  rcases eq_or_lt_of_le (Fin.le_last i₀) with hlast | hlt
  · rw [hlast, Fin.succ_last, hα1]; exact unitInterval.le_one'
  · by_contra! hgt
    let i₁ : Fin (k + 1) := ⟨i₀.val + 1, Nat.succ_lt_succ hlt⟩
    have hi1_eq : α i₁.castSucc = α i₀.succ := congrArg α (Fin.ext (by simp [i₁]))
    have hi1 : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1_eq ▸ hgt⟩
    exact Nat.not_succ_le_self i₀.val (Fin.le_iff_val_le_val.mp (Finset.le_max' S _ hi1))

private lemma coe_nonemptyCompacts_sup' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (K : ι → TopologicalSpace.NonemptyCompacts X) :
    (↑(s.sup' hs K) : Set X) = ⋃ i ∈ s, (K i : Set X) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sup'_cons ht, TopologicalSpace.NonemptyCompacts.coe_sup, ih]
    ext x; simp [Finset.mem_cons]

private lemma levelCompact_eq_sup'_tail {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {k : ℕ} {α : Fin (k + 2) → unitInterval} (hα : StrictMono α) (i : Fin (k + 1))
    {s : Finset (Fin (k + 1))} (hs : s.Nonempty) (hs_iff : ∀ j, j ∈ s ↔ i ≤ j) :
    u.levelCompact (α i.succ) = s.sup' hs (fun j ↦ u.levelCompact (α j.succ)) := by
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [NormalFuzzySet.coe_levelCompact,
    coe_nonemptyCompacts_sup' s hs fun j ↦ u.levelCompact (α j.succ)]
  apply Subset.antisymm
  · intro x hx; exact mem_biUnion ((hs_iff i).mpr le_rfl) hx
  · refine iUnion₂_subset fun j hj ↦ ?_
    exact u.levelCut_antitone (hα.monotone (Fin.succ_le_succ_iff.mpr ((hs_iff j).mp hj)))

private lemma exists_rat_partition_near {k : ℕ} {α : Fin (k + 2) → unitInterval}
    (hα0 : α 0 = 0) (hα1 : α (Fin.last (k + 1)) = 1) (hα : StrictMono α)
    {r : ℝ} (hr : 0 < r) :
    ∃ q : Fin (k + 2) → ℚ, q 0 = 0 ∧ q (Fin.last (k + 1)) = 1 ∧ StrictMono q ∧
      ∀ i : Fin (k + 2), |(q i : ℝ) - (α i : ℝ)| < r := by
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun j : Fin (k + 1) ↦ (α j.succ : ℝ) - (α j.castSucc : ℝ)
  have hgap : 0 < gap :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hα j.castSucc_lt_succ)
  let d : ℝ := min r (gap / 3)
  have hd : 0 < d := lt_min hr (by positivity)
  have h_pt : ∀ i : Fin (k + 2), ∃ q : ℚ,
      (i = 0 → q = 0) ∧ (i = Fin.last (k + 1) → q = 1) ∧ |(q : ℝ) - (α i : ℝ)| < d := by
    intro i
    by_cases h0 : i = 0
    · refine ⟨0, fun _ ↦ rfl, fun h ↦ ?_, by simp [h0, hα0, hd]⟩
      exfalso; exact absurd (Fin.val_eq_of_eq (h0.symm.trans h)) (by simp)
    · by_cases h1 : i = Fin.last (k + 1)
      · refine ⟨1, fun h ↦ absurd h h0, fun _ ↦ rfl, by simp [h1, hα1, hd]⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (α i : ℝ) - d < (α i : ℝ) + d by linarith)
        exact ⟨q, fun h ↦ absurd h h0, fun h ↦ absurd h h1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq0 hq1 hqd using h_pt
  refine ⟨q, hq0 0 rfl, hq1 (Fin.last (k + 1)) rfl, fun i j hij ↦ ?_,
    fun i ↦ (hqd i).trans_le (min_le_left _ _)⟩
  rw [← Rat.cast_lt (K := ℝ)]
  have h_step : gap ≤ (α j : ℝ) - (α i : ℝ) := by
    have hij1 : i.val + 1 ≤ j.val := hij
    let i' : Fin (k + 1) := ⟨i.val, lt_of_lt_of_le hij1 (Nat.lt_succ_iff.mp j.isLt)⟩
    have hi'_gap := Finset.inf'_le (fun m : Fin (k + 1) ↦ (α m.succ : ℝ) - (α m.castSucc : ℝ))
      (Finset.mem_univ i')
    have hle : (α i'.succ : ℝ) ≤ (α j : ℝ) :=
      Subtype.coe_le_coe.mpr (hα.monotone (Fin.le_iff_val_le_val.mpr hij1))
    change gap ≤ (α i'.succ : ℝ) - (α i'.castSucc : ℝ) at hi'_gap
    have hcast : i'.castSucc = i := Fin.ext (by simp [i'])
    rw [hcast] at hi'_gap; linarith
  have hd_gap : 3 * d ≤ gap := by dsimp only [d]; linarith [min_le_right r (gap / 3)]
  linarith [(abs_lt.mp (hqd i)).2, (abs_lt.mp (hqd j)).1]

/-- Separability of `FuzzySkorokhodSpace X` whenever the underlying metric space `X` is
separable. -/
instance FuzzySkorokhodSpace.instSeparableSpace {X : Type*} [MetricSpace X] [SeparableSpace X] :
    SeparableSpace (FuzzySkorokhodSpace X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton (FuzzySkorokhodSpace X) := ⟨fun u _ ↦
      False.elim (IsEmpty.false u.toNormal.nonempty_oneCut.some)⟩
    infer_instance
  · obtain ⟨K_seq, hK_dense⟩ :=
      TopologicalSpace.exists_dense_seq (TopologicalSpace.NonemptyCompacts X)
    let P := Σ (k : ℕ), {q : Fin (k + 2) → ℚ // q 0 = 0 ∧ q (Fin.last (k + 1)) = 1 ∧ StrictMono q} ×
      (Fin (k + 1) → ℕ)
    let mkDense : P → FuzzySkorokhodSpace X := fun ⟨k, q, idx⟩ ↦
      let αq : Fin (k + 1) → unitInterval := fun i ↦
        ⟨(q.val i.succ : ℝ),
          by have h0 := q.property.2.2 (show (0 : Fin (k + 2)) < i.succ from Fin.succ_pos i)
             rw [q.property.1] at h0; exact (Rat.cast_pos.mpr h0).le,
          by have h1 := q.property.2.2.monotone (Fin.le_last i.succ)
             rw [q.property.2.1] at h1; exact_mod_cast h1⟩
      have hpos : ∀ i : Fin (k + 1), 0 < αq i := fun i ↦ by
        rw [← unitInterval.coe_pos]
        have h0 := q.property.2.2 (show (0 : Fin (k + 2)) < i.succ from Fin.succ_pos i)
        rw [q.property.1] at h0; exact Rat.cast_pos.mpr h0
      have htop : ∃ i : Fin (k + 1), αq i = 1 :=
        ⟨Fin.last k, Subtype.ext (by simp [αq, Fin.succ_last, q.property.2.1])⟩
      FuzzySkorokhodSpace.ofNormal (NormalFuzzySet.maxWeighted (Nat.succ_pos k) αq hpos htop
        fun i ↦ K_seq (idx i))
    refine ⟨Set.range mkDense, Set.countable_range mkDense, ?_⟩
    refine Metric.dense_iff.mpr fun u ε hε ↦ ?_
    obtain ⟨N, hN, α, hα0, hα1, hα_mono, hα_Ioc, hα_zero⟩ :=
      u.toNormal.exists_levelPartition_dist_lt (by positivity : 0 < ε / 3)
    cases N with
    | zero => exact absurd rfl hN.ne'
    | succ k =>
      obtain ⟨q, hq0, hq1, hq_mono, hqd⟩ :=
        exists_rat_partition_near hα0 hα1 hα_mono (by positivity : 0 < ε / 2)
      have hK_pick : ∀ i : Fin (k + 1), ∃ m : ℕ,
          dist (u.toNormal.levelCompact (α i.succ)) (K_seq m) < ε / 3 := fun i ↦ by
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp
          (hK_dense (u.toNormal.levelCompact (α i.succ))) (ε / 3) (by positivity)
        exact ⟨m, hm⟩
      choose idx hidx using hK_pick
      let p : P := ⟨k, ⟨q, hq0, hq1, hq_mono⟩, idx⟩
      refine ⟨mkDense p, Metric.mem_ball.mpr ?_, p, rfl⟩
      let t : Fin (k + 2) → ℝ := fun i ↦ (q i : ℝ)
      let s : Fin (k + 2) → ℝ := fun i ↦ (α i : ℝ)
      have ht0 : t 0 = 0 := by simp [t, hq0]
      have ht1 : t (Fin.last (k + 1)) = 1 := by simp [t, hq1]
      have ht_mono : StrictMono t := fun i j hij ↦ Rat.cast_lt.mpr (hq_mono hij)
      have hs0 : s 0 = 0 := by simp [s, hα0]
      have hs1 : s (Fin.last (k + 1)) = 1 := by
        simp only [s]; rw [Fin.last]; exact congrArg Subtype.val hα1
      have hs_mono : StrictMono s := fun i j hij ↦ Subtype.coe_lt_coe.mpr (hα_mono hij)
      let ξ : unitInterval ≃o unitInterval :=
        pwLinearOrderIso ht0 ht1 ht_mono hs0 hs1 hs_mono
      have h_time : timeIsoDist ξ ≤ ε / 2 :=
        timeIsoDist_pwLinearOrderIso_le ht0 ht1 ht_mono hs0 hs1 hs_mono
          fun i ↦ by rw [abs_sub_comm]; exact (hqd i).le
      have hξ_node (i : Fin (k + 2)) : ξ.symm (α i) =
          ⟨t i, ht0 ▸ ht_mono.monotone (Fin.zero_le i),
            ht1 ▸ ht_mono.monotone (Fin.le_last i)⟩ :=
        ξ.symm_apply_eq.mpr
          (Subtype.ext (pwLinearOrderIso_apply_node ht0 ht1 ht_mono hs0 hs1 hs_mono i)).symm
      let v : NormalFuzzySet X := (mkDense p).toNormal
      let tail (i : Fin (k + 1)) : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ i ≤ j
      have htail (i : Fin (k + 1)) : (tail i).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      have htail_iff (i j : Fin (k + 1)) : j ∈ tail i ↔ i ≤ j := by simp [tail]
      have hv_cut (i : Fin (k + 1)) {γ : unitInterval} (hγ0 : γ = 0 → i = 0)
          (hγ1 : (t i.castSucc : ℝ) < (γ : ℝ) ∨ γ = 0) (hγ2 : (γ : ℝ) ≤ t i.succ) :
          v.levelCompact γ = (tail i).sup' (htail i) (fun j ↦ K_seq (idx j)) := by
        dsimp only [v, mkDense, p]
        refine NormalFuzzySet.levelCompact_maxWeighted_eq_sup' (Nat.succ_pos k) _ _ _ _ γ
          (htail i) fun j ↦ ?_
        rw [htail_iff, ← Subtype.coe_le_coe]
        change i ≤ j ↔ (γ : ℝ) ≤ t j.succ
        constructor
        · intro hij; exact hγ2.trans (ht_mono.monotone (Fin.succ_le_succ_iff.mpr hij))
        · intro hle
          by_contra! hji
          have h1 : t j.succ ≤ t i.castSucc :=
            ht_mono.monotone (Fin.le_iff_val_le_val.mpr hji)
          rcases hγ1 with hlt | rfl
          · linarith
          · exact absurd hji (by rw [hγ0 rfl]; exact Fin.not_lt_zero j)
      have h_sup : supDist u.toNormal (v.compIso ξ) ≤ 2 * ε / 3 := by
        refine supDist_le fun β ↦ ?_
        rw [NormalFuzzySet.levelCompact_compIso]
        by_cases hβ0 : β = 0
        · subst hβ0
          rw [orderIso_map_zero]
          have hv0 : v.levelCompact 0 = (tail 0).sup' (htail 0) (fun j ↦ K_seq (idx j)) :=
            hv_cut 0 (fun _ ↦ rfl) (Or.inr rfl) (by
              have := ht_mono.monotone (Fin.zero_le (0 : Fin (k + 1)).succ)
              simpa [ht0] using this)
          rw [hv0]
          have h_u1 : dist (u.toNormal.levelCompact (α (0 : Fin (k + 1)).succ))
              ((tail 0).sup' (htail 0) (fun j ↦ K_seq (idx j))) < ε / 3 := by
            rw [levelCompact_eq_sup'_tail u.toNormal hα_mono 0 (htail 0) (htail_iff 0)]
            exact (dist_sup'_le_sup'_dist (tail 0) (htail 0) _ _).trans_lt
              ((Finset.sup'_lt_iff (htail 0)).mpr fun j _ ↦ hidx j)
          have h01' : dist (u.toNormal.levelCompact 0)
              (u.toNormal.levelCompact (α (0 : Fin (k + 1)).succ)) ≤ ε / 3 := by
            have h_eq : (0 : Fin (k + 1)).succ = ⟨1, Nat.succ_lt_succ (Nat.succ_pos k)⟩ := rfl
            rw [h_eq]; exact hα_zero
          calc dist (u.toNormal.levelCompact 0) _
              ≤ dist (u.toNormal.levelCompact 0)
                  (u.toNormal.levelCompact (α (0 : Fin (k + 1)).succ)) +
                dist (u.toNormal.levelCompact (α (0 : Fin (k + 1)).succ)) _ := dist_triangle _ _ _
            _ ≤ ε / 3 + ε / 3 := add_le_add h01' h_u1.le
            _ = 2 * ε / 3 := by ring
        · obtain ⟨i, hβ1, hβ2⟩ :=
            exists_mem_Ioc_unitInterval hα0 hα1 (unitInterval.pos_iff_ne_zero.mpr hβ0)
          have hsymm1 : (t i.castSucc : ℝ) < (ξ.symm β : ℝ) := by
            have := ξ.symm.strictMono hβ1
            rwa [hξ_node i.castSucc, ← Subtype.coe_lt_coe] at this
          have hsymm2 : (ξ.symm β : ℝ) ≤ t i.succ := by
            have := ξ.symm.monotone hβ2
            rwa [hξ_node i.succ, ← Subtype.coe_le_coe] at this
          have hvi : v.levelCompact (ξ.symm β) =
              (tail i).sup' (htail i) (fun j ↦ K_seq (idx j)) :=
            hv_cut i (fun h ↦ by
              exfalso
              have h0_le : 0 ≤ t i.castSucc := ht0 ▸ ht_mono.monotone (Fin.zero_le _)
              simp only [h, Set.Icc.coe_zero] at hsymm1; linarith) (Or.inl hsymm1) hsymm2
          rw [hvi]
          have h_ui : dist (u.toNormal.levelCompact (α i.succ))
              ((tail i).sup' (htail i) (fun j ↦ K_seq (idx j))) < ε / 3 := by
            rw [levelCompact_eq_sup'_tail u.toNormal hα_mono i (htail i) (htail_iff i)]
            exact (dist_sup'_le_sup'_dist (tail i) (htail i) _ _).trans_lt
              ((Finset.sup'_lt_iff (htail i)).mpr fun j _ ↦ hidx j)
          calc dist (u.toNormal.levelCompact β) _
              ≤ dist (u.toNormal.levelCompact β) (u.toNormal.levelCompact (α i.succ)) +
                dist (u.toNormal.levelCompact (α i.succ)) _ := dist_triangle _ _ _
            _ ≤ ε / 3 + ε / 3 := add_le_add (hα_Ioc i β ⟨hβ1, hβ2⟩).le h_ui.le
            _ = 2 * ε / 3 := by ring
      rw [dist_comm, FuzzySkorokhodSpace.dist_eq]
      calc skorokhodDist u.toNormal v ≤ skorokhodCost u.toNormal v ξ :=
            ciInf_le (bddBelow_skorokhodCost u.toNormal v) ξ
        _ = max (timeIsoDist ξ) (supDist u.toNormal (v.compIso ξ)) := rfl
        _ ≤ max (ε / 2) (2 * ε / 3) := max_le_max h_time h_sup
        _ < ε := max_lt (by linarith) (by linarith)

end Separable

/-! ### Part 6: Concrete `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

/-- Positive non-vacuity and separation witness on $\mathbb{R}$: two step fuzzy sets with the
same level sets $\{0\}$ and $[0, 1]$ at thresholds $1/4$ and $3/4$ satisfy
$0 < d_0(u, v) < d_\infty(u, v)$. -/
theorem exists_nontrivial_skorokhodDist_lt_supDist :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (u v : NormalFuzzySet X),
      u ≠ v ∧ 0 < skorokhodDist u v ∧ skorokhodDist u v < supDist u v := by
  let K01 : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨Icc 0 1, isCompact_Icc⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  let K0 : TopologicalSpace.NonemptyCompacts ℝ := {(0 : ℝ)}
  let q14 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let u : NormalFuzzySet ℝ := NormalFuzzySet.maxWeighted (by norm_num : 0 < 2) ![q14, 1]
    (fun i ↦ by
      fin_cases i
      · exact (show (0 : ℝ) < 1 / 4 by norm_num)
      · exact zero_lt_one)
    ⟨1, rfl⟩ ![K01, K0]
  let v : NormalFuzzySet ℝ := NormalFuzzySet.maxWeighted (by norm_num : 0 < 2) ![q34, 1]
    (fun i ↦ by
      fin_cases i
      · exact (show (0 : ℝ) < 3 / 4 by norm_num)
      · exact zero_lt_one)
    ⟨1, rfl⟩ ![K01, K0]
  let t : Fin 3 → ℝ := ![0, 3 / 4, 1]
  let s : Fin 3 → ℝ := ![0, 1 / 4, 1]
  have ht0 : t 0 = 0 := rfl
  have ht1 : t (Fin.last 2) = 1 := rfl
  have ht_mono : StrictMono t := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp_all [t]); norm_num
  have hs0 : s 0 = 0 := rfl
  have hs1 : s (Fin.last 2) = 1 := rfl
  have hs_mono : StrictMono s := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp_all [s]); norm_num
  let ξ : unitInterval ≃o unitInterval :=
    pwLinearOrderIso ht0 ht1 ht_mono hs0 hs1 hs_mono
  have hξ_node : ξ q34 = q14 := by
    dsimp only [ξ]
    exact Subtype.ext <| by
      simpa [t, s, q34, q14] using pwLinearOrderIso_apply_node ht0 ht1 ht_mono hs0 hs1 hs_mono 1
  have h_comp : v.compIso ξ = u := by
    refine NormalFuzzySet.ext_levelCut_iff.mpr fun α hα ↦ ?_
    rw [NormalFuzzySet.levelCut_compIso]
    simp only [u, v, NormalFuzzySet.levelCut_maxWeighted]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.mem_coe]
    have h_iff : ξ.symm α ≤ q34 ↔ α ≤ q14 := by
      rw [← hξ_node, ξ.symm_apply_le]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact Or.inl ⟨h_iff.mp h1, h2⟩
      · exact Or.inr ⟨unitInterval.le_one', h2⟩
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact Or.inl ⟨h_iff.mpr h1, h2⟩
      · exact Or.inr ⟨unitInterval.le_one', h2⟩
  have h_sko : skorokhodDist u v ≤ 1 / 2 := by
    have h_time : timeIsoDist ξ ≤ 1 / 2 :=
      timeIsoDist_pwLinearOrderIso_le ht0 ht1 ht_mono hs0 hs1 hs_mono fun i ↦ by
        (fin_cases i <;> simp [t, s]); norm_num
    refine (ciInf_le (bddBelow_skorokhodCost u v) ξ).trans ?_
    rw [skorokhodCost_def, h_comp, supDist_self]
    exact max_le h_time (by norm_num)
  have h_sup : 1 ≤ supDist u v := by
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hu_half : u.levelCut half = {0} := by
      simp only [u, NormalFuzzySet.levelCut_maxWeighted]
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.mem_coe,
        TopologicalSpace.NonemptyCompacts.mem_singleton, K0]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exfalso; have := Subtype.coe_le_coe.mp h; norm_num [half, q14] at this
        · exact h
      · intro h; exact Or.inr ⟨unitInterval.le_one', h⟩
    have hv_half : v.levelCut half = Icc 0 1 := by
      simp only [v, NormalFuzzySet.levelCut_maxWeighted]
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.mem_coe,
        TopologicalSpace.NonemptyCompacts.mem_singleton, K01, K0]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, rfl⟩)
        · exact h
        · exact left_mem_Icc.mpr zero_le_one
      · intro h; exact Or.inl ⟨Subtype.coe_le_coe.mp (by norm_num [half, q34]), h⟩
    calc (1 : ℝ) = Metric.infDist (1 : ℝ) {0} := by
          rw [Metric.infDist_singleton, Real.dist_eq]; norm_num
      _ = Metric.infDist (1 : ℝ) ((u.levelCompact half : Set ℝ)) := by
          rw [NormalFuzzySet.coe_levelCompact, hu_half]
      _ ≤ Metric.hausdorffDist (v.levelCompact half : Set ℝ) (u.levelCompact half : Set ℝ) :=
          Metric.infDist_le_hausdorffDist_of_mem
            (by rw [NormalFuzzySet.coe_levelCompact, hv_half]; exact ⟨zero_le_one, le_rfl⟩)
            (edist_ne_top (v.levelCompact half) (u.levelCompact half))
      _ = dist (u.levelCompact half) (v.levelCompact half) := by
          rw [TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
      _ ≤ supDist u v := dist_levelCompact_le_supDist u v half
  have hne : u ≠ v := fun h ↦ by rw [h, supDist_self] at h_sup; norm_num at h_sup
  have hpos : 0 < skorokhodDist u v :=
    lt_of_le_of_ne (skorokhodDist_nonneg u v) fun h ↦ hne (eq_of_skorokhodDist_eq_zero h.symm)
  exact ⟨ℝ, inferInstance, inferInstance, u, v, hne, hpos, h_sko.trans_lt (by linarith)⟩

/-- Positive Zadeh continuity witness on $\mathbb{R}$: translation $x \mapsto x + 1$ induces a
continuous Zadeh extension on `FuzzySkorokhodSpace ℝ` separating distinct points. -/
theorem exists_nontrivial_continuous_zadehMap_fuzzySkorokhodSpace :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (f : X → X) (hf : Continuous f),
      (∃ x y : X, f x ≠ f y) ∧ Continuous (FuzzySkorokhodSpace.zadehMap f hf) := by
  let f : ℝ → ℝ := fun x ↦ x + 1
  have hf : Continuous f := continuous_id.add continuous_const
  refine ⟨ℝ, inferInstance, inferInstance, f, hf, ⟨0, 1, by norm_num [f]⟩,
    FuzzySkorokhodSpace.continuous_zadehMap hf⟩

end Witnesses

end FuzzySet
