module

public import PaperLib.InformationTheory.Entropy.StrongTypicalityCovering
public import PaperLib.InformationTheory.ChannelCapacity.Relay.LayeredPartitionEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Compress-Forward Stage and Source Packing Bounds

Change-of-measure packing bounds for ordered-partition layered compress-forward decoding over
discrete memoryless $d$-node relay networks ($3 \le d$), proved under standard Lean axioms:

1. **Stage marginals and active/conditioning equivalences**: decoder-facing stage projection
   `stageProj`, stage marginal `stageMarginalPMF`, and `stageSplitEquiv` splitting
   `P.prefixParts l` into `P.activeSet S l ∪ P.condSet S l` (and at stage `l - 1`).
2. **Wrong-codeword stage channel and single-stage packing bound**: `stageWrongChannel`,
   its block extension factorization `dmcExtend_stageWrongChannel_apply`, sensitivity constant
   `stagePackingConst`, and `stageWrongCodewordPacking_le`.
3. **Multi-stage ordered-partition product packing bound**: uniform sensitivity constant
   `orderedPartitionPackingConst` and `orderedPartitionWrongWavePacking_le`, telescoping via
   `sum_stage_wrong_exponent_eq_orderedPartitionRateBound` and handling start-up waves where
   `S ⊆ P.prefixParts w`.
4. **Phase-2 source wrong-message packing bound**: `sourceProj`, `sourceMarginalPMF`,
   `sourcePackingConst`, and `sourceWrongMsgPacking_le`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Stage marginals and active/conditioning equivalences -/

section StageMarginals
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
/-- Decoder-facing stage projection extracting `(X_{prefixParts l}, \hat{Y}_{prefixParts (l-1)},
Y_{d-1})` from a network sample `ω`. -/
def stageProj (P : OrderedRelayPartition d) (l : ℤ)
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    (∀ i : ↥(P.prefixParts l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.prefixParts (l - 1)}, Yhat i.val.val) ×
      Y (destNode d hd) :=
  (xSubRV (P.prefixParts l) ω, yhatSubRV (P.prefixParts (l - 1)) ω, yDestRV hd ω)

/-- Pointwise evaluation of `stageProj`. -/
@[simp] theorem stageProj_apply (P : OrderedRelayPartition d) (l : ℤ)
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    stageProj hd P l ω =
      (xSubRV (P.prefixParts l) ω, yhatSubRV (P.prefixParts (l - 1)) ω, yDestRV hd ω) := by rfl

/-- Decoder-facing `S`-independent stage marginal `Q.map (stageProj hd P l)`. -/
def stageMarginalPMF
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
    (P : OrderedRelayPartition d) (l : ℤ) :
    PMF ((∀ i : ↥(P.prefixParts l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.prefixParts (l - 1)}, Yhat i.val.val) ×
      Y (destNode d hd)) := Q.map (stageProj hd P l)

/-- Definitional unfolding of `stageMarginalPMF`. -/
lemma stageMarginalPMF_def
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
    (P : OrderedRelayPartition d) (l : ℤ) :
    stageMarginalPMF hd Q P l = Q.map (stageProj hd P l) := by rfl

/-- Coordinate equivalence splitting a stage tuple on `P.prefixParts l` and `P.prefixParts (l - 1)`
into active coordinates `(X_{activeSet S l}, \hat{Y}_{activeSet S (l-1)})` and conditioning
coordinates `(X_{condSet S l}, \hat{Y}_{condSet S (l-1)}, Y_{d-1})`. -/
def stageSplitEquiv (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ) :
    ((∀ i : ↥(P.prefixParts l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.prefixParts (l - 1)}, Yhat i.val.val) ×
      Y (destNode d hd)) ≃
    ((∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) ×
    ((∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
      Y (destNode d hd)) :=
  let eX := (piFinsetCongr (α := X) (activeSet_union_condSet P S l).symm).trans
    (piFinsetUnionEquiv (α := X) (disjoint_activeSet_condSet P S l))
  let eY := (yhatSubCongr (Yhat := Yhat) (activeSet_union_condSet P S (l - 1)).symm).trans
    (yhatSubUnionEquiv (Yhat := Yhat) (disjoint_activeSet_condSet P S (l - 1)))
  { toFun := fun z ↦ (((eX z.1).1, (eY z.2.1).1), ((eX z.1).2, (eY z.2.1).2, z.2.2))
    invFun := fun p ↦ (eX.symm (p.1.1, p.2.1), eY.symm (p.1.2, p.2.2.1), p.2.2.2)
    left_inv := fun ⟨_, _, _⟩ ↦ by simp
    right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ by simp }

/-- Evaluating `stageSplitEquiv` on `(xSubRV (P.prefixParts l) ω, yhatSubRV (P.prefixParts (l - 1))
ω, yd)` separates active and conditioning coordinate projections. -/
@[simp] theorem stageSplitEquiv_apply_subRV (P : OrderedRelayPartition d) (S : Finset (Fin d))
    (l : ℤ) (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val))
    (yd : Y (destNode d hd)) :
    stageSplitEquiv hd P S l
        (xSubRV (P.prefixParts l) ω, yhatSubRV (P.prefixParts (l - 1)) ω, yd) =
      ((xSubRV (P.activeSet S l) ω, yhatSubRV (P.activeSet S (l - 1)) ω),
        (xSubRV (P.condSet S l) ω, yhatSubRV (P.condSet S (l - 1)) ω, yd)) := by
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)) <;>
    simp [stageSplitEquiv]

/-- Evaluating `stageSplitEquiv` on `stageProj hd P l ω` yields the active/conditioning split of
coordinate projections. -/
theorem stageSplitEquiv_apply_stageProj (P : OrderedRelayPartition d) (S : Finset (Fin d))
    (l : ℤ) (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    stageSplitEquiv hd P S l (stageProj hd P l ω) =
      ((xSubRV (P.activeSet S l) ω, yhatSubRV (P.activeSet S (l - 1)) ω),
        (xSubRV (P.condSet S l) ω, yhatSubRV (P.condSet S (l - 1)) ω, yDestRV hd ω)) := by
  rw [stageProj_apply, stageSplitEquiv_apply_subRV]

section StageSplitSymm
variable (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ)
  (u : (∀ i : ↥(P.activeSet S l), X i.val) ×
    (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val))
  (v : (∀ i : ↥(P.condSet S l), X i.val) ×
    (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd))
/-- Inverse evaluation of `stageSplitEquiv` on an `X`-coordinate in `P.activeSet S l`. -/
@[simp] theorem stageSplitEquiv_symm_apply_x_active (i : ↥(P.prefixParts l))
    (hi : i.val ∈ P.activeSet S l) : ((stageSplitEquiv hd P S l).symm (u, v)).1 i =
        u.1 ⟨i.val, hi⟩ :=
  by simp [stageSplitEquiv, hi]

/-- Inverse evaluation of `stageSplitEquiv` on an `X`-coordinate in `P.condSet S l`. -/
@[simp] theorem stageSplitEquiv_symm_apply_x_cond (i : ↥(P.prefixParts l))
    (hi : i.val ∈ P.condSet S l) : ((stageSplitEquiv hd P S l).symm (u, v)).1 i = v.1 ⟨i.val, hi⟩ :=
  by simp [stageSplitEquiv, hi]

/-- Inverse evaluation of `stageSplitEquiv` on a `\hat{Y}`-coordinate in `P.activeSet S (l - 1)`. -/
@[simp] theorem stageSplitEquiv_symm_apply_yhat_active
    (i : {i : relayNodes d // i.val ∈ P.prefixParts (l -
        1)}) (hi : i.val.val ∈ P.activeSet S (l - 1)) :
    ((stageSplitEquiv hd P S l).symm (u, v)).2.1 i = u.2 ⟨i.val, hi⟩ := by
  simp [stageSplitEquiv, hi]

/-- Inverse evaluation of `stageSplitEquiv` on a `\hat{Y}`-coordinate in `P.condSet S (l - 1)`. -/
@[simp] theorem stageSplitEquiv_symm_apply_yhat_cond
    (i : {i : relayNodes d // i.val ∈ P.prefixParts (l - 1)}) (hi : i.val.val ∈ P.condSet S (l -
        1)) :
    ((stageSplitEquiv hd P S l).symm (u, v)).2.1 i = v.2.1 ⟨i.val, hi⟩ := by
  simp [stageSplitEquiv, hi]

/-- Inverse evaluation of `stageSplitEquiv` on the destination output coordinate `Y_{d-1}`. -/
@[simp] theorem stageSplitEquiv_symm_apply_yDest :
    ((stageSplitEquiv hd P S l).symm (u, v)).2.2 = v.2.2 := by rfl
end StageSplitSymm
end StageMarginals

/-! ### Wrong-codeword stage channel and single-stage packing bound -/

section StagePacking
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Wrong-codeword stage channel generating independent `X_{activeSet S l}` from `pX` and
`\hat{Y}_{activeSet S (l - 1)}` from `cfYhatGivenX` conditioned on the already-known
`X_{activeSet S (l - 1)}` extracted from `X_{condSet S l}`. -/
def stageWrongChannel (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ) :
    DiscreteChannel
      ((∀ i : ↥(P.condSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l -
            1)}, Yhat i.val.val) × Y (destNode d hd))
      ((∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) :=
  fun v ↦
    channelJointPMF
      (PMF.pi fun i : ↥(P.activeSet S l) ↦
        pX ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩)
      (fun _ ↦ PMF.pi fun i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)} ↦
        cfYhatGivenX hd pX1 pX pYhat W i.val
          (v.1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩))

/-- Pointwise evaluation of `stageWrongChannel`. -/
@[simp] theorem stageWrongChannel_apply (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ)
    (v : (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd))
    (u : (∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) :
    stageWrongChannel hd pX1 pX pYhat W P S l v u =
      (∏ i : ↥(P.activeSet S l),
        pX ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩
          (u.1 i)) *
      (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
        cfYhatGivenX hd pX1 pX pYhat W i.val
          (v.1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩) (u.2 i)) := by
  rw [stageWrongChannel, channelJointPMF_apply_prod, PMF.pi_apply, PMF.pi_apply]

/-- Block-extension factorization of `stageWrongChannel` across active `X` and `\hat{Y}`
coordinates. -/
theorem dmcExtend_stageWrongChannel_apply (P : OrderedRelayPartition d)
    (S : Finset (Fin d)) (l : ℤ) (n : ℕ)
    (v : Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd))
    (u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) :
    dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) v u =
      (∏ i : ↥(P.activeSet S l),
        PMF.pi (fun _ : Fin n ↦
          pX ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩)
          (fun t ↦ (u t).1 i)) *
      (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
          (fun t ↦ (v t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
          (fun t ↦ (u t).2 i)) := by
  rw [dmcExtend_apply, PMF.pi_apply]
  simp_rw [stageWrongChannel_apply, Finset.prod_mul_distrib, dmcExtend_apply, PMF.pi_apply]
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ)
    (t := (Finset.univ : Finset {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}))]

private lemma map_swap_relay_pair (i : relayNodes d) (c : Yhat i.val) (a : X i.val) :
    ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.2.2 i, ω.1 i.val))) (c, a) =
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  have hiff : ((c, a) = (ω.2.2 i, ω.1 i.val)) ↔ ((a, c) = (ω.1 i.val, ω.2.2 i)) := by
    simp [Prod.mk.injEq, and_comm]
  by_cases h : (a, c) = (ω.1 i.val, ω.2.2 i)
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

section PackingBound
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

/-- Nonnegative sensitivity constant governing the `δ`-perturbation in
`stageWrongCodewordPacking_le`. -/
def stagePackingConst (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ) : ℝ :=
  let Q := cfJointPMF hd pX1 pX pYhat W
  let Qsplit := (stageMarginalPMF hd Q P l).map (stageSplitEquiv hd P S l)
  let _ : Nonempty ((∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) :=
    ⟨(xSubRV (P.activeSet S l) Q.support_nonempty.some,
      yhatSubRV (P.activeSet S (l - 1)) Q.support_nonempty.some)⟩
  let N : ℝ := (Fintype.card (((∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) ×
      ((∀ i : ↥(P.condSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
        Y (destNode d hd))) : ℝ)
  N * (∑ i : ↥(P.activeSet S l), marginalLogConst
      (pX ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·)
              (P.activeSet_def S l)) i.property)).2⟩)) +
    N * (∑ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
      condLogConst (Q.map fun ω ↦ (ω.2.2 i.val, ω.1 i.val.val))
          (cfYhatGivenX hd pX1 pX pYhat W i.val)) +
    condLogConst Qsplit (condChannelOfPMF Qsplit)

/-- `stagePackingConst` is nonnegative. -/
theorem stagePackingConst_nonneg (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ) :
    0 ≤ stagePackingConst hd pX1 pX pYhat W P S l := by
  unfold stagePackingConst
  refine add_nonneg (add_nonneg ?_ ?_) (condLogConst_nonneg _ _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ marginalLogConst_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ condLogConst_nonneg _ _)

private lemma sum_activeSet_eq_sum_relayNodes (P : OrderedRelayPartition d) (S : Finset (Fin d))
    (l : ℤ) (f : relayNodes d → ℝ) :
    (∑ i : ↥(P.activeSet S l),
        f ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·)
              (P.activeSet_def S l)) i.property)).2⟩) =
      ∑ i : relayNodes d, if i.val ∈ P.activeSet S l then f i else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun i _ ↦ ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
    (fun i₁ _ i₂ _ h ↦ Subtype.ext (congrArg (fun x : relayNodes d ↦ x.val) h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_yhatSub_eq_sum_relayNodes (A : Finset (Fin d)) (f : relayNodes d → ℝ) :
    (∑ i : {i : relayNodes d // i.val ∈ A}, f i.val) =
      ∑ i : relayNodes d, if i.val ∈ A then f i else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i.val)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
    (fun i₁ _ i₂ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma stageWrongChannel_toReal_le_of_mem_strongTypicalSet
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (v : Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd))
    (u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val))
    (huv : (fun t ↦ (u t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd
      ((stageMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W) P l).map
        (stageSplitEquiv hd P S l)) n δ) :
    (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) v u).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) *
        ((∑ i : relayNodes d, if i.val ∈ P.activeSet S l then
            entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 i.val) else 0) +
          (∑ i : relayNodes d, if i.val ∈ P.activeSet S (l - 1) then
            condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
              (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0) -
          (Fintype.card (((∀ i : ↥(P.activeSet S l), X i.val) ×
              (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) ×
            ((∀ i : ↥(P.condSet S l), X i.val) ×
              (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
              Y (destNode d hd))) : ℝ) *
            ((∑ i : ↥(P.activeSet S l), marginalLogConst (pX ⟨i.val,
                P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·)
              (P.activeSet_def S l)) i.property)).2⟩)) +
              (∑ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
                condLogConst ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
                    (ω.2.2 i.val, ω.1 i.val.val))
                  (cfYhatGivenX hd pX1 pX pYhat W i.val))) * δ)) := by
  let Q := cfJointPMF hd pX1 pX pYhat W
  let Qsplit := (stageMarginalPMF hd Q P l).map (stageSplitEquiv hd P S l)
  let N : ℝ := (Fintype.card (((∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) ×
      ((∀ i : ↥(P.condSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
        Y (destNode d hd))) : ℝ)
  have hQsplit : Qsplit = Q.map (fun ω ↦
      ((xSubRV (P.activeSet S l) ω, yhatSubRV (P.activeSet S (l - 1)) ω),
        (xSubRV (P.condSet S l) ω, yhatSubRV (P.condSet S (l - 1)) ω, yDestRV hd ω))) := by
    rw [show Qsplit = (Q.map (stageProj hd P l)).map (stageSplitEquiv hd P S l) from rfl,
      PMF.map_comp]
    congr 1; funext ω; exact stageSplitEquiv_apply_stageProj hd P S l ω
  have hX_fac : ∀ i : ↥(P.activeSet S l),
      (PMF.pi (fun _ : Fin n ↦ pX ⟨i.val,
        P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩)
        (fun t ↦ (u t).1 i)).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (entropyRVBits Q (fun ω ↦ ω.1 i.val) - marginalLogConst (pX ⟨i.val,
        P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·)
              (P.activeSet_def S l)) i.property)).2⟩) *
        (N * δ))) := by
    intro i
    let ri : relayNodes d :=
      ⟨i.val, P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩
    let fX : ((∀ j : ↥(P.activeSet S l), X j.val) ×
        (∀ j : {j : relayNodes d // j.val ∈ P.activeSet S (l - 1)}, Yhat j.val.val)) ×
      ((∀ j : ↥(P.condSet S l), X j.val) ×
        (∀ j : {j : relayNodes d // j.val ∈ P.condSet S (l - 1)}, Yhat j.val.val) ×
        Y (destNode d hd)) → X i.val := fun p ↦ p.1.1 i
    have hmap : Qsplit.map fX = pX ri := by
      rw [hQsplit, PMF.map_comp]
      have hfn : (fX ∘ fun ω ↦ ((xSubRV (P.activeSet S l) ω, yhatSubRV (P.activeSet S (l - 1)) ω),
            (xSubRV (P.condSet S l) ω, yhatSubRV (P.condSet S (l - 1)) ω, yDestRV hd ω))) =
          fun ω ↦ ω.1 ri.val := funext fun ω ↦ xSubRV_apply (P.activeSet S l) ω i
      rw [hfn]; exact cfJointPMF_map_x_relay hd pX1 pX pYhat W ri
    have htyp : (fun t ↦ (u t).1 i) ∈ strongTypicalSet (pX ri) n (N * δ) := by
      have h := @strongTypicalSet_map _ _ _ instDecidableEqProd _ _ _ _ _ huv fX
      rwa [hmap] at h
    have hbd := (pmf_pi_toReal_bounds_of_mem_strongTypicalSet (pX ri) hn htyp).2
    have hH : entropyRVBits (pX ri) id = entropyRVBits Q (fun ω ↦ ω.1 i.val) := by
      rw [entropyRVBits_def, entropyRVBits_def, PMF.map_id,
        cfJointPMF_map_x_relay hd pX1 pX pYhat W ri]
    rwa [hH] at hbd
  have hY_fac : ∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
      (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
        (fun t ↦ (v t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
        (fun t ↦ (u t).2 i)).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (condEntropyRVBits Q (fun ω ↦ ω.2.2 i.val) (fun ω ↦ ω.1 i.val.val) -
        condLogConst (Q.map fun ω ↦ (ω.2.2 i.val, ω.1 i.val.val))
          (cfYhatGivenX hd pX1 pX pYhat W i.val) * (N * δ))) := by
    intro i
    let fY : ((∀ j : ↥(P.activeSet S l), X j.val) ×
        (∀ j : {j : relayNodes d // j.val ∈ P.activeSet S (l - 1)}, Yhat j.val.val)) ×
      ((∀ j : ↥(P.condSet S l), X j.val) ×
        (∀ j : {j : relayNodes d // j.val ∈ P.condSet S (l - 1)}, Yhat j.val.val) ×
        Y (destNode d hd)) → Yhat i.val.val × X i.val.val :=
      fun p ↦ (p.1.2 i, p.2.1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
    let Qpair := Q.map fun ω ↦ (ω.2.2 i.val, ω.1 i.val.val)
    have hmap : Qsplit.map fY = Qpair := by
      rw [hQsplit, PMF.map_comp]; congr 1; funext ω
      exact Prod.ext (yhatSubRV_apply (P.activeSet S (l - 1)) ω i)
        (xSubRV_apply (P.condSet S l) ω ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
    have htyp : (fun t ↦ ((u t).2 i,
        (v t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)) ∈
        strongTypicalSet Qpair n (N * δ) := by
      have h := @strongTypicalSet_map _ _ _ instDecidableEqProd _ _ _ _ _ huv fY
      rwa [hmap] at h
    have hK : ∀ (c : Yhat i.val.val) (a : X i.val.val), Qpair (c, a) ≠ 0 →
        Qpair.map Prod.snd a * cfYhatGivenX hd pX1 pX pYhat W i.val a c = Qpair (c, a) := by
      intro c a _
      have hsnd : Qpair.map Prod.snd = pX i.val := by
        rw [show Qpair = Q.map fun ω ↦ (ω.2.2 i.val, ω.1 i.val.val) from rfl, PMF.map_comp]
        exact cfJointPMF_map_x_relay hd pX1 pX pYhat W i.val
      rw [hsnd, cfYhatGivenX_mul_pX, map_swap_relay_pair]
    have hbd := (dmcExtend_toReal_bounds_of_mem_strongTypicalSet Qpair
      (cfYhatGivenX hd pX1 pX pYhat W i.val) hK hn htyp).2
    have hH : condEntropyRVBits Qpair Prod.fst Prod.snd =
        condEntropyRVBits Q (fun ω ↦ ω.2.2 i.val) (fun ω ↦ ω.1 i.val.val) := by
      rw [condEntropyRVBits_def, condEntropyRVBits_def,
        show Qpair.map (fun p : Yhat i.val.val × X i.val.val ↦ (p.1, p.2)) =
            Qpair from PMF.map_id Qpair]
    rwa [hH] at hbd
  rw [dmcExtend_stageWrongChannel_apply, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  calc (∏ i : ↥(P.activeSet S l), (PMF.pi (fun _ : Fin n ↦ pX ⟨i.val,
            P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·) (P.activeSet_def S l)) i.property)).2⟩)
            (fun t ↦ (u t).1 i)).toReal) *
        (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
          (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
            (fun t ↦ (v t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
            (fun t ↦ (u t).2 i)).toReal)
      ≤ (∏ i : ↥(P.activeSet S l),
          (2 : ℝ) ^ (-(n : ℝ) * (entropyRVBits Q (fun ω ↦ ω.1 i.val) - marginalLogConst (pX ⟨i.val,
            P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·)
              (P.activeSet_def S l)) i.property)).2⟩) *
            (N * δ)))) *
        (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
          (2 : ℝ) ^ (-(n : ℝ) * (condEntropyRVBits Q (fun ω ↦ ω.2.2 i.val) (fun ω ↦ ω.1 i.val.val) -
            condLogConst (Q.map fun ω ↦ (ω.2.2 i.val, ω.1 i.val.val))
              (cfYhatGivenX hd pX1 pX pYhat W i.val) * (N * δ)))) :=
        mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ hX_fac i)
          (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ hY_fac i)
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos (by norm_num) _).le)
    _ = (2 : ℝ) ^ (-(n : ℝ) *
          ((∑ i : relayNodes d, if i.val ∈ P.activeSet S l then
              entropyRVBits Q (fun ω ↦ ω.1 i.val) else 0) +
            (∑ i : relayNodes d, if i.val ∈ P.activeSet S (l - 1) then
              condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0) -
            N * ((∑ i : ↥(P.activeSet S l), marginalLogConst (pX ⟨i.val,
                P.partSet_subset_relay l
          (Finset.mem_inter.mp (Eq.mp (congrArg (i.val ∈ ·)
              (P.activeSet_def S l)) i.property)).2⟩)) +
              (∑ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
                condLogConst (Q.map fun ω ↦ (ω.2.2 i.val, ω.1 i.val.val))
                  (cfYhatGivenX hd pX1 pX pYhat W i.val))) * δ)) := by
        rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          sum_activeSet_eq_sum_relayNodes P S l (fun i ↦ entropyRVBits Q (fun ω ↦ ω.1 i.val)),
          sum_yhatSub_eq_sum_relayNodes (P.activeSet S (l - 1))
            (fun i ↦ condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val))]
        congr 1; ring

/-- **Single-stage wrong-codeword packing bound** for layered compress-forward decoding at stage
`l : ℤ` and error subset `S : Finset (Fin d)`. -/
theorem stageWrongCodewordPacking_le
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (v : Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd))
    [DecidablePred (· ∈ strongTypicalSet
      (stageMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W) P l) n δ)] :
    (∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
        if (fun t ↦ (stageSplitEquiv hd P S l).symm (u t, v t)) ∈
            strongTypicalSet (stageMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W) P l) n δ then
          (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) v u).toReal
        else 0) ≤
      (2 : ℝ) ^ (-(n : ℝ) *
        ((∑ i : relayNodes d, if i.val ∈ P.activeSet S l then
            entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 i.val) else 0) +
          (∑ i : relayNodes d, if i.val ∈ P.activeSet S (l - 1) then
            condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
              (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0) -
          stageCondEntropy P.three_le (cfJointPMF hd pX1 pX pYhat W)
            (P.activeSet S) (P.condSet S) l -
          stagePackingConst hd pX1 pX pYhat W P S l * δ)) := by
  let Q := cfJointPMF hd pX1 pX pYhat W
  let Ql := stageMarginalPMF hd Q P l
  let e := stageSplitEquiv (X := X) (Y := Y) (Yhat := Yhat) hd P S l
  let Qsplit := Ql.map e
  let _ : Nonempty ((∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) :=
    ⟨(xSubRV (P.activeSet S l) Q.support_nonempty.some,
      yhatSubRV (P.activeSet S (l - 1)) Q.support_nonempty.some)⟩
  let _ : DecidablePred (· ∈ @strongTypicalSet _ instDecidableEqProd Qsplit n δ) :=
    Classical.decPred _
  have hsum_eq :
      (∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
        if (fun t ↦ e.symm (u t, v t)) ∈ strongTypicalSet Ql n δ then
          (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) v u).toReal else 0) =
      ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
        if (fun t ↦ (u t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd Qsplit n δ then
          (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) v u).toReal else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hiff : (fun t ↦ e.symm (u t, v t)) ∈ strongTypicalSet Ql n δ ↔
        (fun t ↦ (u t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd Qsplit n δ := by
      have h := (@strongTypicalSet_comp_equiv _ _ _ instDecidableEqProd Ql n δ e
        (fun t ↦ e.symm (u t, v t))).symm
      have hfun : (fun t ↦ e (e.symm (u t, v t))) = fun t ↦ (u t, v t) :=
        funext fun t ↦ e.apply_symm_apply _
      rwa [hfun] at h
    by_cases h : (fun t ↦ (u t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd Qsplit n δ
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  rw [hsum_eq]
  have hpack := sum_dmcExtend_strongTypicalSet_le (δ := δ) Qsplit
    (stageWrongChannel hd pX1 pX pYhat W P S l) hn _ v
    (fun u hu ↦ stageWrongChannel_toReal_le_of_mem_strongTypicalSet hd pX1 pX pYhat W P S l
      hn v u hu)
  have hcond : condEntropyRVBits Qsplit Prod.fst Prod.snd =
      stageCondEntropy P.three_le Q (P.activeSet S) (P.condSet S) l := by
    rw [condEntropyRVBits_def, stageCondEntropy_def, condEntropyRVBits_def]
    congr 2
    rw [show Qsplit.map (fun p ↦ (p.1, p.2)) = Qsplit from PMF.map_id Qsplit,
      show Qsplit = (Q.map (stageProj hd P l)).map e from rfl, PMF.map_comp]
    congr 1; funext ω; exact stageSplitEquiv_apply_stageProj hd P S l ω
  refine hpack.trans_eq ?_
  rw [hcond]; congr 1; unfold stagePackingConst; ring

end PackingBound
end StagePacking

/-! ### Ordered-partition multi-stage product packing bound -/

section OrderedPartitionPacking
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Uniform sensitivity constant across all relay subsets `S ⊆ relayNodes d` and stages
`l ∈ [0, P.numStages]` for `orderedPartitionWrongWavePacking_le`. -/
def orderedPartitionPackingConst (P : OrderedRelayPartition d) : ℝ :=
  ∑ S ∈ (relayNodes d).powerset,
    ∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ), stagePackingConst hd pX1 pX pYhat W P S l

/-- Definitional unfolding of `orderedPartitionPackingConst`. -/
lemma orderedPartitionPackingConst_def (P : OrderedRelayPartition d) :
    orderedPartitionPackingConst hd pX1 pX pYhat W P =
      ∑ S ∈ (relayNodes d).powerset,
        ∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
          stagePackingConst hd pX1 pX pYhat W P S l := by rfl

/-- `orderedPartitionPackingConst` is nonnegative. -/
theorem orderedPartitionPackingConst_nonneg (P : OrderedRelayPartition d) :
    0 ≤ orderedPartitionPackingConst hd pX1 pX pYhat W P := by
  rw [orderedPartitionPackingConst_def]
  exact Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ stagePackingConst_nonneg hd pX1 pX pYhat W P _ _

private lemma prefixParts_subset_relayNodes (P : OrderedRelayPartition d) (k : ℤ) :
    P.prefixParts k ⊆ relayNodes d := fun _ hx ↦ by
  rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion] at hx
  obtain ⟨q, _, hxq⟩ := hx; exact P.partSet_subset_relay q hxq

private lemma activeSet_eq_empty_of_subset_prefixParts (P : OrderedRelayPartition d)
    {S : Finset (Fin d)} {w k : ℤ} (hS : S ⊆ P.prefixParts w) (hwk : w < k) :
    P.activeSet S k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter] at hx
  have hpre := hS hx.1
  rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion] at hpre
  obtain ⟨q, hq, hxq⟩ := hpre
  have hqw : q ≤ w := (Finset.mem_Icc.mp hq).2
  exact Finset.disjoint_left.mp (partSet_disjoint P (by omega : q ≠ k)) hxq hx.2

/-- **Multi-stage ordered-partition product packing bound**: for any wave index `w : ℕ` and relay
error subset `S ⊆ P.prefixParts w`, the product of stagewise wrong-codeword packing probabilities
over `l ∈ [0, min(P.numStages, w + 1)]` is at most
`2 ^ (-n * (orderedPartitionRateBound Q P S - orderedPartitionPackingConst ... * δ))`. -/
theorem orderedPartitionWrongWavePacking_le
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    (P : OrderedRelayPartition d) (w : ℕ) {S : Finset (Fin d)}
    (hS : S ⊆ P.prefixParts (w : ℤ)) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (v : ∀ l : ℤ, Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd))
    [∀ l : ℤ, DecidablePred (· ∈ strongTypicalSet
      (stageMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W) P l) n δ)] :
    (∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)),
      ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
        if (fun t ↦ (stageSplitEquiv hd P S l).symm (u t, v l t)) ∈
            strongTypicalSet (stageMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W) P l) n δ then
          (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) (v l) u).toReal else 0) ≤
      (2 : ℝ) ^ (-(n : ℝ) *
        (orderedPartitionRateBound (cfJointPMF hd pX1 pX pYhat W) P S -
          orderedPartitionPackingConst hd pX1 pX pYhat W P * δ)) := by
  let Q := cfJointPMF hd pX1 pX pYhat W
  let Iw := Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1))
  let Ifull := Finset.Icc (0 : ℤ) (P.numStages : ℤ)
  have hIsub : Iw ⊆ Ifull := Finset.Icc_subset_Icc_right (min_le_left _ _)
  let E : ℤ → ℝ := fun l ↦
    (∑ i : relayNodes d, if i.val ∈ P.activeSet S l then
        entropyRVBits Q (fun ω ↦ ω.1 i.val) else 0) +
      (∑ i : relayNodes d, if i.val ∈ P.activeSet S (l - 1) then
        condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0) -
      stageCondEntropy P.three_le Q (P.activeSet S) (P.condSet S) l
  have hprod :
      (∏ l ∈ Iw, ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
            (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
          if (fun t ↦ (stageSplitEquiv hd P S l).symm (u t, v l t)) ∈
              strongTypicalSet (stageMarginalPMF hd Q P l) n δ then
            (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) (v l) u).toReal else 0) ≤
      ∏ l ∈ Iw,
        (2 : ℝ) ^ (-(n : ℝ) * (E l - stagePackingConst hd pX1 pX pYhat W P S l * δ)) := by
    refine Finset.prod_le_prod₀ (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
      (fun l _ ↦ stageWrongCodewordPacking_le hd pX1 pX pYhat W P S l hn (v l))
    split_ifs <;> positivity
  have hsumE : ∑ l ∈ Iw, E l = orderedPartitionRateBound Q P S := by
    rw [← sum_stage_wrong_exponent_eq_orderedPartitionRateBound Q P S]
    refine Finset.sum_subset hIsub fun l hl hnot ↦ ?_
    have hl0 : 0 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlhi : (w : ℤ) + 1 < l := by
      have h1 : ¬(0 ≤ l ∧ l ≤ min (P.numStages : ℤ) ((w : ℤ) + 1)) := by simpa [Iw] using hnot
      have h2 := (Finset.mem_Icc.mp hl).2; omega
    have hact1 : P.activeSet S l = ∅ := activeSet_eq_empty_of_subset_prefixParts P hS (by omega)
    have hact0 : P.activeSet S (l - 1) = ∅ :=
      activeSet_eq_empty_of_subset_prefixParts P hS (by omega)
    have hstage0 : stageCondEntropy P.three_le Q (P.activeSet S) (P.condSet S) l = 0 :=
      stageCondEntropy_eq_zero_of_empty Q P.three_le (P.activeSet S) (P.condSet S) l hact1 hact0
    simp [E, hact1, hact0, hstage0]
  have hconst_le :
      ∑ l ∈ Iw, stagePackingConst hd pX1 pX pYhat W P S l ≤
        orderedPartitionPackingConst hd pX1 pX pYhat W P := by
    have hSrel : S ∈ (relayNodes d).powerset :=
      Finset.mem_powerset.mpr (hS.trans (prefixParts_subset_relayNodes P (w : ℤ)))
    calc ∑ l ∈ Iw, stagePackingConst hd pX1 pX pYhat W P S l
        ≤ ∑ l ∈ Ifull, stagePackingConst hd pX1 pX pYhat W P S l :=
          Finset.sum_le_sum_of_subset_of_nonneg hIsub
            fun l _ _ ↦ stagePackingConst_nonneg hd pX1 pX pYhat W P S l
      _ ≤ orderedPartitionPackingConst hd pX1 pX pYhat W P :=
          Finset.single_le_sum (f := fun S' ↦
              ∑ l ∈ Ifull, stagePackingConst hd pX1 pX pYhat W P S' l)
            (fun S' _ ↦ Finset.sum_nonneg fun l _ ↦
              stagePackingConst_nonneg hd pX1 pX pYhat W P S' l) hSrel
  refine hprod.trans ?_
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsumE]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hmul : (∑ l ∈ Iw, stagePackingConst hd pX1 pX pYhat W P S l) * δ ≤
      orderedPartitionPackingConst hd pX1 pX pYhat W P * δ :=
    mul_le_mul_of_nonneg_right hconst_le hδ
  dsimp only [Q]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
end OrderedPartitionPacking

/-! ### Phase-2 source wrong-message packing bound -/

section SourcePacking
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
/-- Phase-2 source-decoding projection extracting `(X_0, (X_{\mathcal{R}(d)},
\hat{Y}_{\mathcal{R}(d)}, Y_{d-1}))` from a network sample `ω`. -/
def sourceProj (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    X (sourceNode d hd) × ((∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd)) :=
  (ω.1 (sourceNode d hd), (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω, yDestRV hd ω))

/-- Pointwise evaluation of `sourceProj`. -/
@[simp] theorem sourceProj_apply
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    sourceProj hd ω =
      (ω.1 (sourceNode d hd),
        (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω, yDestRV hd ω)) := by rfl

/-- Phase-2 source-decoding marginal `Q.map (sourceProj hd)`. -/
def sourceMarginalPMF
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val))) :
    PMF (X (sourceNode d hd) × ((∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd))) :=
  Q.map (sourceProj hd)

/-- Definitional unfolding of `sourceMarginalPMF`. -/
lemma sourceMarginalPMF_def
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val))) :
    sourceMarginalPMF hd Q = Q.map (sourceProj hd) := by rfl

section SourcePackingBound
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Nonnegative sensitivity constant governing the `δ`-perturbation in
`sourceWrongMsgPacking_le`. -/
def sourcePackingConst : ℝ :=
  let Q := cfJointPMF hd pX1 pX pYhat W
  let Qsrc := sourceMarginalPMF hd Q
  let _ : Nonempty (X (sourceNode d hd)) := ⟨Q.support_nonempty.some.1 (sourceNode d hd)⟩
  let Nsrc : ℝ := (Fintype.card (X (sourceNode d hd) × ((∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd))) : ℝ)
  Nsrc * marginalLogConst pX1 + condLogConst Qsrc (condChannelOfPMF Qsrc)

/-- `sourcePackingConst` is nonnegative. -/
theorem sourcePackingConst_nonneg : 0 ≤ sourcePackingConst hd pX1 pX pYhat W := by
  unfold sourcePackingConst
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (marginalLogConst_nonneg _))
    (condLogConst_nonneg _ _)

/-- **Phase-2 source wrong-message packing bound**: given any known relay-and-destination tuple
`v`, the total `pX1^n`-probability of source codewords `x₀` jointly `δ`-strongly typical with `v`
under `sourceMarginalPMF hd (cfJointPMF ...)` is at most
`2 ^ (-n * (I(X_0; \hat{Y}_{\mathcal{R}(d)}, Y_{d-1} | X_{\mathcal{R}(d)}) - C * δ))`. -/
theorem sourceWrongMsgPacking_le
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (v : Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd))
    [DecidablePred (· ∈ @strongTypicalSet _ instDecidableEqProd
      (sourceMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W)) n δ)] :
    (∑ x₀ : Fin n → X (sourceNode d hd),
        if (fun t ↦ (x₀ t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd
            (sourceMarginalPMF hd (cfJointPMF hd pX1 pX pYhat W)) n δ then
          (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal else 0) ≤
      (2 : ℝ) ^ (-(n : ℝ) *
        (condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
            (fun ω ↦ ω.1 (sourceNode d hd))
            (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
            (xSubRV (relayNodes d)) -
          sourcePackingConst hd pX1 pX pYhat W * δ)) := by
  let Q := cfJointPMF hd pX1 pX pYhat W
  let Qsrc := sourceMarginalPMF hd Q
  let _ : Nonempty (X (sourceNode d hd)) := ⟨Q.support_nonempty.some.1 (sourceNode d hd)⟩
  let Nsrc : ℝ := (Fintype.card (X (sourceNode d hd) × ((∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd))) : ℝ)
  have hwrong : ∀ x₀ : Fin n → X (sourceNode d hd),
      (fun t ↦ (x₀ t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd Qsrc n δ →
        (dmcExtend n (fun _ ↦ pX1) v x₀).toReal ≤
          (2 : ℝ) ^ (-(n : ℝ) * (entropyRVBits pX1 id - marginalLogConst pX1 * (Nsrc * δ))) := by
    intro x₀ hx₀
    have hmap : Qsrc.map Prod.fst = pX1 := by
      rw [show Qsrc = Q.map (sourceProj hd) from rfl, PMF.map_comp]
      exact cfJointPMF_map_x_source hd pX1 pX pYhat W
    have htyp : x₀ ∈ strongTypicalSet pX1 n (Nsrc * δ) := by
      have h := @strongTypicalSet_map _ _ _ instDecidableEqProd _ _ _ _ _ hx₀ Prod.fst
      rwa [hmap] at h
    exact (pmf_pi_toReal_bounds_of_mem_strongTypicalSet pX1 hn htyp).2
  have hpack := sum_dmcExtend_strongTypicalSet_le (δ := δ) Qsrc (fun _ ↦ pX1) hn
    (entropyRVBits pX1 id - marginalLogConst pX1 * (Nsrc * δ)) v hwrong
  have hcond : condEntropyRVBits Qsrc Prod.fst Prod.snd =
      condEntropyRVBits Q (fun ω ↦ ω.1 (sourceNode d hd))
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω, yDestRV hd ω)) := by
    rw [condEntropyRVBits_def, condEntropyRVBits_def,
      show Qsrc.map (fun p ↦ (p.1, p.2)) = Qsrc from PMF.map_id Qsrc,
      show Qsrc = Q.map (sourceProj hd) from sourceMarginalPMF_def hd Q]
    rfl
  refine hpack.trans_eq ?_
  rw [hcond, cfJointPMF_source_mi_eq_entropy_sub hd pX1 pX pYhat W]
  congr 1; unfold sourcePackingConst; ring

end SourcePackingBound
end SourcePacking

end PaperLib.InformationTheory
end
