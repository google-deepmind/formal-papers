module

public import PaperLib.InformationTheory.ChannelCoding.RelayCompressForward

import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Conditional Channel Laws and Stage-Sum Entropy Telescoping for Ordered Relay Partitions

Single-letter marginal, conditional-channel, and stage-telescoping identities for the factored
compress-forward joint distribution `cfJointPMF` and ordered relay partitions
`OrderedRelayPartition` over $d$-node discrete memoryless relay networks ($3 \le d$), proved under
standard Lean axioms.

## Main declarations

- `PaperLib.InformationTheory.cfJointPMF_map_x_source`,
  `PaperLib.InformationTheory.cfJointPMF_map_x_relay`,
  `PaperLib.InformationTheory.cfJointPMF_map_x_relays`,
  `PaperLib.InformationTheory.cfJointPMF_map_x_source_and_relays`,
  `PaperLib.InformationTheory.cfJointPMF_condEntropy_source_given_relays`,
  `PaperLib.InformationTheory.cfJointPMF_source_mi_eq_entropy_sub`.
- `PaperLib.InformationTheory.cfYhatGivenX`, `PaperLib.InformationTheory.cfYhatGivenX_apply`,
  `PaperLib.InformationTheory.cfYhatGivenX_apply_of_ne_zero`,
  `PaperLib.InformationTheory.cfYhatGivenX_mul_pX`,
  `PaperLib.InformationTheory.cfJointPMF_map_relay_triple`,
  `PaperLib.InformationTheory.cfJointPMF_condYhat_eq_pi`.
- `PaperLib.InformationTheory.stageOf`,
  `PaperLib.InformationTheory.mem_parts_stageOf`,
  `PaperLib.InformationTheory.stageOf_eq_iff`,
  `PaperLib.InformationTheory.partSet_disjoint`,
  `PaperLib.InformationTheory.mem_partSet_iff`,
  `PaperLib.InformationTheory.activeSet_disjoint`,
  `PaperLib.InformationTheory.biUnion_activeSet`,
  `PaperLib.InformationTheory.biUnion_activeSet_pred`,
  `PaperLib.InformationTheory.activeSet_pred_subset_condSet`,
  `PaperLib.InformationTheory.disjoint_activeSet_condSet`,
  `PaperLib.InformationTheory.activeSet_union_condSet`.
- `PaperLib.InformationTheory.stageCondEntropy_eq_zero_of_empty`,
  `PaperLib.InformationTheory.relayCondMI_eq_condEntropy_sub`,
  `PaperLib.InformationTheory.sum_stage_wrong_exponent_eq_orderedPartitionRateBound`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Marginals and conditional distributions of `cfJointPMF` -/

section FactoredMarginals

private lemma map_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (μ : ∀ i, PMF (α i)) (k : ι) :
    (PMF.pi μ).map (fun x ↦ x k) = μ k := by
  classical
  ext a
  rw [PMF.map_apply]
  have heq : (∑' x : ∀ i, α i, if a = x k then PMF.pi μ x else 0) =
      ∑' p : (∀ i : {i // i = k}, α i.val) × (∀ i : {i // i ≠ k}, α i.val),
        if a = p.1 ⟨k, rfl⟩ then
          PMF.pi (fun i : {i // i = k} ↦ μ i.val) p.1 *
            PMF.pi (fun j : {i // i ≠ k} ↦ μ j.val) p.2
        else 0 := by
    refine (Equiv.tsum_eq (piSubtypeSplitEquiv (fun i ↦ i = k)).symm _).symm.trans ?_
    refine tsum_congr fun p ↦ ?_
    simp only [piSubtypeSplitEquiv_symm_apply_pos (P := fun i ↦ i = k) p rfl]
    split_ifs with ha
    · rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Fintype.prod_subtype_mul_prod_subtype (p := fun i ↦ i = k)]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr (by ext x; simp) fun i _ ↦ ?_)
        (Finset.prod_congr (by ext x; simp) fun j _ ↦ ?_)
      · rw [piSubtypeSplitEquiv_symm_apply_pos (P := fun i ↦ i = k) p i.property]
      · rw [piSubtypeSplitEquiv_symm_apply_neg (P := fun i ↦ i = k) p j.property]
    · rfl
  rw [heq, tsum_prod (f := fun u v ↦
    if a = u ⟨k, rfl⟩ then
      PMF.pi (fun i : {i // i = k} ↦ μ i.val) u * PMF.pi (fun j : {i // i ≠ k} ↦ μ j.val) v
    else 0)]
  trans ∑' u : ∀ i : {i // i = k}, α i.val,
      if a = u ⟨k, rfl⟩ then PMF.pi (fun i : {i // i = k} ↦ μ i.val) u else 0
  · refine tsum_congr fun u ↦ ?_
    split_ifs with ha
    · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp
  · let u₀ : ∀ i : {i // i = k}, α i.val := fun i ↦ i.property.symm ▸ a
    rw [tsum_eq_single u₀]
    · simp only [u₀, ↓reduceIte, PMF.pi_apply]
      rw [Finset.prod_eq_single_of_mem ⟨k, rfl⟩ (Finset.mem_univ _)]
      intro ⟨j, hj⟩ _ hne; subst hj; exact False.elim (hne rfl)
    · intro u hu
      split_ifs with ha
      · exact False.elim (hu (funext fun ⟨i, hi⟩ ↦ by subst hi; exact ha.symm))
      · rfl

private def embedRelay {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*} [Unique (X (destNode d hd))]
    (x₀ : X (sourceNode d hd)) (xR : ∀ i : relayNodes d, X i.val) : ∀ i : Fin d, X i := fun i ↦
  if h1 : i = sourceNode d hd then h1 ▸ x₀
  else if hR : i ∈ relayNodes d then xR ⟨i, hR⟩
  else (show i = destNode d hd from
    ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸ default

private lemma embedRelay_source {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*}
    [Unique (X (destNode d hd))] (x₀ : X (sourceNode d hd))
    (xR : ∀ i : relayNodes d, X i.val) :
    embedRelay hd x₀ xR (sourceNode d hd) = x₀ := by
  simp [embedRelay]

private lemma embedRelay_relay {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*}
    [Unique (X (destNode d hd))] (x₀ : X (sourceNode d hd))
    (xR : ∀ i : relayNodes d, X i.val) (i : relayNodes d) :
    embedRelay hd x₀ xR i.val = xR i := by
  simp [embedRelay, show i.val ≠ sourceNode d hd from
    fun h ↦ sourceNode_notMem_relayNodes d hd (h ▸ i.property), i.property]

private lemma eq_embedRelay_iff {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*}
    [Unique (X (destNode d hd))] (x₀ : X (sourceNode d hd))
    (xR : ∀ i : relayNodes d, X i.val) (x : ∀ i : Fin d, X i) :
    (x (sourceNode d hd) = x₀ ∧ (fun i : relayNodes d ↦ x i.val) = xR) ↔
      x = embedRelay hd x₀ xR := by
  refine ⟨fun ⟨hx₀, hxR⟩ ↦ funext fun i ↦ ?_, fun h ↦ h ▸ ⟨embedRelay_source hd x₀ xR,
    funext (embedRelay_relay hd x₀ xR)⟩⟩
  rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hrel | rfl
  · rw [embedRelay_source, hx₀]
  · rw [embedRelay_relay hd x₀ xR ⟨i, hrel⟩, ← hxR]
  · exact Subsingleton.elim _ _

section PMFMarginals
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- Pushing `cfJointPMF` forward onto the source input coordinate recovers `pX1`. -/
@[simp] theorem cfJointPMF_map_x_source :
    (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ ω.1 (sourceNode d hd)) = pX1 := by
  have hcomp : (fun ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val) ↦ ω.1 (sourceNode d hd)) =
      (fun x : ∀ i : Fin d, X i ↦ x (sourceNode d hd)) ∘ Prod.fst := rfl
  rw [hcomp, ← PMF.map_comp, cfJointPMF_map_x, cfInputPMF_def, map_eval_pi]
  simp

/-- Pushing `cfJointPMF` forward onto any relay input coordinate `i` recovers `pX i`. -/
@[simp] theorem cfJointPMF_map_x_relay (i : relayNodes d) :
    (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ ω.1 i.val) = pX i := by
  have hcomp : (fun ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val) ↦ ω.1 i.val) =
      (fun x : ∀ j : Fin d, X j ↦ x i.val) ∘ Prod.fst := rfl
  rw [hcomp, ← PMF.map_comp, cfJointPMF_map_x, cfInputPMF_def, map_eval_pi]
  have hne : i.val ≠ sourceNode d hd := fun h ↦ sourceNode_notMem_relayNodes d hd (h ▸ i.property)
  simp [hne, i.property]

/-- Joint marginal of `(X_0, X_{\mathcal{R}(d)})` under `cfJointPMF` factors as
`pX1 x₀ * PMF.pi pX xR`. -/
theorem cfJointPMF_map_x_source_and_relays (x₀ : X (sourceNode d hd))
    (xR : ∀ i : relayNodes d, X i.val) :
    ((cfJointPMF hd pX1 pX pYhat W).map
      (fun ω ↦ (ω.1 (sourceNode d hd), xSubRV (relayNodes d) ω))) (x₀, xR) =
      pX1 x₀ * PMF.pi pX xR := by
  classical
  have hcomp : (fun ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val) ↦ (ω.1 (sourceNode d hd), xSubRV (relayNodes d) ω)) =
      (fun x : ∀ i : Fin d, X i ↦ (x (sourceNode d hd), fun i : relayNodes d ↦ x i.val)) ∘
        Prod.fst :=
    funext fun ω ↦ Prod.ext rfl (funext fun i ↦ xSubRV_apply (relayNodes d) ω i)
  rw [hcomp, ← PMF.map_comp, cfJointPMF_map_x, PMF.map_apply, tsum_eq_single (embedRelay hd x₀ xR)]
  · have heq : (x₀, xR) = (embedRelay hd x₀ xR (sourceNode d hd),
        fun i : relayNodes d ↦ embedRelay hd x₀ xR i.val) :=
      Prod.ext (embedRelay_source hd x₀ xR).symm
        (funext fun i ↦ (embedRelay_relay hd x₀ xR i).symm)
    simp only [heq, ↓reduceIte]
    rw [cfInputPMF_apply, embedRelay_source, PMF.pi_apply]
    simp_rw [embedRelay_relay]
  · intro x hx
    split_ifs with h
    · exact False.elim (hx ((eq_embedRelay_iff hd x₀ xR x).mp
        ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩))
    · rfl

/-- Pushing `cfJointPMF` forward onto the relay input tuple `xSubRV (relayNodes d)` recovers
`PMF.pi pX`. -/
@[simp] theorem cfJointPMF_map_x_relays :
    (cfJointPMF hd pX1 pX pYhat W).map (xSubRV (relayNodes d)) = PMF.pi pX := by
  ext xR
  have hcomp : (xSubRV (relayNodes d) : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val) → ∀ i : relayNodes d, X i.val) =
      Prod.snd ∘ fun ω ↦ (ω.1 (sourceNode d hd), xSubRV (relayNodes d) ω) := rfl
  rw [hcomp, ← PMF.map_comp, PMF.map_snd_apply]
  simp_rw [cfJointPMF_map_x_source_and_relays]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma cfJointPMF_relay_pair_tsum (i : relayNodes d) (a : X i.val) :
    (∑' c : Yhat i.val,
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c)) = pX i a := by
  rw [← PMF.map_fst_apply, PMF.map_comp]
  exact congrFun (congrArg DFunLike.coe (cfJointPMF_map_x_relay hd pX1 pX pYhat W i)) a

private lemma cfYhatGivenX_hasSum (i : relayNodes d) (a : X i.val) (ha : pX i a ≠ 0) :
    HasSum (fun c : Yhat i.val ↦
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) / pX i a) 1 := by
  have hsum : (∑' c : Yhat i.val,
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) / pX i a) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, cfJointPMF_relay_pair_tsum, ← div_eq_mul_inv,
      ENNReal.div_self ha (PMF.apply_ne_top _ _)]
  exact hsum ▸ CompleteLattice.summable.hasSum

/-- Conditional compression channel $p_{\hat{Y}_i \mid X_i}$ induced by `cfJointPMF` at relay `i`:
equals $P_{X_i, \hat{Y}_i}(a, c) / p_{X_i}(a)$ whenever $p_{X_i}(a) \ne 0$, and defaults to
`pYhat i (a, y₀)` on zero-probability inputs using a witness from `(cfJointPMF ...).support`. -/
def cfYhatGivenX (i : relayNodes d) : DiscreteChannel (X i.val) (Yhat i.val) :=
  fun a ↦
    if h : pX i a ≠ 0 then
      ⟨fun c ↦ ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) / pX i a,
        cfYhatGivenX_hasSum hd pX1 pX pYhat W i a h⟩
    else
      pYhat i (a, (cfJointPMF hd pX1 pX pYhat W).support_nonempty.some.2.1 i.val)

/-- Pointwise evaluation of `cfYhatGivenX`. -/
theorem cfYhatGivenX_apply (i : relayNodes d) (a : X i.val) (c : Yhat i.val) :
    cfYhatGivenX hd pX1 pX pYhat W i a c =
      if pX i a ≠ 0 then
        ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) / pX i a
      else
        pYhat i (a, (cfJointPMF hd pX1 pX pYhat W).support_nonempty.some.2.1 i.val) c := by
  by_cases h : pX i a = 0
  · simp only [cfYhatGivenX, ne_eq, h, not_true_eq_false, ↓reduceDIte, ↓reduceIte]
  · simp only [cfYhatGivenX, ne_eq, h, not_false_eq_true, ↓reduceDIte, ↓reduceIte]; rfl

/-- On inputs `a` with `pX i a ≠ 0`, `cfYhatGivenX` equals the conditional probability ratio
$P_{X_i, \hat{Y}_i}(a, c) / p_{X_i}(a)$. -/
theorem cfYhatGivenX_apply_of_ne_zero (i : relayNodes d) {a : X i.val} (ha : pX i a ≠ 0)
    (c : Yhat i.val) :
    cfYhatGivenX hd pX1 pX pYhat W i a c =
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) / pX i a := by
  rw [cfYhatGivenX_apply]
  split_ifs
  rfl

/-- Disintegration identity $p_{X_i}(a)\, p_{\hat{Y}_i \mid X_i}(c \mid a) =
P_{X_i, \hat{Y}_i}(a, c)$ for `cfYhatGivenX`. -/
@[simp] theorem cfYhatGivenX_mul_pX (i : relayNodes d) (a : X i.val) (c : Yhat i.val) :
    pX i a * cfYhatGivenX hd pX1 pX pYhat W i a c =
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) := by
  by_cases ha : pX i a ≠ 0
  · rw [cfYhatGivenX_apply_of_ne_zero hd pX1 pX pYhat W i ha c,
      ENNReal.mul_div_cancel ha (PMF.apply_ne_top _ _)]
  · push Not at ha
    rw [ha, zero_mul]
    have hle : ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c) ≤ 0 := by
      calc ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c)
          ≤ ∑' c' : Yhat i.val,
              ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c') :=
            le_tsum (f := fun c' : Yhat i.val ↦
              ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.2 i))) (a, c')) c
        _ = pX i a := cfJointPMF_relay_pair_tsum hd pX1 pX pYhat W i a
        _ = 0 := ha
    exact (le_antisymm hle bot_le).symm

/-- Single-relay triple factorization under `cfJointPMF`:
$P_{X_i, Y_i, \hat{Y}_i}(a, b, c) =
  P_{X_i, Y_i}(a, b)\, p_{\hat{Y}_i \mid X_i, Y_i}(c \mid a, b)$. -/
theorem cfJointPMF_map_relay_triple (i : relayNodes d) (a : X i.val) (b : Y i.val)
    (c : Yhat i.val) :
    ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i))) (a, b, c) =
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.1 i.val))) (a, b) *
        pYhat i (a, b) c := by
  classical
  let J := channelJointPMF (cfInputPMF hd pX1 pX) W
  have hmap_xy : (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1 i.val, ω.2.1 i.val)) =
      J.map (fun xy ↦ (xy.1 i.val, xy.2 i.val)) := by
    have hcomp : (fun ω : (∀ k : Fin d, X k) × (∀ k : Fin d, Y k) ×
        (∀ k : relayNodes d, Yhat k.val) ↦ (ω.1 i.val, ω.2.1 i.val)) =
        (fun xy : (∀ k : Fin d, X k) × (∀ k : Fin d, Y k) ↦ (xy.1 i.val, xy.2 i.val)) ∘
          (fun ω ↦ (ω.1, ω.2.1)) := rfl
    rw [hcomp, ← PMF.map_comp, cfJointPMF_map_xy]
  rw [hmap_xy, cfJointPMF_def, PMF.map_bind, PMF.bind_apply, PMF.map_apply,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun xy ↦ ?_
  rw [PMF.map_comp]
  have hinner : ((PMF.pi fun j : relayNodes d ↦ pYhat j (xy.1 j.val, xy.2 j.val)).map
      ((fun ω : (∀ k : Fin d, X k) × (∀ k : Fin d, Y k) × (∀ k : relayNodes d, Yhat k.val) ↦
          (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) ∘
        fun yhat ↦ (xy.1, xy.2, yhat))) (a, b, c) =
      if (a, b) = (xy.1 i.val, xy.2 i.val) then pYhat i (a, b) c else 0 := by
    have hcomp2 : ((fun ω : (∀ k : Fin d, X k) × (∀ k : Fin d, Y k) ×
        (∀ k : relayNodes d, Yhat k.val) ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) ∘
        fun yhat ↦ (xy.1, xy.2, yhat)) =
        (fun c' : Yhat i.val ↦ (xy.1 i.val, xy.2 i.val, c')) ∘ (fun yhat ↦ yhat i) := rfl
    rw [hcomp2, ← PMF.map_comp, map_eval_pi, PMF.map_apply]
    by_cases hab : (a, b) = (xy.1 i.val, xy.2 i.val)
    · simp only [hab, ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      rw [tsum_eq_single c]
      · simp
      · intro c' hc'; simp [Ne.symm hc']
    · simp only [hab, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun c' ↦ ?_
      split_ifs with h
      · exact False.elim (hab (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
      · rfl
  rw [hinner]
  by_cases hab : (a, b) = (xy.1 i.val, xy.2 i.val) <;> simp [hab, J]

/-- Full conditional product factorization of `cfJointPMF` given `(x, y)`:
`cfJointPMF ... (x, y, yhat) = P_{X,Y}(x, y) * PMF.pi (fun i ↦ pYhat i (x i.1, y i.1)) yhat`. -/
theorem cfJointPMF_condYhat_eq_pi (x : ∀ i : Fin d, X i) (y : ∀ i : Fin d, Y i)
    (yhat : ∀ i : relayNodes d, Yhat i.val) :
    cfJointPMF hd pX1 pX pYhat W (x, y, yhat) =
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1, ω.2.1))) (x, y) *
        PMF.pi (fun i : relayNodes d ↦ pYhat i (x i.val, y i.val)) yhat := by
  rw [cfJointPMF_apply, cfJointPMF_map_xy, channelJointPMF_apply, cfInputPMF_apply, PMF.pi_apply]

end PMFMarginals

section SourceEntropyIdentities
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- Independence of source and relay inputs under `cfJointPMF`:
$H(X_0 \mid X_{\mathcal{R}(d)}) = H(X_0)$. -/
theorem cfJointPMF_condEntropy_source_given_relays :
    condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd)) (xSubRV (relayNodes d)) =
      entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 (sourceNode d hd)) := by
  rw [condEntropyRVBits_eq_entropyRVBits_iff]
  intro x₀ xR
  rw [cfJointPMF_map_x_source_and_relays, cfJointPMF_map_x_source, cfJointPMF_map_x_relays]

/-- Source conditional mutual information decomposition under `cfJointPMF`:
$I(X_0; \hat{Y}_{\mathcal{R}(d)}, Y_{d-1} \mid X_{\mathcal{R}(d)}) =
H(X_0) - H(X_0 \mid X_{\mathcal{R}(d)}, \hat{Y}_{\mathcal{R}(d)}, Y_{d-1})$. -/
theorem cfJointPMF_source_mi_eq_entropy_sub [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)] :
    condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
      (xSubRV (relayNodes d)) =
      entropyRVBits pX1 id -
        condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
          (fun ω ↦ ω.1 (sourceNode d hd))
          (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω, yDestRV hd ω)) := by
  rw [condMutualInfoRVBits_eq_cond_sub, cfJointPMF_condEntropy_source_given_relays]
  have hH : entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 (sourceNode d hd)) =
      entropyRVBits pX1 id := by
    rw [entropyRVBits_def, entropyRVBits_def, cfJointPMF_map_x_source, PMF.map_id]
  rw [hH]
  congr 1
  exact condEntropyRVBits_equiv_right (cfJointPMF hd pX1 pX pYhat W)
    (Equiv.prodComm _ _) _ _ _ (fun _ ↦ rfl)

end SourceEntropyIdentities

end FactoredMarginals

/-! ### Ordered-partition stage sets and stage-sum entropy telescoping -/

section OrderedPartitionIdentities

section StageSets
variable {d : ℕ} (P : OrderedRelayPartition d)

/-- Unique stage index `r : Fin P.numStages` whose part `P.parts r` contains relay `i`. -/
def stageOf (i : relayNodes d) : Fin P.numStages :=
  (Finset.mem_biUnion.mp (by rw [P.biUnion_eq]; exact i.property)).choose

/-- Every relay `i : relayNodes d` belongs to `P.parts (stageOf P i)`. -/
theorem mem_parts_stageOf (i : relayNodes d) :
    i.val ∈ P.parts (stageOf P i) :=
  (Finset.mem_biUnion.mp (by rw [P.biUnion_eq]; exact i.property)).choose_spec.2

/-- Characterization of `stageOf P i = r` by membership `i.1 ∈ P.parts r`. -/
@[simp] theorem stageOf_eq_iff (i : relayNodes d) (r : Fin P.numStages) :
    stageOf P i = r ↔ i.val ∈ P.parts r := by
  refine ⟨fun h ↦ h ▸ mem_parts_stageOf P i, fun hr ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint _ _ hne) (mem_parts_stageOf P i) hr

/-- Distinct integer-indexed stage subsets `P.partSet l₁` and `P.partSet l₂` are disjoint. -/
theorem partSet_disjoint {l₁ l₂ : ℤ} (hne : l₁ ≠ l₂) :
    Disjoint (P.partSet l₁) (P.partSet l₂) := by
  rw [OrderedRelayPartition.partSet_def, OrderedRelayPartition.partSet_def]
  split_ifs with h₁ h₂
  · refine P.pairwiseDisjoint _ _ fun heq ↦ hne ?_
    have hval : l₁.toNat = l₂.toNat := congrArg Fin.val heq
    omega
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

/-- A relay `i : relayNodes d` belongs to `P.partSet l` if and only if
`l = ((stageOf P i).val : ℤ)`. -/
theorem mem_partSet_iff (i : relayNodes d) (l : ℤ) :
    i.val ∈ P.partSet l ↔ l = ((stageOf P i).val : ℤ) := by
  rw [OrderedRelayPartition.partSet_def]
  split_ifs with h
  · rw [← stageOf_eq_iff P i ⟨l.toNat, h.2⟩, Fin.ext_iff]
    dsimp only
    omega
  · simp only [Finset.notMem_empty, false_iff]
    intro hl
    have hlt := (stageOf P i).isLt
    exact h ⟨by omega, by omega⟩

/-- Active subsets `P.activeSet S l₁` and `P.activeSet S l₂` are disjoint for `l₁ ≠ l₂`. -/
theorem activeSet_disjoint (S : Finset (Fin d)) {l₁ l₂ : ℤ}
    (hne : l₁ ≠ l₂) : Disjoint (P.activeSet S l₁) (P.activeSet S l₂) := by
  rw [OrderedRelayPartition.activeSet_def, OrderedRelayPartition.activeSet_def]
  exact (partSet_disjoint P hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- For `S ⊆ relayNodes d`, the union of `P.activeSet S l` over `l ∈ [0, P.numStages]` is `S`. -/
theorem biUnion_activeSet {S : Finset (Fin d)} (hS : S ⊆ relayNodes d) :
    (Finset.Icc (0 : ℤ) (P.numStages : ℤ)).biUnion (P.activeSet S) = S := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_Icc, OrderedRelayPartition.activeSet_def,
    Finset.mem_inter]
  refine ⟨fun ⟨_, _, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
  let i : relayNodes d := ⟨x, hS hxS⟩
  have hlt := (stageOf P i).isLt
  refine ⟨((stageOf P i).val : ℤ), ⟨by omega, by omega⟩, hxS, ?_⟩
  exact (mem_partSet_iff P i _).mpr rfl

/-- For `S ⊆ relayNodes d`, the union of `P.activeSet S (l - 1)` over `l ∈ [0, P.numStages]` is
`S`. -/
theorem biUnion_activeSet_pred {S : Finset (Fin d)} (hS : S ⊆ relayNodes d) :
    (Finset.Icc (0 : ℤ) (P.numStages : ℤ)).biUnion (fun l ↦ P.activeSet S (l - 1)) = S := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_Icc, OrderedRelayPartition.activeSet_def,
    Finset.mem_inter]
  refine ⟨fun ⟨_, _, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
  let i : relayNodes d := ⟨x, hS hxS⟩
  have hlt := (stageOf P i).isLt
  refine ⟨((stageOf P i).val : ℤ) + 1, ⟨by omega, by omega⟩, hxS, ?_⟩
  exact (mem_partSet_iff P i _).mpr (by ring)

/-- Every previous-stage active relay `i ∈ P.activeSet S (l - 1)` belongs to the current-stage
conditioning set `P.condSet S l`. -/
theorem activeSet_pred_subset_condSet (S : Finset (Fin d)) (l : ℤ) :
    P.activeSet S (l - 1) ⊆ P.condSet S l := by
  intro x hx
  rw [OrderedRelayPartition.condSet_def, Finset.mem_sdiff]
  refine ⟨?_, Finset.disjoint_left.mp (activeSet_disjoint P S (by omega)) hx⟩
  rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter] at hx
  rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion]
  refine ⟨l - 1, Finset.mem_Icc.mpr ⟨?_, by omega⟩, hx.2⟩
  by_contra hneg
  push Not at hneg
  rw [P.partSet_of_neg hneg] at hx
  exact Finset.notMem_empty x hx.2

/-- At every stage `l`, `P.activeSet S l` and `P.condSet S l` are disjoint. -/
theorem disjoint_activeSet_condSet (S : Finset (Fin d)) (l : ℤ) :
    Disjoint (P.activeSet S l) (P.condSet S l) := by
  rw [OrderedRelayPartition.condSet_def]
  exact disjoint_sdiff_self_right

/-- At every stage `l`, `P.activeSet S l ∪ P.condSet S l = P.prefixParts l`. -/
theorem activeSet_union_condSet (S : Finset (Fin d)) (l : ℤ) :
    P.activeSet S l ∪ P.condSet S l = P.prefixParts l := by
  rw [OrderedRelayPartition.condSet_def]
  refine Finset.union_sdiff_of_subset fun x hx ↦ ?_
  rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter] at hx
  rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion]
  refine ⟨l, Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, hx.2⟩
  by_contra hneg
  push Not at hneg
  rw [P.partSet_of_neg hneg] at hx
  exact Finset.notMem_empty x hx.2

end StageSets

section EntropyTelescoping
variable {d : ℕ} {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (Yhat i)]
  (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))

/-- When both `B l = ∅` and `B (l - 1) = ∅`, `stageCondEntropy hd Q B Btilde l` vanishes. -/
theorem stageCondEntropy_eq_zero_of_empty (hd : 3 ≤ d) (B Btilde : ℤ → Finset (Fin d)) (l : ℤ)
    (h1 : B l = ∅) (h2 : B (l - 1) = ∅) :
    stageCondEntropy hd Q B Btilde l = 0 := by
  have _ : Subsingleton (∀ i : ↥(B l), X i.val) :=
    ⟨fun f g ↦ funext fun i ↦ False.elim (by simpa [h1] using i.property)⟩
  have _ : Subsingleton (∀ i : {i : relayNodes d // i.val ∈ B (l - 1)}, Yhat i.val.val) :=
    ⟨fun f g ↦ funext fun i ↦ False.elim (by simpa [h2] using i.property)⟩
  rw [stageCondEntropy_def]
  exact condEntropyRVBits_of_subsingleton_left Q _ _

/-- Conditional-entropy difference form of `relayCondMI`:
$I(\hat{Y}_i; Y_i \mid X_i) = H(\hat{Y}_i \mid X_i) - H(\hat{Y}_i \mid X_i, Y_i)$. -/
theorem relayCondMI_eq_condEntropy_sub (i : relayNodes d) :
    relayCondMI Q i =
      condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) -
        condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.1 i.val, ω.2.1 i.val)) := by
  rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub]
  congr 1
  exact condEntropyRVBits_equiv_right Q (Equiv.prodComm (Y i.val) (X i.val)) _ _ _ (fun _ ↦ rfl)

/-- **Stage-sum entropy telescoping identity**: summing the stagewise wrong-codeword exponent terms
over `l ∈ [0, P.numStages]` collapses via the single-relay chain rule
$H(X_i) + H(\hat{Y}_i \mid X_i) = H(X_i, \hat{Y}_i)$ to `orderedPartitionRateBound Q P S`. -/
theorem sum_stage_wrong_exponent_eq_orderedPartitionRateBound (P : OrderedRelayPartition d)
    (S : Finset (Fin d)) :
    ∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
      ((∑ i : relayNodes d, if i.val ∈ P.activeSet S l then
          entropyRVBits Q (fun ω ↦ ω.1 i.val) else 0) +
        (∑ i : relayNodes d, if i.val ∈ P.activeSet S (l - 1) then
          condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0) -
        stageCondEntropy P.three_le Q (P.activeSet S) (P.condSet S) l) =
      orderedPartitionRateBound Q P S := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, orderedPartitionRateBound_def]
  congr 1
  have hsumX : (∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
      ∑ i : relayNodes d, if i.val ∈ P.activeSet S l then
        entropyRVBits Q (fun ω ↦ ω.1 i.val) else 0) =
      ∑ i : relayNodes d, if i.val ∈ S then entropyRVBits Q (fun ω ↦ ω.1 i.val) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiS : i.val ∈ S
    · simp only [hiS, ↓reduceIte]
      rw [Finset.sum_eq_single ((stageOf P i).val : ℤ)]
      · simp [OrderedRelayPartition.activeSet_def, hiS, mem_parts_stageOf P i]
      · intro l _ hl
        simp [OrderedRelayPartition.activeSet_def, hiS, mem_partSet_iff P, hl]
      · intro hnot
        have hlt := (stageOf P i).isLt
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · simp only [hiS, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [OrderedRelayPartition.activeSet_def, hiS]
  have hsumYhat : (∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
      ∑ i : relayNodes d, if i.val ∈ P.activeSet S (l - 1) then
        condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0) =
      ∑ i : relayNodes d, if i.val ∈ S then
        condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiS : i.val ∈ S
    · simp only [hiS, ↓reduceIte]
      rw [Finset.sum_eq_single (((stageOf P i).val : ℤ) + 1)]
      · simp [OrderedRelayPartition.activeSet_def, hiS, mem_parts_stageOf P i]
      · intro l _ hl
        have hne : l - 1 ≠ ((stageOf P i).val : ℤ) := by omega
        simp [OrderedRelayPartition.activeSet_def, hiS, mem_partSet_iff P, hne]
      · intro hnot
        have hlt := (stageOf P i).isLt
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · simp only [hiS, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [OrderedRelayPartition.activeSet_def, hiS]
  rw [hsumX, hsumYhat, ← Finset.sum_add_distrib, sumNodeJointEntropyBits_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hiS : i.val ∈ S
  · simp only [hiS, ↓reduceIte, nodeJointEntropyBits_def]
    exact (entropyRVBits_prod_eq_left Q (fun ω ↦ ω.1 i.val) (fun ω ↦ ω.2.2 i)).symm
  · simp [hiS]

end EntropyTelescoping

end OrderedPartitionIdentities

end PaperLib.InformationTheory
end
