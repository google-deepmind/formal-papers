module

public import PaperLib.InformationTheory.ChannelCoding.RelayCompressForward

import PaperLib.InformationTheory.ChannelCapacity.Relay.CompressForwardDecoding
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Layered Ordered-Partition Compress-Forward Coding for Discrete Memoryless Relay Networks

Single-letter compress-forward achievability along ordered relay partitions for $d$-node discrete
memoryless relay networks ($3 \le d$): the Yassaee–Aref ordered-partition compress-forward
achievability theorem under average block error, its Markov codebook expurgation upgrade to maximum
block error, the exact single-relay ($d = 3$) stage-decoding rate-bound identity and Cover–El Gamal
compress-forward specialization, unconditional achievability under trivial (`Subsingleton`)
compression alphabets, and two concrete $3$-node binary relay network counterexamples establishing
hypothesis sharpness when either the source mutual-information bound or the ordered-partition
decodability region constraint is omitted — all proved under standard Lean axioms.

## Main declarations

- `InformationTheory.yassaee_aref_ordered_partition_cf_achievable`,
  `InformationTheory.yassaee_aref_ordered_partition_cf_achievable_max`,
  `InformationTheory.cover_el_gamal_single_relay_cf_achievable`,
  `InformationTheory.orderedPartitionRateBound_singleRelay_sub_relayCondMI`,
  `InformationTheory.cf_achievable_of_subsingleton_yhat`,
  `InformationTheory.exists_sharpness_drop_source_rate`,
  `InformationTheory.exists_sharpness_drop_partition_region`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Yassaee–Aref ordered-partition compress-forward theorem and maximum-error upgrade -/

/-- **Yassaee–Aref ordered-partition compress-forward achievability**: over any $d$-node discrete
memoryless relay network ($3 \le d$) with finite alphabets and passive destination input
`[Unique (X (destNode d hd))]`, for any factored single-letter law `cfJointPMF hd pX1 pX pYhat W`,
ordered relay partition `P : OrderedRelayPartition d`, and compression-rate vector
`Rhat : relayNodes d → ℝ` satisfying per-relay Wyner–Ziv covering (`hcov`) and ordered-stage
destination decodability (`hdec`), every nonnegative communication rate `R` strictly below
$I_2(X_0; (\hat{Y}_{\mathcal{R}(d)}, Y_{d-1}) \mid X_{\mathcal{R}(d)})$ is achievable under average
block decoding error.

Reference: M. H. Yassaee and M. R. Aref, "Generalized compress-and-forward strategy for relay
networks," *Proc. 2008 IEEE International Symposium on Information Theory (ISIT)*, Toronto, ON,
2008, pp. 2683–2687, Theorem 1 (doi:10.1109/ISIT.2008.4595479). -/
theorem yassaee_aref_ordered_partition_cf_achievable
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (P : OrderedRelayPartition d)
    (Rhat : relayNodes d → ℝ)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hcov : ∀ i : relayNodes d,
      relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i)
    (hdec : Rhat ∈ orderedPartitionRateRegion (cfJointPMF hd pX1 pX pYhat W) P)
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
      (xSubRV (relayNodes d))) :
    IsAchievableRelayAvgRate hd W R :=
  PaperLib.InformationTheory.yassaee_aref_ordered_partition_cf_achievable_aux
    hd pX1 pX pYhat W P Rhat hR0 hcov hdec hR

/-- **Maximum-error ordered-partition compress-forward achievability**: under the hypotheses of
`yassaee_aref_ordered_partition_cf_achievable`, Markov half-codebook expurgation upgrades average
block decoding error achievability to maximum block decoding error achievability. -/
theorem yassaee_aref_ordered_partition_cf_achievable_max
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (P : OrderedRelayPartition d) (Rhat : relayNodes d → ℝ) {R : ℝ} (hR0 : 0 ≤ R)
    (hcov : ∀ i : relayNodes d, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i)
    (hdec : Rhat ∈ orderedPartitionRateRegion (cfJointPMF hd pX1 pX pYhat W) P)
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω)) (xSubRV (relayNodes d))) :
    IsAchievableRelayMaxRate hd W R := by
  set I := condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 (sourceNode d hd))
    (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω)) (xSubRV (relayNodes d))
  have havg := yassaee_aref_ordered_partition_cf_achievable hd pX1 pX pYhat W P Rhat
    (R := (R + I) / 2) (by linarith) hcov hdec (by linarith)
  have hne0 : Nonempty (X (sourceNode d hd)) := ⟨pX1.support_nonempty.some⟩
  have hneR : ∀ i : relayNodes d, Nonempty (X i.val) := fun i ↦ ⟨(pX i).support_nonempty.some⟩
  exact @IsAchievableRelayAvgRate.isAchievableRelayMaxRate_of_lt d hd X Y _ _ hne0 hneR W R
    ((R + I) / 2) havg hR0 (by linarith)

/-! ### Single-relay rate-bound identity and Cover–El Gamal specialization ($d = 3$) -/

section SingleRelay

private def castCoordEquiv {ι : Type*} (α : ι → Type*) {a b : ι} (h : a = b) : α a ≃ α b :=
  h ▸ Equiv.refl (α a)

private lemma castCoordEquiv_apply {ι : Type*} (α : ι → Type*) {a b : ι} (h : a = b)
    (f : ∀ k : ι, α k) : castCoordEquiv α h (f a) = f b := by cases h; rfl

private lemma castCoordEquiv_symm_apply {ι : Type*} (α : ι → Type*) {a b : ι} (h : a = b)
    (f : ∀ k : ι, α k) : (castCoordEquiv α h).symm (f b) = f a := by cases h; rfl

private lemma sourceNode_three_eq (hd : 3 ≤ 3) : sourceNode 3 hd = (0 : Fin 3) := by ext; simp

private lemma destNode_three_eq (hd : 3 ≤ 3) : destNode 3 hd = (2 : Fin 3) := by ext; simp

private lemma relayNodes_three : relayNodes 3 = {(1 : Fin 3)} := by
  ext i; fin_cases i <;> simp

private lemma relayNodes_three_eq_single (r : relayNodes 3) : r = ⟨(1 : Fin 3), by simp⟩ :=
  Subtype.ext (Finset.mem_singleton.mp (relayNodes_three ▸ r.property))

private lemma subset_relayNodes_three_eq_of_nonempty {S : Finset (Fin 3)}
    (hS : S ⊆ relayNodes 3) (hne : S.Nonempty) : S = relayNodes 3 := by
  rw [relayNodes_three] at hS ⊢
  obtain ⟨x, hx⟩ := hne
  obtain rfl := Finset.mem_singleton.mp (hS hx)
  exact Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr hx)

private lemma OrderedRelayPartition.parts_eq_relayNodes_three (P : OrderedRelayPartition 3)
    (r : Fin P.numStages) : P.parts r = relayNodes 3 :=
  subset_relayNodes_three_eq_of_nonempty (P.subset_relay r) (P.parts_nonempty r)

private lemma OrderedRelayPartition.numStages_eq_one_three (P : OrderedRelayPartition 3) :
    P.numStages = 1 := by
  have hpos := P.numStages_pos
  by_contra hne
  let r₀ : Fin P.numStages := ⟨0, by omega⟩
  let r₁ : Fin P.numStages := ⟨1, by omega⟩
  have hdisj := P.pairwiseDisjoint r₀ r₁ fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  rw [P.parts_eq_relayNodes_three r₀, P.parts_eq_relayNodes_three r₁, relayNodes_three] at hdisj
  exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

private lemma pmf_pi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ j : ι, PMF (α j)) (i : ι) :
    (PMF.pi f).map (fun yhat : ∀ j, α j ↦ yhat i) = f i := by
  classical
  ext u
  let e₀ : (∀ j : {j : ι // j = i}, α j.val) ≃ α i :=
    { toFun := fun g ↦ g ⟨i, rfl⟩, invFun := fun a j ↦ castCoordEquiv α j.property.symm a
      left_inv := fun g ↦ by ext ⟨j, rfl⟩; rfl
      right_inv := fun _ ↦ rfl }
  let e : (∀ j : ι, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.val) :=
    (piSubtypeSplitEquiv (α := α) (fun j ↦ j = i)).trans (Equiv.prodCongrLeft fun _ ↦ e₀)
  have he_at (a : α i) (rest : ∀ j : {j : ι // j ≠ i}, α j.val) : e.symm (a, rest) i = a := by
    change (piSubtypeSplitEquiv (α := α) (fun j ↦ j = i)).symm (e₀.symm a, rest) i = a
    rw [piSubtypeSplitEquiv_symm_apply_pos (fun j ↦ j = i) (e₀.symm a, rest) rfl]; rfl
  have he_ne (a : α i) (rest : ∀ j : {j : ι // j ≠ i}, α j.val) {j : ι} (hj : j ≠ i) :
      e.symm (a, rest) j = rest ⟨j, hj⟩ :=
    piSubtypeSplitEquiv_symm_apply_neg (fun j ↦ j = i) (e₀.symm a, rest) hj
  have hpi (a : α i) (rest : ∀ j : {j : ι // j ≠ i}, α j.val) :
      PMF.pi f (e.symm (a, rest)) = f i a * PMF.pi (fun j : {j : ι // j ≠ i} ↦ f j.val) rest := by
    rw [PMF.pi_apply, PMF.pi_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (e.symm (a, rest) j)) (Finset.mem_univ i),
      he_at]
    congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    exact Fintype.prod_equiv
      { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
        invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _
      fun j ↦ congrArg (f j.val) (he_ne a rest (Finset.mem_erase.mp j.property).1)
  rw [PMF.map_apply, ← e.symm.tsum_eq, tsum_prod']
  simp_rw [he_at]; rw [tsum_eq_single u]
  · simp only [↓reduceIte]; simp_rw [hpi, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · intro a ha
    have hz : ∀ rest : ∀ j : {j : ι // j ≠ i}, α j.val,
        (if u = a then PMF.pi f (e.symm (a, rest)) else 0) = 0 := fun _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (ha h.symm)
    simp_rw [hz, tsum_zero]

private lemma cfJointPMF_map_yhat_coord {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (i : relayNodes d) {β : Type*} (g : (∀ k : Fin d, X k) × (∀ k : Fin d, Y k) → β)
    (u : Yhat i.val) (v : β) (z : X i.val × Y i.val) :
    ((cfJointPMF hd pX1 pX pYhat W).map
      fun ω ↦ (ω.2.2 i, g (ω.1, ω.2.1), (ω.1 i.val, ω.2.1 i.val))) (u, v, z) =
    pYhat i z u * ((cfJointPMF hd pX1 pX pYhat W).map
      fun ω ↦ (g (ω.1, ω.2.1), (ω.1 i.val, ω.2.1 i.val))) (v, z) := by
  classical
  have hbind : (cfJointPMF hd pX1 pX pYhat W).map
      (fun ω ↦ (ω.2.2 i, g (ω.1, ω.2.1), (ω.1 i.val, ω.2.1 i.val))) =
      (channelJointPMF (cfInputPMF hd pX1 pX) W).bind fun xy ↦
        (pYhat i (xy.1 i.val, xy.2 i.val)).map fun u' ↦ (u', g xy, (xy.1 i.val, xy.2 i.val)) := by
    rw [cfJointPMF_def, PMF.map_bind]; congr 1; funext xy
    rw [PMF.map_comp, ← pmf_pi_map_eval (fun j ↦ pYhat j (xy.1 j.val, xy.2 j.val)) i, PMF.map_comp]
    rfl
  have hxy_map : (cfJointPMF hd pX1 pX pYhat W).map
      (fun ω ↦ (g (ω.1, ω.2.1), (ω.1 i.val, ω.2.1 i.val))) =
      (channelJointPMF (cfInputPMF hd pX1 pX) W).map fun xy ↦ (g xy, (xy.1 i.val, xy.2 i.val)) := by
    rw [← cfJointPMF_map_xy hd pX1 pX pYhat W, PMF.map_comp]; rfl
  rw [hbind, hxy_map, PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun xy ↦ ?_
  by_cases hvz : (v, z) = (g xy, (xy.1 i.val, xy.2 i.val))
  · obtain ⟨rfl, hz⟩ := Prod.mk.inj hvz
    rw [← hz]; simp only [↓reduceIte]; rw [PMF.map_apply, tsum_eq_single u]
    · simp only [↓reduceIte, mul_comm]
    · intro u' hu'; split_ifs with h <;> [exact False.elim (hu' (Prod.mk.inj h).1.symm); rfl]
  · simp only [hvz, ↓reduceIte, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u' ↦ ?_, mul_zero]
    split_ifs with h <;> [exact False.elim (hvz (Prod.mk.inj h).2); rfl]

private lemma condMutualInfoRVBits_yhat_coord_eq_zero {d : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)] [∀ k, Fintype (Yhat k)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (i : relayNodes d) {β : Type*} [Fintype β]
    (g : (∀ k : Fin d, X k) × (∀ k : Fin d, Y k) → β) :
    condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.2.2 i) (fun ω ↦ g (ω.1, ω.2.1)) (fun ω ↦ (ω.1 i.val, ω.2.1 i.val)) = 0 := by
  set Q := cfJointPMF hd pX1 pX pYhat W
  rw [condMutualInfoRVBits_eq_zero_iff]; intro u v z
  have h1 := cfJointPMF_map_yhat_coord hd pX1 pX pYhat W i g u v z
  have h2 := cfJointPMF_map_yhat_coord hd pX1 pX pYhat W i (fun _ ↦ ()) u () z
  have hU : (Q.map fun ω ↦ (ω.2.2 i, (ω.1 i.val, ω.2.1 i.val))) (u, z) =
      (Q.map fun ω ↦ (ω.2.2 i, (), (ω.1 i.val, ω.2.1 i.val))) (u, (), z) := by
    rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
    by_cases h : u = ω.2.2 i ∧ z = (ω.1 i.val, ω.2.1 i.val) <;> [simp [h.1, h.2]; simp [h]]
  have hZ : (Q.map fun ω ↦ (ω.1 i.val, ω.2.1 i.val)) z =
      (Q.map fun ω ↦ ((), (ω.1 i.val, ω.2.1 i.val))) ((), z) := by
    rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
    by_cases h : z = (ω.1 i.val, ω.2.1 i.val) <;> simp [h]
  rw [h1, hU, h2, hZ]; ring

@[instance_reducible]
private def emptyXUnique {d : ℕ} (X : Fin d → Type*) :
    Unique (∀ i : ↥(∅ : Finset (Fin d)), X i.val) where
  default i := False.elim (Finset.notMem_empty _ i.property)
  uniq _ := funext fun i ↦ False.elim (Finset.notMem_empty _ i.property)

@[instance_reducible]
private def emptyYhatUnique {d : ℕ} (Yhat : Fin d → Type*) :
    Unique (∀ i : {i : relayNodes d // i.val ∈ (∅ : Finset (Fin d))}, Yhat i.val.val) where
  default i := False.elim (Finset.notMem_empty _ i.property)
  uniq _ := funext fun i ↦ False.elim (Finset.notMem_empty _ i.property)

private lemma activeSet_zero_three (P : OrderedRelayPartition 3) :
    P.activeSet (relayNodes 3) 0 = {(1 : Fin 3)} := by
  have h0 : (0 : ℤ) = ((⟨0, P.numStages_pos⟩ : Fin P.numStages).val : ℤ) := rfl
  rw [OrderedRelayPartition.activeSet_def, h0, OrderedRelayPartition.partSet_coe,
    P.parts_eq_relayNodes_three, Finset.inter_self, relayNodes_three]

private lemma prefixParts_zero_three (P : OrderedRelayPartition 3) :
    P.prefixParts 0 = {(1 : Fin 3)} := by
  rw [OrderedRelayPartition.prefixParts_def, Finset.Icc_self, Finset.singleton_biUnion]
  have h0 : (0 : ℤ) = ((⟨0, P.numStages_pos⟩ : Fin P.numStages).val : ℤ) := rfl
  rw [h0, OrderedRelayPartition.partSet_coe, P.parts_eq_relayNodes_three, relayNodes_three]

private lemma condSet_zero_three (P : OrderedRelayPartition 3) :
    P.condSet (relayNodes 3) 0 = ∅ := by
  rw [OrderedRelayPartition.condSet_def, prefixParts_zero_three P, activeSet_zero_three P,
    sdiff_self, Finset.bot_eq_empty]

private lemma stageCondEntropy_singleRelay_zero
    {X Y Yhat : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (Q : PMF ((∀ i : Fin 3, X i) × (∀ i : Fin 3, Y i) × (∀ i : relayNodes 3, Yhat i.val)))
    (P : OrderedRelayPartition 3) :
    stageCondEntropy P.three_le Q (P.activeSet (relayNodes 3)) (P.condSet (relayNodes 3)) 0 =
      condEntropyRVBits Q (fun ω ↦ ω.1 (1 : Fin 3)) (fun ω ↦ ω.2.1 (2 : Fin 3)) := by
  have hact_neg1 : P.activeSet (relayNodes 3) (0 - 1) = ∅ := by
    rw [OrderedRelayPartition.activeSet_def,
      OrderedRelayPartition.partSet_of_neg P (by omega : (0 - 1 : ℤ) < 0), Finset.inter_empty]
  have hcond_neg1 : P.condSet (relayNodes 3) (0 - 1) = ∅ := by
    have hIcc : Finset.Icc (0 : ℤ) (0 - 1) = ∅ := by simp
    rw [OrderedRelayPartition.condSet_def, OrderedRelayPartition.prefixParts_def, hIcc,
      Finset.biUnion_empty, Finset.empty_sdiff]
  let _ := emptyXUnique X; let _ := emptyYhatUnique Yhat
  let eL1 := (piFinsetCongr (α := X) (activeSet_zero_three P)).trans
    (piFinsetSingletonEquiv (α := X) (1 : Fin 3))
  let eL := (Equiv.prodCongr eL1 (yhatSubCongr (Yhat := Yhat) hact_neg1)).trans
    (Equiv.prodUnique _ _)
  let eR3 := castCoordEquiv Y (destNode_three_eq P.three_le)
  let eR := (Equiv.prodCongr (piFinsetCongr (α := X) (condSet_zero_three P))
    (Equiv.prodCongr (yhatSubCongr (Yhat := Yhat) hcond_neg1) eR3)).trans
    ((Equiv.uniqueProd _ _).trans (Equiv.uniqueProd _ _))
  rw [stageCondEntropy_def]
  exact (condEntropyRVBits_equiv_left Q eL _ (fun ω ↦ ω.1 (1 : Fin 3))
      (fun ω ↦ by simp [eL, eL1]) _).trans
    (condEntropyRVBits_equiv_right Q eR _ _ (fun ω ↦ ω.2.1 (2 : Fin 3))
      (fun ω ↦ by simp [eR, eR3, castCoordEquiv_apply]))

private lemma stageCondEntropy_singleRelay_one
    {X Y Yhat : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (Q : PMF ((∀ i : Fin 3, X i) × (∀ i : Fin 3, Y i) × (∀ i : relayNodes 3, Yhat i.val)))
    (P : OrderedRelayPartition 3) :
    stageCondEntropy P.three_le Q (P.activeSet (relayNodes 3)) (P.condSet (relayNodes 3)) 1 =
      condEntropyRVBits Q (fun ω ↦ ω.2.2 ⟨(1 : Fin 3), by simp⟩)
        (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))) := by
  have hK := P.numStages_eq_one_three
  have hact1 : P.activeSet (relayNodes 3) 1 = ∅ := by
    rw [OrderedRelayPartition.activeSet_def,
      OrderedRelayPartition.partSet_of_ge P (by omega : (P.numStages : ℤ) ≤ 1), Finset.inter_empty]
  have hIcc01 : Finset.Icc (0 : ℤ) 1 = {0, 1} := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hcond1 : P.condSet (relayNodes 3) 1 = {(1 : Fin 3)} := by
    rw [OrderedRelayPartition.condSet_def, OrderedRelayPartition.prefixParts_def, hIcc01,
      Finset.biUnion_insert, Finset.singleton_biUnion,
      OrderedRelayPartition.partSet_of_ge P (by omega : (P.numStages : ℤ) ≤ 1), Finset.union_empty,
      hact1, Finset.sdiff_empty]
    have h0 : (0 : ℤ) = ((⟨0, P.numStages_pos⟩ : Fin P.numStages).val : ℤ) := rfl
    rw [h0, OrderedRelayPartition.partSet_coe, P.parts_eq_relayNodes_three, relayNodes_three]
  let _ := emptyXUnique X; let _ := emptyYhatUnique Yhat
  have h1rel : (1 : Fin 3) ∈ relayNodes 3 := by simp
  let eL2 := (yhatSubCongr (Yhat := Yhat) (activeSet_zero_three P)).trans
    (yhatSubSingletonEquiv h1rel)
  let eL := (Equiv.prodCongr (piFinsetCongr (α := X) hact1) eL2).trans (Equiv.uniqueProd _ _)
  let eR1 := (piFinsetCongr (α := X) hcond1).trans (piFinsetSingletonEquiv (α := X) (1 : Fin 3))
  let eR3 := castCoordEquiv Y (destNode_three_eq P.three_le)
  let eR := Equiv.prodCongr eR1 ((Equiv.prodCongr
    (yhatSubCongr (Yhat := Yhat) (condSet_zero_three P)) eR3).trans (Equiv.uniqueProd _ _))
  rw [stageCondEntropy_def]
  exact (condEntropyRVBits_equiv_left Q eL _ (fun ω ↦ ω.2.2 ⟨(1 : Fin 3), h1rel⟩)
      (fun ω ↦ by simp [eL, eL2]) _).trans
    (condEntropyRVBits_equiv_right Q eR _ _ (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3)))
      (fun ω ↦ by simp [eR, eR1, eR3, castCoordEquiv_apply]))

private lemma singleRelay_source_mi_eq (hd : 3 ≤ 3)
    {X Y Yhat : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (Q : PMF ((∀ i : Fin 3, X i) × (∀ i : Fin 3, Y i) × (∀ i : relayNodes 3, Yhat i.val))) :
    condMutualInfoRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd))
      (fun ω ↦ (yhatSubRV (relayNodes 3) ω, yDestRV hd ω)) (xSubRV (relayNodes 3)) =
    condMutualInfoRVBits Q (fun ω ↦ ω.1 (0 : Fin 3))
      (fun ω ↦ (ω.2.2 ⟨(1 : Fin 3), by simp⟩, ω.2.1 (2 : Fin 3))) (fun ω ↦ ω.1 (1 : Fin 3)) := by
  have h1rel : (1 : Fin 3) ∈ relayNodes 3 := by simp
  let eX0 := castCoordEquiv X (sourceNode_three_eq hd)
  let eYh := (yhatSubCongr (Yhat := Yhat) relayNodes_three).trans (yhatSubSingletonEquiv h1rel)
  let eSnd := Equiv.prodCongr eYh (castCoordEquiv Y (destNode_three_eq hd))
  let eCond := (piFinsetCongr (α := X) relayNodes_three).trans
    (piFinsetSingletonEquiv (α := X) (1 : Fin 3))
  have hL : (fun ω : (∀ i : Fin 3, X i) × (∀ i : Fin 3, Y i) × (∀ i : relayNodes 3, Yhat i.val) ↦
      ω.1 (0 : Fin 3)) = eX0 ∘ (fun ω ↦ ω.1 (sourceNode 3 hd)) :=
    funext fun ω ↦ (castCoordEquiv_apply X (sourceNode_three_eq hd) ω.1).symm
  have hM : (fun ω : (∀ i : Fin 3, X i) × (∀ i : Fin 3, Y i) × (∀ i : relayNodes 3, Yhat i.val) ↦
      (ω.2.2 ⟨(1 : Fin 3), h1rel⟩, ω.2.1 (2 : Fin 3))) =
      eSnd ∘ (fun ω ↦ (yhatSubRV (relayNodes 3) ω, yDestRV hd ω)) := by
    funext ω; simp [eSnd, eYh, castCoordEquiv_apply]
  have hR : (fun ω : (∀ i : Fin 3, X i) × (∀ i : Fin 3, Y i) × (∀ i : relayNodes 3, Yhat i.val) ↦
      ω.1 (1 : Fin 3)) = eCond ∘ xSubRV (relayNodes 3) := by funext ω; simp [eCond]
  rw [hL, hM, hR, condMutualInfoRVBits_comp_equiv_left, condMutualInfoRVBits_comp_equiv_snd,
    condMutualInfoRVBits_comp_equiv_right]

/-- **Single-relay ($d = 3$) ordered-partition rate-bound identity**: under any factored
compress-forward law `Q = cfJointPMF hd pX1 pX pYhat W` on $3$ nodes (`0` source, `1` relay, `2`
destination) and any ordered relay partition `P : OrderedRelayPartition 3`, the gap between
`orderedPartitionRateBound Q P (relayNodes 3)` and the relay covering mutual information
`relayCondMI Q ⟨1, _⟩` equals $I_2(X_1; Y_2) - I_2(\hat{Y}_1; Y_1 \mid X_1, Y_2)$. -/
theorem orderedPartitionRateBound_singleRelay_sub_relayCondMI (hd : 3 ≤ 3 := by omega)
    {X Y Yhat : Fin 3 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)] [Unique (X (destNode 3 hd))]
    (pX1 : PMF (X (sourceNode 3 hd))) (pX : ∀ i : relayNodes 3, PMF (X i.val))
    (pYhat : ∀ i : relayNodes 3, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin 3, X i) (∀ i : Fin 3, Y i))
    (P : OrderedRelayPartition 3) :
    orderedPartitionRateBound (cfJointPMF hd pX1 pX pYhat W) P (relayNodes 3) -
        relayCondMI (cfJointPMF hd pX1 pX pYhat W) ⟨(1 : Fin 3), by simp⟩ =
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (fun ω ↦ ω.1 (1 : Fin 3)) (fun ω ↦ ω.2.1 (2 : Fin 3)) (fun _ ↦ ()) -
        condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (fun ω ↦ ω.2.2 ⟨(1 : Fin 3), by simp⟩) (fun ω ↦ ω.2.1 (1 : Fin 3))
          (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))) := by
  set Q := cfJointPMF hd pX1 pX pYhat W
  let r₂ : relayNodes 3 := ⟨(1 : Fin 3), by simp⟩
  have hJ : sumNodeJointEntropyBits Q (relayNodes 3) =
      entropyRVBits Q (fun ω ↦ ω.1 (1 : Fin 3)) +
        condEntropyRVBits Q (fun ω ↦ ω.2.2 r₂) (fun ω ↦ ω.1 (1 : Fin 3)) := by
    rw [sumNodeJointEntropyBits_def, Fintype.sum_eq_single r₂]
    · simp [r₂.property, nodeJointEntropyBits_def, entropyRVBits_prod_eq_left]; rfl
    · intro j hj; exact False.elim (hj (relayNodes_three_eq_single j))
  have hIcc01 : Finset.Icc (0 : ℤ) (P.numStages : ℤ) = {0, 1} := by
    rw [P.numStages_eq_one_three]
    ext z; simp only [Nat.cast_one, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hstages : (∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
        stageCondEntropy P.three_le Q (P.activeSet (relayNodes 3)) (P.condSet (relayNodes 3)) l) =
      condEntropyRVBits Q (fun ω ↦ ω.1 (1 : Fin 3)) (fun ω ↦ ω.2.1 (2 : Fin 3)) +
        condEntropyRVBits Q (fun ω ↦ ω.2.2 r₂) (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))) := by
    rw [hIcc01, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      stageCondEntropy_singleRelay_zero Q P, stageCondEntropy_singleRelay_one Q P]
  have hrel : relayCondMI Q r₂ =
      condEntropyRVBits Q (fun ω ↦ ω.2.2 r₂) (fun ω ↦ ω.1 (1 : Fin 3)) -
        condEntropyRVBits Q (fun ω ↦ ω.2.2 r₂) (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (1 : Fin 3))) := by
    rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub]; congr 1
    exact condEntropyRVBits_equiv_right Q (Equiv.prodComm _ _) _ _ _ fun _ ↦ rfl
  have hmc := condMutualInfoRVBits_yhat_coord_eq_zero hd pX1 pX pYhat W r₂
    (fun xy ↦ xy.2 (2 : Fin 3))
  rw [condMutualInfoRVBits_eq_cond_sub] at hmc
  let ePerm : Y (2 : Fin 3) × (X (1 : Fin 3) × Y (1 : Fin 3)) ≃
      Y (1 : Fin 3) × (X (1 : Fin 3) × Y (2 : Fin 3)) :=
    { toFun := fun p ↦ (p.2.2, (p.2.1, p.1)), invFun := fun q ↦ (q.2.2, (q.2.1, q.1))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hperm : condEntropyRVBits Q (fun ω ↦ ω.2.2 r₂)
        (fun ω ↦ (ω.2.1 (2 : Fin 3), (ω.1 (1 : Fin 3), ω.2.1 (1 : Fin 3)))) =
      condEntropyRVBits Q (fun ω ↦ ω.2.2 r₂)
        (fun ω ↦ (ω.2.1 (1 : Fin 3), (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3)))) :=
    condEntropyRVBits_equiv_right Q ePerm _ _ _ fun _ ↦ rfl
  have hlink1 : condMutualInfoRVBits Q (fun ω ↦ ω.1 (1 : Fin 3))
        (fun ω ↦ ω.2.1 (2 : Fin 3)) (fun _ ↦ ()) =
      entropyRVBits Q (fun ω ↦ ω.1 (1 : Fin 3)) -
        condEntropyRVBits Q (fun ω ↦ ω.1 (1 : Fin 3)) (fun ω ↦ ω.2.1 (2 : Fin 3)) := by
    rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right]; congr 1
    exact condEntropyRVBits_equiv_right Q (Equiv.prodPUnit _) _ _ _ fun _ ↦ rfl
  rw [orderedPartitionRateBound_def, hJ, hstages, hrel, hlink1,
    condMutualInfoRVBits_eq_cond_sub (P := Q) (U := fun ω ↦ ω.2.2 r₂)]
  linarith

/-- **Cover–El Gamal single-relay compress-forward achievability**: over any $3$-node discrete
memoryless relay channel (`0` source, `1` relay, `2` destination) with finite alphabets and passive
destination input `[Unique (X (destNode 3 hd))]`, under `Q = cfJointPMF hd pX1 pX pYhat W`, whenever
$I_2(\hat{Y}_1; Y_1 \mid X_1, Y_2) < I_2(X_1; Y_2)$, every nonnegative rate
$R < I_2(X_0; (\hat{Y}_1, Y_2) \mid X_1)$ is achievable under maximum block decoding error.

Reference: T. M. Cover and A. A. El Gamal, "Capacity theorems for the relay channel," *IEEE
Transactions on Information Theory* 25 (1979), no. 5, pp. 572–584, Theorem 6
(doi:10.1109/TIT.1979.1056084). -/
theorem cover_el_gamal_single_relay_cf_achievable (hd : 3 ≤ 3 := by omega)
    {X Y Yhat : Fin 3 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)] [Unique (X (destNode 3 hd))]
    (pX1 : PMF (X (sourceNode 3 hd))) (pX : ∀ i : relayNodes 3, PMF (X i.val))
    (pYhat : ∀ i : relayNodes 3, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin 3, X i) (∀ i : Fin 3, Y i)) {R : ℝ} (hR0 : 0 ≤ R)
    (hlink : condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.2.2 ⟨(1 : Fin 3), by simp⟩) (fun ω ↦ ω.2.1 (1 : Fin 3))
        (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))) <
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 (1 : Fin 3)) (fun ω ↦ ω.2.1 (2 : Fin 3)) (fun _ ↦ ()))
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 (0 : Fin 3))
      (fun ω ↦ (ω.2.2 ⟨(1 : Fin 3), by simp⟩, ω.2.1 (2 : Fin 3))) (fun ω ↦ ω.1 (1 : Fin 3))) :
    IsAchievableRelayMaxRate hd W R := by
  set Q := cfJointPMF hd pX1 pX pYhat W
  let P := singleOrderedRelayPartition 3 hd
  let r₂ : relayNodes 3 := ⟨(1 : Fin 3), by simp⟩
  have hid := orderedPartitionRateBound_singleRelay_sub_relayCondMI hd pX1 pX pYhat W P
  let Rhat : relayNodes 3 → ℝ :=
    fun _ ↦ (relayCondMI Q r₂ + orderedPartitionRateBound Q P (relayNodes 3)) / 2
  have hcov : ∀ i : relayNodes 3, relayCondMI Q i < Rhat i := fun i ↦ by
    rw [relayNodes_three_eq_single i]; dsimp [Rhat]; linarith
  have hdec : Rhat ∈ orderedPartitionRateRegion Q P := by
    rw [mem_orderedPartitionRateRegion_iff]; intro S hS hne
    rw [subset_relayNodes_three_eq_of_nonempty hS hne]
    have hsum : rateSum Rhat (relayNodes 3) = Rhat r₂ := by
      have h1 : relayNodes 3 = {(1 : Fin 3)} := relayNodes_three
      rw [h1, rateSum_singleton Rhat (by simp : (1 : Fin 3) ∈ relayNodes 3)]
    rw [hsum]; dsimp [Rhat]; linarith
  have hR' : R < condMutualInfoRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd))
      (fun ω ↦ (yhatSubRV (relayNodes 3) ω, yDestRV hd ω)) (xSubRV (relayNodes 3)) := by
    rwa [singleRelay_source_mi_eq hd Q]
  exact yassaee_aref_ordered_partition_cf_achievable_max hd pX1 pX pYhat W P Rhat hR0 hcov hdec hR'

end SingleRelay

/-! ### Unconditional achievability under trivial compression alphabets -/

/-- **Unconditional achievability for trivial (`Subsingleton`) relay compressions**: when every
compression alphabet `Yhat i` is a `Subsingleton`, every nonnegative communication rate strictly
below $I_2(X_0; (\hat{Y}_{\mathcal{R}(d)}, Y_{d-1}) \mid X_{\mathcal{R}(d)})$ is achievable under
maximum block decoding error directly under standard Lean axioms, via deterministic constant-relay
reduction to Shannon's point-to-point channel coding theorem. -/
theorem cf_achievable_of_subsingleton_yhat
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [∀ i, Subsingleton (Yhat i)] [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω)) (xSubRV (relayNodes d))) :
    IsAchievableRelayMaxRate hd W R := by
  obtain ⟨xRelay, hge⟩ := exists_constRelay_channelMutualInfo_ge_of_subsingleton_yhat
    hd pX1 pX pYhat W
  have hne : Nonempty (X (sourceNode d hd)) := ⟨pX1.support_nonempty.some⟩
  exact @isAchievableRelayMaxRate_of_constRelay_lt_infoCapacity d hd X Y _ hne _ _ xRelay W R hR0
    (hR.trans_le (hge.trans (channelMutualInfo_le_infoCapacity pX1 _)))

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

private abbrev threeNodeInput (i : Fin 3) : Type := Fin ((if i.val = 2 then 0 else 1) + 1)

@[instance_reducible]
private def instUniqueThreeNodeDest (hd : 3 ≤ 3) :
    Unique (threeNodeInput (destNode 3 hd)) where
  default := 0
  uniq x := by
    apply Fin.ext
    set n : ℕ := x.val
    have hn : n < (if (destNode 3 hd).val = 2 then 0 else 1) + 1 := x.isLt
    rw [destNode_val 3 hd] at hn; norm_num at hn; change n = 0; omega

private lemma condEntropyRVBits_eq_zero_of_support_eq {Ω α β : Type*} [Fintype α] [Fintype β]
    (Q : PMF Ω) (U : Ω → α) (V : Ω → β) (g : β → α)
    (hsupp : ∀ ω, Q ω ≠ 0 → U ω = g (V ω)) :
    condEntropyRVBits Q U V = 0 := by
  have hmap : Q.map (fun ω ↦ (U ω, V ω)) = Q.map (fun ω ↦ ((g ∘ V) ω, V ω)) := by
    ext ⟨a, b⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases h0 : Q ω = 0 <;> [simp [h0]; rw [Function.comp_apply, hsupp ω h0]]
  have hself := condEntropyRVBits_comp_self Q g V
  rw [condEntropyRVBits_def] at hself ⊢
  rwa [hmap]

private lemma cfInputPMF_uniform_three (hd : 3 ≤ 3) :
    let _ := instUniqueThreeNodeDest hd
    let pX1 : PMF (threeNodeInput (sourceNode 3 hd)) := PMF.uniformFintype _
    let pX : ∀ i : relayNodes 3, PMF (threeNodeInput i.val) := fun _ ↦ PMF.uniformFintype _
    ((cfInputPMF hd pX1 pX).map (fun x ↦ x (0 : Fin 3)) = PMF.uniformFintype (Fin 2)) ∧
    ((cfInputPMF hd pX1 pX).map (fun x ↦ x (1 : Fin 3)) = PMF.uniformFintype (Fin 2)) ∧
    (∀ b₀ b₁ : Fin 2,
      ((cfInputPMF hd pX1 pX).map (fun x ↦ (x (0 : Fin 3), x (1 : Fin 3)))) (b₀, b₁) =
        PMF.uniformFintype (Fin 2) b₀ * PMF.uniformFintype (Fin 2) b₁) := by
  classical
  let _ := instUniqueThreeNodeDest hd
  let pX1 : PMF (threeNodeInput (sourceNode 3 hd)) := PMF.uniformFintype _
  let pX : ∀ i : relayNodes 3, PMF (threeNodeInput i.val) := fun _ ↦ PMF.uniformFintype _
  let r₂ : relayNodes 3 := ⟨(1 : Fin 3), by simp⟩
  let eX : (∀ i : Fin 3, threeNodeInput i) ≃ Fin 2 × Fin 2 :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2 | 2 => 0
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> [rfl; rfl; (have hx := (x 2).isLt; simp at hx ⊢)]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hp0 : ∀ u : threeNodeInput (sourceNode 3 hd), pX1 u = (2 : ℝ≥0∞)⁻¹ := fun _ ↦ by
    rw [PMF.uniformFintype_apply,
      Fintype.card_congr (castCoordEquiv threeNodeInput (sourceNode_three_eq hd))]
    simp [threeNodeInput]
  have heval (b₀ b₁ : Fin 2) : cfInputPMF hd pX1 pX (eX.symm (b₀, b₁)) =
      PMF.uniformFintype (Fin 2) b₀ * PMF.uniformFintype (Fin 2) b₁ := by
    rw [cfInputPMF_apply, Fintype.prod_eq_single r₂
        (fun j hj ↦ False.elim (hj (relayNodes_three_eq_single j))), hp0]
    simp only [pX, PMF.uniformFintype_apply]
    have hcard1 : Fintype.card (threeNodeInput r₂.val) = 2 := by simp [r₂, threeNodeInput]
    rw [hcard1]; simp
  have hjoint (b₀ b₁ : Fin 2) :
      ((cfInputPMF hd pX1 pX).map (fun x ↦ (x (0 : Fin 3), x (1 : Fin 3)))) (b₀, b₁) =
        PMF.uniformFintype (Fin 2) b₀ * PMF.uniformFintype (Fin 2) b₁ := by
    rw [PMF.map_apply, tsum_fintype, ← eX.symm.sum_comp, Fintype.sum_eq_single (b₀, b₁)]
    · have hself : (eX.symm (b₀, b₁) 0, eX.symm (b₀, b₁) 1) = (b₀, b₁) := rfl
      rw [hself]; simp only [↓reduceIte, heval]
    · intro p hp; have hp' : (eX.symm p 0, eX.symm p 1) = p := Prod.ext rfl rfl
      rw [hp']; by_cases h : (b₀, b₁) = p <;> [exact False.elim (hp h.symm); simp [h]]
  refine ⟨PMF.ext fun b₀ ↦ ?_, PMF.ext fun b₁ ↦ ?_, hjoint⟩
  · have hcomp : ((cfInputPMF hd pX1 pX).map fun x ↦ x (0 : Fin 3)) =
        ((cfInputPMF hd pX1 pX).map fun x ↦ (x (0 : Fin 3), x (1 : Fin 3))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]; simp only
    rw [Fintype.sum_eq_single b₀]
    · simp only [↓reduceIte]; simp_rw [hjoint, ← Finset.mul_sum]
      have hsum1 : ∑ x : threeNodeInput 1, PMF.uniformFintype (Fin 2) x = 1 := by
        simpa [tsum_fintype] using (PMF.uniformFintype (Fin 2)).tsum_coe
      rw [hsum1, mul_one]
    · intro b₀' hb₀'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases h : b₀ = b₀' <;> [exact False.elim (hb₀' h.symm); simp [h]]
  · have hcomp : ((cfInputPMF hd pX1 pX).map fun x ↦ x (1 : Fin 3)) =
        ((cfInputPMF hd pX1 pX).map fun x ↦ (x (0 : Fin 3), x (1 : Fin 3))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]; simp only
    rw [Fintype.sum_eq_single b₁]
    · simp only [↓reduceIte]; simp_rw [hjoint, ← Finset.sum_mul]
      have hsum0 : ∑ b₀ : threeNodeInput 0, PMF.uniformFintype (Fin 2) b₀ = 1 := by
        simpa [tsum_fintype] using (PMF.uniformFintype (Fin 2)).tsum_coe
      rw [hsum0, one_mul]
    · intro b₁' hb₁'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases h : b₁ = b₁' <;> [exact False.elim (hb₁' h.symm); simp [h]]

/-- **Hypothesis sharpness on the source mutual-information bound (`hR`)**: there exists a concrete
$3$-node binary relay network satisfying `0 ≤ R`, the Wyner–Ziv covering condition `hcov`, and the
ordered-partition decodability condition `hdec`, for which omitting the source rate bound `hR`
yields an unachievable rate (`¬ IsAchievableRelayAvgRate hd W R`). -/
theorem exists_sharpness_drop_source_rate (hd : 3 ≤ 3 := by omega) :
    ∃ (X Y Yhat : Fin 3 → Type)
      (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Fintype (Yhat i))
      (_ : Unique (X (destNode 3 hd)))
      (pX1 : PMF (X (sourceNode 3 hd)))
      (pX : ∀ i : relayNodes 3, PMF (X i.val))
      (pYhat : ∀ i : relayNodes 3, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
      (W : DiscreteChannel (∀ i : Fin 3, X i) (∀ i : Fin 3, Y i))
      (P : OrderedRelayPartition 3) (Rhat : relayNodes 3 → ℝ) (R : ℝ),
      0 ≤ R ∧
      (∀ i : relayNodes 3, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i) ∧
      Rhat ∈ orderedPartitionRateRegion (cfJointPMF hd pX1 pX pYhat W) P ∧
      ¬ IsAchievableRelayAvgRate hd W R := by
  classical
  let _ := instUniqueThreeNodeDest hd
  let A : Fin 3 → Type := fun _ ↦ Fin 2
  let r₂ : relayNodes 3 := ⟨(1 : Fin 3), by simp⟩
  let pX1 : PMF (threeNodeInput (sourceNode 3 hd)) := PMF.uniformFintype _
  let pX : ∀ i : relayNodes 3, PMF (threeNodeInput i.val) := fun _ ↦ PMF.uniformFintype _
  let pYhat : ∀ i : relayNodes 3, DiscreteChannel (threeNodeInput i.val × A i.val) (A i.val) :=
    fun _ xy ↦ PMF.pure xy.2
  let W : DiscreteChannel (∀ i : Fin 3, threeNodeInput i) (∀ i : Fin 3, A i) :=
    fun x ↦ PMF.pure (fun _ ↦ x (1 : Fin 3))
  let P := singleOrderedRelayPartition 3 hd
  set Q := cfJointPMF (X := threeNodeInput) (Y := A) (Yhat := A) hd pX1 pX pYhat W
  have hQ_x1 : Q.map (fun ω ↦ ω.1 (1 : Fin 3)) = PMF.uniformFintype (Fin 2) := by
    rw [← (cfInputPMF_uniform_three hd).2.1, ← cfJointPMF_map_x hd pX1 pX pYhat W, PMF.map_comp]
    rfl
  have hsupp_y : ∀ ω, Q ω ≠ 0 → ω.2.1 = fun _ ↦ ω.1 r₂.val := by
    rintro ⟨x, y, yhat⟩ hne; rw [cfJointPMF_apply] at hne
    have hW : W x y ≠ 0 := fun h0 ↦ hne (by simp [h0])
    by_contra hy; exact hW (by simp [W, hy, r₂])
  have hrel0 : relayCondMI Q r₂ = 0 := by
    apply le_antisymm _ (relayCondMI_nonneg Q r₂)
    rw [relayCondMI_def, condMutualInfoRVBits_comm, condMutualInfoRVBits_eq_cond_sub,
      condEntropyRVBits_eq_zero_of_support_eq Q (fun ω ↦ ω.2.1 r₂.val) (fun ω ↦ ω.1 r₂.val) id
        (fun ω hω ↦ congrFun (hsupp_y ω hω) r₂.val)]
    linarith [condEntropyRVBits_nonneg Q (fun ω ↦ ω.2.1 r₂.val)
      (fun ω ↦ (ω.2.2 r₂, ω.1 r₂.val))]
  have hcond_link0 : condMutualInfoRVBits Q (fun ω ↦ ω.2.2 r₂) (fun ω ↦ ω.2.1 (1 : Fin 3))
      (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))) = 0 := by
    apply le_antisymm _ (condMutualInfoRVBits_nonneg _ _ _ _)
    rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_eq_cond_sub,
      condEntropyRVBits_eq_zero_of_support_eq Q (fun ω ↦ ω.2.1 (1 : Fin 3))
        (fun ω ↦ (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))) Prod.fst
        (fun ω hω ↦ congrFun (hsupp_y ω hω) (1 : Fin 3))]
    linarith [condEntropyRVBits_nonneg Q (fun ω ↦ ω.2.1 (1 : Fin 3))
      (fun ω ↦ (ω.2.2 r₂, (ω.1 (1 : Fin 3), ω.2.1 (2 : Fin 3))))]
  have hmi_x1_y2 : condMutualInfoRVBits Q (fun ω ↦ ω.1 (1 : Fin 3))
      (fun ω ↦ ω.2.1 (2 : Fin 3)) (fun _ ↦ ()) = 1 := by
    rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
      condEntropyRVBits_equiv_right Q (Equiv.prodPUnit _) _ _ (fun ω ↦ ω.2.1 (2 : Fin 3))
        (fun _ ↦ rfl),
      condEntropyRVBits_eq_zero_of_support_eq Q _ _ id
        (fun ω hω ↦ (congrFun (hsupp_y ω hω) (2 : Fin 3)).symm)]
    have hid := entropyRVBits_uniformFintype_id (α := Fin 2)
    rw [entropyRVBits_def, PMF.map_id] at hid
    rw [sub_zero, entropyRVBits_def, hQ_x1]; simpa using hid
  have hbound : orderedPartitionRateBound Q P (relayNodes 3) = 1 := by
    linarith [orderedPartitionRateBound_singleRelay_sub_relayCondMI hd pX1 pX pYhat W P]
  refine ⟨threeNodeInput, A, A, inferInstance, inferInstance, inferInstance, inferInstance,
    pX1, pX, pYhat, W, P, fun _ ↦ (1 / 2 : ℝ), 1, by norm_num, ?_, ?_, ?_⟩
  · intro i; rw [relayNodes_three_eq_single i, hrel0]; norm_num
  · rw [mem_orderedPartitionRateRegion_iff]; intro S hS hne
    rw [subset_relayNodes_three_eq_of_nonempty hS hne, hbound, rateSum_def,
      Fintype.sum_eq_single r₂ (fun j hj ↦ False.elim (hj (relayNodes_three_eq_single j)))]
    simp only [r₂.property, ↓reduceIte]; norm_num
  · refine not_isAchievableRelayAvgRate_of_source_indep (fun x x' hxx' ↦ ?_) (by norm_num)
    have h10 : (1 : Fin 3) ≠ sourceNode 3 hd := by rw [sourceNode_three_eq hd]; decide
    simp only [W, hxx' 1 h10]

/-- **Hypothesis sharpness on the ordered-partition decodability region (`hdec`)**: there exists a
concrete $3$-node binary relay network satisfying `0 ≤ R`, the Wyner–Ziv covering condition `hcov`,
and the source mutual-information rate bound `hR`, for which omitting the destination
ordered-partition region membership `hdec` yields an unachievable rate
(`¬ IsAchievableRelayAvgRate hd W R`). -/
theorem exists_sharpness_drop_partition_region (hd : 3 ≤ 3 := by omega) :
    ∃ (X Y Yhat : Fin 3 → Type)
      (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Fintype (Yhat i))
      (_ : Unique (X (destNode 3 hd)))
      (pX1 : PMF (X (sourceNode 3 hd)))
      (pX : ∀ i : relayNodes 3, PMF (X i.val))
      (pYhat : ∀ i : relayNodes 3, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
      (W : DiscreteChannel (∀ i : Fin 3, X i) (∀ i : Fin 3, Y i))
      (Rhat : relayNodes 3 → ℝ) (R : ℝ),
      0 ≤ R ∧
      (∀ i : relayNodes 3, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i) ∧
      R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 (sourceNode 3 hd))
        (fun ω ↦ (yhatSubRV (relayNodes 3) ω, yDestRV hd ω))
        (xSubRV (relayNodes 3)) ∧
      ¬ IsAchievableRelayAvgRate hd W R := by
  classical
  let _ := instUniqueThreeNodeDest hd
  let A : Fin 3 → Type := fun _ ↦ Fin 2
  let r₂ : relayNodes 3 := ⟨(1 : Fin 3), by simp⟩
  let pX1 : PMF (threeNodeInput (sourceNode 3 hd)) := PMF.uniformFintype _
  let pX : ∀ i : relayNodes 3, PMF (threeNodeInput i.val) := fun _ ↦ PMF.uniformFintype _
  let pYhat : ∀ i : relayNodes 3, DiscreteChannel (threeNodeInput i.val × A i.val) (A i.val) :=
    fun _ xy ↦ PMF.pure xy.2
  let W : DiscreteChannel (∀ i : Fin 3, threeNodeInput i) (∀ i : Fin 3, A i) :=
    fun x ↦ PMF.pure (fun i ↦ if i = (1 : Fin 3) then x (0 : Fin 3) else 0)
  set Q := cfJointPMF (X := threeNodeInput) (Y := A) (Yhat := A) hd pX1 pX pYhat W
  have hm := cfInputPMF_uniform_three hd
  have hQ_x0 : Q.map (fun ω ↦ ω.1 (0 : Fin 3)) = PMF.uniformFintype (Fin 2) := by
    rw [← hm.1, ← cfJointPMF_map_x hd pX1 pX pYhat W, PMF.map_comp]; rfl
  have hQ_indep : condEntropyRVBits Q (fun ω ↦ ω.1 (0 : Fin 3)) (fun ω ↦ ω.1 (1 : Fin 3)) =
      entropyRVBits Q (fun ω ↦ ω.1 (0 : Fin 3)) := by
    rw [condEntropyRVBits_eq_entropyRVBits_iff]; intro b₀ b₁
    have hc01 : Q.map (fun ω ↦ (ω.1 (0 : Fin 3), ω.1 (1 : Fin 3))) =
        (cfInputPMF hd pX1 pX).map (fun x ↦ (x (0 : Fin 3), x (1 : Fin 3))) := by
      rw [← cfJointPMF_map_x hd pX1 pX pYhat W, PMF.map_comp]; rfl
    have hc1 : Q.map (fun ω ↦ ω.1 (1 : Fin 3)) = PMF.uniformFintype (Fin 2) := by
      rw [← hm.2.1, ← cfJointPMF_map_x hd pX1 pX pYhat W, PMF.map_comp]; rfl
    rw [hc01, hQ_x0, hc1, hm.2.2 b₀ b₁]
  have hsupp_yhat : ∀ ω, Q ω ≠ 0 → ω.1 (0 : Fin 3) = ω.2.2 r₂ := by
    rintro ⟨x, y, yhat⟩ hne; rw [cfJointPMF_apply] at hne
    have hW : W x y ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hy : y = fun i ↦ if i = (1 : Fin 3) then x (0 : Fin 3) else 0 := by
      by_contra hy'; exact hW (by simp [W, hy'])
    have hprod : (∏ i : relayNodes 3, pYhat i (x i.val, y i.val) (yhat i)) =
        pYhat r₂ (x 1, y 1) (yhat r₂) :=
      Fintype.prod_eq_single r₂ (fun j hj ↦ False.elim (hj (relayNodes_three_eq_single j)))
    rw [hprod] at hne
    have hpY : pYhat r₂ (x 1, y 1) (yhat r₂) ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
    have hyhat : yhat r₂ = y 1 := by by_contra hyh'; exact hpY (by simp [pYhat, hyh'])
    dsimp only; rw [hyhat, hy]; simp
  have hmi1 : condMutualInfoRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd))
      (fun ω ↦ (yhatSubRV (relayNodes 3) ω, yDestRV hd ω)) (xSubRV (relayNodes 3)) = 1 := by
    rw [singleRelay_source_mi_eq hd Q, condMutualInfoRVBits_eq_cond_sub, hQ_indep,
      condEntropyRVBits_eq_zero_of_support_eq Q _ _
        (fun v : (Fin 2 × Fin 2) × Fin 2 ↦ v.1.1) hsupp_yhat]
    have hid := entropyRVBits_uniformFintype_id (α := Fin 2)
    rw [entropyRVBits_def, PMF.map_id] at hid
    rw [sub_zero, entropyRVBits_def, hQ_x0]; simpa using hid
  have hcov_le : ∀ i : relayNodes 3, relayCondMI Q i ≤ 1 := fun i ↦ by
    rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub]
    have hle := (condEntropyRVBits_le_entropyRVBits Q (fun ω ↦ ω.2.2 i)
      (fun ω ↦ ω.1 i.val)).trans (entropyRVBits_le_logb_card Q (fun ω ↦ ω.2.2 i))
    have hcard : Real.logb 2 (Fintype.card (A i.val)) = 1 := by dsimp [A]; simp
    linarith [condEntropyRVBits_nonneg Q (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.2.1 i.val, ω.1 i.val))]
  refine ⟨threeNodeInput, A, A, inferInstance, inferInstance, inferInstance, inferInstance,
    pX1, pX, pYhat, W, fun _ ↦ 2, 1 / 2, by norm_num,
    fun i ↦ (hcov_le i).trans_lt (by norm_num), ?_, ?_⟩
  · rw [hmi1]; norm_num
  · refine not_isAchievableRelayAvgRate_of_dest_indep ⟨PMF.pure 0, fun x ↦ ?_⟩ (by norm_num)
    rw [PMF.pure_map]
    have h21 : destNode 3 hd ≠ (1 : Fin 3) := by rw [destNode_three_eq hd]; decide
    simp [h21]

end SharpnessCounterexamples

end InformationTheory
end
