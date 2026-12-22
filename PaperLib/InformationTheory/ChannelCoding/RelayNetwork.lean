module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless Relay Networks, Causal Block Codes, and Achievable Rates

Discrete memoryless $d$-node relay networks ($3 \le d$) with source, $d - 2$ relays, and
destination, strictly causal deterministic $(N, M)$ block codes, recursive and product-form output
trajectory `PMF` laws, per-message, average, and maximum block decoding error probabilities,
achievable communication rates, Markov half-codebook expurgation, constant-relay reduction to
Shannon's point-to-point coding theorem, and source-independent or destination-independent
positive-rate impossibility converses, proved under standard Lean axioms.

## Main declarations

- `InformationTheory.sourceNode`, `InformationTheory.destNode`, `InformationTheory.relayNodes`,
  `InformationTheory.eq_source_or_mem_relayNodes_or_eq_dest`, `InformationTheory.card_relayNodes`.
- `InformationTheory.RelayNetworkBlockCode`, `InformationTheory.relayStepInput`,
  `InformationTheory.relayTrajectoryPMF`, `InformationTheory.relayTrajectoryPMF_apply`.
- `InformationTheory.relayCodeWordError`, `InformationTheory.relayCodeWordError_eq_dest_map`,
  `InformationTheory.relayAvgBlockError`, `InformationTheory.relayMaxBlockError`,
  `InformationTheory.IsAchievableRelayAvgRate`, `InformationTheory.IsAchievableRelayMaxRate`.
- `InformationTheory.exists_expurgated_relayBlockCode`,
  `InformationTheory.IsAchievableRelayAvgRate.isAchievableRelayMaxRate_of_lt`,
  `InformationTheory.constRelayChannel`,
  `InformationTheory.isAchievableRelayMaxRate_of_constRelay_lt_infoCapacity`.
- `InformationTheory.relayAvgBlockError_eq_of_dest_map_const`,
  `InformationTheory.not_isAchievableRelayAvgRate_of_source_indep`,
  `InformationTheory.not_isAchievableRelayAvgRate_of_dest_indep`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

/-! ### Network node roles -/

section NodeRoles
/-- Dedicated source node (index `0`) in a `d`-node relay network with `3 ≤ d`. -/
def sourceNode (d : ℕ) (hd : 3 ≤ d := by omega) : Fin d := ⟨0, by omega⟩

/-- Definitional unfolding of `sourceNode`. -/
lemma sourceNode_def (d : ℕ) (hd : 3 ≤ d := by omega) :
    sourceNode d hd = ⟨0, by omega⟩ := by rfl

/-- Underlying natural-number index of `sourceNode d hd`. -/
@[simp] theorem sourceNode_val (d : ℕ) (hd : 3 ≤ d := by omega) :
    (sourceNode d hd).val = 0 := by rfl

/-- Dedicated destination node (index `d - 1`) in a `d`-node relay network with `3 ≤ d`. -/
def destNode (d : ℕ) (hd : 3 ≤ d := by omega) : Fin d := ⟨d - 1, by omega⟩

/-- Definitional unfolding of `destNode`. -/
lemma destNode_def (d : ℕ) (hd : 3 ≤ d := by omega) :
    destNode d hd = ⟨d - 1, by omega⟩ := by rfl

/-- Underlying natural-number index of `destNode d hd`. -/
@[simp] theorem destNode_val (d : ℕ) (hd : 3 ≤ d := by omega) :
    (destNode d hd).val = d - 1 := by rfl

/-- Finite set of intermediate relay nodes `{i : Fin d | 0 < i.val ∧ i.val < d - 1}`. -/
def relayNodes (d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ 0 < i.val ∧ i.val < d - 1

/-- Definitional unfolding of `relayNodes`. -/
lemma relayNodes_def (d : ℕ) :
    relayNodes d = Finset.univ.filter fun i : Fin d ↦ 0 < i.val ∧ i.val < d - 1 := by rfl

/-- Membership characterization for `relayNodes d`. -/
@[simp, grind =] theorem mem_relayNodes_iff {d : ℕ} {i : Fin d} :
    i ∈ relayNodes d ↔ 0 < i.val ∧ i.val < d - 1 := by simp [relayNodes_def]

/-- The source node does not belong to `relayNodes d`. -/
theorem sourceNode_notMem_relayNodes (d : ℕ) (hd : 3 ≤ d := by omega) :
    sourceNode d hd ∉ relayNodes d := by simp

/-- The destination node does not belong to `relayNodes d`. -/
theorem destNode_notMem_relayNodes (d : ℕ) (hd : 3 ≤ d := by omega) :
    destNode d hd ∉ relayNodes d := by simp

/-- Source and destination nodes are distinct whenever `3 ≤ d`. -/
theorem sourceNode_ne_destNode (d : ℕ) (hd : 3 ≤ d := by omega) :
    sourceNode d hd ≠ destNode d hd := by rw [ne_eq, Fin.ext_iff]; simp; omega

/-- Every node in `Fin d` (`3 ≤ d`) is the source node, a relay node, or the destination node. -/
theorem eq_source_or_mem_relayNodes_or_eq_dest {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    i = sourceNode d hd ∨ i ∈ relayNodes d ∨ i = destNode d hd := by
  simp only [Fin.ext_iff, sourceNode_val, mem_relayNodes_iff, destNode_val]; omega

/-- The relay node set `relayNodes d` is nonempty whenever `3 ≤ d`. -/
theorem relayNodes_nonempty (d : ℕ) (hd : 3 ≤ d := by omega) : (relayNodes d).Nonempty :=
  ⟨⟨1, by omega⟩, by simp; omega⟩

/-- The cardinality of `relayNodes d` is `d - 2` whenever `3 ≤ d`. -/
theorem card_relayNodes (d : ℕ) (hd : 3 ≤ d := by omega) : (relayNodes d).card = d - 2 := by
  have heq : relayNodes d = (Finset.Ioo 0 (d - 1)).attach.image fun k ↦
      ⟨k.val, by have := (Finset.mem_Ioo.mp k.property).2; omega⟩ := by
    ext i
    simp only [mem_relayNodes_iff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Ioo, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i.val, ⟨h1, h2⟩, rfl⟩, fun ⟨k, ⟨h1, h2⟩, hk⟩ ↦ hk ▸ ⟨h1, h2⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Nat.card_Ioo]; omega
end NodeRoles

/-! ### Strictly causal relay block codes and output trajectory laws -/

/-- Strictly causal deterministic `(N, M)` block code for a `d`-node relay network (`3 ≤ d`) with
per-node input alphabets `X` and output alphabets `Y`. -/
@[ext]
structure RelayNetworkBlockCode {d : ℕ} (hd : 3 ≤ d) (X Y : Fin d → Type*) (N M : ℕ) where
  /-- Source block encoder mapping each message and time index to `X (sourceNode d hd)`. -/
  encSource : Fin M → Fin N → X (sourceNode d hd)
  /-- Strictly causal relay encoder at `i ∈ relayNodes d` and time `t : Fin N`. -/
  encRelay : ∀ (i : relayNodes d) (t : Fin N), (Fin t.val → Y i.val) → X i.val
  /-- Destination block decoder mapping `Fin N → Y (destNode d hd)` to `Fin M`. -/
  decoder : (Fin N → Y (destNode d hd)) → Fin M

section StepInput
variable {d N M : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*} [Unique (X (destNode d hd))]
  (C : RelayNetworkBlockCode hd X Y N M) (m : Fin M) (t : Fin N)
  (yHist : Fin t.val → ∀ i : Fin d, Y i)
/-- Full `d`-node channel input vector at time `t : Fin N` for message `m : Fin M` given strictly
past network outputs `yHist : Fin t.val → ∀ i : Fin d, Y i`. -/
def relayStepInput : ∀ i : Fin d, X i := fun i ↦
  if h1 : i = sourceNode d hd then h1 ▸ C.encSource m t
  else if hR : i ∈ relayNodes d then C.encRelay ⟨i, hR⟩ t (fun s ↦ yHist s i)
  else (show i = destNode d hd from
    ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸ default

/-- Definitional unfolding of `relayStepInput`. -/
lemma relayStepInput_def : relayStepInput hd C m t yHist = fun i ↦
    if h1 : i = sourceNode d hd then h1 ▸ C.encSource m t
    else if hR : i ∈ relayNodes d then C.encRelay ⟨i, hR⟩ t (fun s ↦ yHist s i)
    else (show i = destNode d hd from
      ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸
      default := by rfl

/-- Evaluating `relayStepInput` at `sourceNode d hd` recovers `C.encSource m t`. -/
@[simp] theorem relayStepInput_source :
    relayStepInput hd C m t yHist (sourceNode d hd) = C.encSource m t := by
  simp [relayStepInput_def]

/-- Evaluating `relayStepInput` at a relay node `i ∈ relayNodes d` recovers `C.encRelay`. -/
@[simp] theorem relayStepInput_relay {i : Fin d} (hi : i ∈ relayNodes d) :
    relayStepInput hd C m t yHist i = C.encRelay ⟨i, hi⟩ t (fun s ↦ yHist s i) := by
  have hne : i ≠ sourceNode d hd := fun h ↦ sourceNode_notMem_relayNodes d hd (h ▸ hi)
  simp [relayStepInput_def, hne, hi]

/-- Evaluating `relayStepInput` at `destNode d hd` yields `default`. -/
@[simp] theorem relayStepInput_dest :
    relayStepInput hd C m t yHist (destNode d hd) = default := Unique.eq_default _
end StepInput

section TrajectoryPMF
private lemma bind_map_snoc_apply {β : Type*} {k : ℕ} (p : PMF (Fin k → β))
    (q : (Fin k → β) → PMF β) (y : Fin (k + 1) → β) :
    (p.bind fun yHist ↦ (q yHist).map (Fin.snoc yHist)) y =
      p (Fin.init y) * q (Fin.init y) (y (Fin.last k)) := by
  classical
  rw [PMF.bind_apply, tsum_eq_single (Fin.init y)]
  · congr 1; rw [PMF.map_apply, tsum_eq_single (y (Fin.last k))]
    · simp [Fin.snoc_init_self]
    · intro yLast hyLast; simp only [ite_eq_right_iff]; intro h
      exact False.elim (hyLast (by simpa [Fin.snoc_last] using (congr_fun h (Fin.last k)).symm))
  · intro yHist hyHist
    suffices hmap : (q yHist).map (Fin.snoc yHist) y = 0 by simp [hmap]
    rw [PMF.map_apply]; convert tsum_zero with yLast; simp only [ite_eq_right_iff]; intro h
    exact False.elim (hyHist (by simpa [Fin.init_snoc] using (congr_arg Fin.init h).symm))

variable {d N M : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*} [Unique (X (destNode d hd))]
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
  (C : RelayNetworkBlockCode hd X Y N M) (m : Fin M)
private def relayTrajectoryPrefix : (k : ℕ) → k ≤ N → PMF (Fin k → ∀ i : Fin d, Y i)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk =>
    (relayTrajectoryPrefix k (Nat.le_of_succ_le hk)).bind fun yHist ↦
      (W (relayStepInput hd C m ⟨k, hk⟩ yHist)).map (Fin.snoc yHist)

private lemma relayTrajectoryPrefix_apply :
    ∀ (k : ℕ) (hk : k ≤ N) (y : Fin k → ∀ i : Fin d, Y i),
      relayTrajectoryPrefix hd W C m k hk y = ∏ t : Fin k,
        W (relayStepInput hd C m ⟨t.val, t.isLt.trans_le hk⟩
          (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)) (y t)
  | 0, _, y => by
    classical
    obtain rfl : y = Fin.elim0 := Subsingleton.elim _ _; simp [relayTrajectoryPrefix]
  | k + 1, hk, y => by
    simp only [relayTrajectoryPrefix]
    rw [bind_map_snoc_apply, relayTrajectoryPrefix_apply k (Nat.le_of_succ_le hk),
      Fin.prod_univ_castSucc]; rfl

/-- Full `N`-step output trajectory `PMF` induced by message `m` under causal code `C` on `W`. -/
def relayTrajectoryPMF : PMF (Fin N → ∀ i : Fin d, Y i) := relayTrajectoryPrefix hd W C m N le_rfl

/-- Exact causal product factorization of `relayTrajectoryPMF` at output trajectory `y`. -/
@[simp] theorem relayTrajectoryPMF_apply (y : Fin N → ∀ i : Fin d, Y i) :
    relayTrajectoryPMF hd W C m y = ∏ t : Fin N,
      W (relayStepInput hd C m t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)) (y t) :=
  relayTrajectoryPrefix_apply hd W C m N le_rfl y
end TrajectoryPMF

/-! ### Decoding error probabilities and operational achievable rates -/

section DecodingErrors
variable {d : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*} [∀ i, Fintype (Y i)]
  [Unique (X (destNode d hd))] {N M : ℕ}
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
  (C : RelayNetworkBlockCode hd X Y N M)
/-- Per-message block decoding error probability when message `m : Fin M` is transmitted. -/
def relayCodeWordError (m : Fin M) : ℝ :=
  ∑ y : Fin N → ∀ i : Fin d, Y i,
    if C.decoder (fun t ↦ y t (destNode d hd)) ≠ m then
      (relayTrajectoryPMF hd W C m y).toReal else 0

/-- Definitional unfolding of `relayCodeWordError`. -/
lemma relayCodeWordError_def (m : Fin M) :
    relayCodeWordError hd W C m = ∑ y : Fin N → ∀ i : Fin d, Y i,
      if C.decoder (fun t ↦ y t (destNode d hd)) ≠ m then
        (relayTrajectoryPMF hd W C m y).toReal else 0 := by rfl

/-- Every per-message relay block decoding error probability is nonnegative. -/
theorem relayCodeWordError_nonneg (m : Fin M) : 0 ≤ relayCodeWordError hd W C m := by
  rw [relayCodeWordError_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Every per-message relay block decoding error probability is at most `1`. -/
theorem relayCodeWordError_le_one (m : Fin M) : relayCodeWordError hd W C m ≤ 1 := by
  rw [relayCodeWordError_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (relayTrajectoryPMF hd W C m).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Representation of `relayCodeWordError` via the destination-output marginal of
`relayTrajectoryPMF`. -/
theorem relayCodeWordError_eq_dest_map (m : Fin M) :
    relayCodeWordError hd W C m = ∑ yDest : Fin N → Y (destNode d hd),
      if C.decoder yDest ≠ m then
        ((relayTrajectoryPMF hd W C m).map (fun y t ↦ y t (destNode d hd)) yDest).toReal
      else 0 := by
  classical
  let π : (Fin N → ∀ i : Fin d, Y i) → (Fin N → Y (destNode d hd)) :=
    fun y t ↦ y t (destNode d hd)
  let p := relayTrajectoryPMF hd W C m
  change relayCodeWordError hd W C m =
    ∑ yDest, if C.decoder yDest ≠ m then (p.map π yDest).toReal else 0
  have hmap : ∀ yDest, (p.map π yDest).toReal =
      ∑ y, if yDest = π y then (p y).toReal else 0 := fun yDest ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    · intro y _; split_ifs <;> [exact p.apply_ne_top y; simp]
  have hpush : ∀ yDest,
      (if C.decoder yDest ≠ m then ∑ y, if yDest = π y then (p y).toReal else 0 else 0) =
      ∑ y, if yDest = π y then (if C.decoder yDest ≠ m then (p y).toReal else 0) else 0 :=
    fun yDest ↦ by by_cases hdec : C.decoder yDest ≠ m <;> simp [hdec]
  simp_rw [hmap, hpush]
  rw [Finset.sum_comm, relayCodeWordError_def]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [π, p]

/-- Uniform-message average block decoding error probability of causal relay block code `C`. -/
def relayAvgBlockError : ℝ := (∑ m : Fin M, relayCodeWordError hd W C m) / (M : ℝ)

/-- Definitional unfolding of `relayAvgBlockError`. -/
lemma relayAvgBlockError_def :
    relayAvgBlockError hd W C = (∑ m : Fin M, relayCodeWordError hd W C m) / (M : ℝ) := by rfl

/-- Average relay block decoding error probability is nonnegative. -/
theorem relayAvgBlockError_nonneg : 0 ≤ relayAvgBlockError hd W C := by
  rw [relayAvgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ relayCodeWordError_nonneg hd W C m)
    (Nat.cast_nonneg M)

/-- Average relay block decoding error probability is at most `1`. -/
theorem relayAvgBlockError_le_one : relayAvgBlockError hd W C ≤ 1 := by
  rw [relayAvgBlockError_def]; rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hM)]
    exact (Finset.sum_le_sum fun m _ ↦ relayCodeWordError_le_one hd W C m).trans_eq (by simp)

/-- Worst-case maximum block decoding error probability of causal relay block code `C`. -/
def relayMaxBlockError : ℝ := sSup (Set.range fun m : Fin M ↦ relayCodeWordError hd W C m)

/-- Definitional unfolding of `relayMaxBlockError`. -/
lemma relayMaxBlockError_def :
    relayMaxBlockError hd W C =
      sSup (Set.range fun m : Fin M ↦ relayCodeWordError hd W C m) := by rfl

private lemma bddAbove_range_relayCodeWordError :
    BddAbove (Set.range fun m : Fin M ↦ relayCodeWordError hd W C m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact relayCodeWordError_le_one hd W C m⟩

/-- Every per-message error is bounded above by `relayMaxBlockError hd W C`. -/
theorem relayCodeWordError_le_relayMaxBlockError (m : Fin M) :
    relayCodeWordError hd W C m ≤ relayMaxBlockError hd W C := by
  rw [relayMaxBlockError_def]; exact le_csSup (bddAbove_range_relayCodeWordError hd W C) ⟨m, rfl⟩

/-- Upper-bound characterization of `relayMaxBlockError` when `1 ≤ M`. -/
theorem relayMaxBlockError_le_iff (hM : 1 ≤ M) {ε : ℝ} :
    relayMaxBlockError hd W C ≤ ε ↔ ∀ m : Fin M, relayCodeWordError hd W C m ≤ ε := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [relayMaxBlockError_def, csSup_le_iff (bddAbove_range_relayCodeWordError hd W C)
    (Set.range_nonempty _), Set.forall_mem_range]

/-- Maximum relay block decoding error probability is nonnegative. -/
theorem relayMaxBlockError_nonneg : 0 ≤ relayMaxBlockError hd W C := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [relayMaxBlockError_def]
  · exact (relayCodeWordError_nonneg hd W C ⟨0, hM⟩).trans
      (relayCodeWordError_le_relayMaxBlockError hd W C ⟨0, hM⟩)

/-- Maximum relay block decoding error probability is at most `1`. -/
theorem relayMaxBlockError_le_one : relayMaxBlockError hd W C ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [relayMaxBlockError_def]
  · exact (relayMaxBlockError_le_iff hd W C hM).mpr (relayCodeWordError_le_one hd W C)

/-- When `1 ≤ M`, average relay block error does not exceed maximum relay block error. -/
theorem relayAvgBlockError_le_relayMaxBlockError (hM : 1 ≤ M) :
    relayAvgBlockError hd W C ≤ relayMaxBlockError hd W C := by
  rw [relayAvgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
  exact (Finset.sum_le_sum fun m _ ↦ relayCodeWordError_le_relayMaxBlockError hd W C m).trans_eq
    (by simp [mul_comm])
end DecodingErrors

section AchievableRateDefs
variable {d : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*} [∀ i, Fintype (Y i)]
  [Unique (X (destNode d hd))] (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Achievability of communication rate `R ≥ 0` under average block error over `W`. -/
def IsAchievableRelayAvgRate (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ N, RelayNetworkBlockCode hd X Y N (M N)),
    (∀ N, 1 ≤ N → 1 ≤ M N ∧ R ≤ Real.logb 2 (M N) / (N : ℝ)) ∧
      Tendsto (fun N ↦ relayAvgBlockError hd W (C N)) atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRelayAvgRate`. -/
lemma isAchievableRelayAvgRate_def (R : ℝ) : IsAchievableRelayAvgRate hd W R =
    (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ N, RelayNetworkBlockCode hd X Y N (M N)),
      (∀ N, 1 ≤ N → 1 ≤ M N ∧ R ≤ Real.logb 2 (M N) / (N : ℝ)) ∧
        Tendsto (fun N ↦ relayAvgBlockError hd W (C N)) atTop (nhds 0)) := by rfl

/-- Achievability of communication rate `R ≥ 0` under maximum block error over `W`. -/
def IsAchievableRelayMaxRate (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ N, RelayNetworkBlockCode hd X Y N (M N)),
    (∀ N, 1 ≤ N → 1 ≤ M N ∧ R ≤ Real.logb 2 (M N) / (N : ℝ)) ∧
      Tendsto (fun N ↦ relayMaxBlockError hd W (C N)) atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRelayMaxRate`. -/
lemma isAchievableRelayMaxRate_def (R : ℝ) : IsAchievableRelayMaxRate hd W R =
    (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ N, RelayNetworkBlockCode hd X Y N (M N)),
      (∀ N, 1 ≤ N → 1 ≤ M N ∧ R ≤ Real.logb 2 (M N) / (N : ℝ)) ∧
        Tendsto (fun N ↦ relayMaxBlockError hd W (C N)) atTop (nhds 0)) := by rfl
end AchievableRateDefs

section AchievableRateAPI
variable {d : ℕ} {hd : 3 ≤ d} {X Y : Fin d → Type*} [∀ i, Fintype (Y i)]
  [Unique (X (destNode d hd))] {W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)}
/-- Equivalence characterization of `IsAchievableRelayAvgRate`. -/
@[simp, grind =] theorem isAchievableRelayAvgRate_iff {R : ℝ} :
    IsAchievableRelayAvgRate hd W R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ N, RelayNetworkBlockCode hd X Y N (M N)),
        (∀ N, 1 ≤ N → 1 ≤ M N ∧ R ≤ Real.logb 2 (M N) / (N : ℝ)) ∧
          Tendsto (fun N ↦ relayAvgBlockError hd W (C N)) atTop (nhds 0) := by rfl

/-- Equivalence characterization of `IsAchievableRelayMaxRate`. -/
@[simp, grind =] theorem isAchievableRelayMaxRate_iff {R : ℝ} :
    IsAchievableRelayMaxRate hd W R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ N, RelayNetworkBlockCode hd X Y N (M N)),
        (∀ N, 1 ≤ N → 1 ≤ M N ∧ R ≤ Real.logb 2 (M N) / (N : ℝ)) ∧
          Tendsto (fun N ↦ relayMaxBlockError hd W (C N)) atTop (nhds 0) := by rfl

/-- Every rate achievable under maximum block error is achievable under average block error. -/
theorem IsAchievableRelayMaxRate.isAchievableRelayAvgRate {R : ℝ}
    (h : IsAchievableRelayMaxRate hd W R) : IsAchievableRelayAvgRate hd W R := by
  rw [isAchievableRelayMaxRate_iff] at h; obtain ⟨hR0, M, C, hM, herr⟩ := h
  rw [isAchievableRelayAvgRate_iff]; refine ⟨hR0, M, C, hM, squeeze_zero' ?_ ?_ herr⟩
  · exact Filter.Eventually.of_forall fun N ↦ relayAvgBlockError_nonneg hd W (C N)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact relayAvgBlockError_le_relayMaxBlockError hd W (C N) (hM N hN).1

/-- Downward monotonicity of `IsAchievableRelayAvgRate` on `[0, ∞)`. -/
theorem IsAchievableRelayAvgRate.of_le {R R' : ℝ} (h : IsAchievableRelayAvgRate hd W R')
    (hR0 : 0 ≤ R) (hRR' : R ≤ R') : IsAchievableRelayAvgRate hd W R := by
  rw [isAchievableRelayAvgRate_iff] at h ⊢; obtain ⟨_, M, C, hM, herr⟩ := h
  exact ⟨hR0, M, C, fun N hN ↦ ⟨(hM N hN).1, hRR'.trans (hM N hN).2⟩, herr⟩

/-- Downward monotonicity of `IsAchievableRelayMaxRate` on `[0, ∞)`. -/
theorem IsAchievableRelayMaxRate.of_le {R R' : ℝ} (h : IsAchievableRelayMaxRate hd W R')
    (hR0 : 0 ≤ R) (hRR' : R ≤ R') : IsAchievableRelayMaxRate hd W R := by
  rw [isAchievableRelayMaxRate_iff] at h ⊢; obtain ⟨_, M, C, hM, herr⟩ := h
  exact ⟨hR0, M, C, fun N hN ↦ ⟨(hM N hN).1, hRR'.trans (hM N hN).2⟩, herr⟩
end AchievableRateAPI

section ZeroRate
variable {d : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*} [∀ i, Fintype (Y i)]
  [Unique (X (destNode d hd))] [Nonempty (X (sourceNode d hd))]
  [∀ i : relayNodes d, Nonempty (X i.val)]
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Zero rate `R = 0` is achievable under maximum error on nonempty source and relay alphabets. -/
theorem isAchievableRelayMaxRate_zero : IsAchievableRelayMaxRate hd W 0 := by
  let C : ∀ N, RelayNetworkBlockCode hd X Y N 1 := fun N ↦
    { encSource := fun _ _ ↦ Classical.arbitrary _
      encRelay := fun _ _ _ ↦ Classical.arbitrary _, decoder := fun _ ↦ 0 }
  rw [isAchievableRelayMaxRate_def]
  refine ⟨le_rfl, fun _ ↦ 1, C, fun N _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have herr0 : ∀ N, relayMaxBlockError hd W (C N) = 0 := fun N ↦ le_antisymm
    ((relayMaxBlockError_le_iff hd W (C N) le_rfl).mpr fun m ↦ by
      rw [relayCodeWordError_def, Finset.sum_eq_zero fun y _ ↦ by simp [Subsingleton.elim _ m]])
    (relayMaxBlockError_nonneg hd W (C N))
  simp_rw [herr0]; exact tendsto_const_nhds

/-- Zero rate `R = 0` is achievable under average error on nonempty source and relay alphabets. -/
theorem isAchievableRelayAvgRate_zero : IsAchievableRelayAvgRate hd W 0 :=
  (isAchievableRelayMaxRate_zero hd W).isAchievableRelayAvgRate
end ZeroRate

/-! ### Markov half-codebook expurgation -/

section Expurgation
private lemma rate_le_logb_div {R : ℝ} {N K : ℕ} (hN : 1 ≤ N)
    (hpow : (2 : ℝ) ^ (R * (N : ℝ)) ≤ (K : ℝ)) : R ≤ Real.logb 2 K / (N : ℝ) := by
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  refine (le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr ?_
  rw [Real.logb]; exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)

/-- **Markov relay codebook expurgation**: from any `(N, M')` causal relay block code `C` with
`1 ≤ k` and `2 * k ≤ M'`, retaining `k` low-error messages yields an `(N, k)` causal relay block
code `C'` with `relayMaxBlockError hd W C' ≤ 2 * relayAvgBlockError hd W C`. -/
theorem exists_expurgated_relayBlockCode {d N k M' : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*}
    [∀ i, Fintype (Y i)] [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (hk : 1 ≤ k) (hM' : 2 * k ≤ M') (C : RelayNetworkBlockCode hd X Y N M') :
    ∃ C' : RelayNetworkBlockCode hd X Y N k,
      relayMaxBlockError hd W C' ≤ 2 * relayAvgBlockError hd W C := by
  classical
  have hM'_pos : 0 < M' := by omega
  let G := Finset.univ.filter fun m : Fin M' ↦
    relayCodeWordError hd W C m ≤ 2 * relayAvgBlockError hd W C
  have hG_card : k ≤ G.card := by
    by_contra hlt; push Not at hlt
    let B := Finset.univ.filter fun m : Fin M' ↦
      ¬ relayCodeWordError hd W C m ≤ 2 * relayAvgBlockError hd W C
    have hpart : G.card + B.card = M' := by
      simpa [G, B, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (p := fun m : Fin M' ↦ relayCodeWordError hd W C m ≤ 2 * relayAvgBlockError hd W C)
        (s := Finset.univ)
    have h2B : (M' : ℝ) < 2 * B.card := by exact_mod_cast (show M' < 2 * B.card by omega)
    have hsum_gt : (B.card : ℝ) * (2 * relayAvgBlockError hd W C) <
        ∑ m ∈ B, relayCodeWordError hd W C m := by
      rw [show (B.card : ℝ) * (2 * relayAvgBlockError hd W C) =
        ∑ _m ∈ B, 2 * relayAvgBlockError hd W C by simp]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun m hm ↦
        not_le.mp (Finset.mem_filter.mp hm).2
    have hsum_le : (∑ m ∈ B, relayCodeWordError hd W C m) ≤
        (M' : ℝ) * relayAvgBlockError hd W C :=
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦ relayCodeWordError_nonneg hd W C m).trans_eq <| by
        rw [relayAvgBlockError_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM'_pos.ne')]
    nlinarith [relayAvgBlockError_nonneg hd W C]
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG_card
  let e : Fin k ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let ι : Fin k → Fin M' := fun j ↦ (e j).val
  have hι_inj : Function.Injective ι := fun j₁ j₂ h ↦ e.injective (Subtype.ext h)
  let C' : RelayNetworkBlockCode hd X Y N k :=
    { encSource := fun j ↦ C.encSource (ι j), encRelay := C.encRelay
      decoder := fun y ↦ if h : ∃ j : Fin k, ι j = C.decoder y then h.choose else ⟨0, hk⟩ }
  refine ⟨C', (relayMaxBlockError_le_iff hd W C' hk).mpr fun j ↦ ?_⟩
  have htraj : relayTrajectoryPMF hd W C' j = relayTrajectoryPMF hd W C (ι j) := by
    ext y; simp only [relayTrajectoryPMF_apply]; rfl
  refine (?_ : relayCodeWordError hd W C' j ≤ relayCodeWordError hd W C (ι j)).trans
    ((Finset.mem_filter.mp (hSG (e j).property)).2)
  rw [relayCodeWordError_def, relayCodeWordError_def, htraj]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h1 h2
  · rfl
  · exfalso
    have hy : C.decoder (fun t ↦ y t (destNode d hd)) = ι j := not_not.mp h2
    have hex : ∃ j' : Fin k, ι j' = C.decoder (fun t ↦ y t (destNode d hd)) := ⟨j, hy.symm⟩
    exact h1 (by simp only [C', hex, ↓reduceDIte]; exact hι_inj (hex.choose_spec.trans hy))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Any nonnegative rate `R` strictly below an average-error achievable rate `R'` is achievable
under maximum block error via Markov half-codebook expurgation. -/
theorem IsAchievableRelayAvgRate.isAchievableRelayMaxRate_of_lt {d : ℕ} {hd : 3 ≤ d}
    {X Y : Fin d → Type*} [∀ i, Fintype (Y i)] [Unique (X (destNode d hd))]
    [Nonempty (X (sourceNode d hd))] [∀ i : relayNodes d, Nonempty (X i.val)]
    {W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)} {R R' : ℝ}
    (h : IsAchievableRelayAvgRate hd W R') (hR0 : 0 ≤ R) (hRR' : R < R') :
    IsAchievableRelayMaxRate hd W R := by
  classical
  rw [isAchievableRelayAvgRate_iff] at h; obtain ⟨_, M₁, C₁, hM₁, herr₁⟩ := h
  let N₀ : ℕ := max 1 ⌈2 / (R' - R)⌉₊
  have hgap : 0 < R' - R := sub_pos.mpr hRR'
  have hlarge : ∀ N : ℕ, N₀ ≤ N →
      1 ≤ M₁ N / 2 ∧ 2 * (M₁ N / 2) ≤ M₁ N ∧ R ≤ Real.logb 2 (M₁ N / 2 : ℕ) / (N : ℝ) := by
    intro N hN
    have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hceil : 2 / (R' - R) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hN))
    have hRN2 : R * (N : ℝ) + 2 ≤ R' * (N : ℝ) := by
      have := (div_le_iff₀ hgap).mp hceil; nlinarith
    obtain ⟨hM₁_ge1, hM₁_rate⟩ := hM₁ N hN1
    have hexp_le : (2 : ℝ) ^ (R * (N : ℝ) + 2) ≤ (M₁ N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (hRN2.trans ((le_div_iff₀ hN_pos).mp hM₁_rate))).trans_eq
        (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hM₁_ge1))
    have hpow_ge1 : 1 ≤ (2 : ℝ) ^ (R * (N : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hR0 (Nat.cast_nonneg N))
    have h4pow : 4 * (2 : ℝ) ^ (R * (N : ℝ)) ≤ (M₁ N : ℝ) := by
      have : (2 : ℝ) ^ (R * (N : ℝ) + 2) = 4 * (2 : ℝ) ^ (R * (N : ℝ)) := by
        rw [Real.rpow_add (by norm_num)]; norm_num; ring
      linarith
    have hM₁_ge4 : 4 ≤ M₁ N := by exact_mod_cast (show (4 : ℝ) ≤ M₁ N by nlinarith)
    have hM₁_lt : (M₁ N : ℝ) ≤ 2 * ((M₁ N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show M₁ N ≤ 2 * (M₁ N / 2) + 1 by omega)
    exact ⟨by omega, Nat.mul_div_le (M₁ N) 2, rate_le_logb_div hN1 (by linarith)⟩
  let expCode (N : ℕ) (hN : N₀ ≤ N) :=
    exists_expurgated_relayBlockCode hd W (hlarge N hN).1 (hlarge N hN).2.1 (C₁ N)
  let pack : ∀ N : ℕ, Σ' M : ℕ, RelayNetworkBlockCode hd X Y N M := fun N ↦
    if hN : N₀ ≤ N then ⟨M₁ N / 2, (expCode N hN).choose⟩
    else ⟨max 1 ⌈(2 : ℝ) ^ (R * (N : ℝ))⌉₊,
      { encSource := fun _ _ ↦ Classical.arbitrary _
        encRelay := fun _ _ _ ↦ Classical.arbitrary _
        decoder := fun _ ↦ ⟨0, le_max_left 1 _⟩ }⟩
  rw [isAchievableRelayMaxRate_iff]
  refine ⟨hR0, fun N ↦ (pack N).1, fun N ↦ (pack N).2, ?_, ?_⟩
  · intro N hN1; by_cases hN : N₀ ≤ N
    · simp only [pack, hN, ↓reduceDIte]; exact ⟨(hlarge N hN).1, (hlarge N hN).2.2⟩
    · simp only [pack, hN, ↓reduceDIte]
      exact ⟨le_max_left 1 _,
        rate_le_logb_div hN1 ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))⟩
  · have h2err : Tendsto (fun N ↦ 2 * relayAvgBlockError hd W (C₁ N)) atTop (nhds 0) := by
      simpa using herr₁.const_mul 2
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun N ↦ relayMaxBlockError_nonneg hd W (pack N).2) ?_ h2err
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have heq : pack N = ⟨M₁ N / 2, (expCode N hN).choose⟩ := by simp [pack, hN]
    rw [heq]; exact (expCode N hN).choose_spec
end Expurgation

/-! ### Constant-relay reduction to Shannon's point-to-point coding theorem -/

section ConstRelayDefs
variable {d : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*} [Unique (X (destNode d hd))]
  (xRelay : ∀ i : relayNodes d, X i.val)
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Point-to-point discrete channel from `X (sourceNode d hd)` to `Y (destNode d hd)` induced by
holding every relay node `i ∈ relayNodes d` at fixed input symbol `xRelay i`. -/
def constRelayChannel : DiscreteChannel (X (sourceNode d hd)) (Y (destNode d hd)) :=
  fun x₀ ↦ (W (fun i ↦
    if h1 : i = sourceNode d hd then h1 ▸ x₀
    else if hR : i ∈ relayNodes d then xRelay ⟨i, hR⟩
    else (show i = destNode d hd from
      ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸
      default)).map (fun y ↦ y (destNode d hd))

/-- Definitional unfolding of `constRelayChannel`. -/
lemma constRelayChannel_def : constRelayChannel hd xRelay W = fun x₀ ↦ (W (fun i ↦
    if h1 : i = sourceNode d hd then h1 ▸ x₀
    else if hR : i ∈ relayNodes d then xRelay ⟨i, hR⟩
    else (show i = destNode d hd from
      ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸
      default)).map (fun y ↦ y (destNode d hd)) := by rfl

/-- Evaluating `constRelayChannel hd xRelay W` at source symbol `x₀`. -/
@[simp] theorem constRelayChannel_apply (x₀ : X (sourceNode d hd)) :
    constRelayChannel hd xRelay W x₀ = (W (fun i ↦
      if h1 : i = sourceNode d hd then h1 ▸ x₀
      else if hR : i ∈ relayNodes d then xRelay ⟨i, hR⟩
      else (show i = destNode d hd from
        ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸
        default)).map (fun y ↦ y (destNode d hd)) := by rfl
end ConstRelayDefs

section ConstantRelayReduction
private lemma map_pi_coord {ι α β : Type*} [Fintype ι] [Finite α] (μ : ι → PMF α) (f : α → β) :
    (PMF.pi μ).map (fun y i ↦ f (y i)) = PMF.pi (fun i ↦ (μ i).map f) := by
  classical
  cases nonempty_fintype α; ext z; rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  have hprod : ∏ i : ι, (μ i).map f (z i) =
      ∏ i : ι, ∑ a : α, if z i = f a then μ i a else 0 :=
    Finset.prod_congr rfl fun i _ ↦ by rw [PMF.map_apply, tsum_fintype]
  rw [hprod, Fintype.prod_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [PMF.pi_apply]
  by_cases hz : z = fun i ↦ f (y i)
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have ⟨i₀, hi₀⟩ : ∃ i : ι, z i ≠ f (y i) := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- Holding all relay encoders constant at `xRelay` achieves under maximum block error every rate
`0 ≤ R < infoCapacity (constRelayChannel hd xRelay W)`. -/
theorem isAchievableRelayMaxRate_of_constRelay_lt_infoCapacity {d : ℕ} (hd : 3 ≤ d)
    {X Y : Fin d → Type*} [Fintype (X (sourceNode d hd))] [Nonempty (X (sourceNode d hd))]
    [∀ i, Fintype (Y i)] [Unique (X (destNode d hd))] (xRelay : ∀ i : relayNodes d, X i.val)
    {W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R < infoCapacity (constRelayChannel hd xRelay W)) :
    IsAchievableRelayMaxRate hd W R := by
  classical
  let W₀ := constRelayChannel hd xRelay W
  obtain ⟨_, M, C₀, hM, herr⟩ := isAchievableMaxRate_of_lt_infoCapacity (W := W₀) hR0 hR
  let liftCode : ∀ N, RelayNetworkBlockCode hd X Y N (M N) := fun N ↦
    { encSource := (C₀ N).encoder, encRelay := fun i _ _ ↦ xRelay i, decoder := (C₀ N).decoder }
  have htraj_map : ∀ (N : ℕ) (m : Fin (M N)),
      (relayTrajectoryPMF hd W (liftCode N) m).map (fun y t ↦ y t (destNode d hd)) =
        dmcExtend N W₀ ((C₀ N).encoder m) := by
    intro N m
    let xStep : Fin N → ∀ i : Fin d, X i := fun t i ↦
      if h1 : i = sourceNode d hd then h1 ▸ (C₀ N).encoder m t
      else if hR : i ∈ relayNodes d then xRelay ⟨i, hR⟩
      else (show i = destNode d hd from
        ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸ default
    have hpi : relayTrajectoryPMF hd W (liftCode N) m = PMF.pi (fun t ↦ W (xStep t)) := by
      ext y; rw [relayTrajectoryPMF_apply, PMF.pi_apply]; rfl
    rw [hpi, map_pi_coord (fun t ↦ W (xStep t)) (fun u ↦ u (destNode d hd)), dmcExtend_apply]; rfl
  have herr_eq : ∀ N, relayMaxBlockError hd W (liftCode N) = maxBlockError W₀ (C₀ N) := by
    intro N; simp only [relayMaxBlockError_def, maxBlockError_def]; congr 1; ext v
    simp only [Set.mem_range]; refine exists_congr fun m ↦ ?_
    rw [relayCodeWordError_eq_dest_map, htraj_map N m, codeWordError_def]
  rw [isAchievableRelayMaxRate_iff]
  refine ⟨hR0, M, liftCode, hM, ?_⟩
  simp_rw [herr_eq]; exact herr
end ConstantRelayReduction

/-! ### Positive-rate impossibility converses -/

section ImpossibilityConverses
private lemma map_dest_relayTrajectoryPrefix_eq_pi {d N M : ℕ} (hd : 3 ≤ d)
    {X Y : Fin d → Type*} [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (C : RelayNetworkBlockCode hd X Y N M) (m : Fin M) (q₀ : PMF (Y (destNode d hd)))
    (hq₀ : ∀ x : ∀ i : Fin d, X i, (W x).map (fun y ↦ y (destNode d hd)) = q₀) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (relayTrajectoryPrefix hd W C m k hk).map (fun y t ↦ y t (destNode d hd)) =
        PMF.pi (fun _ : Fin k ↦ q₀)
  | 0, _ => by
    classical
    ext yDest; obtain rfl : yDest = Fin.elim0 := Subsingleton.elim _ _
    rw [PMF.pi_apply, Fintype.prod_empty, relayTrajectoryPrefix, PMF.pure_map, PMF.pure_apply]
    simp [Subsingleton.elim (fun _ : Fin 0 ↦ _) Fin.elim0]
  | k + 1, hk => by
    classical
    let πk (y : Fin k → ∀ i : Fin d, Y i) (t : Fin k) := y t (destNode d hd)
    let πsucc (y : Fin (k + 1) → ∀ i : Fin d, Y i) (t : Fin (k + 1)) := y t (destNode d hd)
    let snocDest := Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y (destNode d hd))
    change ((relayTrajectoryPrefix hd W C m (k + 1) hk).map πsucc) = PMF.pi fun _ ↦ q₀
    simp only [relayTrajectoryPrefix]; rw [PMF.map_bind]
    have hstep (yHist : Fin k → ∀ i : Fin d, Y i) :
        ((W (relayStepInput hd C m ⟨k, hk⟩ yHist)).map (Fin.snoc yHist)).map πsucc =
          q₀.map (snocDest (πk yHist)) := by
      rw [PMF.map_comp]
      have hcomp : πsucc ∘ Fin.snoc yHist =
          snocDest (πk yHist) ∘ (fun yLast : ∀ i : Fin d, Y i ↦ yLast (destNode d hd)) := by
        ext yLast t; refine Fin.lastCases (by simp [πsucc, snocDest]) (fun s ↦ ?_) t
        simp [πsucc, πk, snocDest]
      rw [hcomp, ← PMF.map_comp, hq₀]
    simp_rw [hstep]
    have hbind_map := (PMF.bind_map (relayTrajectoryPrefix hd W C m k (Nat.le_of_succ_le hk)) πk
      (fun yDestHist ↦ q₀.map (snocDest yDestHist))).symm
    change ((relayTrajectoryPrefix hd W C m k (Nat.le_of_succ_le hk)).bind
      ((fun yDestHist ↦ q₀.map (snocDest yDestHist)) ∘ πk)) = _
    rw [hbind_map, map_dest_relayTrajectoryPrefix_eq_pi hd W C m q₀ hq₀ k (Nat.le_of_succ_le hk)]
    ext yDest; rw [bind_map_snoc_apply, PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_castSucc]; rfl

variable {d : ℕ} {X Y : Fin d → Type*} [∀ i, Fintype (Y i)]
/-- Whenever the destination-output marginal of `relayTrajectoryPMF hd W C m` equals a common law
`Q` independent of `m : Fin M` (`1 ≤ M`), the average decoding error is `1 - 1 / M`. -/
theorem relayAvgBlockError_eq_of_dest_map_const {N M : ℕ} (hd : 3 ≤ d)
    [Unique (X (destNode d hd))] (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (C : RelayNetworkBlockCode hd X Y N M) (hM : 1 ≤ M) (Q : PMF (Fin N → Y (destNode d hd)))
    (hQ : ∀ m : Fin M,
      (relayTrajectoryPMF hd W C m).map (fun y t ↦ y t (destNode d hd)) = Q) :
    relayAvgBlockError hd W C = 1 - 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : ∑ m : Fin M, relayCodeWordError hd W C m = (M : ℝ) - 1 := by
    simp_rw [relayCodeWordError_eq_dest_map, hQ]; rw [Finset.sum_comm]
    have hinner (yDest : Fin N → Y (destNode d hd)) :
        (∑ m : Fin M, if C.decoder yDest ≠ m then (Q yDest).toReal else 0) =
          ((M : ℝ) - 1) * (Q yDest).toReal := by
      set c : ℝ := (Q yDest).toReal
      have h1 : (∑ m : Fin M, if C.decoder yDest ≠ m then c else 0) +
          (∑ m : Fin M, if C.decoder yDest = m then c else 0) = (M : ℝ) * c := by
        rw [← Finset.sum_add_distrib]; trans (∑ _m : Fin M, c)
        · exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : C.decoder yDest = m <;> simp [hm]
        · simp
      have h2 : (∑ m : Fin M, if C.decoder yDest = m then c else 0) = c := by simp
      linarith
    simp_rw [hinner, ← Finset.mul_sum, Q.sum_toReal_eq_one, mul_one]
  rw [relayAvgBlockError_def, hsum, sub_div, div_self hM_pos.ne']

private lemma not_isAchievableRelayAvgRate_of_avgError_formula (hd : 3 ≤ d)
    [Unique (X (destNode d hd))] (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (hform : ∀ (N M : ℕ) (C : RelayNetworkBlockCode hd X Y N M),
      1 ≤ M → relayAvgBlockError hd W C = 1 - 1 / (M : ℝ)) {R : ℝ} (hR : 0 < R) :
    ¬ IsAchievableRelayAvgRate hd W R := by
  rw [isAchievableRelayAvgRate_iff]; rintro ⟨_, M, C, hM, herr⟩
  let N₁ : ℕ := max 1 ⌈1 / R⌉₊
  have hev_lt : ∀ᶠ N in atTop, relayAvgBlockError hd W (C N) < 1 / 2 :=
    herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hlt, hN₁⟩ := (hev_lt.and (eventually_ge_atTop N₁)).exists
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN₁
  obtain ⟨hM1, hrate⟩ := hM N hN1
  have hRN : 1 ≤ R * (N : ℝ) := by
    have := (div_le_iff₀ hR).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hN₁)))
    linarith
  have hlogb : 1 ≤ Real.logb 2 (M N) := hRN.trans ((le_div_iff₀ (by exact_mod_cast hN1)).mp hrate)
  have hM2 : 2 ≤ M N := by
    by_contra hlt2; rw [show M N = 1 by omega] at hlogb; simp at hlogb; linarith
  have hinv_le : 1 / (M N : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM2)
  have herr_ge : 1 / 2 ≤ relayAvgBlockError hd W (C N) := by
    rw [hform N (M N) (C N) hM1]; linarith
  linarith

/-- **Source-independent positive-rate impossibility converse**: if `W x` is invariant under
changing `x (sourceNode d hd)`, then no rate `0 < R` is achievable under average block error. -/
theorem not_isAchievableRelayAvgRate_of_source_indep {hd : 3 ≤ d} [Unique (X (destNode d hd))]
    {W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)}
    (hsrc : ∀ x x' : ∀ i : Fin d, X i, (∀ i, i ≠ sourceNode d hd → x i = x' i) → W x = W x')
    {R : ℝ} (hR : 0 < R) : ¬ IsAchievableRelayAvgRate hd W R := by
  refine not_isAchievableRelayAvgRate_of_avgError_formula hd W (fun N M C hM ↦ ?_) hR
  let m₀ : Fin M := ⟨0, hM⟩
  refine relayAvgBlockError_eq_of_dest_map_const hd W C hM
    ((relayTrajectoryPMF hd W C m₀).map (fun y t ↦ y t (destNode d hd))) fun m ↦ ?_
  congr 1; ext y; simp only [relayTrajectoryPMF_apply]; refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [hsrc (relayStepInput hd C m t _) (relayStepInput hd C m₀ t _)]
  intro i hi; rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hrel | rfl
  · exact False.elim (hi rfl)
  · simp [hrel]
  · simp

/-- **Destination-independent positive-rate impossibility converse**: if `(W x).map (· destNode)`
is constant across `x`, then no rate `0 < R` is achievable under average block error. -/
theorem not_isAchievableRelayAvgRate_of_dest_indep {hd : 3 ≤ d} [Unique (X (destNode d hd))]
    {W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)}
    (hdest : ∃ q₀ : PMF (Y (destNode d hd)),
      ∀ x : ∀ i : Fin d, X i, (W x).map (fun y ↦ y (destNode d hd)) = q₀)
    {R : ℝ} (hR : 0 < R) : ¬ IsAchievableRelayAvgRate hd W R := by
  obtain ⟨q₀, hq₀⟩ := hdest
  refine not_isAchievableRelayAvgRate_of_avgError_formula hd W (fun N M C hM ↦ ?_) hR
  exact relayAvgBlockError_eq_of_dest_map_const hd W C hM (PMF.pi (fun _ : Fin N ↦ q₀))
    fun m ↦ map_dest_relayTrajectoryPrefix_eq_pi hd W C m q₀ hq₀ N le_rfl
end ImpossibilityConverses

end InformationTheory
end
