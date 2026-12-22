module

public import PaperLib.Analysis.Approximation.PermutationEquivariant
public import PaperLib.NumericalAnalysis.Transformer.PiecewiseLinearBlocks

/-!
# Selective-Shift Broadcast, Contextual Hash Mapping, and Tokenwise Value Lookup

This module constructs three transformer approximation stages on `ℝ^d` (`0 < d`) from
layer-norm-free two-head self-attention (`Function.multiHeadAttention`) and width-`4` residual
`relu` feed-forward stacks (`FeedForwardSublayer d 4`):

1. **Stage 3 — Selective-shift global OOB broadcast** (`oobBroadcastWQ`, `coordZeroProj`,
   `coordZeroOut`, `oobBroadcastAttn`, `oobCleanupFFNs`, `globalOOBBroadcastStep`): preserves
   in-range labels `L j ∈ Finset.Icc 1 n` while broadcasting any `10000 * n ^ 2` sentinel across
   all `m` tokens as `125 * n`, mapping `Set.Icc 1 (10000 * n ^ 2)` into `Set.Icc 1 (125 * n)`.
2. **Stage 4 — Contextual spikes, uniform attention, and base-`(m + 2)` hash**
   (`contextualSpikeHeight`, `contextualSpikeFFNs`, `uniformAvgCoordAttn`, `contextualHash`,
   `contextualOOBVal`, `contextualMapStep`, `finsetMinGap`): separates distinct token-multiset
   pairs up to a token-fixing permutation (`contextualHash_inj_perm`) while locking OOB sequences
   at `contextualOOBVal n`.
3. **Stage 5 — Tokenwise value lookup and final kill-switch** (`finalLookupClampFFN`,
   `valueLookupFFNs`): maps separated keys `v ∈ vals` to `val v`, maps `Q_oob` to `0`, and
   bounds every output coordinate globally by `M_f`.

## Main declarations

- `NeuralNetwork.oobBroadcastWQ`, `NeuralNetwork.coordZeroProj`, `NeuralNetwork.coordZeroOut`,
  `NeuralNetwork.oobBroadcastAttn`, `NeuralNetwork.oobCleanupFFNs`,
  `NeuralNetwork.globalOOBBroadcastStep`, `NeuralNetwork.globalOOBBroadcastStep_mem_Icc`,
  `NeuralNetwork.globalOOBBroadcastStep_good`, `NeuralNetwork.globalOOBBroadcastStep_oob`.
- `NeuralNetwork.contextualSpikeHeight`, `NeuralNetwork.contextualSpikeFFNs`,
  `NeuralNetwork.uniformAvgCoordAttn`, `NeuralNetwork.contextualHash`,
  `NeuralNetwork.contextualOOBVal`, `NeuralNetwork.contextualMapStep`, `NeuralNetwork.finsetMinGap`,
  `NeuralNetwork.contextualHash_perm`, `NeuralNetwork.contextualHash_mem_Ioo`,
  `NeuralNetwork.contextualHash_lt_oob`, `NeuralNetwork.contextualHash_inj_perm`,
  `NeuralNetwork.contextualMapStep_mem_Icc`, `NeuralNetwork.contextualMapStep_good`,
  `NeuralNetwork.contextualMapStep_oob`.
- `NeuralNetwork.finalLookupClampFFN`, `NeuralNetwork.valueLookupFFNs`,
  `NeuralNetwork.evalFFNResidualVec_valueLookupFFNs_bound`,
  `NeuralNetwork.evalFFNResidualVec_valueLookupFFNs_good`,
  `NeuralNetwork.evalFFNResidualVec_valueLookupFFNs_oob`,
  `NeuralNetwork.evalFFNResidualStack_valueLookupFFNs_bound`,
  `NeuralNetwork.evalFFNResidualStack_valueLookupFFNs_good`,
  `NeuralNetwork.evalFFNResidualStack_valueLookupFFNs_oob`.

## References

* Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang, *A Hyper-Transformer model for Controllable
  Pareto Front Learning with Split Feasibility Constraints*, arXiv:2402.05955 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### 1. Stage 3 — Selective-Shift Global OOB Broadcast -/
section GlobalOOBBroadcast

/-- Query projection placing `Real.log (2 * m + 1) / ((3 / 4) * (10000 * n ^ 2))` at `(0, 0)`. -/
noncomputable def oobBroadcastWQ {d : ℕ} (hd : 0 < d) (m n : ℕ) : Fin 2 → Fin d → Fin 1 → ℝ :=
  fun h r _ ↦ if h = 0 ∧ r = ⟨0, hd⟩ then
    Real.log (2 * (m : ℝ) + 1) / ((3 / 4) * (10000 * (n : ℝ) ^ 2)) else 0

lemma oobBroadcastWQ_def {d : ℕ} (hd : 0 < d) (m n : ℕ) : oobBroadcastWQ hd m n = fun h r _ ↦
    if h = 0 ∧ r = ⟨0, hd⟩ then Real.log (2 * (m : ℝ) + 1) / ((3 / 4) * (10000 * (n : ℝ) ^ 2))
    else 0 := by rfl

@[simp, grind =]
lemma oobBroadcastWQ_apply {d : ℕ} (hd : 0 < d) (m n : ℕ) (h : Fin 2) (r : Fin d) (k : Fin 1) :
    oobBroadcastWQ hd m n h r k = if h = 0 ∧ r = ⟨0, hd⟩ then
      Real.log (2 * (m : ℝ) + 1) / ((3 / 4) * (10000 * (n : ℝ) ^ 2)) else 0 := by rfl

/-- Shared coordinate-`0` key/value projection selecting head `0`, coordinate `0`. -/
def coordZeroProj {d : ℕ} (hd : 0 < d) : Fin 2 → Fin d → Fin 1 → ℝ :=
  fun h r _ ↦ if h = 0 ∧ r = ⟨0, hd⟩ then 1 else 0

lemma coordZeroProj_def {d : ℕ} (hd : 0 < d) :
    coordZeroProj hd = fun h r _ ↦ if h = 0 ∧ r = ⟨0, hd⟩ then 1 else 0 := by rfl

@[simp, grind =]
lemma coordZeroProj_apply {d : ℕ} (hd : 0 < d) (h : Fin 2) (r : Fin d) (k : Fin 1) :
    coordZeroProj hd h r k = if h = 0 ∧ r = ⟨0, hd⟩ then 1 else 0 := by rfl

/-- Output projection routing head `0` scaled by `α` into coordinate `0`. -/
def coordZeroOut {d : ℕ} (hd : 0 < d) (α : ℝ) : Fin 2 → Fin 1 → Fin d → ℝ :=
  fun h _ r ↦ if h = 0 ∧ r = ⟨0, hd⟩ then α else 0

lemma coordZeroOut_def {d : ℕ} (hd : 0 < d) (α : ℝ) :
    coordZeroOut hd α = fun h _ r ↦ if h = 0 ∧ r = ⟨0, hd⟩ then α else 0 := by rfl

@[simp, grind =]
lemma coordZeroOut_apply {d : ℕ} (hd : 0 < d) (α : ℝ) (h : Fin 2) (l : Fin 1) (r : Fin d) :
    coordZeroOut hd α h l r = if h = 0 ∧ r = ⟨0, hd⟩ then α else 0 := by rfl

private lemma mha_coordZero_ne {d : ℕ} (hd : 0 < d) (WQ WK : Fin 2 → Fin d → Fin 1 → ℝ)
    (α : ℝ) {m' : ℕ} (X : Fin m' → Fin d → ℝ) (i : Fin m') {r : Fin d} (hr : r ≠ ⟨0, hd⟩) :
    Function.multiHeadAttention WQ WK (coordZeroProj hd) (coordZeroOut hd α)
      (fun _ ↦ 1) X i r = 0 := by
  rw [Function.multiHeadAttention_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr]

private lemma mha_coordZero_zero {d : ℕ} (hd : 0 < d) (WQ WK : Fin 2 → Fin d → Fin 1 → ℝ)
    (α : ℝ) {m' : ℕ} (X : Fin m' → Fin d → ℝ) (i : Fin m') :
    Function.multiHeadAttention WQ WK (coordZeroProj hd) (coordZeroOut hd α)
      (fun _ ↦ 1) X i ⟨0, hd⟩ =
      α * ∑ j : Fin m', Function.attentionWeight (WQ 0) (WK 0) 1 X i j * X j ⟨0, hd⟩ := by
  rw [Function.multiHeadAttention_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [Function.selfAttention_apply, Finset.mul_sum, mul_comm]

/-- Residual two-head self-attention step used for selective-shift OOB broadcasting. -/
noncomputable def oobBroadcastAttn {d : ℕ} (hd : 0 < d) (m n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) : Fin m' → Fin d → ℝ :=
  X + Function.multiHeadAttention (oobBroadcastWQ hd m n) (coordZeroProj hd)
    (coordZeroProj hd) (coordZeroOut hd (1 / (4 * (n : ℝ)))) (fun _ ↦ 1) X

lemma oobBroadcastAttn_def {d : ℕ} (hd : 0 < d) (m n : ℕ) {m' : ℕ} (X : Fin m' → Fin d → ℝ) :
    oobBroadcastAttn hd m n X = X + Function.multiHeadAttention (oobBroadcastWQ hd m n)
      (coordZeroProj hd) (coordZeroProj hd) (coordZeroOut hd (1 / (4 * (n : ℝ))))
      (fun _ ↦ 1) X := by rfl

/-- Coordinates other than `⟨0, hd⟩` are left unchanged by `oobBroadcastAttn`. -/
@[grind =]
theorem oobBroadcastAttn_apply_ne {d : ℕ} (hd : 0 < d) (m n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) (i : Fin m') {r : Fin d} (hr : r ≠ ⟨0, hd⟩) :
    oobBroadcastAttn hd m n X i r = X i r := by
  rw [oobBroadcastAttn_def, Pi.add_apply, Pi.add_apply, mha_coordZero_ne hd _ _ _ X i hr, add_zero]

/-- Explicit scalar formula for coordinate `0` under `oobBroadcastAttn`. -/
theorem oobBroadcastAttn_apply_zero {d : ℕ} (hd : 0 < d) (m n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) (i : Fin m') : oobBroadcastAttn hd m n X i ⟨0, hd⟩ =
      X i ⟨0, hd⟩ + (1 / (4 * (n : ℝ))) * ∑ j : Fin m', Finset.univ.softmax (fun j' ↦
        (X i ⟨0, hd⟩ * (Real.log (2 * (m : ℝ) + 1) /
          ((3 / 4) * (10000 * (n : ℝ) ^ 2)))) * X j' ⟨0, hd⟩) j * X j ⟨0, hd⟩ := by
  rw [oobBroadcastAttn_def, Pi.add_apply, Pi.add_apply, mha_coordZero_zero hd _ _ _ X i]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [Function.attentionWeight_def]; congr 1; ext j'
  rw [Function.attentionScore_def, Fin.sum_univ_one]; simp [one_mul]

/-- Cleanup FFN stack flattening `[ℓ, ℓ + 1 / 2]` (`ℓ = 1..n`) and clamping at `125 * n`. -/
noncomputable def oobCleanupFFNs {d : ℕ} (hd : 0 < d) (n : ℕ) : List (FeedForwardSublayer d 4) :=
  (((List.range n).map (· + 1)).map fun ℓ : ℕ ↦
    flattenIntervalFFN ⟨0, hd⟩ (ℓ : ℝ) ((ℓ : ℝ) + 1 / 2) (1 / 4)) ++
      [upperClampFFN ⟨0, hd⟩ (125 * (n : ℝ))]

lemma oobCleanupFFNs_def {d : ℕ} (hd : 0 < d) (n : ℕ) : oobCleanupFFNs hd n =
    (((List.range n).map (· + 1)).map fun ℓ : ℕ ↦
      flattenIntervalFFN ⟨0, hd⟩ (ℓ : ℝ) ((ℓ : ℝ) + 1 / 2) (1 / 4)) ++
        [upperClampFFN ⟨0, hd⟩ (125 * (n : ℝ))] := by rfl

private noncomputable def oobFlatBlock {d : ℕ} (hd : 0 < d) (ℓ : ℕ) : FeedForwardSublayer d 4 :=
  flattenIntervalFFN ⟨0, hd⟩ (ℓ : ℝ) ((ℓ : ℝ) + 1 / 2) (1 / 4)

private lemma oobFlattenStack_ge_one {d : ℕ} (hd : 0 < d) (ls : List ℕ) (hls : ∀ ℓ ∈ ls, 1 ≤ ℓ)
    {x : Fin d → ℝ} (hx : 1 ≤ x ⟨0, hd⟩) :
    1 ≤ evalFFNResidualVec (ls.map (oobFlatBlock hd)) x ⟨0, hd⟩ := by
  induction ls generalizing x with
  | nil => rw [List.map_nil, evalFFNResidualVec_nil]; exact hx
  | cons a t ih =>
    rw [List.map_cons, evalFFNResidualVec_cons]
    refine ih (fun ℓ hℓ ↦ hls ℓ (List.mem_cons_of_mem a hℓ)) ?_
    rw [Pi.add_apply, oobFlatBlock, flattenIntervalFFN_eval_eq]
    have ha : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (hls a List.mem_cons_self)
    exact (flattenInterval_eq_self_of_le ha (by linarith) (by norm_num)).symm.trans_le
      (flattenInterval_mono (by linarith) (by norm_num) hx)

private lemma oobFlattenStack_fix {d : ℕ} (hd : 0 < d) (ls : List ℕ) (x : Fin d → ℝ)
    (hxs : ∀ ℓ ∈ ls, x ⟨0, hd⟩ ≤ (ℓ : ℝ) ∨ (ℓ : ℝ) + 3 / 4 ≤ x ⟨0, hd⟩) :
    evalFFNResidualVec (ls.map (oobFlatBlock hd)) x ⟨0, hd⟩ = x ⟨0, hd⟩ := by
  induction ls generalizing x with
  | nil => rw [List.map_nil, evalFFNResidualVec_nil]
  | cons a t ih =>
    rw [List.map_cons, evalFFNResidualVec_cons]
    have hhead : (x + (oobFlatBlock hd a).eval relu x) ⟨0, hd⟩ = x ⟨0, hd⟩ := by
      rw [Pi.add_apply, oobFlatBlock, flattenIntervalFFN_eval_eq]
      rcases hxs a List.mem_cons_self with h | h
      exacts [flattenInterval_eq_self_of_le h (by linarith) (by norm_num),
        flattenInterval_eq_self_of_ge (by linarith) (by norm_num) (by linarith)]
    rw [ih _ (fun ℓ hℓ ↦ by rw [hhead]; exact hxs ℓ (List.mem_cons_of_mem a hℓ)), hhead]

private lemma oobFlattenStack_of_mem_Icc {d : ℕ} (hd : 0 < d) (ls : List ℕ)
    (hpair : ls.Pairwise (· < ·)) {ℓ₀ : ℕ} (hmem : ℓ₀ ∈ ls) {x : Fin d → ℝ}
    (hx : x ⟨0, hd⟩ ∈ Set.Icc (ℓ₀ : ℝ) ((ℓ₀ : ℝ) + 1 / 2)) :
    evalFFNResidualVec (ls.map (oobFlatBlock hd)) x ⟨0, hd⟩ = (ℓ₀ : ℝ) := by
  induction ls generalizing x with
  | nil => simp at hmem
  | cons a t ih =>
    rw [List.pairwise_cons] at hpair; rw [List.map_cons, evalFFNResidualVec_cons]
    have hhead : (x + (oobFlatBlock hd a).eval relu x) ⟨0, hd⟩ =
        flattenInterval (a : ℝ) ((a : ℝ) + 1 / 2) (1 / 4) (x ⟨0, hd⟩) := by
      rw [Pi.add_apply, oobFlatBlock, flattenIntervalFFN_eval_eq]
    rcases List.mem_cons.mp hmem with rfl | hmem_t
    · have hflat := flattenInterval_eq_left_of_mem (w := 1 / 4) hx (by norm_num)
      rw [oobFlattenStack_fix hd t _ fun b hb ↦ Or.inl (by
        rw [hhead, hflat]; exact Nat.cast_le.mpr (hpair.1 b hb).le), hhead, hflat]
    · have ha_lt : (a : ℝ) + 1 ≤ (ℓ₀ : ℝ) := by exact_mod_cast hpair.1 ℓ₀ hmem_t
      have hflat : flattenInterval (a : ℝ) ((a : ℝ) + 1 / 2) (1 / 4) (x ⟨0, hd⟩) = x ⟨0, hd⟩ :=
        flattenInterval_eq_self_of_ge (by linarith) (by norm_num) (by linarith [hx.1])
      exact ih hpair.2 hmem_t (by rw [hhead, hflat]; exact hx)

private lemma pairwise_lt_range_succ (n : ℕ) : ((List.range n).map (· + 1)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun hab ↦ Nat.add_lt_add_right hab 1)

private lemma oobCleanupFFNs_eq_min {d : ℕ} (hd : 0 < d) (n : ℕ) (x : Fin d → ℝ) :
    evalFFNResidualVec (oobCleanupFFNs hd n) x ⟨0, hd⟩ =
      min (evalFFNResidualVec (((List.range n).map (· + 1)).map (oobFlatBlock hd)) x ⟨0, hd⟩)
        (125 * (n : ℝ)) := by
  rw [oobCleanupFFNs_def, evalFFNResidualVec_append, evalFFNResidualVec_cons,
    evalFFNResidualVec_nil, Pi.add_apply, upperClampFFN_eval_eq]; rfl

/-- Coordinates other than `⟨0, hd⟩` are left unchanged by `oobCleanupFFNs`. -/
@[grind =]
theorem oobCleanupFFNs_eval_ne {d : ℕ} (hd : 0 < d) (n : ℕ) (x : Fin d → ℝ)
    {r : Fin d} (hr : r ≠ ⟨0, hd⟩) : evalFFNResidualVec (oobCleanupFFNs hd n) x r = x r := by
  rw [oobCleanupFFNs_def, evalFFNResidualVec_append, evalFFNResidualVec_cons,
    evalFFNResidualVec_nil, Pi.add_apply, upperClampFFN_eval_ne hr, add_zero]
  exact evalFFNResidualVec_eq_of_forall_eval_eq_zero (fun F hF z ↦ by
    rcases List.mem_map.mp hF with ⟨ℓ, _, rfl⟩; exact flattenIntervalFFN_eval_ne hr _ _ _ z) x

/-- For `1 ≤ n` and `1 ≤ x ⟨0, hd⟩`, `oobCleanupFFNs` maps coord `0` into `Set.Icc 1 (125 * n)`. -/
theorem oobCleanupFFNs_eval_zero_mem_Icc {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin d → ℝ} (hx : 1 ≤ x ⟨0, hd⟩) :
    evalFFNResidualVec (oobCleanupFFNs hd n) x ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ)) := by
  rw [oobCleanupFFNs_eq_min]
  have hge1 := oobFlattenStack_ge_one hd ((List.range n).map (· + 1)) (fun ℓ hℓ ↦ by
    rcases List.mem_map.mp hℓ with ⟨k, _, rfl⟩; omega) hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact ⟨le_min hge1 (by linarith), min_le_right _ _⟩

/-- On `[ℓ, ℓ + 1 / 2]` for `ℓ ∈ Finset.Icc 1 n`, `oobCleanupFFNs` outputs `ℓ` at coordinate `0`. -/
theorem oobCleanupFFNs_eval_zero_of_mem {d : ℕ} (hd : 0 < d) {n ℓ : ℕ}
    (hℓ : ℓ ∈ Finset.Icc 1 n) {x : Fin d → ℝ}
    (hx : x ⟨0, hd⟩ ∈ Set.Icc (ℓ : ℝ) ((ℓ : ℝ) + 1 / 2)) :
    evalFFNResidualVec (oobCleanupFFNs hd n) x ⟨0, hd⟩ = (ℓ : ℝ) := by
  have hℓ' := Finset.mem_Icc.mp hℓ
  have hmem : ℓ ∈ (List.range n).map (· + 1) :=
    List.mem_map.mpr ⟨ℓ - 1, List.mem_range.mpr (by omega), by omega⟩
  rw [oobCleanupFFNs_eq_min, oobFlattenStack_of_mem_Icc hd _ (pairwise_lt_range_succ n) hmem hx]
  exact min_eq_left (by have : (ℓ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hℓ'.2; linarith)

/-- For `1 ≤ n` and `125 * n ≤ x ⟨0, hd⟩`, `oobCleanupFFNs` clamps coord `0` to `125 * n`. -/
theorem oobCleanupFFNs_eval_zero_of_ge {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin d → ℝ} (hx : 125 * (n : ℝ) ≤ x ⟨0, hd⟩) :
    evalFFNResidualVec (oobCleanupFFNs hd n) x ⟨0, hd⟩ = 125 * (n : ℝ) := by
  rw [oobCleanupFFNs_eq_min, oobFlattenStack_fix hd _ x fun ℓ hℓ ↦ Or.inr (by
    rcases List.mem_map.mp hℓ with ⟨k, hk, rfl⟩
    have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (List.mem_range.mp hk)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith)]
  exact min_eq_right hx

/-- Combined Stage 3 selective-shift OOB broadcast transformer step. -/
noncomputable def globalOOBBroadcastStep {d : ℕ} (hd : 0 < d) (m n : ℕ)
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  evalFFNResidualStack (oobCleanupFFNs hd n) (oobBroadcastAttn hd m n X)

lemma globalOOBBroadcastStep_def {d : ℕ} (hd : 0 < d) (m n : ℕ) (X : Fin m → Fin d → ℝ) :
    globalOOBBroadcastStep hd m n X =
      evalFFNResidualStack (oobCleanupFFNs hd n) (oobBroadcastAttn hd m n X) := by rfl

/-- Coordinates other than `⟨0, hd⟩` are left unchanged by `globalOOBBroadcastStep`. -/
@[grind =]
theorem globalOOBBroadcastStep_apply_ne {d : ℕ} (hd : 0 < d) (m n : ℕ)
    (X : Fin m → Fin d → ℝ) (i : Fin m) {r : Fin d} (hr : r ≠ ⟨0, hd⟩) :
    globalOOBBroadcastStep hd m n X i r = X i r := by
  rw [globalOOBBroadcastStep_def, evalFFNResidualStack_apply, oobCleanupFFNs_eval_ne hd n _ hr,
    oobBroadcastAttn_apply_ne hd m n X i hr]

/-- For `1 ≤ n` and `X · 0 ∈ [1, 10000 * n ^ 2]`, `globalOOBBroadcastStep` stays in `[1, 125*n]`. -/
theorem globalOOBBroadcastStep_mem_Icc {d : ℕ} (hd : 0 < d) {m n : ℕ} (hn : 1 ≤ n)
    {X : Fin m → Fin d → ℝ}
    (hX : ∀ j : Fin m, X j ⟨0, hd⟩ ∈ Set.Icc 1 (10000 * (n : ℝ) ^ 2)) (i : Fin m) :
    globalOOBBroadcastStep hd m n X i ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ)) := by
  rw [globalOOBBroadcastStep_def, evalFFNResidualStack_apply]
  refine oobCleanupFFNs_eval_zero_mem_Icc hd hn ?_; rw [oobBroadcastAttn_apply_zero]
  have hsum : 0 ≤ ∑ j : Fin m, Finset.univ.softmax (fun j' ↦
      (X i ⟨0, hd⟩ * (Real.log (2 * (m : ℝ) + 1) /
        ((3 / 4) * (10000 * (n : ℝ) ^ 2)))) * X j' ⟨0, hd⟩) j * X j ⟨0, hd⟩ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Finset.softmax_nonneg _ _ j) (by linarith [(hX j).1])
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * (n : ℝ))) hsum, (hX i).1]

/-- On labels `L j ∈ Finset.Icc 1 n`, `globalOOBBroadcastStep` preserves every label exactly. -/
theorem globalOOBBroadcastStep_good {d : ℕ} (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    {X : Fin m → Fin d → ℝ} {L : Fin m → ℕ} (hXL : ∀ j : Fin m, X j ⟨0, hd⟩ = (L j : ℝ))
    (hL : ∀ j : Fin m, L j ∈ Finset.Icc 1 n) (i : Fin m) :
    globalOOBBroadcastStep hd m n X i ⟨0, hd⟩ = (L i : ℝ) := by
  rw [globalOOBBroadcastStep_def, evalFFNResidualStack_apply]
  refine oobCleanupFFNs_eval_zero_of_mem hd (hL i) ?_; rw [oobBroadcastAttn_apply_zero]
  set w : Fin m → ℝ := fun j ↦ Finset.univ.softmax (fun j' ↦
    (X i ⟨0, hd⟩ * (Real.log (2 * (m : ℝ) + 1) /
      ((3 / 4) * (10000 * (n : ℝ) ^ 2)))) * X j' ⟨0, hd⟩) j
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ Finset.softmax_nonneg _ _ j
  have hw1 : ∑ j : Fin m, w j = 1 := Finset.sum_softmax ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : 0 ≤ ∑ j : Fin m, w j * X j ⟨0, hd⟩ :=
    Finset.sum_nonneg fun j _ ↦ by rw [hXL j]; exact mul_nonneg (hw0 j) (Nat.cast_nonneg _)
  have hhi : ∑ j : Fin m, w j * X j ⟨0, hd⟩ ≤ (n : ℝ) := le_trans
    (Finset.sum_le_sum (g := fun j ↦ w j * (n : ℝ)) fun j _ ↦ mul_le_mul_of_nonneg_left
      (by rw [hXL j]; exact Nat.cast_le.mpr (Finset.mem_Icc.mp (hL j)).2) (hw0 j))
    (by rw [← Finset.sum_mul, hw1, one_mul])
  have hsh0 : 0 ≤ (1 / (4 * (n : ℝ))) * ∑ j : Fin m, w j * X j ⟨0, hd⟩ := by positivity
  have hsh1 : (1 / (4 * (n : ℝ))) * ∑ j : Fin m, w j * X j ⟨0, hd⟩ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans (by field_simp; norm_num)
  change X i ⟨0, hd⟩ + (1 / (4 * (n : ℝ))) * ∑ j : Fin m, w j * X j ⟨0, hd⟩ ∈ _
  rw [hXL i] at *; exact ⟨by linarith, by linarith⟩

/-- If coordinate `0` lies in `[1, 10000 * n ^ 2]` and some token hits `10000 * n ^ 2`,
`globalOOBBroadcastStep` broadcasts `125 * n` to every token. -/
theorem globalOOBBroadcastStep_oob {d : ℕ} (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    {X : Fin m → Fin d → ℝ}
    (hX : ∀ j : Fin m, X j ⟨0, hd⟩ ∈ Set.Icc 1 (10000 * (n : ℝ) ^ 2))
    (hoob : ∃ j₀ : Fin m, X j₀ ⟨0, hd⟩ = 10000 * (n : ℝ) ^ 2) (i : Fin m) :
    globalOOBBroadcastStep hd m n X i ⟨0, hd⟩ = 125 * (n : ℝ) := by
  rw [globalOOBBroadcastStep_def, evalFFNResidualStack_apply]
  refine oobCleanupFFNs_eval_zero_of_ge hd hn ?_; rw [oobBroadcastAttn_apply_zero]
  set C : ℝ := 10000 * (n : ℝ) ^ 2; set Δ : ℝ := (3 / 4) * C
  set a : ℝ := Real.log (2 * (m : ℝ) + 1) / Δ; set β : ℝ := X i ⟨0, hd⟩ * a
  set H : Fin m → ℝ := fun j ↦ -(X j ⟨0, hd⟩)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hΔ_pos : 0 < Δ := by positivity
  have hlog_pos : 0 < Real.log (2 * (m : ℝ) + 1) := Real.log_pos (by linarith)
  have hβ_pos : 0 < β := mul_pos (by linarith [(hX i).1]) (div_pos hlog_pos hΔ_pos)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let t : Finset (Fin m) := Finset.univ.filter fun j ↦ X j ⟨0, hd⟩ ≤ C / 4
  set w : Fin m → ℝ := fun j ↦ Finset.univ.softmax (fun j' ↦ -(β * H j')) j
  simp_rw [show ∀ j, Finset.univ.softmax (fun j' ↦ β * X j' ⟨0, hd⟩) j = w j from
    fun j ↦ by congr 1; ext j'; dsimp [H]; ring]
  have hΔ_bound : ∀ j ∈ t, (Finset.univ : Finset (Fin m)).inf' hne H + Δ ≤ H j := fun j hj ↦ by
    rcases hoob with ⟨j₀, hj₀⟩; have := Finset.inf'_le H (Finset.mem_univ j₀)
    have := (Finset.mem_filter.mp hj).2; dsimp [H, Δ] at *; linarith
  have hβΔ : Real.log (2 * (m : ℝ) + 1) ≤ β * Δ :=
    ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (hX i).1 hlog_pos.le)).trans_eq
      (by dsimp [β, a]; rw [mul_assoc, div_mul_cancel₀ _ hΔ_pos.ne'])
  have hexp : Real.exp (-(β * Δ)) ≤ (2 * (m : ℝ) + 1)⁻¹ :=
    (Real.exp_le_exp.mpr (neg_le_neg hβΔ)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by linarith)])
  have hcard : (t.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ t).trans_eq (Finset.card_fin m)
  have hm_lt : (m : ℝ) * (2 * (m : ℝ) + 1)⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have ht_sum : ∑ j ∈ t, w j < 1 / 2 :=
    ((Finset.sum_softmax_neg_mul_le_card_mul_exp hne hβ_pos.le H t hΔ_bound).trans
      (mul_le_mul hcard hexp (Real.exp_nonneg _) (Nat.cast_nonneg _))).trans_lt hm_lt
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ Finset.softmax_nonneg _ _ j
  have hcomp_sum : 1 / 2 < ∑ j ∈ Finset.univ \ t, w j := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ t) (f := w)
    rw [Finset.sum_softmax hne _] at hsplit; linarith
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ w j * X j ⟨0, hd⟩)
    (Finset.sdiff_subset (s := Finset.univ) (t := t))
    fun j _ _ ↦ mul_nonneg (hw0 j) (by linarith [(hX j).1])
  have hgt : C / 8 < ∑ j ∈ Finset.univ \ t, w j * (C / 4) := by
    rw [← Finset.sum_mul, show C / 8 = (1 / 2) * (C / 4) by ring]
    exact mul_lt_mul_of_pos_right hcomp_sum (by positivity)
  have hlow := Finset.sum_le_sum (f := fun j ↦ w j * (C / 4))
    (g := fun j ↦ w j * X j ⟨0, hd⟩) (s := Finset.univ \ t) fun j hj ↦ by
    have hnot := (Finset.mem_sdiff.mp hj).2
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact mul_le_mul_of_nonneg_left hnot.le (hw0 j)
  have hscaled := mul_lt_mul_of_pos_left (by linarith : C / 8 < ∑ j : Fin m, w j * X j ⟨0, hd⟩)
    (by positivity : (0 : ℝ) < 1 / (4 * (n : ℝ)))
  have hcalc : (1 / (4 * (n : ℝ))) * (C / 8) = (625 / 2) * (n : ℝ) := by
    dsimp [C]; field_simp; norm_num
  linarith [(hX i).1]

end GlobalOOBBroadcast

/-! ### 2. Stage 4 — Contextual Spikes, Uniform-Average Attention & Base-`(m + 2)` Hash -/
section ContextualHashMap

/-- Base-`(m + 2)` exponential spike height `1 / (2 * (n + 1) * (m + 1) * (m + 2) ^ ℓ)`. -/
noncomputable def contextualSpikeHeight (m n ℓ : ℕ) : ℝ :=
  1 / (2 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ ℓ)

lemma contextualSpikeHeight_def (m n ℓ : ℕ) : contextualSpikeHeight m n ℓ =
    1 / (2 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ ℓ) := by rfl

theorem contextualSpikeHeight_pos (m n ℓ : ℕ) : 0 < contextualSpikeHeight m n ℓ := by
  rw [contextualSpikeHeight_def]; positivity

theorem contextualSpikeHeight_le (m n ℓ : ℕ) :
    contextualSpikeHeight m n ℓ ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  rw [contextualSpikeHeight_def]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m + 2))))

private lemma contextualSpikeHeight_le_eighth (m : ℕ) {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    contextualSpikeHeight m n ℓ ≤ 1 / 8 := by
  rw [contextualSpikeHeight_def]
  have hn' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
  have hpow : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ ℓ :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by linarith) hℓ)
  have h1 : 4 ≤ 2 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by nlinarith
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

/-- Residual FFN stack adding a spike of height `contextualSpikeHeight m n ℓ` at `ℓ ∈ 1..n`. -/
noncomputable def contextualSpikeFFNs {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    List (FeedForwardSublayer d 4) :=
  ((List.range n).map (· + 1)).map fun ℓ : ℕ ↦
    spikeTentFFN ⟨0, hd⟩ ⟨0, hd⟩ (ℓ : ℝ) (1 / 4) (contextualSpikeHeight m n ℓ)

lemma contextualSpikeFFNs_def {d : ℕ} (hd : 0 < d) (m n : ℕ) : contextualSpikeFFNs hd m n =
    ((List.range n).map (· + 1)).map fun ℓ : ℕ ↦
      spikeTentFFN ⟨0, hd⟩ ⟨0, hd⟩ (ℓ : ℝ) (1 / 4) (contextualSpikeHeight m n ℓ) := by rfl

private noncomputable def spikeBlock {d : ℕ} (hd : 0 < d) (m n ℓ : ℕ) : FeedForwardSublayer d 4 :=
  spikeTentFFN ⟨0, hd⟩ ⟨0, hd⟩ (ℓ : ℝ) (1 / 4) (contextualSpikeHeight m n ℓ)

private lemma spikeStack_fix {d : ℕ} (hd : 0 < d) (m n : ℕ) (ls : List ℕ) (x : Fin d → ℝ)
    (hxs : ∀ ℓ ∈ ls, x ⟨0, hd⟩ ≤ (ℓ : ℝ) - 1 / 4 ∨ (ℓ : ℝ) + 1 / 4 ≤ x ⟨0, hd⟩) :
    evalFFNResidualVec (ls.map (spikeBlock hd m n)) x ⟨0, hd⟩ = x ⟨0, hd⟩ := by
  induction ls generalizing x with
  | nil => rw [List.map_nil, evalFFNResidualVec_nil]
  | cons a t ih =>
    rw [List.map_cons, evalFFNResidualVec_cons]
    have hhead : (x + (spikeBlock hd m n a).eval relu x) ⟨0, hd⟩ = x ⟨0, hd⟩ := by
      rw [Pi.add_apply, spikeBlock, spikeTentFFN_eval_eq]
      rcases hxs a List.mem_cons_self with h | h
      · rw [spikeTent_eq_zero_of_le h (by norm_num), add_zero]
      · rw [spikeTent_eq_zero_of_ge (by norm_num) h, add_zero]
    rw [ih _ (fun ℓ hℓ ↦ by rw [hhead]; exact hxs ℓ (List.mem_cons_of_mem a hℓ)), hhead]

private lemma spikeStack_classify {d : ℕ} (hd : 0 < d) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ls : List ℕ) (hpair : ls.Pairwise (· < ·)) (hls : ∀ ℓ ∈ ls, 1 ≤ ℓ) (x : Fin d → ℝ) :
    let out := evalFFNResidualVec (ls.map (spikeBlock hd m n)) x ⟨0, hd⟩
    ((∀ ℓ ∈ ls, x ⟨0, hd⟩ ≤ (ℓ : ℝ) - 1 / 4 ∨ (ℓ : ℝ) + 1 / 4 ≤ x ⟨0, hd⟩) ∧ out = x ⟨0, hd⟩) ∨
      ∃ ℓ ∈ ls, (ℓ : ℝ) - 1 / 4 < x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ < (ℓ : ℝ) + 1 / 4 ∧ out =
        x ⟨0, hd⟩ + spikeTent (ℓ : ℝ) (1 / 4) (contextualSpikeHeight m n ℓ) (x ⟨0, hd⟩) := by
  induction ls generalizing x with
  | nil => exact Or.inl ⟨fun _ h ↦ absurd h (by simp), by rw [List.map_nil, evalFFNResidualVec_nil]⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hpair; rw [List.map_cons, evalFFNResidualVec_cons]
    have hht := contextualSpikeHeight_le_eighth m hn (hls a List.mem_cons_self)
    have hhead : (x + (spikeBlock hd m n a).eval relu x) ⟨0, hd⟩ =
        x ⟨0, hd⟩ + spikeTent (a : ℝ) (1 / 4) (contextualSpikeHeight m n a) (x ⟨0, hd⟩) := by
      rw [Pi.add_apply, spikeBlock, spikeTentFFN_eval_eq]
    by_cases hfix : x ⟨0, hd⟩ ≤ (a : ℝ) - 1 / 4 ∨ (a : ℝ) + 1 / 4 ≤ x ⟨0, hd⟩
    · have heq : (x + (spikeBlock hd m n a).eval relu x) ⟨0, hd⟩ = x ⟨0, hd⟩ := by
        rw [hhead]; rcases hfix with h1 | h2
        · rw [spikeTent_eq_zero_of_le h1 (by norm_num), add_zero]
        · rw [spikeTent_eq_zero_of_ge (by norm_num) h2, add_zero]
      rcases ih hpair.2 (fun ℓ hℓ ↦ hls ℓ (List.mem_cons_of_mem a hℓ)) _ with
        ⟨ht, ho⟩ | ⟨ℓ, hℓ, l1, l2, lo⟩
      · exact Or.inl ⟨fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hb'; exacts [hfix, heq ▸ ht b hb'], ho.trans heq⟩
      · rw [heq] at l1 l2 lo; exact Or.inr ⟨ℓ, List.mem_cons_of_mem a hℓ, l1, l2, lo⟩
    · rw [not_or, not_le, not_le] at hfix
      have hsp_le := (spikeTent_le (c := (a : ℝ)) (ρ := 1 / 4) (t := x ⟨0, hd⟩)
        (by norm_num) (contextualSpikeHeight_pos m n a).le).trans hht
      refine Or.inr ⟨a, List.mem_cons_self, hfix.1, hfix.2, ?_⟩
      rw [spikeStack_fix hd m n t _ (fun b hb ↦ Or.inl (by
        have hab : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hpair.1 b hb
        rw [hhead]; linarith)), hhead]

/-- Coordinates other than `⟨0, hd⟩` are left unchanged by `contextualSpikeFFNs`. -/
@[grind =]
theorem contextualSpikeFFNs_eval_ne {d : ℕ} (hd : 0 < d) (m n : ℕ) (x : Fin d → ℝ)
    {r : Fin d} (hr : r ≠ ⟨0, hd⟩) : evalFFNResidualVec (contextualSpikeFFNs hd m n) x r = x r :=
  evalFFNResidualVec_eq_of_forall_eval_eq_zero (fun F hF z ↦ by
    rcases List.mem_map.mp hF with ⟨ℓ, _, rfl⟩; exact spikeTentFFN_eval_ne hr _ _ _ z) x

/-- For `1 ≤ n`, `contextualSpikeFFNs` preserves `Set.Icc 1 (125 * (n : ℝ))` on coordinate `0`. -/
theorem contextualSpikeFFNs_eval_zero_mem_Icc {d : ℕ} (hd : 0 < d) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin d → ℝ} (hx : x ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ))) :
    evalFFNResidualVec (contextualSpikeFFNs hd m n) x ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ)) := by
  rw [contextualSpikeFFNs_def]
  change evalFFNResidualVec (((List.range n).map (· + 1)).map (spikeBlock hd m n)) x ⟨0, hd⟩ ∈ _
  rcases spikeStack_classify hd m hn _ (pairwise_lt_range_succ n)
    (fun ℓ hℓ ↦ by rcases List.mem_map.mp hℓ with ⟨k, _, rfl⟩; omega) x with
    ⟨_, h⟩ | ⟨ℓ, hℓ, _, hl2, ho⟩
  · rw [h]; exact hx
  · rw [ho]; rcases List.mem_map.mp hℓ with ⟨k, hk, rfl⟩
    have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (List.mem_range.mp hk)
    have hsp0 := spikeTent_nonneg (c := ((k + 1 : ℕ) : ℝ)) (ρ := 1 / 4)
      (h := contextualSpikeHeight m n (k + 1)) (t := x ⟨0, hd⟩) (by norm_num)
      (contextualSpikeHeight_pos m n (k + 1)).le
    have hsp1 := (spikeTent_le (c := ((k + 1 : ℕ) : ℝ)) (ρ := 1 / 4)
      (h := contextualSpikeHeight m n (k + 1)) (t := x ⟨0, hd⟩) (by norm_num)
      (contextualSpikeHeight_pos m n (k + 1)).le).trans
      (contextualSpikeHeight_le_eighth m hn (by omega))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; exact ⟨by linarith [hx.1], by linarith⟩

/-- At `x ⟨0, hd⟩ = (ℓ : ℝ)` with `ℓ ∈ Finset.Icc 1 n`, `contextualSpikeFFNs` adds the spike. -/
theorem contextualSpikeFFNs_eval_zero_of_label {d : ℕ} (hd : 0 < d) (m : ℕ) {n ℓ : ℕ}
    (hℓ : ℓ ∈ Finset.Icc 1 n) {x : Fin d → ℝ} (hx : x ⟨0, hd⟩ = (ℓ : ℝ)) :
    evalFFNResidualVec (contextualSpikeFFNs hd m n) x ⟨0, hd⟩ =
      (ℓ : ℝ) + contextualSpikeHeight m n ℓ := by
  rw [contextualSpikeFFNs_def]
  change evalFFNResidualVec (((List.range n).map (· + 1)).map (spikeBlock hd m n)) x ⟨0, hd⟩ = _
  have hℓ' := Finset.mem_Icc.mp hℓ
  have hmem : ℓ ∈ (List.range n).map (· + 1) :=
    List.mem_map.mpr ⟨ℓ - 1, List.mem_range.mpr (by omega), by omega⟩
  rcases spikeStack_classify hd m (hℓ'.1.trans hℓ'.2) _ (pairwise_lt_range_succ n)
    (fun a ha ↦ by rcases List.mem_map.mp ha with ⟨k, _, rfl⟩; omega) x with
    ⟨hno, _⟩ | ⟨a, _, ha1, ha2, ho⟩
  · exfalso; rcases hno ℓ hmem with h | h <;> linarith [hx]
  · have ha_eq : a = ℓ := by
      rw [hx] at ha1 ha2
      have h1 : a < ℓ + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (ℓ : ℝ) + 1)
      have h2 : ℓ < a + 1 := by exact_mod_cast (by linarith : (ℓ : ℝ) < (a : ℝ) + 1)
      omega
    subst ha_eq; rw [ho, hx, spikeTent_at_center (a : ℝ) (by norm_num)]

/-- When `x ⟨0, hd⟩ = 125 * (n : ℝ)` and `1 ≤ n`, `contextualSpikeFFNs` fixes coordinate `0`. -/
theorem contextualSpikeFFNs_eval_zero_of_oob {d : ℕ} (hd : 0 < d) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin d → ℝ} (hx : x ⟨0, hd⟩ = 125 * (n : ℝ)) :
    evalFFNResidualVec (contextualSpikeFFNs hd m n) x ⟨0, hd⟩ = 125 * (n : ℝ) := by
  rw [contextualSpikeFFNs_def]
  refine (spikeStack_fix hd m n _ x fun ℓ hℓ ↦ Or.inr ?_).trans hx
  rcases List.mem_map.mp hℓ with ⟨k, hk, rfl⟩
  have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (List.mem_range.mp hk)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; rw [hx]; linarith

/-- Uniform-average two-head attention residual layer adding `(1 / (4 * n)) * mean(X · 0)`. -/
noncomputable def uniformAvgCoordAttn {d : ℕ} (hd : 0 < d) (n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) : Fin m' → Fin d → ℝ :=
  X + Function.multiHeadAttention (0 : Fin 2 → Fin d → Fin 1 → ℝ)
    (0 : Fin 2 → Fin d → Fin 1 → ℝ) (coordZeroProj hd)
    (coordZeroOut hd (1 / (4 * (n : ℝ)))) (fun _ ↦ 1) X

lemma uniformAvgCoordAttn_def {d : ℕ} (hd : 0 < d) (n : ℕ) {m' : ℕ} (X : Fin m' → Fin d → ℝ) :
    uniformAvgCoordAttn hd n X = X + Function.multiHeadAttention (0 : Fin 2 → Fin d → Fin 1 → ℝ)
      (0 : Fin 2 → Fin d → Fin 1 → ℝ) (coordZeroProj hd)
      (coordZeroOut hd (1 / (4 * (n : ℝ)))) (fun _ ↦ 1) X := by rfl

/-- Coordinates other than `⟨0, hd⟩` are left unchanged by `uniformAvgCoordAttn`. -/
@[grind =]
theorem uniformAvgCoordAttn_apply_ne {d : ℕ} (hd : 0 < d) (n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) (i : Fin m') {r : Fin d} (hr : r ≠ ⟨0, hd⟩) :
    uniformAvgCoordAttn hd n X i r = X i r := by
  rw [uniformAvgCoordAttn_def, Pi.add_apply, Pi.add_apply, mha_coordZero_ne hd _ _ _ X i hr,
    add_zero]

/-- For `0 < m'`, `uniformAvgCoordAttn` adds `(1 / (4 * n)) * ((m' : ℝ)⁻¹ * ∑ j, X j ⟨0, hd⟩)`. -/
theorem uniformAvgCoordAttn_apply_zero {d : ℕ} (hd : 0 < d) (n : ℕ) {m' : ℕ} (hm : 0 < m')
    (X : Fin m' → Fin d → ℝ) (i : Fin m') : uniformAvgCoordAttn hd n X i ⟨0, hd⟩ =
      X i ⟨0, hd⟩ + (1 / (4 * (n : ℝ))) * ((m' : ℝ)⁻¹ * ∑ j : Fin m', X j ⟨0, hd⟩) := by
  rw [uniformAvgCoordAttn_def, Pi.add_apply, Pi.add_apply, mha_coordZero_zero hd _ _ _ X i]
  have hw : ∀ j : Fin m', Function.attentionWeight ((0 : Fin 2 → Fin d → Fin 1 → ℝ) 0)
      ((0 : Fin 2 → Fin d → Fin 1 → ℝ) 0) 1 X i j = (m' : ℝ)⁻¹ := fun j ↦ by
    rw [Function.attentionWeight_def, show (fun j' : Fin m' ↦ Function.attentionScore
        ((0 : Fin 2 → Fin d → Fin 1 → ℝ) 0) ((0 : Fin 2 → Fin d → Fin 1 → ℝ) 0) 1 X i j') =
        fun _ ↦ 0 from funext fun j' ↦ by rw [Function.attentionScore_def]; simp,
      Finset.softmax_const ⟨⟨0, hm⟩, Finset.mem_univ _⟩ 0 j, Finset.card_fin]
  simp_rw [hw, ← Finset.mul_sum]

/-- Contextual hash encoding token `i` of a label sequence `L : Fin m → ℕ`. -/
noncomputable def contextualHash (m n : ℕ) (L : Fin m → ℕ) (i : Fin m) : ℝ :=
  (L i : ℝ) + contextualSpikeHeight m n (L i) +
    (1 / (4 * (n : ℝ))) * ((m : ℝ)⁻¹ * ∑ j : Fin m, ((L j : ℝ) + contextualSpikeHeight m n (L j)))

lemma contextualHash_def (m n : ℕ) (L : Fin m → ℕ) (i : Fin m) : contextualHash m n L i =
    (L i : ℝ) + contextualSpikeHeight m n (L i) + (1 / (4 * (n : ℝ))) *
      ((m : ℝ)⁻¹ * ∑ j : Fin m, ((L j : ℝ) + contextualSpikeHeight m n (L j))) := by rfl

/-- Fixed out-of-bounds value `125 * (n : ℝ) + 125 / 4` produced by Stage 4. -/
noncomputable def contextualOOBVal (n : ℕ) : ℝ := 125 * (n : ℝ) + 125 / 4

lemma contextualOOBVal_def (n : ℕ) : contextualOOBVal n = 125 * (n : ℝ) + 125 / 4 := by rfl

/-- Combined Stage 4 contextual spike + uniform-average attention step. -/
noncomputable def contextualMapStep {d : ℕ} (hd : 0 < d) (m n : ℕ)
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  uniformAvgCoordAttn hd n (evalFFNResidualStack (contextualSpikeFFNs hd m n) X)

lemma contextualMapStep_def {d : ℕ} (hd : 0 < d) (m n : ℕ) (X : Fin m → Fin d → ℝ) :
    contextualMapStep hd m n X =
      uniformAvgCoordAttn hd n (evalFFNResidualStack (contextualSpikeFFNs hd m n) X) := by rfl

/-- Coordinates other than `⟨0, hd⟩` are left unchanged by `contextualMapStep`. -/
@[grind =]
theorem contextualMapStep_apply_ne {d : ℕ} (hd : 0 < d) (m n : ℕ) (X : Fin m → Fin d → ℝ)
    (i : Fin m) {r : Fin d} (hr : r ≠ ⟨0, hd⟩) : contextualMapStep hd m n X i r = X i r := by
  rw [contextualMapStep_def, uniformAvgCoordAttn_apply_ne hd n _ i hr,
    evalFFNResidualStack_apply, contextualSpikeFFNs_eval_ne hd m n _ hr]

/-- Positive minimum pairwise separation gap among distinct elements of `s : Finset ℝ`. -/
noncomputable def finsetMinGap (s : Finset ℝ) : ℝ :=
  if h : (s.offDiag.image fun p ↦ |p.1 - p.2|).Nonempty then
    (s.offDiag.image fun p ↦ |p.1 - p.2|).min' h else 1

lemma finsetMinGap_def (s : Finset ℝ) : finsetMinGap s =
    if h : (s.offDiag.image fun p ↦ |p.1 - p.2|).Nonempty then
      (s.offDiag.image fun p ↦ |p.1 - p.2|).min' h else 1 := by rfl

/-- `finsetMinGap s` is strictly positive for every `s : Finset ℝ`. -/
theorem finsetMinGap_pos (s : Finset ℝ) : 0 < finsetMinGap s := by
  rw [finsetMinGap_def]; split_ifs with h
  · rcases Finset.mem_image.mp (Finset.min'_mem _ h) with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
  · exact zero_lt_one

/-- `finsetMinGap s` lower-bounds `|u - v|` for any distinct `u, v ∈ s`. -/
theorem finsetMinGap_le {s : Finset ℝ} {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
    finsetMinGap s ≤ |u - v| := by
  rw [finsetMinGap_def]
  have him : |u - v| ∈ s.offDiag.image fun p ↦ |p.1 - p.2| :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
  split_ifs with h; exacts [Finset.min'_le _ _ him, absurd ⟨|u - v|, him⟩ h]

/-- Permutation equivariance of `contextualHash`. -/
theorem contextualHash_perm (m n : ℕ) (L : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    contextualHash m n (L ∘ σ) i = contextualHash m n L (σ i) := by
  simp only [contextualHash_def, Function.comp_apply]
  congr 3; exact Equiv.sum_comp σ fun j ↦ (L j : ℝ) + contextualSpikeHeight m n (L j)

/-- For `0 < m`, `1 ≤ n`, and `L j ∈ Finset.Icc 1 n`, `contextualHash m n L i ∈ (L i, L i + 1)`. -/
theorem contextualHash_mem_Ioo {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) {L : Fin m → ℕ}
    (hL : ∀ j : Fin m, L j ∈ Finset.Icc 1 n) (i : Fin m) :
    (L i : ℝ) < contextualHash m n L i ∧ contextualHash m n L i < (L i : ℝ) + 1 := by
  rw [contextualHash_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsp_pos : ∀ j, 0 < contextualSpikeHeight m n (L j) := fun j ↦ contextualSpikeHeight_pos m n _
  have hsp_le : ∀ j, contextualSpikeHeight m n (L j) ≤ 1 / 8 :=
    fun j ↦ contextualSpikeHeight_le_eighth m hn (Finset.mem_Icc.mp (hL j)).1
  have hsum_pos : 0 < ∑ j : Fin m, ((L j : ℝ) + contextualSpikeHeight m n (L j)) :=
    Finset.sum_pos (fun j _ ↦ by
      have : (1 : ℝ) ≤ (L j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp (hL j)).1
      linarith [hsp_pos j]) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum_le : ∑ j : Fin m, ((L j : ℝ) + contextualSpikeHeight m n (L j)) ≤
      (m : ℝ) * ((n : ℝ) + 1 / 8) := le_trans
    (Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) + 1 / 8) fun j _ ↦ by
      have : (L j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp (hL j)).2
      linarith [hsp_le j]) (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have h1 : (m : ℝ)⁻¹ * ∑ j : Fin m, ((L j : ℝ) + contextualSpikeHeight m n (L j)) ≤
      (n : ℝ) + 1 / 8 :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
  have h2 : (1 / (4 * (n : ℝ))) * ((n : ℝ) + 1 / 8) ≤ 3 / 8 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  have havg_pos : 0 < (1 / (4 * (n : ℝ))) *
      ((m : ℝ)⁻¹ * ∑ j : Fin m, ((L j : ℝ) + contextualSpikeHeight m n (L j))) := by positivity
  have havg_le := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  exact ⟨by linarith [hsp_pos i], by linarith [hsp_le i]⟩

/-- Strict gap `contextualHash m n L i + 1 < contextualOOBVal n`. -/
theorem contextualHash_lt_oob {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) {L : Fin m → ℕ}
    (hL : ∀ j : Fin m, L j ∈ Finset.Icc 1 n) (i : Fin m) :
    contextualHash m n L i + 1 < contextualOOBVal n := by
  have hlt := (contextualHash_mem_Ioo hm hn hL i).2
  have hLi : (L i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp (hL i)).2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; rw [contextualOOBVal_def]; linarith

private lemma nat_base_digits_inj {b : ℕ} (hb : 0 < b) :
    ∀ {K : ℕ} {a₁ a₂ : ℕ → ℕ}, (∀ k < K, a₁ k < b) → (∀ k < K, a₂ k < b) →
      (∑ k ∈ Finset.range K, a₁ k * b ^ k = ∑ k ∈ Finset.range K, a₂ k * b ^ k) →
      ∀ k < K, a₁ k = a₂ k := by
  intro K; induction K with
  | zero => intro _ _ _ _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ K ih =>
    intro a₁ a₂ ha₁ ha₂ hsum k hk
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
    simp only [pow_zero, mul_one, pow_succ', ← mul_assoc] at hsum
    have hfactor : ∀ a : ℕ → ℕ, ∑ x ∈ Finset.range K, a (x + 1) * b * b ^ x =
        (∑ x ∈ Finset.range K, a (x + 1) * b ^ x) * b :=
      fun a ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor a₁, hfactor a₂] at hsum
    have hmod := congrArg (· % b) hsum
    rw [add_comm _ (a₁ 0), add_comm _ (a₂ 0), Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha₁ 0 (Nat.zero_lt_succ K)),
      Nat.mod_eq_of_lt (ha₂ 0 (Nat.zero_lt_succ K))] at hmod
    have hrec := ih (fun x hx ↦ ha₁ (x + 1) (Nat.add_lt_add_right hx 1))
      (fun x hx ↦ ha₂ (x + 1) (Nat.add_lt_add_right hx 1)) (Nat.mul_right_cancel hb (by omega))
    rcases k with _ | k; exacts [hmod, hrec k (Nat.lt_of_succ_lt_succ hk)]

/-- Injectivity up to permutation: equal contextual hashes force a token-fixing permutation `σ`. -/
theorem contextualHash_inj_perm {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    {L₁ L₂ : Fin m → ℕ} (hL₁ : ∀ j : Fin m, L₁ j ∈ Finset.Icc 1 n)
    (hL₂ : ∀ j : Fin m, L₂ j ∈ Finset.Icc 1 n) {i₁ i₂ : Fin m}
    (heq : contextualHash m n L₁ i₁ = contextualHash m n L₂ i₂) :
    ∃ σ : Equiv.Perm (Fin m), L₂ = L₁ ∘ σ ∧ σ i₂ = i₁ := by
  have hI₁ := contextualHash_mem_Ioo hm hn hL₁ i₁; have hI₂ := contextualHash_mem_Ioo hm hn hL₂ i₂
  have hlabel : L₁ i₁ = L₂ i₂ := Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hI₁.1, hI₂.2, heq])))
    (Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hI₁.2, hI₂.1, heq])))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_eq : ∑ j : Fin m, ((L₁ j : ℝ) + contextualSpikeHeight m n (L₁ j)) =
      ∑ j : Fin m, ((L₂ j : ℝ) + contextualSpikeHeight m n (L₂ j)) := by
    refine mul_left_cancel₀ (a := (1 / (4 * (n : ℝ))) * (m : ℝ)⁻¹) (by positivity) ?_
    have hprefix : (L₁ i₁ : ℝ) + contextualSpikeHeight m n (L₁ i₁) =
        (L₂ i₂ : ℝ) + contextualSpikeHeight m n (L₂ i₂) := by rw [hlabel]
    have := heq; rw [contextualHash_def, contextualHash_def, hprefix] at this; linarith
  simp_rw [Finset.sum_add_distrib] at hsum_eq
  have hsp_bound : ∀ L : Fin m → ℕ, 0 < ∑ j : Fin m, contextualSpikeHeight m n (L j) ∧
      ∑ j : Fin m, contextualSpikeHeight m n (L j) < 1 / 2 := fun L ↦ by
    refine ⟨Finset.sum_pos (fun j _ ↦ contextualSpikeHeight_pos m n _)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩, ?_⟩
    have hle := (Finset.sum_le_sum fun j _ ↦ contextualSpikeHeight_le m n (L j)).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hden : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    have hn2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    have hm1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
    refine hle.trans_lt ?_; rw [mul_one_div, div_lt_div_iff₀ hden (by norm_num)]; nlinarith
  have hb₁ := hsp_bound L₁; have hb₂ := hsp_bound L₂
  have hsum_nat : ∑ j : Fin m, L₁ j = ∑ j : Fin m, L₂ j := Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp (by
      push_cast; linarith [hb₁.1, hb₂.2, hsum_eq])))
    (Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp (by
      push_cast; linarith [hb₁.2, hb₂.1, hsum_eq])))
  have hpow_eq : ∑ j : Fin m, (((m + 2 : ℕ) : ℝ) ^ (L₁ j))⁻¹ =
      ∑ j : Fin m, (((m + 2 : ℕ) : ℝ) ^ (L₂ j))⁻¹ := by
    have hrw : ∀ L : Fin m → ℕ, ∑ j : Fin m, contextualSpikeHeight m n (L j) =
        (2 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ *
          ∑ j : Fin m, (((m + 2 : ℕ) : ℝ) ^ (L j))⁻¹ := fun L ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [contextualSpikeHeight_def]; ring
    have hsp_eq : ∑ j : Fin m, contextualSpikeHeight m n (L₁ j) =
        ∑ j : Fin m, contextualSpikeHeight m n (L₂ j) := by
      have : (∑ j : Fin m, (L₁ j : ℝ)) = ∑ j : Fin m, (L₂ j : ℝ) := by exact_mod_cast hsum_nat
      linarith
    rw [hrw L₁, hrw L₂] at hsp_eq; exact mul_left_cancel₀ (by positivity) hsp_eq
  have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow_nat : ∑ j : Fin m, (m + 2) ^ (n - L₁ j) = ∑ j : Fin m, (m + 2) ^ (n - L₂ j) := by
    have hmul := congrArg (((m + 2 : ℕ) : ℝ) ^ n * ·) hpow_eq
    have hterm : ∀ L : Fin m → ℕ, (∀ j, L j ∈ Finset.Icc 1 n) →
        ((m + 2 : ℕ) : ℝ) ^ n * ∑ j : Fin m, (((m + 2 : ℕ) : ℝ) ^ (L j))⁻¹ =
          ((∑ j : Fin m, (m + 2) ^ (n - L j) : ℕ) : ℝ) := fun L hL ↦ by
      rw [Finset.mul_sum, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hm2_ne), ← pow_add,
        Nat.sub_add_cancel (Finset.mem_Icc.mp (hL j)).2]
    rw [hterm L₁ hL₁, hterm L₂ hL₂] at hmul; exact Nat.cast_injective hmul
  let cnt : (Fin m → ℕ) → ℕ → ℕ := fun L ℓ ↦ (Finset.univ.filter fun j ↦ L j = ℓ).card
  have hgroup : ∀ L : Fin m → ℕ, (∀ j, L j ∈ Finset.Icc 1 n) →
      ∑ j : Fin m, (m + 2) ^ (n - L j) = ∑ k ∈ Finset.range n, cnt L (n - k) * (m + 2) ^ k :=
    fun L hL ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 n) (g := L)
        (f := fun j ↦ (m + 2) ^ (n - L j)) (fun j _ ↦ hL j)]
      rw [Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
          Finset.sum_const, smul_eq_mul]]
      refine Finset.sum_bij' (fun ℓ _ ↦ n - ℓ) (fun k _ ↦ n - k) ?_ ?_ ?_ ?_ ?_
      · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Nat.sub_sub_self hℓ.2]
  rw [hgroup L₁ hL₁, hgroup L₂ hL₂] at hpow_nat
  have hcnt_k := nat_base_digits_inj (by omega : 0 < m + 2)
    (fun k _ ↦ (Finset.card_le_univ _).trans_lt (by rw [Fintype.card_fin]; omega))
    (fun k _ ↦ (Finset.card_le_univ _).trans_lt (by rw [Fintype.card_fin]; omega)) hpow_nat
  have hcnt_all : ∀ ℓ : ℕ, Fintype.card {j : Fin m // L₁ j = ℓ} =
      Fintype.card {j : Fin m // L₂ j = ℓ} := fun ℓ ↦ by
    simp_rw [Fintype.card_subtype]; by_cases hℓ : ℓ ∈ Finset.Icc 1 n
    · have hc := hcnt_k (n - ℓ) (by rw [Finset.mem_Icc] at hℓ; omega)
      rwa [show n - (n - ℓ) = ℓ by rw [Finset.mem_Icc] at hℓ; omega] at hc
    · have hempty : ∀ L : Fin m → ℕ, (∀ j, L j ∈ Finset.Icc 1 n) →
          (Finset.univ.filter fun j ↦ L j = ℓ) = ∅ := fun L hL ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hℓ ((Finset.mem_filter.mp hj).2 ▸ hL j)
      rw [hempty L₁ hL₁, hempty L₂ hL₂]
  have hequiv : ∀ ℓ : ℕ, {j : Fin m // L₂ j = ℓ} ≃ {j : Fin m // L₁ j = ℓ} :=
    fun ℓ ↦ (Fintype.card_eq.mp (hcnt_all ℓ).symm).some
  let τ : Equiv.Perm (Fin m) := (Equiv.sigmaFiberEquiv L₂).symm.trans
    ((Equiv.sigmaCongrRight hequiv).trans (Equiv.sigmaFiberEquiv L₁))
  have hτ : ∀ j : Fin m, L₁ (τ j) = L₂ j := fun j ↦ (hequiv (L₂ j) ⟨j, rfl⟩).property
  refine ⟨τ.trans (Equiv.swap (τ i₂) i₁), ?_, Equiv.swap_apply_left _ _⟩
  ext j; rw [Function.comp_apply]; change L₂ j = L₁ (Equiv.swap (τ i₂) i₁ (τ j))
  by_cases h1 : τ j = τ i₂
  · rw [h1, Equiv.swap_apply_left, hlabel, ← hτ j, h1, hτ i₂]
  · by_cases h2 : τ j = i₁
    · rw [h2, Equiv.swap_apply_right, hτ i₂, ← hlabel, ← h2, hτ j]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hτ j]

/-- For `0 < m`, `1 ≤ n`, and `X · 0 ∈ [1, 125 * n]`, `contextualMapStep` maps coordinate `0` into
`[1, contextualOOBVal n]`. -/
theorem contextualMapStep_mem_Icc {d : ℕ} (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    {X : Fin m → Fin d → ℝ} (hX : ∀ j : Fin m, X j ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ)))
    (i : Fin m) : contextualMapStep hd m n X i ⟨0, hd⟩ ∈ Set.Icc 1 (contextualOOBVal n) := by
  rw [contextualMapStep_def, uniformAvgCoordAttn_apply_zero hd n hm]
  set Z : Fin m → Fin d → ℝ := evalFFNResidualStack (contextualSpikeFFNs hd m n) X
  have hZ : ∀ j : Fin m, Z j ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ)) := fun j ↦ by
    dsimp [Z]; rw [evalFFNResidualStack_apply]
    exact contextualSpikeFFNs_eval_zero_mem_Icc hd m hn (hX j)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_lo : 0 ≤ ∑ j : Fin m, Z j ⟨0, hd⟩ :=
    Finset.sum_nonneg fun j _ ↦ by linarith [(hZ j).1]
  have hsum_hi : ∑ j : Fin m, Z j ⟨0, hd⟩ ≤ (m : ℝ) * (125 * (n : ℝ)) :=
    (Finset.sum_le_sum fun j _ ↦ (hZ j).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hsh0 : 0 ≤ (1 / (4 * (n : ℝ))) * ((m : ℝ)⁻¹ * ∑ j : Fin m, Z j ⟨0, hd⟩) := by positivity
  have h1 : (m : ℝ)⁻¹ * ∑ j : Fin m, Z j ⟨0, hd⟩ ≤ 125 * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hm_pos.le)).trans_eq
      (by field_simp [hm_pos.ne'])
  have hsh1 : (1 / (4 * (n : ℝ))) * ((m : ℝ)⁻¹ * ∑ j : Fin m, Z j ⟨0, hd⟩) ≤ 125 / 4 :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  rw [contextualOOBVal_def]; exact ⟨by linarith [(hZ i).1], by linarith [(hZ i).2]⟩

/-- On labels `L j ∈ Finset.Icc 1 n`, `contextualMapStep` outputs `contextualHash` at coord `0`. -/
theorem contextualMapStep_good {d : ℕ} (hd : 0 < d) {m n : ℕ} (hm : 0 < m)
    {X : Fin m → Fin d → ℝ} {L : Fin m → ℕ} (hXL : ∀ j : Fin m, X j ⟨0, hd⟩ = (L j : ℝ))
    (hL : ∀ j : Fin m, L j ∈ Finset.Icc 1 n) (i : Fin m) :
    contextualMapStep hd m n X i ⟨0, hd⟩ = contextualHash m n L i := by
  rw [contextualMapStep_def, uniformAvgCoordAttn_apply_zero hd n hm, contextualHash_def]
  simp_rw [show ∀ j : Fin m, evalFFNResidualStack (contextualSpikeFFNs hd m n) X j ⟨0, hd⟩ =
    (L j : ℝ) + contextualSpikeHeight m n (L j) from fun j ↦ by
      rw [evalFFNResidualStack_apply]
      exact contextualSpikeFFNs_eval_zero_of_label hd m (hL j) (hXL j)]

/-- On constant OOB inputs `125 * n`, `contextualMapStep` outputs `contextualOOBVal n`. -/
theorem contextualMapStep_oob {d : ℕ} (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    {X : Fin m → Fin d → ℝ} (hX : ∀ j : Fin m, X j ⟨0, hd⟩ = 125 * (n : ℝ)) (i : Fin m) :
    contextualMapStep hd m n X i ⟨0, hd⟩ = contextualOOBVal n := by
  rw [contextualMapStep_def, uniformAvgCoordAttn_apply_zero hd n hm, contextualOOBVal_def]
  simp_rw [show ∀ j : Fin m, evalFFNResidualStack (contextualSpikeFFNs hd m n) X j ⟨0, hd⟩ =
    125 * (n : ℝ) from fun j ↦ by
      rw [evalFFNResidualStack_apply]; exact contextualSpikeFFNs_eval_zero_of_oob hd m hn (hX j),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp

end ContextualHashMap

/-! ### 3. Stage 5 — Tokenwise Value Lookup + Final Compact-Support Kill-Switch -/
section ValueLookup

/-- Final coordinate-`0` decoder block mapping `0 ↦ 0`, `[0, Q_oob + 2] ↦ [-M_f, 0]`, and
`Q_oob + M_f + 2 + y ↦ y` for `-M_f ≤ y`. -/
noncomputable def finalLookupClampFFN {d : ℕ} (hd : 0 < d) (M_f Q_oob : ℝ) :
    FeedForwardSublayer d 4 :=
  singleCoordFFN ⟨0, hd⟩ ![1, 1, 0, 0] ![0, -(Q_oob + 2), 0, 0]
    ![-(1 + M_f / (Q_oob + 2)), 1 + M_f / (Q_oob + 2), 0, 0] 0

lemma finalLookupClampFFN_def {d : ℕ} (hd : 0 < d) (M_f Q_oob : ℝ) :
    finalLookupClampFFN hd M_f Q_oob = singleCoordFFN ⟨0, hd⟩ ![1, 1, 0, 0] ![0, -(Q_oob + 2), 0, 0]
      ![-(1 + M_f / (Q_oob + 2)), 1 + M_f / (Q_oob + 2), 0, 0] 0 := by rfl

@[grind =]
lemma finalLookupClampFFN_eval_eq {d : ℕ} (hd : 0 < d) (M_f Q_oob : ℝ) (x : Fin d → ℝ) :
    x ⟨0, hd⟩ + (finalLookupClampFFN hd M_f Q_oob).eval relu x ⟨0, hd⟩ =
      x ⟨0, hd⟩ - (1 + M_f / (Q_oob + 2)) * relu (x ⟨0, hd⟩) +
        (1 + M_f / (Q_oob + 2)) * relu (x ⟨0, hd⟩ - (Q_oob + 2)) := by
  rw [finalLookupClampFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four]
  simp [sub_eq_add_neg]; ring

@[grind =]
lemma finalLookupClampFFN_eval_ne {d : ℕ} (hd : 0 < d) {r : Fin d} (hr : r ≠ ⟨0, hd⟩)
    (M_f Q_oob : ℝ) (x : Fin d → ℝ) : (finalLookupClampFFN hd M_f Q_oob).eval relu x r = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- When `0 ≤ Q_oob` and `x ⟨0, hd⟩ = 0`, `finalLookupClampFFN` outputs `0`. -/
theorem finalLookupClampFFN_eval_zero {d : ℕ} (hd : 0 < d) (M_f : ℝ) {Q_oob : ℝ}
    (hQ : 0 ≤ Q_oob) {x : Fin d → ℝ} (hx : x ⟨0, hd⟩ = 0) :
    x ⟨0, hd⟩ + (finalLookupClampFFN hd M_f Q_oob).eval relu x ⟨0, hd⟩ = 0 := by
  rw [finalLookupClampFFN_eval_eq, hx, relu_zero, relu_eq_zero_of_nonpos (by linarith)]; ring

/-- When `0 ≤ Q_oob`, `Q_oob + 2 ≤ x ⟨0, hd⟩`, `finalLookupClampFFN` shifts by `-(Q_oob+M_f+2)`. -/
theorem finalLookupClampFFN_eval_shift {d : ℕ} (hd : 0 < d) (M_f : ℝ) {Q_oob : ℝ}
    (hQ : 0 ≤ Q_oob) {x : Fin d → ℝ} (hx : Q_oob + 2 ≤ x ⟨0, hd⟩) :
    x ⟨0, hd⟩ + (finalLookupClampFFN hd M_f Q_oob).eval relu x ⟨0, hd⟩ =
      x ⟨0, hd⟩ - (Q_oob + M_f + 2) := by
  have : Q_oob + 2 ≠ 0 := by linarith
  rw [finalLookupClampFFN_eval_eq, relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]; field_simp; ring

/-- When `0 ≤ M_f` and `0 ≤ Q_oob`, `finalLookupClampFFN` maps `[0, Q_oob + 2]` into `[-M_f, 0]`. -/
theorem finalLookupClampFFN_eval_mem_Icc_of_le {d : ℕ} (hd : 0 < d) {M_f Q_oob : ℝ}
    (hMf : 0 ≤ M_f) (hQ : 0 ≤ Q_oob) {x : Fin d → ℝ}
    (hx : x ⟨0, hd⟩ ∈ Set.Icc 0 (Q_oob + 2)) :
    x ⟨0, hd⟩ + (finalLookupClampFFN hd M_f Q_oob).eval relu x ⟨0, hd⟩ ∈ Set.Icc (-M_f) 0 := by
  have hA : 0 < Q_oob + 2 := by linarith
  rw [finalLookupClampFFN_eval_eq, relu_eq_self_of_nonneg hx.1,
    relu_eq_zero_of_nonpos (by linarith [hx.2]), mul_zero, add_zero,
    show x ⟨0, hd⟩ - (1 + M_f / (Q_oob + 2)) * x ⟨0, hd⟩ = -(M_f / (Q_oob + 2)) * x ⟨0, hd⟩
      by ring]
  have hrate : 0 ≤ M_f / (Q_oob + 2) := div_nonneg hMf hA.le
  have hhi : (M_f / (Q_oob + 2)) * x ⟨0, hd⟩ ≤ M_f :=
    (mul_le_mul_of_nonneg_left hx.2 hrate).trans_eq (div_mul_cancel₀ _ hA.ne')
  exact ⟨by linarith, by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hrate hx.1)⟩

/-- For `0 ≤ M_f`, `0 ≤ Q_oob`, `finalLookupClampFFN` maps `[0, Q_oob+2*M_f+2]` to `[-M_f, M_f]`. -/
theorem finalLookupClampFFN_eval_mem_Icc {d : ℕ} (hd : 0 < d) {M_f Q_oob : ℝ}
    (hMf : 0 ≤ M_f) (hQ : 0 ≤ Q_oob) {x : Fin d → ℝ}
    (hx : x ⟨0, hd⟩ ∈ Set.Icc 0 (Q_oob + 2 * M_f + 2)) :
    x ⟨0, hd⟩ + (finalLookupClampFFN hd M_f Q_oob).eval relu x ⟨0, hd⟩ ∈ Set.Icc (-M_f) M_f := by
  rcases le_or_gt (x ⟨0, hd⟩) (Q_oob + 2) with h | h
  · exact ⟨(finalLookupClampFFN_eval_mem_Icc_of_le hd hMf hQ ⟨hx.1, h⟩).1,
      (finalLookupClampFFN_eval_mem_Icc_of_le hd hMf hQ ⟨hx.1, h⟩).2.trans hMf⟩
  · rw [finalLookupClampFFN_eval_shift hd M_f hQ h.le]; exact ⟨by linarith, by linarith [hx.2]⟩

/-- Stage 5 tokenwise value-lookup residual FFN stack. -/
noncomputable def valueLookupFFNs {d : ℕ} (hd : 0 < d) (vals : Finset ℝ) (ρ M_f Q_oob : ℝ)
    (val : ℝ → Fin d → ℝ) : List (FeedForwardSublayer d 4) :=
  (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦ zeroNonnegCoordFFN r) ++
    (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).flatMap fun r ↦
      vals.toList.map fun v : ℝ ↦ spikeTentFFN ⟨0, hd⟩ r v ρ (val v r)) ++
    [killSwitchFFN ⟨0, hd⟩ (Q_oob - 1 / 2) Q_oob] ++
    ((vals.sort (· ≥ ·)).map fun v : ℝ ↦
      pointMoverFFN ⟨0, hd⟩ v (Q_oob + M_f + 2 + val v ⟨0, hd⟩) ρ) ++
    [finalLookupClampFFN hd M_f Q_oob]

lemma valueLookupFFNs_def {d : ℕ} (hd : 0 < d) (vals : Finset ℝ) (ρ M_f Q_oob : ℝ)
    (val : ℝ → Fin d → ℝ) : valueLookupFFNs hd vals ρ M_f Q_oob val =
      (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦ zeroNonnegCoordFFN r) ++
        (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).flatMap fun r ↦
          vals.toList.map fun v : ℝ ↦ spikeTentFFN ⟨0, hd⟩ r v ρ (val v r)) ++
        [killSwitchFFN ⟨0, hd⟩ (Q_oob - 1 / 2) Q_oob] ++
        ((vals.sort (· ≥ ·)).map fun v : ℝ ↦
          pointMoverFFN ⟨0, hd⟩ v (Q_oob + M_f + 2 + val v ⟨0, hd⟩) ρ) ++
        [finalLookupClampFFN hd M_f Q_oob] := by rfl

private noncomputable def pointMoverBlock {d : ℕ} (hd : 0 < d) (M_f Q_oob ρ : ℝ)
    (val : ℝ → Fin d → ℝ) (v : ℝ) : FeedForwardSublayer d 4 :=
  pointMoverFFN ⟨0, hd⟩ v (Q_oob + M_f + 2 + val v ⟨0, hd⟩) ρ

private lemma step2_eval_coord_sum {d : ℕ} (hd : 0 < d) (fs : List (FeedForwardSublayer d 4))
    (hzero : ∀ F ∈ fs, ∀ z : Fin d → ℝ, F.eval relu z ⟨0, hd⟩ = 0)
    (hread : ∀ F ∈ fs, ∀ z₁ z₂ : Fin d → ℝ, ∀ r,
      z₁ ⟨0, hd⟩ = z₂ ⟨0, hd⟩ → F.eval relu z₁ r = F.eval relu z₂ r)
    (x : Fin d → ℝ) (r : Fin d) :
    evalFFNResidualVec fs x r = x r + (fs.map fun F ↦ F.eval relu x r).sum := by
  induction fs generalizing x with
  | nil => rw [evalFFNResidualVec_nil, List.map_nil, List.sum_nil, add_zero]
  | cons F t ih =>
    rw [evalFFNResidualVec_cons, List.map_cons, List.sum_cons]
    have h0 : (x + F.eval relu x) ⟨0, hd⟩ = x ⟨0, hd⟩ := by
      rw [Pi.add_apply, hzero F List.mem_cons_self x, add_zero]
    rw [ih (fun G hG ↦ hzero G (List.mem_cons_of_mem F hG))
      (fun G hG ↦ hread G (List.mem_cons_of_mem F hG)) _, Pi.add_apply,
      List.map_congr_left fun G hG ↦ hread G (List.mem_cons_of_mem F hG) _ _ r h0]; ring

private lemma valueLookup_step1_zero {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    evalFFNResidualVec (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map
      fun r ↦ zeroNonnegCoordFFN r) x ⟨0, hd⟩ = x ⟨0, hd⟩ :=
  evalFFNResidualVec_eq_of_forall_eval_eq_zero (fun F hF z ↦ by
    rcases List.mem_map.mp hF with ⟨r, hr, rfl⟩
    exact zeroNonnegCoordFFN_eval_ne (of_decide_eq_true (List.mem_filter.mp hr).2).symm z) x

private lemma valueLookup_eval_ne {d : ℕ} (hd : 0 < d) (vals : Finset ℝ) (ρ M_f Q_oob : ℝ)
    (val : ℝ → Fin d → ℝ) {x : Fin d → ℝ} {r : Fin d} (hr : r ≠ ⟨0, hd⟩) (hxr : 0 ≤ x r) :
    evalFFNResidualVec (valueLookupFFNs hd vals ρ M_f Q_oob val) x r =
      ∑ v ∈ vals, spikeTent v ρ (val v r) (x ⟨0, hd⟩) := by
  rw [valueLookupFFNs_def]; simp only [evalFFNResidualVec_append]
  set coords := (List.finRange d).filter (fun r' ↦ r' ≠ ⟨0, hd⟩)
  set s1 := coords.map fun r' ↦ zeroNonnegCoordFFN r'
  set s2 := coords.flatMap fun r' ↦ vals.toList.map fun v : ℝ ↦
    spikeTentFFN ⟨0, hd⟩ r' v ρ (val v r')
  have hnodup : coords.Nodup := (List.nodup_finRange d).filter _
  have hmem : r ∈ coords := List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩
  have h1 : evalFFNResidualVec s1 x r = 0 := by
    have hflat : s1 = coords.flatMap fun r' ↦ [zeroNonnegCoordFFN r'] := by
      dsimp [s1]; clear hmem hnodup; induction coords <;> simp [*]
    rw [hflat, evalFFNResidualVec_flatMap_coord]
    · simp only [hmem, ↓reduceIte, evalFFNResidualVec_cons, evalFFNResidualVec_nil,
        Pi.add_apply, zeroNonnegCoordFFN_eval_eq r hxr]
    · intro _ _ hr₁₂ _ hF z
      rw [List.mem_singleton] at hF; subst hF; exact zeroNonnegCoordFFN_eval_ne hr₁₂ z
    · intro _ _ hF _ _ hx₁₂; rw [List.mem_singleton] at hF; subst hF
      rw [zeroNonnegCoordFFN_def, singleCoordFFN_eval_eq, singleCoordFFN_eval_eq, hx₁₂]
    · exact hnodup
  have h1_0 : evalFFNResidualVec s1 x ⟨0, hd⟩ = x ⟨0, hd⟩ := valueLookup_step1_zero hd x
  have h2 : evalFFNResidualVec s2 (evalFFNResidualVec s1 x) r =
      ∑ v ∈ vals, spikeTent v ρ (val v r) (x ⟨0, hd⟩) := by
    refine (step2_eval_coord_sum hd s2 (fun F hF z ↦ ?_) (fun F hF z₁ z₂ r' hz ↦ ?_) _ r).trans ?_
    · rcases List.mem_flatMap.mp hF with ⟨r', hr', hF'⟩; rcases List.mem_map.mp hF' with ⟨v, _, rfl⟩
      exact spikeTentFFN_eval_ne (of_decide_eq_true (List.mem_filter.mp hr').2).symm _ _ _ z
    · rcases List.mem_flatMap.mp hF with ⟨r₀, _, hF'⟩; rcases List.mem_map.mp hF' with ⟨v, _, rfl⟩
      by_cases hr' : r' = r₀
      · subst hr'; rw [spikeTentFFN_eval_eq, spikeTentFFN_eval_eq, hz]
      · rw [spikeTentFFN_eval_ne hr', spikeTentFFN_eval_ne hr']
    rw [h1, zero_add]
    dsimp [s2]; rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      ← List.sum_toFinset _ hnodup]
    rw [Finset.sum_eq_single r ?_ (fun h ↦ absurd (List.mem_toFinset.mpr hmem) h)]
    · rw [Function.comp_apply, List.map_map]
      refine (congrArg List.sum (List.map_congr_left fun v _ ↦
        (spikeTentFFN_eval_eq ⟨0, hd⟩ r v ρ (val v r) _).trans (by rw [h1_0]))).trans ?_
      rw [← List.sum_toFinset _ vals.nodup_toList, Finset.toList_toFinset]
    · intro r' _ hne; rw [Function.comp_apply]
      exact List.sum_eq_zero fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨F, hF, rfl⟩; rcases List.mem_map.mp hF with ⟨v, _, rfl⟩
        exact spikeTentFFN_eval_ne hne.symm _ _ _ _
  rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply,
    finalLookupClampFFN_eval_ne hd hr, add_zero,
    evalFFNResidualVec_eq_of_forall_eval_eq_zero (fun F hF w ↦ by
      rcases List.mem_map.mp hF with ⟨v, _, rfl⟩; exact pointMoverFFN_eval_ne hr _ _ _ w),
    evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply, killSwitchFFN_eval_ne hr,
    add_zero, h2]

private lemma step4_mem_Icc {d : ℕ} (hd : 0 < d) (ls : List ℝ) (vals : Finset ℝ)
    (hls : ∀ v ∈ ls, v ∈ vals) {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob)
    (hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f) {x : Fin d → ℝ}
    (hx : x ⟨0, hd⟩ ∈ Set.Icc 0 (Q_oob + 2 * M_f + 2)) :
    evalFFNResidualVec (ls.map (pointMoverBlock hd M_f Q_oob ρ val)) x ⟨0, hd⟩ ∈
      Set.Icc 0 (Q_oob + 2 * M_f + 2) := by
  induction ls generalizing x with
  | nil => rw [List.map_nil, evalFFNResidualVec_nil]; exact hx
  | cons a t ih =>
    rw [List.map_cons, evalFFNResidualVec_cons]
    refine ih (fun v hv ↦ hls v (List.mem_cons_of_mem a hv)) ?_
    rw [Pi.add_apply, pointMoverBlock, pointMoverFFN_eval_eq]
    have ha := hvals a (hls a List.mem_cons_self)
    have hba := abs_le.mp (hvalB a (hls a List.mem_cons_self) ⟨0, hd⟩)
    exact pointMover_mem_Icc hρ0 (by linarith [ha.1, hρ1]) (by linarith [ha.2, hba.1, hba.2, hρ1])
      ⟨by linarith [ha.1, ha.2, hba.1], by linarith [hba.2]⟩ hx

private lemma step4_fix {d : ℕ} (hd : 0 < d) (ls : List ℝ) {M_f Q_oob ρ : ℝ}
    (val : ℝ → Fin d → ℝ) (hρ0 : 0 < ρ) {x : Fin d → ℝ}
    (hx : ∀ v ∈ ls, x ⟨0, hd⟩ ≤ v - ρ ∨ v + ρ ≤ x ⟨0, hd⟩) :
    evalFFNResidualVec (ls.map (pointMoverBlock hd M_f Q_oob ρ val)) x ⟨0, hd⟩ = x ⟨0, hd⟩ := by
  induction ls generalizing x with
  | nil => rw [List.map_nil, evalFFNResidualVec_nil]
  | cons a t ih =>
    rw [List.map_cons, evalFFNResidualVec_cons]
    have hhead : (x + (pointMoverBlock hd M_f Q_oob ρ val a).eval relu x) ⟨0, hd⟩ = x ⟨0, hd⟩ := by
      rw [Pi.add_apply, pointMoverBlock, pointMoverFFN_eval_eq]
      rcases hx a List.mem_cons_self with h | h
      exacts [pointMover_eq_self_of_le hρ0 h, pointMover_eq_self_of_ge hρ0 h]
    rw [ih (fun v hv ↦ by rw [hhead]; exact hx v (List.mem_cons_of_mem a hv)), hhead]

private lemma step4_at_val {d : ℕ} (hd : 0 < d) (ls : List ℝ) (hnodup : ls.Nodup)
    (vals : Finset ℝ) (hls : ∀ v ∈ ls, v ∈ vals) {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ)
    (hsep : ∀ u ∈ vals, ∀ v ∈ vals, u ≠ v → 3 * ρ ≤ |u - v|)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob)
    (hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f) {v : ℝ} (hv_mem : v ∈ ls)
    {x : Fin d → ℝ} (hx : x ⟨0, hd⟩ = v) :
    evalFFNResidualVec (ls.map (pointMoverBlock hd M_f Q_oob ρ val)) x ⟨0, hd⟩ =
      Q_oob + M_f + 2 + val v ⟨0, hd⟩ := by
  induction ls generalizing x with
  | nil => simp at hv_mem
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup; rw [List.map_cons, evalFFNResidualVec_cons]
    have hhead : (x + (pointMoverBlock hd M_f Q_oob ρ val a).eval relu x) ⟨0, hd⟩ =
        pointMover a (Q_oob + M_f + 2 + val a ⟨0, hd⟩) ρ (x ⟨0, hd⟩) := by
      rw [Pi.add_apply, pointMoverBlock, pointMoverFFN_eval_eq]
    rcases List.mem_cons.mp hv_mem with hav | hv_t
    · subst hav
      have hmv : pointMover v (Q_oob + M_f + 2 + val v ⟨0, hd⟩) ρ (x ⟨0, hd⟩) =
          Q_oob + M_f + 2 + val v ⟨0, hd⟩ := by rw [hx]; exact pointMover_at_center v _ hρ0
      have := abs_le.mp (hvalB v (hls v List.mem_cons_self) ⟨0, hd⟩)
      rw [step4_fix hd t val hρ0 (fun u hu ↦ Or.inr (by
        rw [hhead, hmv]; linarith [(hvals u (hls u (List.mem_cons_of_mem v hu))).2, hρ1])),
        hhead, hmv]
    · have hgap := hsep a (hls a List.mem_cons_self) v (hls v (List.mem_cons_of_mem a hv_t))
        fun h ↦ hnodup.1 (h ▸ hv_t)
      have hfix : pointMover a (Q_oob + M_f + 2 + val a ⟨0, hd⟩) ρ (x ⟨0, hd⟩) = v := by
        rw [hx]; rcases le_or_gt v a with hle | hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
          exact pointMover_eq_self_of_le hρ0 (by linarith)
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hgap
          exact pointMover_eq_self_of_ge hρ0 (by linarith)
      exact ih hnodup.2 (fun u hu ↦ hls u (List.mem_cons_of_mem a hu)) hv_t (by rw [hhead, hfix])

private lemma valueLookup_eval_zero_chain {d : ℕ} (hd : 0 < d) (vals : Finset ℝ) (ρ M_f Q_oob : ℝ)
    (val : ℝ → Fin d → ℝ) (x : Fin d → ℝ) :
    let y : Fin d → ℝ := Function.update x ⟨0, hd⟩ (killSwitch (Q_oob - 1 / 2) Q_oob (x ⟨0, hd⟩))
    let w : Fin d → ℝ :=
      evalFFNResidualVec ((vals.sort (· ≥ ·)).map (pointMoverBlock hd M_f Q_oob ρ val)) y
    evalFFNResidualVec (valueLookupFFNs hd vals ρ M_f Q_oob val) x ⟨0, hd⟩ =
      w ⟨0, hd⟩ + (finalLookupClampFFN hd M_f Q_oob).eval relu w ⟨0, hd⟩ := by
  intro y w; rw [valueLookupFFNs_def]
  rw [evalFFNResidualVec_append, evalFFNResidualVec_append, evalFFNResidualVec_append]
  set s12 := (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦ zeroNonnegCoordFFN r) ++
    (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).flatMap fun r ↦
      vals.toList.map fun v : ℝ ↦ spikeTentFFN ⟨0, hd⟩ r v ρ (val v r))
  set s4 := (vals.sort (· ≥ ·)).map fun v : ℝ ↦
    pointMoverFFN ⟨0, hd⟩ v (Q_oob + M_f + 2 + val v ⟨0, hd⟩) ρ
  set z3 := evalFFNResidualVec [killSwitchFFN ⟨0, hd⟩ (Q_oob - 1 / 2) Q_oob]
    (evalFFNResidualVec s12 x)
  have hs12 : evalFFNResidualVec s12 x ⟨0, hd⟩ = x ⟨0, hd⟩ := by
    rw [evalFFNResidualVec_append]
    exact (evalFFNResidualVec_eq_of_forall_eval_eq_zero (r' := ⟨0, hd⟩) (l := 4) (fun F hF z ↦ by
      rcases List.mem_flatMap.mp hF with ⟨r, hr, hF'⟩; rcases List.mem_map.mp hF' with ⟨v, _, rfl⟩
      exact spikeTentFFN_eval_ne (of_decide_eq_true (List.mem_filter.mp hr).2).symm _ _ _ z) _
      ).trans (valueLookup_step1_zero hd x)
  have hz3 : z3 ⟨0, hd⟩ = y ⟨0, hd⟩ := by
    dsimp [z3, y]; rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply,
      killSwitchFFN_eval_eq, hs12, Function.update_self]
  have hs4_congr : evalFFNResidualVec s4 z3 ⟨0, hd⟩ = w ⟨0, hd⟩ :=
    evalFFNResidualVec_eq_of_coord_congr (fun F hF a b hab ↦ by
      rcases List.mem_map.mp hF with ⟨v, _, rfl⟩
      rw [pointMoverFFN_def, singleCoordFFN_eval_eq_of_coord_eq _ _ _ _ _ hab]) hz3
  change evalFFNResidualVec [finalLookupClampFFN hd M_f Q_oob]
    (evalFFNResidualVec s4 z3) ⟨0, hd⟩ = _
  rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply, finalLookupClampFFN_def,
    hs4_congr, singleCoordFFN_eval_eq_of_coord_eq ⟨0, hd⟩ ![1, 1, 0, 0] ![0, -(Q_oob + 2), 0, 0]
      ![-(1 + M_f / (Q_oob + 2)), 1 + M_f / (Q_oob + 2), 0, 0] 0 hs4_congr]

/-- Global range bound `≤ M_f` for `valueLookupFFNs` on `x 0 ∈ [0, Q_oob]`, `x r ≥ 0`. -/
theorem evalFFNResidualVec_valueLookupFFNs_bound {d : ℕ} (hd : 0 < d) (vals : Finset ℝ)
    {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ)
    (hsep : ∀ u ∈ vals, ∀ v ∈ vals, u ≠ v → 3 * ρ ≤ |u - v|) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob) (hQ : 1 ≤ Q_oob) (hMf : 0 ≤ M_f)
    (hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f) {x : Fin d → ℝ}
    (hx0 : x ⟨0, hd⟩ ∈ Set.Icc 0 Q_oob) (hxr : ∀ r ≠ ⟨0, hd⟩, 0 ≤ x r) (r : Fin d) :
    |evalFFNResidualVec (valueLookupFFNs hd vals ρ M_f Q_oob val) x r| ≤ M_f := by
  by_cases hr : r = ⟨0, hd⟩
  · subst hr; rw [valueLookup_eval_zero_chain]
    have hkill := killSwitch_mem_Icc (by linarith : 0 ≤ Q_oob - 1 / 2)
      (by linarith : Q_oob - 1 / 2 < Q_oob) hx0
    rw [min_self] at hkill
    exact abs_le.mpr (finalLookupClampFFN_eval_mem_Icc hd hMf (by linarith)
      (step4_mem_Icc hd (vals.sort (· ≥ ·)) vals (fun v hv ↦ (Finset.mem_sort _).mp hv)
        val hρ0 hρ1 hvals hvalB
        (x := Function.update x ⟨0, hd⟩ (killSwitch (Q_oob - 1 / 2) Q_oob (x ⟨0, hd⟩)))
        ⟨by rw [Function.update_self]; exact hkill.1,
          by rw [Function.update_self]; linarith [hkill.2]⟩))
  · rw [valueLookup_eval_ne hd vals ρ M_f Q_oob val hr (hxr r hr)]
    by_cases hex : ∃ v ∈ vals, |x ⟨0, hd⟩ - v| < ρ
    · rcases hex with ⟨v₀, hv₀, hv₀_near⟩
      have hsingle : (∑ v ∈ vals, spikeTent v ρ (val v r) (x ⟨0, hd⟩)) =
          spikeTent v₀ ρ (val v₀ r) (x ⟨0, hd⟩) := by
        refine Finset.sum_eq_single v₀ (fun v hv hne ↦ ?_) (fun h ↦ (h hv₀).elim)
        have hdist : ρ ≤ |x ⟨0, hd⟩ - v| := by
          by_contra hlt; push Not at hlt
          have h1 := hsep v hv v₀ hv₀ hne
          have h2 : |v - v₀| ≤ |x ⟨0, hd⟩ - v| + |x ⟨0, hd⟩ - v₀| := by
            rw [show v - v₀ = (x ⟨0, hd⟩ - v₀) - (x ⟨0, hd⟩ - v) by ring]
            exact (abs_sub _ _).trans (by rw [add_comm])
          linarith
        rcases le_abs.mp hdist with hpos | hneg
        · exact spikeTent_eq_zero_of_ge hρ0 (by linarith)
        · exact spikeTent_eq_zero_of_le (by linarith) hρ0
      rw [hsingle, spikeTent_eq_scaled_unit, abs_mul]
      have hunit := spikeTent_unit_mem_Icc (c := v₀) (t := x ⟨0, hd⟩) hρ0
      exact (mul_le_mul (hvalB v₀ hv₀ r) (abs_le.mpr ⟨by linarith [hunit.1], hunit.2⟩)
        (abs_nonneg _) hMf).trans_eq (mul_one M_f)
    · push Not at hex
      rw [Finset.sum_eq_zero fun v hv ↦ by
        rcases le_abs.mp (hex v hv) with hpos | hneg
        · exact spikeTent_eq_zero_of_ge hρ0 (by linarith)
        · exact spikeTent_eq_zero_of_le (by linarith) hρ0, abs_zero]
      exact hMf

/-- Exact good-token value lookup for `valueLookupFFNs`. -/
theorem evalFFNResidualVec_valueLookupFFNs_good {d : ℕ} (hd : 0 < d) (vals : Finset ℝ)
    {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ)
    (hsep : ∀ u ∈ vals, ∀ v ∈ vals, u ≠ v → 3 * ρ ≤ |u - v|) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob) (hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f)
    {v : ℝ} (hv : v ∈ vals) {x : Fin d → ℝ} (hx0 : x ⟨0, hd⟩ = v)
    (hxr : ∀ r ≠ ⟨0, hd⟩, 0 ≤ x r) :
    evalFFNResidualVec (valueLookupFFNs hd vals ρ M_f Q_oob val) x = val v := by
  ext r; have hQ0 : 0 ≤ Q_oob := by linarith [(hvals v hv).1, (hvals v hv).2]
  by_cases hr : r = ⟨0, hd⟩
  · subst hr; rw [valueLookup_eval_zero_chain]
    have hkill : Function.update x ⟨0, hd⟩ (killSwitch (Q_oob - 1 / 2) Q_oob (x ⟨0, hd⟩))
        ⟨0, hd⟩ = v := by
      rw [Function.update_self, hx0]
      exact killSwitch_eq_self (by linarith [(hvals v hv).2]) (by linarith)
    have h4 := step4_at_val hd (vals.sort (· ≥ ·)) (vals.sort_nodup _) vals
      (fun u hu ↦ (Finset.mem_sort _).mp hu) val hsep hρ0 hρ1 hvals hvalB
      ((Finset.mem_sort _).mpr hv) hkill
    have hbv := abs_le.mp (hvalB v hv ⟨0, hd⟩)
    rw [finalLookupClampFFN_eval_shift hd M_f hQ0 (by rw [h4]; linarith [hbv.1]), h4]; ring
  · rw [valueLookup_eval_ne hd vals ρ M_f Q_oob val hr (hxr r hr), hx0]
    rw [Finset.sum_eq_single v (fun u hu hne ↦ ?_) (fun h ↦ (h hv).elim)]
    · exact spikeTent_at_center v hρ0 (val v r)
    · have hdist := hsep u hu v hv hne; rcases le_or_gt v u with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
        exact spikeTent_eq_zero_of_le (by linarith) hρ0
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
        exact spikeTent_eq_zero_of_ge hρ0 (by linarith)

/-- Out-of-bounds suppression for `valueLookupFFNs`: `x ⟨0, hd⟩ = Q_oob` maps to `0`. -/
theorem evalFFNResidualVec_valueLookupFFNs_oob {d : ℕ} (hd : 0 < d) (vals : Finset ℝ)
    {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob) (hQ : 1 ≤ Q_oob) {x : Fin d → ℝ}
    (hx0 : x ⟨0, hd⟩ = Q_oob) (hxr : ∀ r ≠ ⟨0, hd⟩, 0 ≤ x r) :
    evalFFNResidualVec (valueLookupFFNs hd vals ρ M_f Q_oob val) x = 0 := by
  ext r; simp only [Pi.zero_apply]; by_cases hr : r = ⟨0, hd⟩
  · subst hr; rw [valueLookup_eval_zero_chain]
    have hkill : Function.update x ⟨0, hd⟩ (killSwitch (Q_oob - 1 / 2) Q_oob (x ⟨0, hd⟩))
        ⟨0, hd⟩ = 0 := by
      rw [Function.update_self, hx0]; exact killSwitch_eq_zero (by linarith) le_rfl
    have h4 := step4_fix hd (vals.sort (· ≥ ·)) (M_f := M_f) (Q_oob := Q_oob) val hρ0
      (x := Function.update x ⟨0, hd⟩ (killSwitch (Q_oob - 1 / 2) Q_oob (x ⟨0, hd⟩)))
      (fun u hu ↦ Or.inl (by rw [hkill]; linarith [(hvals u ((Finset.mem_sort _).mp hu)).1, hρ1]))
    exact finalLookupClampFFN_eval_zero hd M_f (by linarith) (h4.trans hkill)
  · rw [valueLookup_eval_ne hd vals ρ M_f Q_oob val hr (hxr r hr), hx0]
    exact Finset.sum_eq_zero fun v hv ↦ spikeTent_eq_zero_of_ge hρ0 (by linarith [(hvals v hv).2])

/-- Sequence-level range bound for `valueLookupFFNs` via `evalFFNResidualStack`. -/
theorem evalFFNResidualStack_valueLookupFFNs_bound {d m : ℕ} (hd : 0 < d) (vals : Finset ℝ)
    {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ)
    (hsep : ∀ u ∈ vals, ∀ v ∈ vals, u ≠ v → 3 * ρ ≤ |u - v|) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob) (hQ : 1 ≤ Q_oob) (hMf : 0 ≤ M_f)
    (hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f) {X : Fin m → Fin d → ℝ}
    (hX0 : ∀ i, X i ⟨0, hd⟩ ∈ Set.Icc 0 Q_oob) (hXr : ∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ X i r)
    (i : Fin m) (r : Fin d) :
    |evalFFNResidualStack (valueLookupFFNs hd vals ρ M_f Q_oob val) X i r| ≤ M_f := by
  rw [evalFFNResidualStack_apply]
  exact evalFFNResidualVec_valueLookupFFNs_bound hd vals val hsep hρ0 hρ1 hvals hQ hMf hvalB
    (hX0 i) (hXr i) r

/-- Sequence-level good-token lookup for `valueLookupFFNs` via `evalFFNResidualStack`. -/
theorem evalFFNResidualStack_valueLookupFFNs_good {d m : ℕ} (hd : 0 < d) (vals : Finset ℝ)
    {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ)
    (hsep : ∀ u ∈ vals, ∀ v ∈ vals, u ≠ v → 3 * ρ ≤ |u - v|) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob) (hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f)
    {v : Fin m → ℝ} (hv : ∀ i, v i ∈ vals) {X : Fin m → Fin d → ℝ}
    (hX0 : ∀ i, X i ⟨0, hd⟩ = v i) (hXr : ∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ X i r) (i : Fin m) :
    evalFFNResidualStack (valueLookupFFNs hd vals ρ M_f Q_oob val) X i = val (v i) := by
  rw [evalFFNResidualStack_apply]
  exact evalFFNResidualVec_valueLookupFFNs_good hd vals val hsep hρ0 hρ1 hvals hvalB
    (hv i) (hX0 i) (hXr i)

/-- Sequence-level OOB suppression for `valueLookupFFNs` via `evalFFNResidualStack`. -/
theorem evalFFNResidualStack_valueLookupFFNs_oob {d m : ℕ} (hd : 0 < d) (vals : Finset ℝ)
    {ρ M_f Q_oob : ℝ} (val : ℝ → Fin d → ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ Q_oob) (hQ : 1 ≤ Q_oob) {X : Fin m → Fin d → ℝ}
    (hX0 : ∀ i, X i ⟨0, hd⟩ = Q_oob) (hXr : ∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ X i r) (i : Fin m) :
    evalFFNResidualStack (valueLookupFFNs hd vals ρ M_f Q_oob val) X i = 0 := by
  rw [evalFFNResidualStack_apply]
  exact evalFFNResidualVec_valueLookupFFNs_oob hd vals val hρ0 hρ1 hvals hQ (hX0 i) (hXr i)

end ValueLookup

end NeuralNetwork
