module

public import PaperLib.InformationTheory.Entropy.StrongTypicalityCovering
public import PaperLib.InformationTheory.ChannelCapacity.Relay.LayeredPartitionEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Block Compress-Forward Random Codebook Ensemble and Marginal Invariance

Paper-independent random codebook ensemble and strictly causal multi-block relay execution
infrastructure for discrete memoryless $d$-node relay networks ($3 \le d$), proved under standard
Lean axioms:

1. **Single-block and multi-block codebooks**: `CFBlockCodebook`, `cfBlockCodebookEquiv`,
   `CFMultiBlockCodebook`, and their product ensemble distributions `cfBlockCodebookPMF` and
   `cfMultiBlockPMF` with exact product evaluations.
2. **Causal per-relay compression execution and block trajectory law**: `CFCompressRule`,
   `cfRelayPrevIdx`, `cfBlockPrevIdx`, `cfBlockCurrIdx`, `cfBlockInput`, `cfBlockYhat`,
   `cfBlockOutcome`, and `cfBlockTrajectoryPMF` with exact block-product factorization.
3. **Strictly causal `RelayNetworkBlockCode` with tail padding**: `cfMsgEquiv`, `extractBlocks`,
   `cfMultiBlockRelayCode`, exact pushforward identity
   `relayTrajectoryPMF_cfMultiBlockRelayCode_map_extractBlocks`, and padding-eliminated error
   formulas `relayCodeWordError_cfMultiBlockRelayCode` and
   `relayAvgBlockError_cfMultiBlockRelayCode`.
4. **Single-block marginal invariance**: `cfEnsemble_block_expectation_eq_singleBlock`, proving
   that the ensemble expectation of any observable of block `b₀` coincides with its single-block
   i.i.d. expectation under `channelJointPMF (cfInputPMF hd pX1 pX) W` and independent per-relay
   compression codebooks drawn from `cfYhatGivenX`.
5. **Deterministic code existence**: `exists_relayBlockCode_avgError_le_of_ensemble`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Private PMF and causal-product helpers -/

section PrivateHelpers

private lemma blockPos_lt {T n : ℕ} (b : Fin T) (s : Fin n) : b.val * n + s.val < T * n := by
  have hmul : (b.val + 1) * n ≤ T * n := Nat.mul_le_mul_right n b.isLt
  have hlt : b.val * n + s.val < (b.val + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left s.isLt _
  exact hlt.trans_le hmul

private lemma pmf_map_equiv_apply {α β : Type*} (μ : PMF α) (e : α ≃ β) (b : β) :
    μ.map e b = μ (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]

private lemma pmf_map_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    (μ : ∀ i, PMF (α i)) (k : ι) : (PMF.pi μ).map (fun x ↦ x k) = μ k := by
  classical
  ext a; rw [PMF.map_apply]
  have heq : (∑' x : ∀ i, α i, if a = x k then PMF.pi μ x else 0) =
      ∑' p : (∀ i : {i // i = k}, α i.val) × (∀ i : {i // i ≠ k}, α i.val),
        if a = p.1 ⟨k, rfl⟩ then
          PMF.pi (fun i : {i // i = k} ↦ μ i.val) p.1 *
            PMF.pi (fun j : {i // i ≠ k} ↦ μ j.val) p.2
        else 0 := by
    refine (Equiv.tsum_eq (piSubtypeSplitEquiv (fun i ↦ i = k)).symm _).symm.trans
      (tsum_congr fun p ↦ ?_)
    simp only [piSubtypeSplitEquiv_symm_apply_pos (P := fun i ↦ i = k) p rfl]
    split_ifs with ha
    · rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Fintype.prod_subtype_mul_prod_subtype (p := fun i ↦ i = k)]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr (by ext x; simp) fun i _ ↦
          by rw [piSubtypeSplitEquiv_symm_apply_pos (P := fun i ↦ i = k) p i.property])
        (Finset.prod_congr (by ext x; simp) fun j _ ↦
          by rw [piSubtypeSplitEquiv_symm_apply_neg (P := fun i ↦ i = k) p j.property])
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
    · intro u hu; split_ifs with ha
      · exact False.elim (hu (funext fun ⟨i, hi⟩ ↦ by subst hi; exact ha.symm))
      · rfl

private lemma pmf_map_pi_dep {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Finite (α i)] (μ : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi μ).map (fun x i ↦ f i (x i)) = PMF.pi (fun i ↦ (μ i).map (f i)) := by
  classical
  have _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext z; rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  have hprod : ∏ i : ι, (μ i).map (f i) (z i) =
      ∏ i : ι, ∑ a : α i, if z i = f i a then μ i a else 0 :=
    Finset.prod_congr rfl fun i _ ↦ by rw [PMF.map_apply, tsum_fintype]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [PMF.pi_apply]
  by_cases hz : z = fun i ↦ f i (x i)
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have ⟨i₀, hi₀⟩ : ∃ i : ι, z i ≠ f i (x i) := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

private lemma sum_toReal_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (π : α → β) (g : β → ℝ) :
    ∑ x : α, (p x).toReal * g (π x) = ∑ z : β, (p.map π z).toReal * g z := by
  classical
  have hmap : ∀ z : β, (p.map π z).toReal = ∑ x : α, if z = π x then (p x).toReal else 0 :=
    fun z ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      · intro x _; split_ifs <;> [exact p.apply_ne_top x; simp]
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (π x)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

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

private def finSnocEquiv {β : Type*} (k : ℕ) : (Fin k → β) × β ≃ (Fin (k + 1) → β) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last k))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv y := Fin.snoc_init_self y

private lemma tsum_causal_prod_eq_one {α : Type*} :
    ∀ (k : ℕ) (q : ∀ (t : Fin k), (Fin t.val → α) → PMF α),
      (∑' y : Fin k → α,
        ∏ t : Fin k, q t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) = 1
  | 0, _ => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → α)]
    · simp
    · intro y hy; exact False.elim (hy (Subsingleton.elim _ _))
  | k + 1, q => by
    rw [← Equiv.tsum_eq (finSnocEquiv k), tsum_prod']
    have hcoe : ∀ (yInit : Fin k → α) (yLast : α),
        finSnocEquiv k (yInit, yLast) = Fin.snoc (α := fun _ ↦ α) yInit yLast := fun _ _ ↦ rfl
    simp_rw [hcoe]
    have hstep : ∀ yInit : Fin k → α,
        (∑' yLast : α,
          ∏ t : Fin (k + 1),
            q t (fun s : Fin t.val ↦ Fin.snoc (α :=
                fun _ ↦ α) yInit yLast ⟨s.val, s.isLt.trans t.isLt⟩)
              (Fin.snoc (α := fun _ ↦ α) yInit yLast t)) =
          ∏ t : Fin k,
            q t.castSucc (fun s : Fin t.val ↦ yInit ⟨s.val, s.isLt.trans t.isLt⟩) (yInit t) :=
              fun yInit ↦ by
      have hfactor : ∀ yLast : α,
          (∏ t : Fin (k + 1),
            q t (fun s : Fin t.val ↦ Fin.snoc (α :=
                fun _ ↦ α) yInit yLast ⟨s.val, s.isLt.trans t.isLt⟩)
              (Fin.snoc (α := fun _ ↦ α) yInit yLast t)) =
          (∏ t : Fin k,
            q t.castSucc (fun s : Fin t.val ↦ yInit ⟨s.val, s.isLt.trans t.isLt⟩) (yInit t)) *
            q (Fin.last k) yInit yLast := fun yLast ↦ by
        rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ ↦ ?_) ?_
        · have hhist : (fun s : Fin t.castSucc.val ↦
              Fin.snoc (α := fun _ ↦ α) yInit yLast ⟨s.val, s.isLt.trans t.castSucc.isLt⟩) =
              (fun s : Fin t.val ↦ yInit ⟨s.val, s.isLt.trans t.isLt⟩) :=
            funext fun s ↦ by
              have hcs : (⟨s.val, s.isLt.trans t.castSucc.isLt⟩ : Fin (k + 1)) =
                  (⟨s.val, s.isLt.trans t.isLt⟩ : Fin k).castSucc := rfl
              rw [hcs]; exact Fin.snoc_castSucc (α := fun _ ↦ α) yLast yInit _
          rw [hhist, Fin.snoc_castSucc]
        · have hhist : (fun s : Fin (Fin.last k).val ↦
              Fin.snoc (α := fun _ ↦ α) yInit yLast ⟨s.val, s.isLt.trans (Fin.last k).isLt⟩) =
                  yInit :=
            funext fun s ↦ by
              have hcs : (⟨s.val, s.isLt.trans (Fin.last k).isLt⟩ : Fin (k + 1)) = s.castSucc := rfl
              rw [hcs]; exact Fin.snoc_castSucc (α := fun _ ↦ α) yLast yInit s
          rw [hhist, Fin.snoc_last]
      simp_rw [hfactor]; rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    simp_rw [hstep]; exact tsum_causal_prod_eq_one k (fun t ↦ q t.castSucc)

private def embedRelay {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*} [Unique (X (destNode d hd))]
    (x₀ : X (sourceNode d hd)) (xR : ∀ i : relayNodes d, X i.val) : ∀ i : Fin d, X i := fun i ↦
  if h1 : i = sourceNode d hd then h1 ▸ x₀
  else if hR : i ∈ relayNodes d then xR ⟨i, hR⟩
  else (show i = destNode d hd from
    ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸ default

private lemma embedRelay_source {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*}
    [Unique (X (destNode d hd))] (x₀ : X (sourceNode d hd)) (xR : ∀ i : relayNodes d, X i.val) :
    embedRelay hd x₀ xR (sourceNode d hd) = x₀ := by simp [embedRelay]

private lemma embedRelay_relay {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*}
    [Unique (X (destNode d hd))] (x₀ : X (sourceNode d hd)) (xR : ∀ i : relayNodes d, X i.val)
    (i : relayNodes d) : embedRelay hd x₀ xR i.val = xR i := by
  simp [embedRelay, show i.val ≠ sourceNode d hd from
    fun h ↦ sourceNode_notMem_relayNodes d hd (h ▸ i.property), i.property]

private def blockInputEquiv {d n : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*}
    [Unique (X (destNode d hd))] :
    (Fin n → X (sourceNode d hd)) × (∀ i : relayNodes d, Fin n → X i.val) ≃
      (Fin n → ∀ i : Fin d, X i) where
  toFun p s := embedRelay hd (p.1 s) (fun i ↦ p.2 i s)
  invFun x := (fun s ↦ x s (sourceNode d hd), fun i s ↦ x s i.val)
  left_inv p := Prod.ext (funext fun s ↦ by dsimp only; exact embedRelay_source hd _ _)
    (funext fun i ↦ funext fun s ↦ by dsimp only; exact embedRelay_relay hd _ _ i)
  right_inv x := funext fun s ↦ funext fun i ↦ by
    rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hR | rfl
    · exact embedRelay_source hd _ _
    · exact embedRelay_relay hd _ _ ⟨i, hR⟩
    · exact Subsingleton.elim _ _

end PrivateHelpers

/-! ### Single-block and multi-block codebooks and ensemble PMFs -/

section CodebookEnsemble

/-- Single-block compress-forward codebook for blocklength `n`, `M₁` source codewords,
and per-relay compression codebook sizes `L : relayNodes d → ℕ`. -/
@[ext]
structure CFBlockCodebook {d : ℕ} (hd : 3 ≤ d) (X Yhat : Fin d → Type*) (n M₁ : ℕ)
    (L : relayNodes d → ℕ) where
  /-- Source codewords `x₀(m)` for `m : Fin M₁`. -/
  src : Fin M₁ → Fin n → X (sourceNode d hd)
  /-- Relay transmission codewords `xᵢ(kPrev)` for `i : relayNodes d` and `kPrev : Fin (L i)`. -/
  relayX : ∀ i : relayNodes d, Fin (L i) → Fin n → X i.val
  /-- Relay compression codewords `ŷᵢ(kCurr | kPrev)` conditioned on `relayX i kPrev`. -/
  relayYhat : ∀ i : relayNodes d, Fin (L i) → Fin (L i) → Fin n → Yhat i.val

/-- Equivalence decomposing `CFBlockCodebook` into source codewords and per-relay `(xᵢ, ŷᵢ)`
codebook pairs indexed by previous compression indices. -/
def cfBlockCodebookEquiv {d : ℕ} (hd : 3 ≤ d) (X Yhat : Fin d → Type*) (n M₁ : ℕ)
    (L : relayNodes d → ℕ) :
    CFBlockCodebook hd X Yhat n M₁ L ≃
      (Fin M₁ → Fin n → X (sourceNode d hd)) ×
        (∀ i : relayNodes d, Fin (L i) →
          (Fin n → X i.val) × (Fin (L i) → Fin n → Yhat i.val)) where
  toFun C := (C.src, fun i kPrev ↦ (C.relayX i kPrev, C.relayYhat i kPrev))
  invFun p := ⟨p.1, fun i kPrev ↦ (p.2 i kPrev).1, fun i kPrev ↦ (p.2 i kPrev).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `cfBlockCodebookEquiv`. -/
lemma cfBlockCodebookEquiv_apply {d : ℕ} (hd : 3 ≤ d) (X Yhat : Fin d → Type*) (n M₁ : ℕ)
    (L : relayNodes d → ℕ) (C : CFBlockCodebook hd X Yhat n M₁ L) :
    cfBlockCodebookEquiv hd X Yhat n M₁ L C =
      (C.src, fun i kPrev ↦ (C.relayX i kPrev, C.relayYhat i kPrev)) := by rfl

/-- Finite type instance for `CFBlockCodebook` over finite node alphabets. -/
instance {d : ℕ} {hd : 3 ≤ d} {X Yhat : Fin d → Type*} [∀ i, Fintype (X i)]
    [∀ i, Fintype (Yhat i)] {n M₁ : ℕ} {L : relayNodes d → ℕ} :
    Fintype (CFBlockCodebook hd X Yhat n M₁ L) :=
  Fintype.ofEquiv _ (cfBlockCodebookEquiv hd X Yhat n M₁ L).symm

/-- Multi-block compress-forward codebook consisting of `T` independent block codebooks. -/
abbrev CFMultiBlockCodebook {d : ℕ} (hd : 3 ≤ d) (X Yhat : Fin d → Type*)
    (T n M₁ : ℕ) (L : relayNodes d → ℕ) :=
  Fin T → CFBlockCodebook hd X Yhat n M₁ L

section EnsemblePMFs
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- Single-block compress-forward random codebook ensemble PMF generating independent source
codewords from `pX1`, relay transmission codewords from `pX i`, and conditionally independent
compression codewords from `cfYhatGivenX`. -/
def cfBlockCodebookPMF (n M₁ : ℕ) (L : relayNodes d → ℕ) :
    PMF (CFBlockCodebook hd X Yhat n M₁ L) :=
  (channelJointPMF (PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin n ↦ pX1)
    (fun _ ↦ PMF.pi fun i : relayNodes d ↦ PMF.pi fun _ : Fin (L i) ↦
      channelJointPMF (PMF.pi fun _ : Fin n ↦ pX i)
        (fun x ↦ PMF.pi fun _ : Fin (L i) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x))).map
    (cfBlockCodebookEquiv hd X Yhat n M₁ L).symm

/-- Definitional unfolding of `cfBlockCodebookPMF`. -/
lemma cfBlockCodebookPMF_def (n M₁ : ℕ) (L : relayNodes d → ℕ) :
    cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L =
      (channelJointPMF (PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin n ↦ pX1)
        (fun _ ↦ PMF.pi fun i : relayNodes d ↦ PMF.pi fun _ : Fin (L i) ↦
          channelJointPMF (PMF.pi fun _ : Fin n ↦ pX i)
            (fun x ↦ PMF.pi fun _ : Fin (L i) ↦
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x))).map
        (cfBlockCodebookEquiv hd X Yhat n M₁ L).symm := by rfl

/-- Exact product formula for `cfBlockCodebookPMF` evaluated at a codebook `C`. -/
@[simp] theorem cfBlockCodebookPMF_apply (n M₁ : ℕ) (L : relayNodes d → ℕ)
    (C : CFBlockCodebook hd X Yhat n M₁ L) :
    cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L C =
      (∏ m : Fin M₁, PMF.pi (fun _ : Fin n ↦ pX1) (C.src m)) *
        (∏ i : relayNodes d, ∏ kPrev : Fin (L i),
          PMF.pi (fun _ : Fin n ↦ pX i) (C.relayX i kPrev) *
            ∏ kCurr : Fin (L i),
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (C.relayX i kPrev)
                (C.relayYhat i kPrev kCurr)) := by
  rw [cfBlockCodebookPMF_def, pmf_map_equiv_apply]
  simp [cfBlockCodebookEquiv_apply, channelJointPMF_apply, PMF.pi_apply]

/-- Multi-block random codebook ensemble PMF drawing `T` independent single-block codebooks. -/
def cfMultiBlockPMF (T n M₁ : ℕ) (L : relayNodes d → ℕ) :
    PMF (CFMultiBlockCodebook hd X Yhat T n M₁ L) :=
  PMF.pi fun _ : Fin T ↦ cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L

/-- Definitional unfolding of `cfMultiBlockPMF`. -/
lemma cfMultiBlockPMF_def (T n M₁ : ℕ) (L : relayNodes d → ℕ) :
    cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L =
      PMF.pi fun _ : Fin T ↦ cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L := by rfl

/-- Exact product formula for `cfMultiBlockPMF` evaluated at a multi-block codebook `C`. -/
@[simp] theorem cfMultiBlockPMF_apply (T n M₁ : ℕ) (L : relayNodes d → ℕ)
    (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) :
    cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C =
      ∏ b : Fin T, cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L (C b) := by
  rw [cfMultiBlockPMF_def, PMF.pi_apply]

end EnsemblePMFs
end CodebookEnsemble

/-! ### Parameterized per-relay causal compression execution and block trajectory PMF -/

section CausalExecution

/-- Per-block, per-relay compression index selector mapping `(xᵢ, yᵢ, ŷᵢ(· | kPrev))` to the next
compression index in `Fin (L i)`. -/
abbrev CFCompressRule {d : ℕ} (X Y Yhat : Fin d → Type*) (T n : ℕ) (L : relayNodes d → ℕ) :=
  Fin T → ∀ (i : relayNodes d),
    (Fin n → X i.val) → (Fin n → Y i.val) → (Fin (L i) → Fin n → Yhat i.val) → Fin (L i)

section RelayIndices
variable {d T n M₁ : ℕ} {hd : 3 ≤ d} {X Y Yhat : Fin d → Type*} {L : relayNodes d → ℕ}

private def cfRelayPrevIdxAux (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
    (hL : ∀ i : relayNodes d, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (i : relayNodes d) : (k : ℕ) → k ≤ T → (Fin k → Fin n → Y i.val) → Fin (L i)
  | 0, _, _ => ⟨0, hL i⟩
  | k + 1, hk, yPast =>
    let kPrev := cfRelayPrevIdxAux C hL compress i k (Nat.le_of_succ_le hk)
      (fun r : Fin k ↦ yPast r.castSucc)
    compress ⟨k, hk⟩ i ((C ⟨k, hk⟩).relayX i kPrev) (yPast (Fin.last k))
      ((C ⟨k, hk⟩).relayYhat i kPrev)

private lemma cfRelayPrevIdxAux_congr {C₁ C₂ : CFMultiBlockCodebook hd X Yhat T n M₁ L}
    (hL : ∀ i : relayNodes d, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (i : relayNodes d) :
    ∀ (k : ℕ) (hk : k ≤ T) {y₁ y₂ : Fin k → Fin n → Y i.val},
      (∀ b : Fin T, b.val < k → C₁ b = C₂ b) → y₁ = y₂ →
      cfRelayPrevIdxAux C₁ hL compress i k hk y₁ = cfRelayPrevIdxAux C₂ hL compress i k hk y₂
  | 0, _, _, _, _, _ => rfl
  | k + 1, hk, y₁, y₂, hC, hy => by
    subst hy; simp only [cfRelayPrevIdxAux]
    have hprev := cfRelayPrevIdxAux_congr hL compress i k (Nat.le_of_succ_le hk)
      (y₁ := fun r : Fin k ↦ y₁ r.castSucc) (y₂ := fun r : Fin k ↦ y₁ r.castSucc)
      (fun b hb ↦ hC b (Nat.lt_succ_of_lt hb)) rfl
    rw [hprev, hC ⟨k, hk⟩ (Nat.lt_succ_self k)]

variable (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (hL : ∀ i : relayNodes d, 0 < L i)
  (compress : CFCompressRule X Y Yhat T n L)

/-- Strictly causal previous compression index of relay `i` at block `b`, depending only on relay
`i`'s own strictly past block outputs `yPast : Fin b.val → Fin n → Y i.1`. -/
def cfRelayPrevIdx (b : Fin T) (i : relayNodes d) (yPast : Fin b.val → Fin n → Y i.val) :
    Fin (L i) := cfRelayPrevIdxAux C hL compress i b.val b.isLt.le yPast

/-- Previous compression index of relay `i` at block `b` along a full block trajectory `yBlk`. -/
def cfBlockPrevIdx (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) (i : relayNodes d) :
    Fin (L i) :=
  cfRelayPrevIdx C hL compress b i
    (fun r : Fin b.val ↦ fun s : Fin n ↦ yBlk ⟨r.val, r.isLt.trans b.isLt⟩ s i.val)

/-- Definitional unfolding of `cfBlockPrevIdx`. -/
lemma cfBlockPrevIdx_def (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T)
    (i : relayNodes d) : cfBlockPrevIdx C hL compress yBlk b i =
      cfRelayPrevIdx C hL compress b i
        (fun r : Fin b.val ↦ fun s : Fin n ↦ yBlk ⟨r.val, r.isLt.trans b.isLt⟩ s i.val) := by rfl

/-- Current compression index selected by relay `i` at the end of block `b`. -/
def cfBlockCurrIdx (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) (i : relayNodes d) :
    Fin (L i) :=
  let kPrev := cfBlockPrevIdx C hL compress yBlk b i
  compress b i ((C b).relayX i kPrev) (fun s ↦ yBlk b s i.val) ((C b).relayYhat i kPrev)

/-- Definitional unfolding of `cfBlockCurrIdx`. -/
lemma cfBlockCurrIdx_def (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T)
    (i : relayNodes d) : cfBlockCurrIdx C hL compress yBlk b i =
      compress b i ((C b).relayX i (cfBlockPrevIdx C hL compress yBlk b i))
        (fun s ↦ yBlk b s i.val) ((C b).relayYhat i (cfBlockPrevIdx C hL compress yBlk b i)) :=
            by rfl

/-- At block `0`, every relay uses the initial compression index `⟨0, hL i⟩`. -/
@[simp] theorem cfBlockPrevIdx_zero (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (hT : 0 < T)
    (i : relayNodes d) : cfBlockPrevIdx C hL compress yBlk ⟨0, hT⟩ i = ⟨0, hL i⟩ := by rfl

/-- At block `k + 1`, the previous compression index equals the current index at block `k`. -/
@[simp] theorem cfBlockPrevIdx_succ (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) {k : ℕ}
    (hk : k + 1 < T) (i : relayNodes d) :
    cfBlockPrevIdx C hL compress yBlk ⟨k + 1, hk⟩ i =
      cfBlockCurrIdx C hL compress yBlk ⟨k, Nat.lt_of_succ_lt hk⟩ i := by rfl

/-- `cfBlockPrevIdx` at block `b` depends only on `yBlk` at strictly earlier blocks `b' < b`. -/
theorem cfBlockPrevIdx_congr {yBlk₁ yBlk₂ : Fin T → Fin n → ∀ i : Fin d, Y i} {b : Fin T}
    (hy : ∀ b' : Fin T, b' < b → yBlk₁ b' = yBlk₂ b') (i : relayNodes d) :
    cfBlockPrevIdx C hL compress yBlk₁ b i = cfBlockPrevIdx C hL compress yBlk₂ b i := by
  rw [cfBlockPrevIdx_def, cfBlockPrevIdx_def]; congr 1; funext r s
  exact congrFun (congrFun (hy ⟨r.val, r.isLt.trans b.isLt⟩ r.isLt) s) i.val

/-- Selected relay compression codeword symbols at block `b` and time `s`. -/
def cfBlockYhat (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) (s : Fin n)
    (i : relayNodes d) : Yhat i.val :=
  (C b).relayYhat i (cfBlockPrevIdx C hL compress yBlk b i)
    (cfBlockCurrIdx C hL compress yBlk b i) s

/-- Definitional unfolding of `cfBlockYhat`. -/
lemma cfBlockYhat_def (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) (s : Fin n)
    (i : relayNodes d) : cfBlockYhat C hL compress yBlk b s i =
      (C b).relayYhat i (cfBlockPrevIdx C hL compress yBlk b i)
        (cfBlockCurrIdx C hL compress yBlk b i) s := by rfl

end RelayIndices

section BlockInputAndOutcome
variable {d T n M₁ B : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  {L : relayNodes d → ℕ} (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
  (hL : ∀ i : relayNodes d, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
  (hM₁ : 0 < M₁) (m : Fin B → Fin M₁)

private def cfBlockStepInput (b : Fin T) (yHist : Fin b.val → Fin n → ∀ i : Fin d, Y i)
    (s : Fin n) : ∀ i : Fin d, X i :=
  embedRelay hd ((C b).src (if hb : b.val < B then m ⟨b.val, hb⟩ else ⟨0, hM₁⟩) s)
    (fun i : relayNodes d ↦
      (C b).relayX i (cfRelayPrevIdx C hL compress b i (fun r s' ↦ yHist r s' i.val)) s)

/-- Full `d`-node channel input vector at block `b` and within-block time `s` under multi-block
codebook `C`, message tuple `m`, and block trajectory `yBlk`. -/
def cfBlockInput (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) (s : Fin n) :
    ∀ i : Fin d, X i :=
  cfBlockStepInput hd C hL compress hM₁ m b
    (fun r : Fin b.val ↦ yBlk ⟨r.val, r.isLt.trans b.isLt⟩) s

/-- Definitional unfolding of `cfBlockInput` at each node coordinate. -/
lemma cfBlockInput_def (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) (s : Fin n) :
    cfBlockInput hd C hL compress hM₁ m yBlk b s = fun i ↦
      if h1 : i = sourceNode d hd then
        h1 ▸ (C b).src (if hb : b.val < B then m ⟨b.val, hb⟩ else ⟨0, hM₁⟩) s
      else if hR : i ∈ relayNodes d then
        (C b).relayX ⟨i, hR⟩ (cfBlockPrevIdx C hL compress yBlk b ⟨i, hR⟩) s
      else
        (show i = destNode d hd from
          ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸
          default := by rfl

/-- Source coordinate of `cfBlockInput`. -/
@[simp] theorem cfBlockInput_source (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T)
    (s : Fin n) : cfBlockInput hd C hL compress hM₁ m yBlk b s (sourceNode d hd) =
      (C b).src (if hb : b.val < B then m ⟨b.val, hb⟩ else ⟨0, hM₁⟩) s := by
  dsimp only [cfBlockInput, cfBlockStepInput]; exact embedRelay_source hd _ _

/-- Relay coordinate of `cfBlockInput`. -/
@[simp] theorem cfBlockInput_relay (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T)
    (s : Fin n) {i : Fin d} (hi : i ∈ relayNodes d) :
    cfBlockInput hd C hL compress hM₁ m yBlk b s i =
      (C b).relayX ⟨i, hi⟩ (cfBlockPrevIdx C hL compress yBlk b ⟨i, hi⟩) s := by
  dsimp only [cfBlockInput, cfBlockStepInput]; exact embedRelay_relay hd _ _ ⟨i, hi⟩

/-- Destination coordinate of `cfBlockInput`. -/
@[simp] theorem cfBlockInput_dest (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T)
    (s : Fin n) : cfBlockInput hd C hL compress hM₁ m yBlk b s (destNode d hd) = default :=
  Unique.eq_default _

/-- `cfBlockInput` at block `b` depends only on `yBlk` at strictly earlier blocks `b' < b`. -/
theorem cfBlockInput_congr {yBlk₁ yBlk₂ : Fin T → Fin n → ∀ i : Fin d, Y i} {b : Fin T}
    (hy : ∀ b' : Fin T, b' < b → yBlk₁ b' = yBlk₂ b') :
    cfBlockInput hd C hL compress hM₁ m yBlk₁ b = cfBlockInput hd C hL compress hM₁ m yBlk₂ b := by
  funext s i
  rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hR | rfl
  · simp
  · simp [hR, cfBlockPrevIdx_congr C hL compress hy ⟨i, hR⟩]
  · simp

/-- Joint `(X, Y, Yhat)` length-`n` block outcome tuple at block `b`. -/
def cfBlockOutcome (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) :
    Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val) :=
  fun s ↦ (cfBlockInput hd C hL compress hM₁ m yBlk b s, yBlk b s,
    cfBlockYhat C hL compress yBlk b s)

/-- Definitional unfolding of `cfBlockOutcome`. -/
lemma cfBlockOutcome_def (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) :
    cfBlockOutcome hd C hL compress hM₁ m yBlk b =
      fun s ↦ (cfBlockInput hd C hL compress hM₁ m yBlk b s, yBlk b s,
        cfBlockYhat C hL compress yBlk b s) := by rfl

end BlockInputAndOutcome

section BlockTrajectory
variable {d T n M₁ B : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  {L : relayNodes d → ℕ} (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
  (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (hL : ∀ i : relayNodes d, 0 < L i)
  (compress : CFCompressRule X Y Yhat T n L) (hM₁ : 0 < M₁) (m : Fin B → Fin M₁)

private def cfBlockTrajectoryPrefix : (k : ℕ) → k ≤ T → PMF (Fin k → Fin n → ∀ i : Fin d, Y i)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk =>
    (cfBlockTrajectoryPrefix k (Nat.le_of_succ_le hk)).bind fun yHist ↦
      (dmcExtend n W (cfBlockStepInput hd C hL compress hM₁ m ⟨k, hk⟩ yHist)).map (Fin.snoc yHist)

private lemma cfBlockTrajectoryPrefix_apply :
    ∀ (k : ℕ) (hk : k ≤ T) (y : Fin k → Fin n → ∀ i : Fin d, Y i),
      cfBlockTrajectoryPrefix hd W C hL compress hM₁ m k hk y =
        ∏ b : Fin k, dmcExtend n W
          (cfBlockStepInput hd C hL compress hM₁ m ⟨b.val, b.isLt.trans_le hk⟩
            (fun r : Fin b.val ↦ y ⟨r.val, r.isLt.trans b.isLt⟩)) (y b)
  | 0, _, y => by
    classical
    obtain rfl : y = Fin.elim0 := Subsingleton.elim _ _
    simp [cfBlockTrajectoryPrefix]
  | k + 1, hk, y => by
    simp only [cfBlockTrajectoryPrefix]
    rw [bind_map_snoc_apply, cfBlockTrajectoryPrefix_apply k (Nat.le_of_succ_le hk),
      Fin.prod_univ_castSucc]; rfl

/-- Blockwise output trajectory PMF across all `T` blocks of length `n` induced by codebook `C`,
compression rule `compress`, and message tuple `m`. -/
def cfBlockTrajectoryPMF : PMF (Fin T → Fin n → ∀ i : Fin d, Y i) :=
  cfBlockTrajectoryPrefix hd W C hL compress hM₁ m T le_rfl

/-- Exact causal block-product factorization of `cfBlockTrajectoryPMF`. -/
@[simp] theorem cfBlockTrajectoryPMF_apply (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) :
    cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk =
      ∏ b : Fin T, dmcExtend n W (cfBlockInput hd C hL compress hM₁ m yBlk b) (yBlk b) :=
  cfBlockTrajectoryPrefix_apply hd W C hL compress hM₁ m T le_rfl yBlk

end BlockTrajectory
end CausalExecution

/-! ### Strictly causal `RelayNetworkBlockCode` with tail padding and exact error identity -/

section CausalRelayCode

/-- Bijection between flat message indices `Fin (M₁ ^ B)` and `B`-block message tuples
`Fin B → Fin M₁`. -/
def cfMsgEquiv (B M₁ : ℕ) : Fin (M₁ ^ B) ≃ (Fin B → Fin M₁) := finFunctionFinEquiv.symm

/-- Definitional unfolding of `cfMsgEquiv`. -/
lemma cfMsgEquiv_def (B M₁ : ℕ) : cfMsgEquiv B M₁ = finFunctionFinEquiv.symm := by rfl

/-- Extract the first `T` contiguous blocks of length `n` from a length-`N` sequence (`T * n ≤ N`),
discarding any tail padding positions `t ≥ T * n`. -/
def extractBlocks {α : Type*} {T n N : ℕ} (hN : T * n ≤ N) (y : Fin N → α) : Fin T → Fin n → α :=
  fun b s ↦ y ⟨b.val * n + s.val, by
    have hmul : (b.val + 1) * n ≤ T * n := Nat.mul_le_mul_right n b.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact (Nat.add_lt_add_left s.isLt _).trans_le (hmul.trans hN)⟩

/-- Definitional unfolding of `extractBlocks`. -/
lemma extractBlocks_def {α : Type*} {T n N : ℕ} (hN : T * n ≤ N) (y : Fin N → α) :
    extractBlocks hN y = fun b s ↦ y ⟨b.val * n + s.val, by
      have hmul : (b.val + 1) * n ≤ T * n := Nat.mul_le_mul_right n b.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact (Nat.add_lt_add_left s.isLt _).trans_le (hmul.trans hN)⟩ := by rfl

/-- Pointwise evaluation of `extractBlocks`. -/
@[simp] theorem extractBlocks_apply {α : Type*} {T n N : ℕ} (hN : T * n ≤ N)
    (y : Fin N → α) (b : Fin T) (s : Fin n) :
    extractBlocks hN y b s = y ⟨b.val * n + s.val, by
      have hmul : (b.val + 1) * n ≤ T * n := Nat.mul_le_mul_right n b.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact (Nat.add_lt_add_left s.isLt _).trans_le (hmul.trans hN)⟩ := by rfl

/-- Strictly causal `(N, M₁ ^ B)` relay network block code induced by a `T`-block codebook `C`
of blocklength `n` (`T * n ≤ N`), compression selector `compress`, and block-level decoder `dec`,
padding unused tail positions `T * n ≤ t < N` with fixed default symbols from `C`. -/
def cfMultiBlockRelayCode {d T n M₁ B N : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    {L : relayNodes d → ℕ} (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
    (hT : 0 < T) (hn : 0 < n) (hM₁ : 0 < M₁) (hL : ∀ i : relayNodes d, 0 < L i)
    (hN : T * n ≤ N) (compress : CFCompressRule X Y Yhat T n L)
    (dec : (Fin T → Fin n → Y (destNode d hd)) → (Fin B → Fin M₁)) :
    RelayNetworkBlockCode hd X Y N (M₁ ^ B) where
  encSource mIdx t :=
    if ht : t.val < T * n then
      let b : Fin T := ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      let s : Fin n := ⟨t.val % n, Nat.mod_lt t.val hn⟩
      (C b).src (if hb : b.val < B then cfMsgEquiv B M₁ mIdx ⟨b.val, hb⟩ else ⟨0, hM₁⟩) s
    else (C ⟨0, hT⟩).src ⟨0, hM₁⟩ ⟨0, hn⟩
  encRelay i t yHist :=
    if ht : t.val < T * n then
      let b : Fin T := ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      let s : Fin n := ⟨t.val % n, Nat.mod_lt t.val hn⟩
      let yPast : Fin b.val → Fin n → Y i.val := fun r s' ↦
        yHist ⟨r.val * n + s'.val, (blockPos_lt r s').trans_le (Nat.div_mul_le_self t.val n)⟩
      (C b).relayX i (cfRelayPrevIdx C hL compress b i yPast) s
    else (C ⟨0, hT⟩).relayX i ⟨0, hL i⟩ ⟨0, hn⟩
  decoder yDest := (cfMsgEquiv B M₁).symm (dec (extractBlocks hN yDest))

private def splitBlocksTailEquiv {α : Type*} {T n N : ℕ} (hN : T * n ≤ N) :
    (Fin T → Fin n → α) × (Fin (N - T * n) → α) ≃ (Fin N → α) where
  toFun p t :=
    if ht : t.val < T * n then
      have hn : 0 < n := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht
      p.1 ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩ ⟨t.val % n, Nat.mod_lt t.val hn⟩
    else p.2 ⟨t.val - T * n, by omega⟩
  invFun y := (extractBlocks hN y, fun j ↦ y ⟨T * n + j.val, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun b ↦ funext fun s ↦ ?_) (funext fun j ↦ ?_)
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by have := s.isLt; omega
      have hdiv : (b.val * n + s.val) / n = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
      have hmod : (b.val * n + s.val) % n = s.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]
      simp only [extractBlocks_apply, blockPos_lt b s, ↓reduceDIte]
      exact congrArg₂ p.1 (Fin.ext hdiv) (Fin.ext hmod)
    · have hnot : ¬(T * n + j.val < T * n) := by omega
      simp only [hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by simp))
  right_inv y := funext fun t ↦ by
    by_cases ht : t.val < T * n
    · have hn : 0 < n := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht
      simp only [ht, ↓reduceDIte, extractBlocks_apply]
      exact congrArg y (Fin.ext (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod t.val n))
    · simp only [ht, ↓reduceDIte]; exact congrArg y (Fin.ext (by dsimp only; omega))

private lemma extractBlocks_splitBlocksTailEquiv {α : Type*} {T n N : ℕ} (hN : T * n ≤ N)
    (yBlk : Fin T → Fin n → α) (yTail : Fin (N - T * n) → α) :
    extractBlocks hN (splitBlocksTailEquiv hN (yBlk, yTail)) = yBlk :=
  congrArg Prod.fst ((splitBlocksTailEquiv hN).left_inv (yBlk, yTail))

private def blockIndexSplitEquiv {T n N : ℕ} (hN : T * n ≤ N) :
    (Fin T × Fin n) ⊕ Fin (N - T * n) ≃ Fin N :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN)))

section CausalRelayCodeTheorems
variable {d T n M₁ B N : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  {L : relayNodes d → ℕ} (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
  (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (hT : 0 < T) (hn : 0 < n) (hM₁ : 0 < M₁)
  (hL : ∀ i : relayNodes d, 0 < L i) (hN : T * n ≤ N) (compress : CFCompressRule X Y Yhat T n L)
  (dec : (Fin T → Fin n → Y (destNode d hd)) → (Fin B → Fin M₁))

private lemma relayStepInput_cfMultiBlockRelayCode_block (mIdx : Fin (M₁ ^ B))
    (y : Fin N → ∀ i : Fin d, Y i) (b : Fin T) (s : Fin n) (ht : b.val * n + s.val < N) :
    relayStepInput hd (cfMultiBlockRelayCode hd C hT hn hM₁ hL hN compress dec) mIdx
        ⟨b.val * n + s.val, ht⟩ (fun u : Fin (b.val * n + s.val) ↦ y ⟨u.val, u.isLt.trans ht⟩) =
      cfBlockInput hd C hL compress hM₁ (cfMsgEquiv B M₁ mIdx) (extractBlocks hN y) b s := by
  have hlt : b.val * n + s.val < T * n := blockPos_lt b s
  have hdiv : (b.val * n + s.val) / n = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
  have hmod : (b.val * n + s.val) % n = s.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  have hbEq : (⟨(b.val * n + s.val) / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩ : Fin T) = b :=
    Fin.ext hdiv
  have hsEq : (⟨(b.val * n + s.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = s := Fin.ext hmod
  funext i
  rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hR | rfl
  · simp only [relayStepInput_source, cfBlockInput_source, cfMultiBlockRelayCode, hlt, ↓reduceDIte]
    have hgen : ∀ (b' : Fin T) (s' : Fin n), b' = b → s' = s →
        (C b').src (if hb : b'.val < B then cfMsgEquiv B M₁ mIdx ⟨b'.val, hb⟩ else ⟨0, hM₁⟩) s' =
        (C b).src (if hb : b.val < B then cfMsgEquiv B M₁ mIdx ⟨b.val, hb⟩ else ⟨0, hM₁⟩) s := by
      rintro _ _ rfl rfl; rfl
    exact hgen _ _ hbEq hsEq
  · simp only [relayStepInput_relay, cfBlockInput_relay, hR, cfMultiBlockRelayCode, hlt,
      ↓reduceDIte]
    have hgen : ∀ (b' : Fin T) (s' : Fin n) (hbd : b'.val * n ≤ b.val * n + s.val),
        b' = b → s' = s →
        (C b').relayX ⟨i, hR⟩ (cfRelayPrevIdx C hL compress b' ⟨i, hR⟩ fun r s'' ↦
          y ⟨r.val * n + s''.val, ((blockPos_lt r s'').trans_le hbd).trans ht⟩ i) s' =
        (C b).relayX ⟨i, hR⟩ (cfBlockPrevIdx C hL compress (extractBlocks hN y) b ⟨i, hR⟩) s := by
      rintro _ _ _ rfl rfl; rfl
    exact hgen _ _ (Nat.div_mul_le_self (b.val * n + s.val) n) hbEq hsEq
  · simp

/-- Exact trajectory pushforward identity: pushing `relayTrajectoryPMF` of `cfMultiBlockRelayCode`
forward along `extractBlocks hN` eliminates any tail padding `N - T * n` and recovers
`cfBlockTrajectoryPMF`. -/
theorem relayTrajectoryPMF_cfMultiBlockRelayCode_map_extractBlocks (mIdx : Fin (M₁ ^ B)) :
    (relayTrajectoryPMF hd W
      (cfMultiBlockRelayCode hd C hT hn hM₁ hL hN compress dec) mIdx).map (extractBlocks hN) =
      cfBlockTrajectoryPMF hd W C hL compress hM₁ (cfMsgEquiv B M₁ mIdx) := by
  classical
  let code := cfMultiBlockRelayCode hd C hT hn hM₁ hL hN compress dec
  ext yBlk
  change ((relayTrajectoryPMF hd W code mIdx).map (extractBlocks hN)) yBlk =
    cfBlockTrajectoryPMF hd W C hL compress hM₁ (cfMsgEquiv B M₁ mIdx) yBlk
  rw [PMF.map_apply, ← Equiv.tsum_eq (splitBlocksTailEquiv hN)]
  have hpair : ∀ c : (Fin T → Fin n → ∀ i : Fin d, Y i) × (Fin (N - T * n) → ∀ i : Fin d, Y i),
      splitBlocksTailEquiv hN c = splitBlocksTailEquiv hN (c.1, c.2) := fun _ ↦ rfl
  simp_rw [hpair]
  rw [tsum_prod (f := fun (yBlk' : Fin T → Fin n → ∀ i : Fin d, Y i)
      (yTail : Fin (N - T * n) → ∀ i : Fin d, Y i) ↦
      if yBlk = extractBlocks hN (splitBlocksTailEquiv hN (yBlk', yTail)) then
        relayTrajectoryPMF hd W code mIdx (splitBlocksTailEquiv hN (yBlk', yTail))
      else 0)]
  simp_rw [extractBlocks_splitBlocksTailEquiv]
  rw [tsum_eq_single yBlk]
  · simp only [↓reduceIte, cfBlockTrajectoryPMF_apply]
    let qTail : ∀ (j : Fin (N - T * n)),
        (Fin j.val → ∀ i : Fin d, Y i) → PMF (∀ i : Fin d, Y i) := fun j yTailHist ↦
      let t : Fin N := ⟨T * n + j.val, by omega⟩
      W (relayStepInput hd code mIdx t fun u ↦
        if hu : u.val < T * n then
          yBlk ⟨u.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hu⟩ ⟨u.val % n, Nat.mod_lt u.val hn⟩
        else yTailHist ⟨u.val - T * n, by have hu_lt : u.val < T * n + j.val := u.isLt; omega⟩)
    have hfactor : ∀ yTail : Fin (N - T * n) → ∀ i : Fin d, Y i,
        relayTrajectoryPMF hd W code mIdx (splitBlocksTailEquiv hN (yBlk, yTail)) =
          (∏ b : Fin T,
            dmcExtend n W (cfBlockInput hd C hL compress hM₁ (cfMsgEquiv B M₁ mIdx) yBlk b)
              (yBlk b)) *
          (∏ j : Fin (N - T * n),
            qTail j (fun u : Fin j.val ↦ yTail ⟨u.val, u.isLt.trans j.isLt⟩) (yTail j)) :=
                fun yTail ↦ by
      let y := splitBlocksTailEquiv hN (yBlk, yTail)
      rw [relayTrajectoryPMF_apply, ← Equiv.prod_comp (blockIndexSplitEquiv hN),
        Fintype.prod_sum_type, Fintype.prod_prod_type]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun b _ ↦ ?_)
        (Finset.prod_congr rfl fun j _ ↦ ?_)
      · rw [dmcExtend_apply, PMF.pi_apply]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hbn : b.val * n + s.val < N := (blockPos_lt b s).trans_le hN
        have hidx : blockIndexSplitEquiv hN (Sum.inl (b, s)) = ⟨b.val * n + s.val, hbn⟩ := by
          ext
          simp only [blockIndexSplitEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
            finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
          change s.val + n * b.val = b.val * n + s.val
          rw [Nat.add_comm, Nat.mul_comm]
        rw [hidx]
        change W (relayStepInput hd code mIdx ⟨b.val * n + s.val, hbn⟩
            (fun u : Fin (b.val * n + s.val) ↦ y ⟨u.val, u.isLt.trans hbn⟩))
          (y ⟨b.val * n + s.val, hbn⟩) = _
        have hybs : y ⟨b.val * n + s.val, hbn⟩ = yBlk b s := by
          simpa [y] using congrFun (congrFun (extractBlocks_splitBlocksTailEquiv hN yBlk yTail) b) s
        have hstep := relayStepInput_cfMultiBlockRelayCode_block hd C hT hn hM₁ hL hN compress dec
          mIdx y b s hbn
        rw [extractBlocks_splitBlocksTailEquiv] at hstep; rw [hstep, hybs]
      · have hidx : blockIndexSplitEquiv hN (Sum.inr j) = ⟨T * n + j.val, by omega⟩ := by
          ext; simp [blockIndexSplitEquiv]
        rw [hidx]
        change W (relayStepInput hd code mIdx ⟨T * n + j.val, by omega⟩
            (fun u : Fin (T * n + j.val) ↦ y ⟨u.val, by omega⟩))
          (y ⟨T * n + j.val, by omega⟩) = _
        have hyj : y ⟨T * n + j.val, by omega⟩ = yTail j := by
          have hnot : ¬(T * n + j.val < T * n) := by omega
          simp [y, splitBlocksTailEquiv, hnot]
        have hhist : (fun u : Fin (T * n + j.val) ↦ y ⟨u.val, by omega⟩) =
            (fun u : Fin (T * n + j.val) ↦
              if hu : u.val < T * n then
                yBlk ⟨u.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hu⟩ ⟨u.val % n, Nat.mod_lt u.val hn⟩
              else yTail ⟨u.val - T * n, by omega⟩) :=
          funext fun u ↦ by by_cases hu : u.val < T * n <;> simp [y, splitBlocksTailEquiv, hu]
        rw [hyj, hhist]
    simp_rw [hfactor]; rw [ENNReal.tsum_mul_left, tsum_causal_prod_eq_one (N -
      T * n) qTail, mul_one]
  · intro yBlk' hyBlk'; simp [Ne.symm hyBlk']

/-- Per-message decoding error probability of `cfMultiBlockRelayCode` expressed directly via
`cfBlockTrajectoryPMF`, eliminating tail padding `N - T * n`. -/
theorem relayCodeWordError_cfMultiBlockRelayCode [∀ i, Fintype (Y i)] (mIdx : Fin (M₁ ^ B)) :
    relayCodeWordError hd W (cfMultiBlockRelayCode hd C hT hn hM₁ hL hN compress dec) mIdx =
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        if dec (fun b s ↦ yBlk b s (destNode d hd)) ≠ cfMsgEquiv B M₁ mIdx then
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ (cfMsgEquiv B M₁ mIdx) yBlk).toReal
        else 0 := by
  classical
  let code := cfMultiBlockRelayCode hd C hT hn hM₁ hL hN compress dec
  let g : (Fin T → Fin n → ∀ i : Fin d, Y i) → ℝ := fun yBlk ↦
    if dec (fun b s ↦ yBlk b s (destNode d hd)) ≠ cfMsgEquiv B M₁ mIdx then 1 else 0
  have h1 : relayCodeWordError hd W code mIdx =
      ∑ y : Fin N → ∀ i : Fin d, Y i,
        (relayTrajectoryPMF hd W code mIdx y).toReal * g (extractBlocks hN y) := by
    rw [relayCodeWordError_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff : code.decoder (fun t ↦ y t (destNode d hd)) ≠ mIdx ↔
        dec (fun b s ↦ extractBlocks hN y b s (destNode d hd)) ≠ cfMsgEquiv B M₁ mIdx := by
      change (cfMsgEquiv B M₁).symm (dec (extractBlocks hN (fun t ↦ y t (destNode d hd)))) ≠
          mIdx ↔ _
      have heq : extractBlocks hN (fun t ↦ y t (destNode d hd)) =
          fun b s ↦ extractBlocks hN y b s (destNode d hd) := rfl
      rw [heq, not_iff_not, Equiv.symm_apply_eq]
    dsimp only [g]; simp_rw [hiff]; split_ifs <;> simp
  rw [h1, sum_toReal_map, relayTrajectoryPMF_cfMultiBlockRelayCode_map_extractBlocks]
  refine Finset.sum_congr rfl fun yBlk _ ↦ by dsimp only [g]; split_ifs <;> simp

/-- Average block decoding error probability of `cfMultiBlockRelayCode` expressed directly via
`cfBlockTrajectoryPMF`, eliminating tail padding `N - T * n`. -/
theorem relayAvgBlockError_cfMultiBlockRelayCode [∀ i, Fintype (Y i)] :
    relayAvgBlockError hd W (cfMultiBlockRelayCode hd C hT hn hM₁ hL hN compress dec) =
      (∑ m : Fin B → Fin M₁,
        ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
          if dec (fun b s ↦ yBlk b s (destNode d hd)) ≠ m then
            (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal
          else 0) / ((M₁ ^ B : ℕ) : ℝ) := by
  rw [relayAvgBlockError_def]; congr 1
  simp_rw [relayCodeWordError_cfMultiBlockRelayCode]
  exact Equiv.sum_comp (cfMsgEquiv B M₁) fun m ↦
    ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
      if dec (fun b s ↦ yBlk b s (destNode d hd)) ≠ m then
        (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal
      else 0

end CausalRelayCodeTheorems
end CausalRelayCode

/-! ### Single-block marginal invariance theorem -/

section SingleBlockInvariance

private lemma map_cfBlockCodebookPMF_active {d n M₁ : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Yhat i)]
    [Unique (X (destNode d hd))] {L : relayNodes d → ℕ}
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (m₀ : Fin M₁) (kPrev : ∀ i : relayNodes d, Fin (L i)) :
    (cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L).map
      (fun C ↦ (fun s ↦ embedRelay hd (C.src m₀ s) (fun i ↦ C.relayX i (kPrev i) s),
                fun i ↦ C.relayYhat i (kPrev i))) =
      channelJointPMF (PMF.pi fun _ : Fin n ↦ cfInputPMF hd pX1 pX)
        (fun x ↦ PMF.pi fun i : relayNodes d ↦
          PMF.pi fun _ : Fin (L i) ↦
            dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun s ↦ x s i.val)) := by
  classical
  let srcPMF := PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin n ↦ pX1
  let pairPMF (i : relayNodes d) :=
    channelJointPMF (PMF.pi fun _ : Fin n ↦ pX i)
      (fun x ↦ PMF.pi fun _ : Fin (L i) ↦ dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x)
  let relayPMF := PMF.pi fun i : relayNodes d ↦ PMF.pi fun _ : Fin (L i) ↦ pairPMF i
  let πSrc : (Fin M₁ → Fin n → X (sourceNode d hd)) → (Fin n → X (sourceNode d hd)) :=
    fun f ↦ f m₀
  let πRel : (∀ i : relayNodes d, Fin (L i) →
        (Fin n → X i.val) × (Fin (L i) → Fin n → Yhat i.val)) →
      (∀ i : relayNodes d, (Fin n → X i.val) × (Fin (L i) → Fin n → Yhat i.val)) :=
    fun g i ↦ g i (kPrev i)
  let combine : (Fin n → X (sourceNode d hd)) ×
      (∀ i : relayNodes d, (Fin n → X i.val) × (Fin (L i) → Fin n → Yhat i.val)) ≃
      (Fin n → ∀ i : Fin d, X i) × (∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val) :=
    { toFun p := (blockInputEquiv hd (p.1, fun i ↦ (p.2 i).1), fun i ↦ (p.2 i).2)
      invFun q := let bx := (blockInputEquiv hd).symm q.1; (bx.1, fun i ↦ (bx.2 i, q.2 i))
      left_inv p := by
        refine Prod.ext ?_ (funext fun i ↦ Prod.ext ?_ rfl)
        · dsimp only
          exact congrArg Prod.fst ((blockInputEquiv hd).left_inv (p.1, fun i ↦ (p.2 i).1))
        · dsimp only
          exact congrFun (congrArg Prod.snd
            ((blockInputEquiv hd).left_inv (p.1, fun i ↦ (p.2 i).1))) i
      right_inv q := Prod.ext ((blockInputEquiv hd).right_inv q.1) rfl }
  have hsrc : srcPMF.map πSrc = PMF.pi fun _ : Fin n ↦ pX1 := pmf_map_eval_pi _ m₀
  have hrel : relayPMF.map πRel = PMF.pi pairPMF := by
    have h1 : relayPMF.map πRel = PMF.pi fun i ↦
        (PMF.pi fun _ : Fin (L i) ↦ pairPMF i).map (fun g ↦ g (kPrev i)) :=
      pmf_map_pi_dep (fun i ↦ PMF.pi fun _ : Fin (L i) ↦ pairPMF i) (fun i g ↦ g (kPrev i))
    rw [h1]; congr 1; funext i; exact pmf_map_eval_pi _ (kPrev i)
  have hprod : (channelJointPMF srcPMF (fun _ ↦ relayPMF)).map (fun p ↦ (πSrc p.1, πRel p.2)) =
      channelJointPMF (PMF.pi fun _ : Fin n ↦ pX1) (fun _ ↦ PMF.pi pairPMF) := by
    rw [channelJointPMF_def, PMF.map_bind, ← hsrc, ← hrel]
    have hstep : ∀ a, ((relayPMF.map fun b ↦ (a, b)).map fun p ↦ (πSrc p.1, πRel p.2)) =
        (relayPMF.map πRel).map fun b' ↦ (πSrc a, b') := fun a ↦ by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    simp_rw [hstep]; rw [channelJointPMF_def, PMF.bind_map]; rfl
  have hcomp : ((fun C : CFBlockCodebook hd X Yhat n M₁ L ↦
      (fun s ↦ embedRelay hd (C.src m₀ s) (fun i ↦ C.relayX i (kPrev i) s),
       fun i ↦ C.relayYhat i (kPrev i))) ∘ (cfBlockCodebookEquiv hd X Yhat n M₁ L).symm) =
      combine ∘ (fun p ↦ (πSrc p.1, πRel p.2)) := funext fun _ ↦ rfl
  rw [cfBlockCodebookPMF_def, PMF.map_comp, hcomp, ← PMF.map_comp, hprod]
  ext ⟨x, c⟩
  have hcomb : combine.symm (x, c) =
      (fun s ↦ x s (sourceNode d hd), fun i ↦ (fun s ↦ x s i.val, c i)) := rfl
  rw [pmf_map_equiv_apply, hcomb, channelJointPMF_apply, channelJointPMF_apply, PMF.pi_apply,
    PMF.pi_apply, PMF.pi_apply, PMF.pi_apply]
  dsimp only [pairPMF]
  simp_rw [channelJointPMF_apply, PMF.pi_apply, cfInputPMF_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm (t := Finset.univ),
    mul_assoc]

section PrefixJoint
variable {d T n M₁ B : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  {L : relayNodes d → ℕ}
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
  (hL : ∀ i : relayNodes d, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
  (hM₁ : 0 < M₁) (m : Fin B → Fin M₁)

private def cfPrefixPrevIdx (k : ℕ) (hk : k ≤ T)
    (CPre : Fin k → CFBlockCodebook hd X Yhat n M₁ L)
    (yPre : Fin k → Fin n → ∀ i : Fin d, Y i) (i : relayNodes d) : Fin (L i) :=
  cfRelayPrevIdxAux
    (fun b : Fin T ↦ if hb : b.val < k then CPre ⟨b.val, hb⟩ else
      (cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L).support_nonempty.some)
    hL compress i k hk (fun r s ↦ yPre r s i.val)

private def cfPrefixJointPMF : (k : ℕ) → k ≤ T →
    PMF ((Fin k → CFBlockCodebook hd X Yhat n M₁ L) × (Fin k → Fin n → ∀ i : Fin d, Y i))
  | 0, _ => PMF.pure (Fin.elim0, Fin.elim0)
  | k + 1, hk =>
    (cfPrefixJointPMF k (Nat.le_of_succ_le hk)).bind fun p ↦
      let prevIdx := cfPrefixPrevIdx hd pX1 pX pYhat W hL compress k (Nat.le_of_succ_le hk) p.1 p.2
      let m₀ : Fin M₁ := if hkB : k < B then m ⟨k, hkB⟩ else ⟨0, hM₁⟩
      (cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L).bind fun C₀ ↦
        (dmcExtend n W fun s ↦ embedRelay hd (C₀.src m₀ s) (fun i ↦ C₀.relayX i (prevIdx i) s)).map
          fun y₀ ↦ (Fin.snoc p.1 C₀, Fin.snoc p.2 y₀)

private lemma cfPrefixJointPMF_apply :
    ∀ (k : ℕ) (hk : k ≤ T) (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
      (y : Fin k → Fin n → ∀ i : Fin d, Y i),
      cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m k hk
          (fun b : Fin k ↦ C ⟨b.val, b.isLt.trans_le hk⟩, y) =
        (∏ b : Fin k, cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L (C ⟨b.val, b.isLt.trans_le hk⟩)) *
          cfBlockTrajectoryPrefix hd W C hL compress hM₁ m k hk y
  | 0, _, C, y => by
    classical
    obtain rfl : y = Fin.elim0 := Subsingleton.elim _ _
    have hC0 : (fun b : Fin 0 ↦ C ⟨b.val, b.isLt.trans_le (Nat.zero_le T)⟩) = Fin.elim0 :=
      Subsingleton.elim _ _
    simp [cfPrefixJointPMF, cfBlockTrajectoryPrefix, hC0]
  | k + 1, hk, C, y => by
    classical
    let CPre : Fin k → CFBlockCodebook hd X Yhat n M₁ L :=
      fun b ↦ C ⟨b.val, b.isLt.trans_le (Nat.le_of_succ_le hk)⟩
    let Ck : CFBlockCodebook hd X Yhat n M₁ L := C ⟨k, hk⟩
    have hsnocC : (fun b : Fin (k + 1) ↦ C ⟨b.val, b.isLt.trans_le hk⟩) = Fin.snoc CPre Ck :=
      funext fun b ↦ Fin.lastCases (by simp [Ck]) (fun r ↦ by simp [CPre]) b
    simp only [cfPrefixJointPMF, PMF.bind_apply]
    rw [tsum_eq_single (CPre, Fin.init y)]
    · rw [tsum_eq_single Ck]
      · have hprev : ∀ i : relayNodes d,
            cfPrefixPrevIdx hd pX1 pX pYhat W hL compress k (Nat.le_of_succ_le hk) CPre
              (Fin.init y) i =
            cfRelayPrevIdx C hL compress ⟨k, hk⟩ i (fun r s ↦ Fin.init y r s i.val) := fun i ↦
          cfRelayPrevIdxAux_congr hL compress i k (Nat.le_of_succ_le hk)
            (fun b hb ↦ by simp [hb, CPre]) rfl
        have hx0 : (fun s ↦ embedRelay hd
            (Ck.src (if hkB : k < B then m ⟨k, hkB⟩ else ⟨0, hM₁⟩) s)
            (fun i ↦ Ck.relayX i (cfPrefixPrevIdx hd pX1 pX pYhat W hL compress k
              (Nat.le_of_succ_le hk) CPre (Fin.init y) i) s)) =
            cfBlockStepInput hd C hL compress hM₁ m ⟨k, hk⟩ (Fin.init y) := by
          funext s; simp only [cfBlockStepInput, hprev, Ck]
        rw [hx0, PMF.map_apply, tsum_eq_single (y (Fin.last k))]
        · have heq : (fun b : Fin (k + 1) ↦ C ⟨b.val, b.isLt.trans_le hk⟩, y) =
              (Fin.snoc CPre Ck, Fin.snoc (Fin.init y) (y (Fin.last k))) :=
            Prod.ext hsnocC (Fin.snoc_init_self y).symm
          simp only [heq, ↓reduceIte]
          rw [cfPrefixJointPMF_apply k (Nat.le_of_succ_le hk) C (Fin.init y),
            cfBlockTrajectoryPrefix, bind_map_snoc_apply, Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Ck]; exact mul_mul_mul_comm _ _ _ _
        · intro yLast hyLast; simp only [ite_eq_right_iff]; intro h
          have h2 := congr_fun (congrArg Prod.snd h) (Fin.last k)
          simp only [Fin.snoc_last] at h2; exact False.elim (hyLast h2.symm)
      · intro C' hC'; refine mul_eq_zero.mpr (Or.inr ?_); rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun y₀ ↦ ?_; simp only [ite_eq_right_iff]; intro h
        have h1 := congr_fun (congrArg Prod.fst h) (Fin.last k)
        simp only [Fin.snoc_last] at h1; exact False.elim (hC' h1.symm)
    · intro p hp
      refine mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun C' ↦ mul_eq_zero.mpr (Or.inr ?_)))
      rw [PMF.map_apply]; refine tsum_eq_zero_iff.mpr fun y₀ ↦ ?_; simp only [ite_eq_right_iff]
      intro h
      have h1 : CPre = p.1 := by
        simpa [hsnocC, Fin.init_snoc] using congrArg (fun q ↦ Fin.init q.1) h
      have h2 : Fin.init y = p.2 := by
        simpa [Fin.init_snoc] using congrArg (fun q ↦ Fin.init q.2) h
      exact False.elim (hp (Prod.ext h1.symm h2.symm))

private lemma cfPrefixJointPMF_map_init (k : ℕ) (hk : k + 1 ≤ T) :
    (cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m (k + 1) hk).map
      (fun q ↦ (Fin.init q.1, Fin.init q.2)) =
      cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m k (Nat.le_of_succ_le hk) := by
  simp only [cfPrefixJointPMF, PMF.map_bind]
  have hmap_snoc : ∀ (p : (Fin k → CFBlockCodebook hd X Yhat n M₁ L) ×
      (Fin k → Fin n → ∀ i : Fin d, Y i)) (C₀ : CFBlockCodebook hd X Yhat n M₁ L)
      (μ : PMF (Fin n → ∀ i : Fin d, Y i)),
      (μ.map fun y₀ ↦ (Fin.snoc (α := fun _ ↦ CFBlockCodebook hd X Yhat n M₁ L) p.1 C₀,
        Fin.snoc (α := fun _ ↦ Fin n → ∀ i : Fin d, Y i) p.2 y₀)).map
        (fun q ↦ (Fin.init q.1, Fin.init q.2)) = PMF.pure p := fun p C₀ μ ↦ by
    rw [PMF.map_comp]
    have hconst : ((fun q : (Fin (k + 1) → CFBlockCodebook hd X Yhat n M₁ L) ×
        (Fin (k + 1) → Fin n → ∀ i : Fin d, Y i) ↦ (Fin.init q.1, Fin.init q.2)) ∘
        fun y₀ ↦ (Fin.snoc p.1 C₀, Fin.snoc p.2 y₀)) = fun _ ↦ p :=
      funext fun y₀ ↦ by simp [Fin.init_snoc]
    rw [hconst]; exact PMF.map_const μ p
  simp_rw [hmap_snoc, PMF.bind_const, PMF.bind_pure]

private lemma cfPrefixJointPMF_map_trunc_le {k : ℕ} :
    ∀ {r : ℕ} (hkr : k ≤ r) (hrT : r ≤ T),
      (cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m r hrT).map
        (fun q ↦ (fun b : Fin k ↦ q.1 ⟨b.val, b.isLt.trans_le hkr⟩,
                  fun b : Fin k ↦ q.2 ⟨b.val, b.isLt.trans_le hkr⟩)) =
        cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m k (hkr.trans hrT) := by
  intro r hkr
  induction hkr with
  | refl => intro hrT; exact PMF.map_id _
  | @step r hkr ih =>
    intro hrT
    have hcomp : (fun q : (Fin (r + 1) → CFBlockCodebook hd X Yhat n M₁ L) ×
        (Fin (r + 1) → Fin n → ∀ i : Fin d, Y i) ↦
          (fun b : Fin k ↦ q.1 ⟨b.val, b.isLt.trans_le (Nat.le_succ_of_le hkr)⟩,
           fun b : Fin k ↦ q.2 ⟨b.val, b.isLt.trans_le (Nat.le_succ_of_le hkr)⟩)) =
        (fun q : (Fin r → CFBlockCodebook hd X Yhat n M₁ L) ×
          (Fin r → Fin n → ∀ i : Fin d, Y i) ↦
            (fun b : Fin k ↦ q.1 ⟨b.val, b.isLt.trans_le hkr⟩,
             fun b : Fin k ↦ q.2 ⟨b.val, b.isLt.trans_le hkr⟩)) ∘
        (fun q ↦ (Fin.init q.1, Fin.init q.2)) := rfl
    rw [hcomp, ← PMF.map_comp, cfPrefixJointPMF_map_init, ih (Nat.le_of_succ_le hrT)]

private def cfBlockExtract (b₀ : Fin T)
    (q : (Fin (b₀.val + 1) → CFBlockCodebook hd X Yhat n M₁ L) ×
      (Fin (b₀.val + 1) → Fin n → ∀ i : Fin d, Y i)) :
    (Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i)) ×
      (∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val) :=
  let prevIdx := cfPrefixPrevIdx hd pX1 pX pYhat W hL compress b₀.val b₀.isLt.le
    (Fin.init q.1) (Fin.init q.2)
  let m₀ : Fin M₁ := if hb : b₀.val < B then m ⟨b₀.val, hb⟩ else ⟨0, hM₁⟩
  let C₀ := q.1 (Fin.last b₀.val)
  let y₀ := q.2 (Fin.last b₀.val)
  (fun s ↦ (embedRelay hd (C₀.src m₀ s) (fun i ↦ C₀.relayX i (prevIdx i) s), y₀ s),
    fun i ↦ C₀.relayYhat i (prevIdx i))

private lemma cfPrefixJointPMF_map_cfBlockExtract [∀ i, Finite (X i)] [∀ i, Finite (Yhat i)]
    (b₀ : Fin T) :
    (cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m (b₀.val + 1) b₀.isLt).map
      (cfBlockExtract hd pX1 pX pYhat W hL compress hM₁ m b₀) =
      channelJointPMF (PMF.pi fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W)
        (fun xy ↦ PMF.pi fun i : relayNodes d ↦ PMF.pi fun _ : Fin (L i) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun s ↦ (xy s).1 i.val)) := by
  classical
  let singlePMF := channelJointPMF (PMF.pi fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W)
    (fun xy ↦ PMF.pi fun i : relayNodes d ↦ PMF.pi fun _ : Fin (L i) ↦
      dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun s ↦ (xy s).1 i.val))
  simp only [cfPrefixJointPMF, PMF.map_bind]
  have hstep : ∀ p : (Fin b₀.val → CFBlockCodebook hd X Yhat n M₁ L) ×
      (Fin b₀.val → Fin n → ∀ i : Fin d, Y i),
      ((cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L).bind fun C₀ ↦
        ((dmcExtend n W (fun s ↦ embedRelay hd
          (C₀.src (if hb : b₀.val < B then m ⟨b₀.val, hb⟩ else ⟨0, hM₁⟩) s)
          (fun i ↦ C₀.relayX i (cfPrefixPrevIdx hd pX1 pX pYhat W hL compress b₀.val b₀.isLt.le
            p.1 p.2 i) s))).map
          fun y₀ ↦ (Fin.snoc p.1 C₀, Fin.snoc p.2 y₀)).map
          (cfBlockExtract hd pX1 pX pYhat W hL compress hM₁ m b₀)) = singlePMF := fun p ↦ by
    let kPrev := cfPrefixPrevIdx hd pX1 pX pYhat W hL compress b₀.val b₀.isLt.le p.1 p.2
    let m₀ : Fin M₁ := if hb : b₀.val < B then m ⟨b₀.val, hb⟩ else ⟨0, hM₁⟩
    have hinner : ∀ C₀ : CFBlockCodebook hd X Yhat n M₁ L,
        (((dmcExtend n W (fun s ↦ embedRelay hd (C₀.src m₀ s)
            (fun i ↦ C₀.relayX i (kPrev i) s))).map
          fun y₀ ↦ (Fin.snoc p.1 C₀, Fin.snoc p.2 y₀)).map
          (cfBlockExtract hd pX1 pX pYhat W hL compress hM₁ m b₀)) =
        (dmcExtend n W (fun s ↦ embedRelay hd (C₀.src m₀ s)
            (fun i ↦ C₀.relayX i (kPrev i) s))).map
          (fun y₀ ↦ (fun s ↦ (embedRelay hd (C₀.src m₀ s)
              (fun i ↦ C₀.relayX i (kPrev i) s), y₀ s), fun i ↦ C₀.relayYhat i (kPrev i))) :=
      fun C₀ ↦ by
        rw [PMF.map_comp]; congr 1; funext y₀
        dsimp only [Function.comp_apply, cfBlockExtract]
        rw [Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_last]
    change (cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L).bind (fun C₀ ↦
        (((dmcExtend n W (fun s ↦ embedRelay hd (C₀.src m₀ s)
            (fun i ↦ C₀.relayX i (kPrev i) s))).map
          fun y₀ ↦ (Fin.snoc p.1 C₀, Fin.snoc p.2 y₀)).map
          (cfBlockExtract hd pX1 pX pYhat W hL compress hM₁ m b₀))) = singlePMF
    simp_rw [hinner]
    have hbind := (PMF.bind_map (cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L)
      (fun C₀ ↦ (fun s ↦ embedRelay hd (C₀.src m₀ s) (fun i ↦ C₀.relayX i (kPrev i) s),
        fun i ↦ C₀.relayYhat i (kPrev i)))
      (fun xc ↦ (dmcExtend n W xc.1).map fun y₀ ↦ (fun s ↦ (xc.1 s, y₀ s), xc.2))).symm
    change (cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L).bind
      ((fun xc : (Fin n → ∀ i : Fin d, X i) × (∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val) ↦
        (dmcExtend n W xc.1).map fun y₀ ↦ (fun s ↦ (xc.1 s, y₀ s), xc.2)) ∘
        fun C₀ ↦ (fun s ↦ embedRelay hd (C₀.src m₀ s) (fun i ↦ C₀.relayX i (kPrev i) s),
          fun i ↦ C₀.relayYhat i (kPrev i))) = singlePMF
    rw [hbind, map_cfBlockCodebookPMF_active hd pX1 pX pYhat W m₀ kPrev]
    ext ⟨xy, c⟩
    rw [PMF.bind_apply, tsum_eq_single (fun s ↦ (xy s).1, c)]
    · rw [PMF.map_apply, tsum_eq_single (fun s ↦ (xy s).2)]
      · simp only [Prod.mk.eta, ↓reduceIte, singlePMF, channelJointPMF_apply_prod,
          PMF.pi_apply, dmcExtend_apply]
        rw [Finset.prod_mul_distrib]; exact mul_right_comm _ _ _
      · intro y₀ hy₀; simp only [ite_eq_right_iff]; intro h
        exact False.elim (hy₀ (funext fun s ↦
          congrArg Prod.snd (congr_fun (congrArg Prod.fst h) s)).symm)
    · rintro ⟨x', c'⟩ hxc; refine mul_eq_zero.mpr (Or.inr ?_); rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun y₀ ↦ ?_; simp only [ite_eq_right_iff]; intro h
      exact False.elim (hxc (Prod.ext
        (funext fun s ↦ congrArg Prod.fst (congr_fun (congrArg Prod.fst h) s)).symm
        (congrArg Prod.snd h).symm))
  simp_rw [hstep, PMF.bind_const]; rfl

end PrefixJoint

/-- **Single-block marginal invariance**: for any block `b₀ : Fin T`, any message tuple `m`, and
any real-valued observable `f` of block `b₀`'s joint `(X, Y, Yhat)` block outcome, the expectation
under the full multi-block ensemble and causal relay trajectory equals the single-block i.i.d.
expectation under `channelJointPMF (cfInputPMF hd pX1 pX) W` and independent per-relay compression
codebooks drawn from `cfYhatGivenX`. -/
theorem cfEnsemble_block_expectation_eq_singleBlock {d T n M₁ B : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))] {L : relayNodes d → ℕ}
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (hL : ∀ i : relayNodes d, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (b₀ : Fin T)
    (f : (Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val)) → ℝ) :
    ∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal *
            f (cfBlockOutcome hd C hL compress hM₁ m yBlk b₀) =
    ∑ xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i),
      ∑ c : ∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val,
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) xy).toReal *
          (PMF.pi (fun i : relayNodes d ↦
            PMF.pi fun _ : Fin (L i) ↦
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun s ↦ (xy s).1 i.val)) c).toReal *
          f (fun s ↦ ((xy s).1, (xy s).2, fun i ↦
            c i (compress b₀ i (fun s' ↦ (xy s').1 i.val) (fun s' ↦ (xy s').2 i.val)
                (c i)) s)) := by
  classical
  let ψ : (Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i)) ×
      (∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val) →
      Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val) :=
    fun q s ↦ ((q.1 s).1, (q.1 s).2, fun i ↦
      q.2 i (compress b₀ i (fun s' ↦ (q.1 s').1 i.val) (fun s' ↦ (q.1 s').2 i.val) (q.2 i)) s)
  let trunc : (CFMultiBlockCodebook hd X Yhat T n M₁ L) × (Fin T → Fin n → ∀ i : Fin d, Y i) →
      (Fin (b₀.val + 1) → CFBlockCodebook hd X Yhat n M₁ L) ×
      (Fin (b₀.val + 1) → Fin n → ∀ i : Fin d, Y i) := fun q ↦
    (fun b : Fin (b₀.val + 1) ↦ q.1 ⟨b.val, b.isLt.trans_le b₀.isLt⟩,
     fun b : Fin (b₀.val + 1) ↦ q.2 ⟨b.val, b.isLt.trans_le b₀.isLt⟩)
  let φ := cfBlockExtract hd pX1 pX pYhat W hL compress hM₁ m b₀
  have hfull : ∀ q : CFMultiBlockCodebook hd X Yhat T n M₁ L × (Fin T → Fin n → ∀ i : Fin d, Y i),
      cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m T le_rfl q =
        cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L q.1 *
          cfBlockTrajectoryPMF hd W q.1 hL compress hM₁ m q.2 := fun ⟨C, yBlk⟩ ↦ by
    simpa [cfMultiBlockPMF_apply, cfBlockTrajectoryPMF] using
      cfPrefixJointPMF_apply hd pX1 pX pYhat W hL compress hM₁ m T le_rfl C yBlk
  have hmapFull : (cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m T le_rfl).map (φ ∘ trunc) =
      channelJointPMF (PMF.pi fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W)
        (fun xy ↦ PMF.pi fun i : relayNodes d ↦ PMF.pi fun _ : Fin (L i) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun s ↦ (xy s).1 i.val)) := by
    rw [← PMF.map_comp, cfPrefixJointPMF_map_trunc_le hd pX1 pX pYhat W hL compress hM₁ m
      b₀.isLt le_rfl, cfPrefixJointPMF_map_cfBlockExtract]
  have hout : ∀ C yBlk, cfBlockOutcome hd C hL compress hM₁ m yBlk b₀ = ψ (φ (trunc (C, yBlk))) :=
    fun C yBlk ↦ by
      have hkPrev : ∀ i : relayNodes d,
          cfPrefixPrevIdx hd pX1 pX pYhat W hL compress b₀.val b₀.isLt.le
            (Fin.init (trunc (C, yBlk)).1) (Fin.init (trunc (C, yBlk)).2) i =
          cfBlockPrevIdx C hL compress yBlk b₀ i := fun i ↦
        cfRelayPrevIdxAux_congr hL compress i b₀.val b₀.isLt.le
          (fun b hb ↦ by simp [trunc, Fin.init, hb]) rfl
      have hlastC : (trunc (C, yBlk)).1 (Fin.last b₀.val) = C b₀ := rfl
      have hφ : φ (trunc (C, yBlk)) =
          (fun s ↦ (cfBlockInput hd C hL compress hM₁ m yBlk b₀ s, yBlk b₀ s),
            fun i ↦ (C b₀).relayYhat i (cfBlockPrevIdx C hL compress yBlk b₀ i)) :=
        Prod.ext (funext fun s ↦ Prod.ext (by simp only [φ, cfBlockExtract, hlastC, hkPrev]; rfl)
            rfl)
          (funext fun i ↦ by simp only [φ, cfBlockExtract, hlastC, hkPrev])
      rw [hφ]; funext s; refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
      simp only [cfBlockOutcome_def, cfBlockYhat_def, cfBlockCurrIdx_def, ψ]
      have hrel : (fun s' : Fin n ↦ cfBlockInput hd C hL compress hM₁ m yBlk b₀ s' i.val) =
          (C b₀).relayX i (cfBlockPrevIdx C hL compress yBlk b₀ i) :=
        funext fun s' ↦ cfBlockInput_relay hd C hL compress hM₁ m yBlk b₀ s' i.property
      rw [hrel]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hlhs : ∑ q : CFMultiBlockCodebook hd X Yhat T n M₁ L × (Fin T → Fin n → ∀ i : Fin d, Y i),
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L q.1).toReal *
          (cfBlockTrajectoryPMF hd W q.1 hL compress hM₁ m q.2).toReal *
          f (cfBlockOutcome hd q.1 hL compress hM₁ m q.2 b₀) =
      ∑ q : CFMultiBlockCodebook hd X Yhat T n M₁ L × (Fin T → Fin n → ∀ i : Fin d, Y i),
        (cfPrefixJointPMF hd pX1 pX pYhat W hL compress hM₁ m T le_rfl q).toReal *
          f (ψ ((φ ∘ trunc) q)) :=
    Finset.sum_congr rfl fun q _ ↦ by rw [hfull q, ENNReal.toReal_mul, hout q.1 q.2]; rfl
  rw [hlhs, sum_toReal_map _ (φ ∘ trunc) (fun z ↦ f (ψ z)), hmapFull]
  refine Finset.sum_congr rfl fun q _ ↦ by simp only [channelJointPMF_apply_prod,
    ENNReal.toReal_mul, ψ]

end SingleBlockInvariance

/-! ### Deterministic code existence via ensemble averaging -/

section DeterministicExistence

/-- **Finite-ensemble deterministic code existence**: if the `μ`-average of
`relayAvgBlockError hd W (code a)` over a finite random ensemble `μ : PMF α` is at most `ε`, then
there exists a deterministic member `a : α` with `relayAvgBlockError hd W (code a) ≤ ε`. -/
theorem exists_relayBlockCode_avgError_le_of_ensemble {d : ℕ} (hd : 3 ≤ d)
    {X Y : Fin d → Type*} [∀ i, Fintype (Y i)] [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {α : Type*} [Fintype α] (μ : PMF α) {N M : ℕ}
    (code : α → RelayNetworkBlockCode hd X Y N M) {ε : ℝ}
    (havg : ∑ a : α, (μ a).toReal * relayAvgBlockError hd W (code a) ≤ ε) :
    ∃ a : α, relayAvgBlockError hd W (code a) ≤ ε := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hpos : 0 < (μ a₀).toReal := ENNReal.toReal_pos ha₀ (μ.apply_ne_top a₀)
  have hlt : ε < ∑ a : α, (μ a).toReal * relayAvgBlockError hd W (code a) := by
    calc ε = (∑ a : α, (μ a).toReal) * ε := by rw [μ.sum_toReal_eq_one, one_mul]
      _ = ∑ a : α, (μ a).toReal * ε := Finset.sum_mul _ _ _
      _ < ∑ a : α, (μ a).toReal * relayAvgBlockError hd W (code a) :=
        Finset.sum_lt_sum
          (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
          ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) hpos⟩
  linarith

end DeterministicExistence

end PaperLib.InformationTheory
end
