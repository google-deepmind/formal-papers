module

public import PaperLib.InformationTheory.ChannelCapacity.Relay.RelayMarkovCovering
public import PaperLib.InformationTheory.ChannelCapacity.Relay.CompressForwardEnsemble

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Leave-One-Out Ensemble Coupling and Conditional Stage Independence for Compress-Forward

Paper-independent ensemble-factoring theorems for multi-block compress-forward over $d$-node
discrete memoryless relay networks ($3 \le d$), proved under standard Lean axioms:

1. **Real and leave-$k'_S$-out compression rules**: `cfRealCompressRule`, `cfSkipCompressRule`,
   and the single-block atypicality bridge `cfEnsemble_block_notTypical_eq_singleBlock`.
2. **Wave-stage indexing and candidate/conditioning tuples**:
   `prefixParts_subset_relay`, `activeSet_subset_relay`,
   `condSet_subset_relay`, `waveStageBlock`, `cfWaveActiveTuple`, and
   `cfWaveCondTuple`.
3. **Wave-$w$ leave-$k'_S$-out coupling and conditional stage independence**:
   `cfBlock_real_eq_skip_of_ne` and `cfEnsemble_wave_leaveOneOut_le`.
4. **Phase-2 unused-source-codeword independence**: `cfSrcKnownTuple`,
   `cfEnsemble_wrongSource_eq`, and `cfEnsemble_wrongSource_le`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Private PMF and product-factoring helpers -/

section PrivatePMFHelpers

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
          PMF.pi (fun i : {i // i = k} ↦ μ i.val) p.1 * PMF.pi (fun j : {i // i ≠ k} ↦ μ j.val) p.2
        else 0 := by
    refine (Equiv.tsum_eq (piSubtypeSplitEquiv (fun i ↦ i = k)).symm _).symm.trans
      (tsum_congr fun p ↦ ?_)
    simp only [piSubtypeSplitEquiv_symm_apply_pos (P := fun i ↦ i = k) p rfl]
    split_ifs with ha
    · rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Fintype.prod_subtype_mul_prod_subtype (p := fun i ↦ i = k)]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr (by ext x; simp) fun i _ ↦
          by rw [piSubtypeSplitEquiv_symm_apply_pos (P := fun i ↦ i = k) p i.property])
        (Finset.prod_congr (by ext x; simp) fun j _ ↦
          by rw [piSubtypeSplitEquiv_symm_apply_neg (P := fun i ↦ i = k) p j.property])
    · rfl
  rw [heq, tsum_prod (f := fun u v ↦ if a = u ⟨k, rfl⟩ then
      PMF.pi (fun i : {i // i = k} ↦ μ i.val) u * PMF.pi (fun j : {i // i ≠ k} ↦ μ j.val) v else 0)]
  trans ∑' u : ∀ i : {i // i = k}, α i.val,
      if a = u ⟨k, rfl⟩ then PMF.pi (fun i : {i // i = k} ↦ μ i.val) u else 0
  · exact tsum_congr fun u ↦ by split_ifs <;> [rw [ENNReal.tsum_mul_left, PMF.tsum_coe,
    mul_one]; simp]
  · let u₀ : ∀ i : {i // i = k}, α i.val := fun i ↦ i.property.symm ▸ a
    rw [tsum_eq_single u₀]
    · simp only [u₀, ↓reduceIte, PMF.pi_apply]
      rw [Finset.prod_eq_single_of_mem ⟨k, rfl⟩ (Finset.mem_univ _)]
      intro ⟨_, hj⟩ _ hne; subst hj; exact False.elim (hne rfl)
    · intro u hu; split_ifs with ha
      · exact False.elim (hu (funext fun ⟨_, hi⟩ ↦ by subst hi; exact ha.symm))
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

private lemma sum_toReal_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  have hterm : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma channelJointPMF_map_prod {α₁ α₂ β₁ β₂ : Type*}
    (p : PMF α₁) (q : PMF α₂) (f : α₁ → β₁) (g : α₂ → β₂) :
    (channelJointPMF p (fun _ ↦ q)).map (fun z ↦ (f z.1, g z.2)) =
      channelJointPMF (p.map f) (fun _ ↦ q.map g) := by
  rw [channelJointPMF_def, PMF.map_bind, channelJointPMF_def, PMF.bind_map]
  refine congrArg (PMF.bind p) (funext fun a ↦ ?_)
  dsimp only [Function.comp_apply]; rw [PMF.map_comp, PMF.map_comp]; rfl

private lemma pmf_pi_sum_toReal_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ) :
    ∑ f : ∀ i, α i, (PMF.pi μ f).toReal * (∏ i : ι, g i (f i)) =
      ∏ i : ι, ∑ x : α i, (μ i x).toReal * g i x := by
  have hfactor : ∀ f : ∀ i, α i,
      (PMF.pi μ f).toReal * (∏ i : ι, g i (f i)) = ∏ i : ι, (μ i (f i)).toReal * g i (f i) :=
    fun f ↦ by rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]; exact (Fintype.prod_sum (fun i x ↦ (μ i x).toReal * g i x)).symm

private lemma prod_univ_split_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [CommMonoid M] (k₀ : ι) (f : ι → M) :
    (∏ k : ι, f k) = (∏ k : {k : ι // k ≠ k₀}, f k.val) * f k₀ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun k : ι ↦ k ≠ k₀)]; congr 1
  rw [Finset.prod_eq_single_of_mem ⟨k₀, by simp⟩ (Finset.mem_univ _)]
  intro ⟨_, hj⟩ _ hne; exact False.elim (hne (Subtype.ext (by simpa using hj)))

private lemma prod_subtype_ite {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    {M : Type*} [CommMonoid M] (f : {i : ι // p i} → M) :
    (∏ i : ι, if h : p i then f ⟨i, h⟩ else 1) = ∏ i : {i : ι // p i}, f i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := p)]
  have h1 : (∏ i : {i : ι // p i}, if h : p i.val then f ⟨i.val, h⟩ else 1) =
      ∏ i : {i : ι // p i}, f i := Finset.prod_congr rfl fun i _ ↦ by simp [i.property]
  have h2 : (∏ i : {i : ι // ¬p i}, if h : p i.val then f ⟨i.val, h⟩ else 1) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [i.property]
  rw [h1, h2, mul_one]

private lemma cfEnsemble_total_prob_eq_one {d T n M₁ B : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))] {L : relayNodes d → ℕ}
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (hL : ∀ i, 0 < L i) (compress : CFCompressRule X Y Yhat T n L) (hM₁ : 0 < M₁)
    (m : Fin B → Fin M₁) :
    (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal) = 1 := by
  simp_rw [← Finset.mul_sum,
    fun C ↦ (cfBlockTrajectoryPMF hd W C hL compress hM₁ m).sum_toReal_eq_one, mul_one]
  exact (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L).sum_toReal_eq_one

private lemma cfBlockIdx_eq_of_step {d T n M₁ : ℕ} {hd : 3 ≤ d} {X Y Yhat : Fin d → Type*}
    {L : relayNodes d → ℕ} {C₁ C₂ : CFMultiBlockCodebook hd X Yhat T n M₁ L}
    (hL : ∀ i, 0 < L i) {c₁ c₂ : CFCompressRule X Y Yhat T n L}
    (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i)
    (hstep : ∀ (b : Fin T) (i : relayNodes d),
      cfBlockPrevIdx C₁ hL c₁ yBlk b i = cfBlockPrevIdx C₂ hL c₂ yBlk b i →
      cfBlockCurrIdx C₁ hL c₁ yBlk b i = cfBlockCurrIdx C₂ hL c₂ yBlk b i) :
    (∀ b i, cfBlockPrevIdx C₁ hL c₁ yBlk b i = cfBlockPrevIdx C₂ hL c₂ yBlk b i) ∧
    (∀ b i, cfBlockCurrIdx C₁ hL c₁ yBlk b i = cfBlockCurrIdx C₂ hL c₂ yBlk b i) := by
  have hind : ∀ (k : ℕ) (hk : k < T) (i : relayNodes d),
      cfBlockPrevIdx C₁ hL c₁ yBlk ⟨k, hk⟩ i = cfBlockPrevIdx C₂ hL c₂ yBlk ⟨k, hk⟩ i ∧
      cfBlockCurrIdx C₁ hL c₁ yBlk ⟨k, hk⟩ i = cfBlockCurrIdx C₂ hL c₂ yBlk ⟨k, hk⟩ i := by
    intro k; induction k with
    | zero =>
      intro hk i
      have hp : cfBlockPrevIdx C₁ hL c₁ yBlk ⟨0, hk⟩ i = cfBlockPrevIdx C₂ hL c₂ yBlk ⟨0, hk⟩ i :=
        by rw [cfBlockPrevIdx_zero, cfBlockPrevIdx_zero]
      exact ⟨hp, hstep ⟨0, hk⟩ i hp⟩
    | succ k ih =>
      intro hk i
      have hp : cfBlockPrevIdx C₁ hL c₁ yBlk ⟨k + 1, hk⟩ i =
          cfBlockPrevIdx C₂ hL c₂ yBlk ⟨k + 1, hk⟩ i := by
        rw [cfBlockPrevIdx_succ, cfBlockPrevIdx_succ]; exact (ih (Nat.lt_of_succ_lt hk) i).2
      exact ⟨hp, hstep ⟨k + 1, hk⟩ i hp⟩
  exact ⟨fun b i ↦ (hind b.val b.isLt i).1, fun b i ↦ (hind b.val b.isLt i).2⟩

end PrivatePMFHelpers

/-! ### 1. Real and leave-$k'_S$-out compression rules -/

section CompressionRules

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- Multi-block real compress-forward compression rule applying `cfRelayCompressIdx` uniformly
across all blocks and relays. -/
def cfRealCompressRule {T n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i) (δcov : ℝ) :
    CFCompressRule X Y Yhat T n L :=
  fun _b i x y c ↦ cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov x y c

/-- Definitional unfolding of `cfRealCompressRule`. -/
lemma cfRealCompressRule_def {T n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i) (δcov : ℝ) :
    cfRealCompressRule hd pX1 pX pYhat W (T := T) (n := n) hL δcov =
      fun _b i x y c ↦ cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov x y c := by rfl

/-- Pointwise evaluation of `cfRealCompressRule`. -/
@[simp] theorem cfRealCompressRule_apply {T n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i)
    (δcov : ℝ) (b : Fin T) (i : relayNodes d) (x : Fin n → X i.val) (y : Fin n → Y i.val)
    (c : Fin (L i) → Fin n → Yhat i.val) :
    cfRealCompressRule hd pX1 pX pYhat W hL δcov b i x y c =
      cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov x y c := by rfl

/-- Leave-$k'_S$-out compress-forward compression rule at wave `w`: skips candidate index `k' i`
at block `b` and relay `i` whenever `i.1 ∈ S` and `b.val + (stageOf P i).val = w`, and otherwise
applies `cfRelayCompressIdx`. -/
def cfSkipCompressRule {T n : ℕ} {L : relayNodes d → ℕ} (P : OrderedRelayPartition d) (w : ℕ)
    (S : Finset (Fin d)) (k' : ∀ i : relayNodes d, Fin (L i)) (hL2 : ∀ i, 2 ≤ L i) (δcov : ℝ) :
    CFCompressRule X Y Yhat T n L :=
  fun b i x y c ↦
    if i.val ∈ S ∧ b.val + (stageOf P i).val = w then
      cfRelayCompressIdxSkip hd pX1 pX pYhat W i (hL2 i) (k' i) δcov x y c
    else cfRelayCompressIdx hd pX1 pX pYhat W i (by have := hL2 i; omega) δcov x y c

/-- Definitional unfolding of `cfSkipCompressRule`. -/
lemma cfSkipCompressRule_def {T n : ℕ} {L : relayNodes d → ℕ} (P : OrderedRelayPartition d) (w : ℕ)
    (S : Finset (Fin d)) (k' : ∀ i : relayNodes d, Fin (L i)) (hL2 : ∀ i, 2 ≤ L i) (δcov : ℝ) :
    cfSkipCompressRule hd pX1 pX pYhat W (T := T) (n := n) P w S k' hL2 δcov =
      fun b i x y c ↦
        if i.val ∈ S ∧ b.val + (stageOf P i).val = w then
          cfRelayCompressIdxSkip hd pX1 pX pYhat W i (hL2 i) (k' i) δcov x y c
        else cfRelayCompressIdx hd pX1 pX pYhat W i (by have := hL2 i; omega) δcov x y c := by rfl

/-- Pointwise evaluation of `cfSkipCompressRule`. -/
@[simp] theorem cfSkipCompressRule_apply {T n : ℕ} {L : relayNodes d → ℕ}
    (P : OrderedRelayPartition d) (w : ℕ) (S : Finset (Fin d)) (k' : ∀ i : relayNodes d, Fin (L i))
    (hL2 : ∀ i, 2 ≤ L i) (δcov : ℝ) (b : Fin T) (i : relayNodes d)
    (x : Fin n → X i.val) (y : Fin n → Y i.val) (c : Fin (L i) → Fin n → Yhat i.val) :
    cfSkipCompressRule hd pX1 pX pYhat W P w S k' hL2 δcov b i x y c =
      if i.val ∈ S ∧ b.val + (stageOf P i).val = w then
        cfRelayCompressIdxSkip hd pX1 pX pYhat W i (hL2 i) (k' i) δcov x y c
      else cfRelayCompressIdx hd pX1 pX pYhat W i (by have := hL2 i; omega) δcov x y c := by rfl

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

/-- Under `cfRealCompressRule`, the multi-block ensemble probability that block `b₀`'s joint outcome
fails to be `δout`-strongly typical equals `cfSingleBlockNotTypicalProb`. -/
theorem cfEnsemble_block_notTypical_eq_singleBlock {T n M₁ B : ℕ} {L : relayNodes d → ℕ}
    (hL : ∀ i, 0 < L i) (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (b₀ : Fin T) (δcov δout : ℝ)
    [DecidablePred (· ∈ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout)] :
    (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        if cfBlockOutcome hd C hL (cfRealCompressRule hd pX1 pX pYhat W hL δcov) hM₁ m yBlk b₀ ∉
            strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then
          (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
            (cfBlockTrajectoryPMF hd W C hL (cfRealCompressRule hd pX1 pX pYhat W hL δcov)
              hM₁ m yBlk).toReal
        else 0) =
      cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) hL δcov δout := by
  let real : CFCompressRule X Y Yhat T n L := cfRealCompressRule hd pX1 pX pYhat W hL δcov
  let f : (Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val)) → ℝ :=
    fun ω ↦ if ω ∉ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then 1 else 0
  have hlhs : (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        if cfBlockOutcome hd C hL real hM₁ m yBlk b₀ ∉
            strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then
          (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
            (cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk).toReal else 0) =
      ∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
        ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
          (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
            (cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk).toReal *
            f (cfBlockOutcome hd C hL real hM₁ m yBlk b₀) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [f]; split_ifs <;> ring
  rw [hlhs, cfEnsemble_block_expectation_eq_singleBlock, cfSingleBlockNotTypicalProb_def]
  have hrhs : (∑ ω : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
        (∀ i : relayNodes d, Yhat i.val),
      if ω ∉ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then
        (cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov ω).toReal else 0) =
      ∑ ω : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val),
        (cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov ω).toReal * f ω :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [f]; split_ifs <;> ring
  rw [hrhs, cfSingleBlockOutcomePMF_def, sum_toReal_bind_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← sum_toReal_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]; rfl

end CompressionRules

/-! ### 2. Stage block index and active/conditioning stage tuples -/

section WaveTuples

/-- Every prefix union `P.prefixParts l` is contained in `relayNodes d`. -/
theorem prefixParts_subset_relay {d : ℕ} (P : OrderedRelayPartition d)
    (l : ℤ) : P.prefixParts l ⊆ relayNodes d := fun _ hx ↦ by
  rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion] at hx
  rcases hx with ⟨q, _, hxq⟩; exact P.partSet_subset_relay q hxq

/-- Every active stage subset `P.activeSet S l` is contained in `relayNodes d`. -/
theorem activeSet_subset_relay {d : ℕ} (P : OrderedRelayPartition d)
    (S : Finset (Fin d)) (l : ℤ) : P.activeSet S l ⊆ relayNodes d := fun _ hx ↦ by
  rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter] at hx
  exact P.partSet_subset_relay l hx.2

/-- Every conditioning stage subset `P.condSet S l` is contained in `relayNodes d`. -/
theorem condSet_subset_relay {d : ℕ} (P : OrderedRelayPartition d)
    (S : Finset (Fin d)) (l : ℤ) : P.condSet S l ⊆ relayNodes d :=
  Finset.Subset.trans (by rw [OrderedRelayPartition.condSet_def]; exact Finset.sdiff_subset)
    (prefixParts_subset_relay P l)

/-- Block index `w + 1 - l.toNat` in `Fin T` corresponding to stage `l` (`0 ≤ l ≤ w + 1`) of
wave `w` (`w + 1 < T`). -/
def waveStageBlock {T : ℕ} (w : ℕ) (hw : w + 1 < T) (l : ℤ) (hl0 : 0 ≤ l)
    (hlw : l ≤ (w : ℤ) + 1) : Fin T :=
  ⟨w + 1 - l.toNat, by have _ := hl0; have _ := hlw; omega⟩

/-- Value of `waveStageBlock`. -/
@[simp] theorem waveStageBlock_val {T : ℕ} (w : ℕ) (hw : w + 1 < T) (l : ℤ) (hl0 : 0 ≤ l)
    (hlw : l ≤ (w : ℤ) + 1) : (waveStageBlock w hw l hl0 hlw).val = w + 1 - l.toNat := by rfl

section StageTupleDefs
variable {d T n M₁ : ℕ} {hd : 3 ≤ d} {X Y Yhat : Fin d → Type*} {L : relayNodes d → ℕ}
  (P : OrderedRelayPartition d) (S : Finset (Fin d)) (l : ℤ)
  (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (hL : ∀ i, 0 < L i)
  (compress : CFCompressRule X Y Yhat T n L) (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i)

/-- Candidate active-stage tuple at stage `l` and block `b` using candidate indices `k'` for
`X_{A_l}` and `\hat{Y}_{A_{l-1}}`. -/
def cfWaveActiveTuple (k' : ∀ i : relayNodes d, Fin (L i)) (b : Fin T) :
    Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val) :=
  fun t ↦
    (fun i ↦ (C b).relayX ⟨i.val, activeSet_subset_relay P S l i.property⟩
        (k' ⟨i.val, activeSet_subset_relay P S l i.property⟩) t,
     fun i ↦ (C b).relayYhat i.val (cfBlockPrevIdx C hL compress yBlk b i.val) (k' i.val) t)

/-- Definitional unfolding of `cfWaveActiveTuple`. -/
lemma cfWaveActiveTuple_def (k' : ∀ i : relayNodes d, Fin (L i)) (b : Fin T) :
    cfWaveActiveTuple P S l C hL compress yBlk k' b =
      fun t ↦
        (fun i : ↥(P.activeSet S l) ↦ (C b).relayX ⟨i.val, activeSet_subset_relay P S l i.property⟩
            (k' ⟨i.val, activeSet_subset_relay P S l i.property⟩) t,
         fun i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)} ↦
          (C b).relayYhat i.val (cfBlockPrevIdx C hL compress yBlk b i.val) (k' i.val) t) := by rfl

/-- Known conditioning-stage tuple at stage `l` and block `b` containing true relay inputs on
`P.condSet S l`, true relay compression codewords on `P.condSet S (l - 1)`, and the destination
output `yBlk b · (destNode d hd)`. -/
def cfWaveCondTuple (b : Fin T) :
    Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
      Y (destNode d hd) :=
  fun t ↦
    (fun i ↦ (C b).relayX ⟨i.val, condSet_subset_relay P S l i.property⟩
        (cfBlockPrevIdx C hL compress yBlk b ⟨i.val, condSet_subset_relay P S l i.property⟩) t,
     fun i ↦ cfBlockYhat C hL compress yBlk b t i.val, yBlk b t (destNode d hd))

/-- Definitional unfolding of `cfWaveCondTuple`. -/
lemma cfWaveCondTuple_def (b : Fin T) :
    cfWaveCondTuple P S l C hL compress yBlk b =
      fun t ↦
        (fun i : ↥(P.condSet S l) ↦ (C b).relayX ⟨i.val, condSet_subset_relay P S l i.property⟩
            (cfBlockPrevIdx C hL compress yBlk b ⟨i.val, condSet_subset_relay P S l i.property⟩) t,
         fun i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)} ↦
            cfBlockYhat C hL compress yBlk b t i.val, yBlk b t (destNode d hd)) := by rfl

end StageTupleDefs
end WaveTuples

/-! ### 3. Leave-$k'_S$-out coupling and wave-$w$ conditional stage independence -/

section WaveCoupling

section RealEqSkip

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)] in
/-- **Exact execution coupling**: if for every relay `i` with `i.1 ∈ S` and `(stageOf P i).val ≤ w`
the real compression rule avoids `k' i` at block `w - (stageOf P i).val`, then the real and
leave-$k'_S$-out executions produce identical previous indices, current indices, selected
compression codewords, block channel inputs, and block trajectory probabilities across all blocks.
-/
theorem cfBlock_real_eq_skip_of_ne {T n M₁ B : ℕ} {L : relayNodes d → ℕ}
    (P : OrderedRelayPartition d) {w : ℕ} (hw : w < T) (S : Finset (Fin d))
    (k' : ∀ i : relayNodes d, Fin (L i)) (hL2 : ∀ i, 2 ≤ L i) (δcov : ℝ)
    (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
    (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i)
    (hne : ∀ i : relayNodes d, i.val ∈ S → (stageOf P i).val ≤ w →
      cfBlockCurrIdx C (fun j ↦ by have := hL2 j; omega)
        (cfRealCompressRule hd pX1 pX pYhat W (fun j ↦ by have := hL2 j; omega) δcov)
        yBlk ⟨w - (stageOf P i).val, by omega⟩ i ≠ k' i) :
    let hL : ∀ i, 0 < L i := fun i ↦ by have := hL2 i; omega
    let real := cfRealCompressRule hd pX1 pX pYhat W hL δcov
    let skip := cfSkipCompressRule hd pX1 pX pYhat W P w S k' hL2 δcov
    (∀ b i, cfBlockPrevIdx C hL real yBlk b i = cfBlockPrevIdx C hL skip yBlk b i) ∧
    (∀ b i, cfBlockCurrIdx C hL real yBlk b i = cfBlockCurrIdx C hL skip yBlk b i) ∧
    (∀ b, cfBlockYhat C hL real yBlk b = cfBlockYhat C hL skip yBlk b) ∧
    (∀ b, cfBlockInput hd C hL real hM₁ m yBlk b = cfBlockInput hd C hL skip hM₁ m yBlk b) ∧
    cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk =
      cfBlockTrajectoryPMF hd W C hL skip hM₁ m yBlk := by
  intro hL real skip
  have hstep : ∀ (b : Fin T) (i : relayNodes d),
      cfBlockPrevIdx C hL real yBlk b i = cfBlockPrevIdx C hL skip yBlk b i →
      cfBlockCurrIdx C hL real yBlk b i = cfBlockCurrIdx C hL skip yBlk b i := fun b i hprev ↦ by
    rw [cfBlockCurrIdx_def, cfBlockCurrIdx_def, ← hprev]
    simp only [real, skip, cfRealCompressRule_apply, cfSkipCompressRule_apply]
    split_ifs with hcond
    · have hbEq : b = ⟨w - (stageOf P i).val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hne_b : cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
          ((C b).relayX i (cfBlockPrevIdx C hL real yBlk b i)) (fun s ↦ yBlk b s i.val)
          ((C b).relayYhat i (cfBlockPrevIdx C hL real yBlk b i)) ≠ k' i := by
        have h := hne i hcond.1 (by omega); rw [← hbEq, cfBlockCurrIdx_def] at h; exact h
      exact cfRelayCompressIdx_eq_cfRelayCompressIdxSkip hd pX1 pX pYhat W i (hL2 i) (k' i) δcov
        _ _ _ hne_b
    · rfl
  obtain ⟨hprev, hcurr⟩ := cfBlockIdx_eq_of_step hL yBlk hstep
  have hyhat : ∀ b, cfBlockYhat C hL real yBlk b = cfBlockYhat C hL skip yBlk b := fun b ↦
    funext fun _ ↦ funext fun i ↦ by rw [cfBlockYhat_def, cfBlockYhat_def, hprev b i, hcurr b i]
  have hinput : ∀ b, cfBlockInput hd C hL real hM₁ m yBlk b =
      cfBlockInput hd C hL skip hM₁ m yBlk b := fun b ↦
    funext fun _ ↦ funext fun i ↦ by
      rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hR | rfl
      · simp
      · simp [hR, hprev b ⟨i, hR⟩]
      · simp
  exact ⟨hprev, hcurr, hyhat, hinput, by
    rw [cfBlockTrajectoryPMF_apply, cfBlockTrajectoryPMF_apply]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [hinput b]⟩

end RealEqSkip

/-! #### Private block-level kept/held codebook decomposition -/

section PrivateBlockSplit

private abbrev KeptBlock {d : ℕ} (hd : 3 ≤ d) (X Yhat : Fin d → Type*) (n M₁ : ℕ)
    (L : relayNodes d → ℕ) (k' : ∀ i : relayNodes d, Fin (L i)) (AX AY : Finset (Fin d)) :=
  (Fin M₁ → Fin n → X (sourceNode d hd)) ×
  (∀ i : relayNodes d, {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)} → Fin n → X i.val) ×
  (∀ i : relayNodes d, {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)} →
    {k : Fin (L i) // ¬(i.val ∈ AY ∧ k = k' i)} → Fin n → Yhat i.val)

private abbrev HeldBlock {d : ℕ} (X Yhat : Fin d → Type*) (n : ℕ)
    (L : relayNodes d → ℕ) (AX AY : Finset (Fin d)) :=
  (∀ i : {i : relayNodes d // i.val ∈ AX},
    (Fin n → X i.val.val) × (Fin (L i.val) → Fin n → Yhat i.val.val)) ×
  (∀ i : {i : relayNodes d // i.val ∈ AY}, Fin (L i.val) → Fin n → Yhat i.val.val)

private def blockSplitEquiv {d n M₁ : ℕ} (hd : 3 ≤ d) {X Yhat : Fin d → Type*}
    {L : relayNodes d → ℕ} (k' : ∀ i : relayNodes d, Fin (L i))
    {AX AY : Finset (Fin d)} (hdisj : Disjoint AX AY) :
    CFBlockCodebook hd X Yhat n M₁ L ≃
      KeptBlock hd X Yhat n M₁ L k' AX AY × HeldBlock X Yhat n L AX AY where
  toFun C :=
    ((C.src, fun i kP ↦ C.relayX i kP.val, fun i kP kC ↦ C.relayYhat i kP.val kC.val),
     (fun i ↦ (C.relayX i.val (k' i.val), C.relayYhat i.val (k' i.val)),
      fun i kP ↦ C.relayYhat i.val kP (k' i.val)))
  invFun p :=
    { src := p.1.1
      relayX := fun i kP ↦
        if hX : i.val ∈ AX ∧ kP = k' i then (p.2.1 ⟨i, hX.1⟩).1 else p.1.2.1 i ⟨kP, hX⟩
      relayYhat := fun i kP kC ↦
        if hX : i.val ∈ AX ∧ kP = k' i then (p.2.1 ⟨i, hX.1⟩).2 kC
        else if hY : i.val ∈ AY ∧ kC = k' i then p.2.2 ⟨i, hY.1⟩ kP
        else p.1.2.2 i ⟨kP, hX⟩ ⟨kC, hY⟩ }
  left_inv C := by
    ext
    · rfl
    · dsimp only; split_ifs with hX
      · rw [hX.2]
      · rfl
    · dsimp only; split_ifs with hX hY
      · rw [hX.2]
      · rw [hY.2]
      · rfl
  right_inv p := by
    rcases p with ⟨⟨src, rx, ry⟩, ⟨hx, hy⟩⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    · funext i ⟨kP, hk⟩; dsimp only; simp [hk]
    · funext i ⟨kP, hkP⟩ ⟨kC, hkC⟩; dsimp only; simp [hkP, hkC]
    · funext ⟨i, hiX⟩
      exact Prod.ext (by dsimp only; simp [hiX]) (funext fun _ ↦ by dsimp only; simp [hiX])
    · funext ⟨i, hiY⟩ kP
      have hnotX : i.val ∉ AX := fun h ↦ Finset.disjoint_left.mp hdisj h hiY
      dsimp only; simp [hnotX, hiY]

private def heldExtract {d n : ℕ} {X Yhat : Fin d → Type*} {L : relayNodes d → ℕ}
    {AX AY : Finset (Fin d)} (hAX : AX ⊆ relayNodes d)
    (kPrevFun : ∀ i : relayNodes d, Fin (L i)) (held : HeldBlock X Yhat n L AX AY) :
    Fin n → (∀ i : ↥AX, X i.val) × (∀ i : {i : relayNodes d // i.val ∈ AY}, Yhat i.val.val) :=
  fun t ↦ (fun i ↦ (held.1 ⟨⟨i.val, hAX i.property⟩, i.property⟩).1 t,
    fun i ↦ held.2 i (kPrevFun i.val) t)

private def heldTransposeEquiv {d n : ℕ} {X Yhat : Fin d → Type*} (AX AY : Finset (Fin d)) :
    ((∀ i : ↥AX, Fin n → X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ AY}, Fin n → Yhat i.val.val)) ≃
    (Fin n → (∀ i : ↥AX, X i.val) × (∀ i : {i : relayNodes d // i.val ∈ AY}, Yhat i.val.val)) where
  toFun p t := (fun i ↦ p.1 i t, fun i ↦ p.2 i t)
  invFun u := (fun i t ↦ (u t).1 i, fun i t ↦ (u t).2 i)
  left_inv _ := rfl
  right_inv _ := rfl

section BlockSplitPMFs

variable {d n M₁ : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  {L : relayNodes d → ℕ}
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

private def keptBlockWeight (k' : ∀ i : relayNodes d, Fin (L i)) (AX AY : Finset (Fin d))
    (kept : KeptBlock hd X Yhat n M₁ L k' AX AY) : ℝ≥0∞ :=
  (∏ m : Fin M₁, PMF.pi (fun _ : Fin n ↦ pX1) (kept.1 m)) *
    (∏ i : relayNodes d,
      ∏ kP : {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)},
        PMF.pi (fun _ : Fin n ↦ pX i) (kept.2.1 i kP) *
          ∏ kC : {k : Fin (L i) // ¬(i.val ∈ AY ∧ k = k' i)},
            dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (kept.2.1 i kP) (kept.2.2 i kP kC))

private def heldBlockPMF (k' : ∀ i : relayNodes d, Fin (L i)) {AX AY : Finset (Fin d)}
    (hdisj : Disjoint AX AY) (kept : KeptBlock hd X Yhat n M₁ L k' AX AY) :
    PMF (HeldBlock X Yhat n L AX AY) :=
  channelJointPMF
    (PMF.pi fun i : {i : relayNodes d // i.val ∈ AX} ↦
      channelJointPMF (PMF.pi fun _ : Fin n ↦ pX i.val)
        (fun x ↦ PMF.pi fun _ : Fin (L i.val) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val) x))
    (fun _ ↦ PMF.pi fun i : {i : relayNodes d // i.val ∈ AY} ↦
      PMF.pi fun kP : Fin (L i.val) ↦
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
          (kept.2.1 i.val ⟨kP, fun h ↦ Finset.disjoint_left.mp hdisj h.1 i.property⟩))

private lemma cfBlockCodebookPMF_blockSplitEquiv (k' : ∀ i : relayNodes d, Fin (L i))
    {AX AY : Finset (Fin d)} (hdisj : Disjoint AX AY)
    (kept : KeptBlock hd X Yhat n M₁ L k' AX AY) (held : HeldBlock X Yhat n L AX AY) :
    cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L
        ((blockSplitEquiv hd k' hdisj).symm (kept, held)) =
      keptBlockWeight hd pX1 pX pYhat W k' AX AY kept *
        heldBlockPMF hd pX1 pX pYhat W k' hdisj kept held := by
  let C := (blockSplitEquiv hd k' hdisj).symm (kept, held)
  let heldXFactor : relayNodes d → ℝ≥0∞ := fun i ↦
    if hiX : i.val ∈ AX then
      PMF.pi (fun _ : Fin n ↦ pX i) (held.1 ⟨i, hiX⟩).1 *
        ∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
          (held.1 ⟨i, hiX⟩).1 ((held.1 ⟨i, hiX⟩).2 kC)
    else 1
  let heldYFactor : relayNodes d → ℝ≥0∞ := fun i ↦
    if hiY : i.val ∈ AY then
      ∏ kP : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
        (kept.2.1 i ⟨kP, fun h ↦ Finset.disjoint_left.mp hdisj h.1 hiY⟩) (held.2 ⟨i, hiY⟩ kP)
    else 1
  have hrelay : ∀ i : relayNodes d,
      (∏ kP : Fin (L i), PMF.pi (fun _ : Fin n ↦ pX i) (C.relayX i kP) *
        ∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
          (C.relayX i kP) (C.relayYhat i kP kC)) =
      (∏ kP : {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)},
        PMF.pi (fun _ : Fin n ↦ pX i) (kept.2.1 i kP) *
          ∏ kC : {k : Fin (L i) // ¬(i.val ∈ AY ∧ k = k' i)},
            dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (kept.2.1 i kP) (kept.2.2 i kP kC)) *
        (heldXFactor i * heldYFactor i) := fun i ↦ by
    rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun kP ↦ ¬(i.val ∈ AX ∧ kP = k' i))]
    have hXpart : (∏ kP : {k : Fin (L i) // ¬¬(i.val ∈ AX ∧ k = k' i)},
        PMF.pi (fun _ : Fin n ↦ pX i) (C.relayX i kP.val) *
          ∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
            (C.relayX i kP.val) (C.relayYhat i kP.val kC)) = heldXFactor i := by
      by_cases hiX : i.val ∈ AX
      · rw [Finset.prod_eq_single_of_mem ⟨k' i, not_not.mpr ⟨hiX, rfl⟩⟩ (Finset.mem_univ _)]
        · simp only [C, blockSplitEquiv, Equiv.coe_fn_symm_mk, hiX, and_self, ↓reduceDIte,
            heldXFactor]
        · intro ⟨_, hk⟩ _ hne; exact False.elim (hne (Subtype.ext (not_not.mp hk).2))
      · simp only [heldXFactor, hiX, ↓reduceDIte]
        exact Finset.prod_eq_one fun ⟨_, hk⟩ _ ↦ False.elim (hiX (not_not.mp hk).1)
    have hKpart : (∏ kP : {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)},
        PMF.pi (fun _ : Fin n ↦ pX i) (C.relayX i kP.val) *
          ∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
            (C.relayX i kP.val) (C.relayYhat i kP.val kC)) =
        (∏ kP : {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)},
          PMF.pi (fun _ : Fin n ↦ pX i) (kept.2.1 i kP) *
            ∏ kC : {k : Fin (L i) // ¬(i.val ∈ AY ∧ k = k' i)},
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (kept.2.1 i kP) (kept.2.2 i kP kC)) *
          heldYFactor i := by
      have hinner : ∀ kP : {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)},
          PMF.pi (fun _ : Fin n ↦ pX i) (C.relayX i kP.val) *
            (∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
              (C.relayX i kP.val) (C.relayYhat i kP.val kC)) =
          (PMF.pi (fun _ : Fin n ↦ pX i) (kept.2.1 i kP) *
            ∏ kC : {k : Fin (L i) // ¬(i.val ∈ AY ∧ k = k' i)},
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (kept.2.1 i kP) (kept.2.2 i kP kC)) *
            (if hiY : i.val ∈ AY then
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (kept.2.1 i kP)
                (held.2 ⟨i, hiY⟩ kP.val)
            else 1) := fun kP ↦ by
        have hrx : C.relayX i kP.val = kept.2.1 i kP := by
          simp only [C, blockSplitEquiv, Equiv.coe_fn_symm_mk, kP.property, ↓reduceDIte]
        rw [hrx, ← Fintype.prod_subtype_mul_prod_subtype
          (p := fun kC : Fin (L i) ↦ ¬(i.val ∈ AY ∧ kC = k' i)), ← mul_assoc]
        refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun kC _ ↦ by
          simp only [C, blockSplitEquiv, Equiv.coe_fn_symm_mk, kP.property, kC.property,
            ↓reduceDIte])) ?_
        by_cases hiY : i.val ∈ AY
        · rw [Finset.prod_eq_single_of_mem ⟨k' i, not_not.mpr ⟨hiY, rfl⟩⟩ (Finset.mem_univ _)]
          · simp only [C, blockSplitEquiv, Equiv.coe_fn_symm_mk, kP.property, hiY, and_self,
              ↓reduceDIte]
          · intro ⟨_, hk⟩ _ hne; exact False.elim (hne (Subtype.ext (not_not.mp hk).2))
        · simp only [hiY, ↓reduceDIte]
          exact Finset.prod_eq_one fun ⟨_, hk⟩ _ ↦ False.elim (hiY (not_not.mp hk).1)
      simp_rw [hinner]; rw [Finset.prod_mul_distrib]; congr 1
      by_cases hiY : i.val ∈ AY
      · have hnotX : i.val ∉ AX := fun h ↦ Finset.disjoint_left.mp hdisj h hiY
        let eP : Fin (L i) ≃ {k : Fin (L i) // ¬(i.val ∈ AX ∧ k = k' i)} :=
          { toFun := fun k ↦ ⟨k, fun h ↦ hnotX h.1⟩, invFun := Subtype.val
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        simp only [heldYFactor, hiY, ↓reduceDIte]
        exact (Fintype.prod_equiv eP _ _ fun _ ↦ rfl).symm
      · simp only [heldYFactor, hiY, ↓reduceDIte]; exact Finset.prod_const_one
    rw [hKpart, hXpart]; ac_rfl
  change cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L C = _
  rw [cfBlockCodebookPMF_apply]
  simp_rw [hrelay]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← mul_assoc]; congr 1
  rw [heldBlockPMF, channelJointPMF_apply, PMF.pi_apply, PMF.pi_apply]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← prod_subtype_ite (p := fun i : relayNodes d ↦ i.val ∈ AX)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [heldXFactor]; split_ifs with hiX
      · rw [channelJointPMF_apply_prod, PMF.pi_apply, PMF.pi_apply]
      · rfl
  · rw [← prod_subtype_ite (p := fun i : relayNodes d ↦ i.val ∈ AY)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [heldYFactor]; split_ifs with hiY
      · rw [PMF.pi_apply]
      · rfl

private lemma heldBlockPMF_map_heldExtract [∀ i, Finite (X i)] [∀ i, Finite (Yhat i)]
    (k' : ∀ i : relayNodes d, Fin (L i)) {AX AY : Finset (Fin d)} (hAX : AX ⊆ relayNodes d)
    (hdisj : Disjoint AX AY) (kept : KeptBlock hd X Yhat n M₁ L k' AX AY)
    (kPrevFun : ∀ i : relayNodes d, Fin (L i))
    (u : Fin n → (∀ i : ↥AX, X i.val) × (∀ i : {i : relayNodes d // i.val ∈ AY}, Yhat i.val.val)) :
    (heldBlockPMF hd pX1 pX pYhat W k' hdisj kept).map (heldExtract hAX kPrevFun) u =
      (∏ i : ↥AX, PMF.pi (fun _ : Fin n ↦ pX ⟨i.val, hAX i.property⟩) (fun t ↦ (u t).1 i)) *
        (∏ i : {i : relayNodes d // i.val ∈ AY},
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
            (kept.2.1 i.val ⟨kPrevFun i.val, fun h ↦ Finset.disjoint_left.mp hdisj h.1 i.property⟩)
            (fun t ↦ (u t).2 i)) := by
  let projX : (∀ i : {i : relayNodes d // i.val ∈ AX},
      (Fin n → X i.val.val) × (Fin (L i.val) → Fin n → Yhat i.val.val)) →
      (∀ i : ↥AX, Fin n → X i.val) := fun h₁ i ↦ (h₁ ⟨⟨i.val, hAX i.property⟩, i.property⟩).1
  let projY : (∀ i : {i : relayNodes d // i.val ∈ AY}, Fin (L i.val) → Fin n → Yhat i.val.val) →
      (∀ i : {i : relayNodes d // i.val ∈ AY}, Fin n → Yhat i.val.val) :=
    fun h₂ i ↦ h₂ i (kPrevFun i.val)
  have hcomp : heldExtract (X := X) (Yhat := Yhat) hAX kPrevFun =
      heldTransposeEquiv AX AY ∘ fun h ↦ (projX h.1, projY h.2) := rfl
  have hp1 : (PMF.pi fun i : {i : relayNodes d // i.val ∈ AX} ↦
      channelJointPMF (PMF.pi fun _ : Fin n ↦ pX i.val)
        (fun x ↦ PMF.pi fun _ : Fin (L i.val) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val) x)).map projX =
      PMF.pi (fun i : ↥AX ↦ PMF.pi fun _ : Fin n ↦ pX ⟨i.val, hAX i.property⟩) := by
    let eAX : ↥AX ≃ {i : relayNodes d // i.val ∈ AX} :=
      { toFun := fun i ↦ ⟨⟨i.val, hAX i.property⟩, i.property⟩
        invFun := fun i ↦ ⟨i.val.val, i.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let reidx : (∀ i : {i : relayNodes d // i.val ∈ AX}, Fin n → X i.val.val) ≃
        (∀ i : ↥AX, Fin n → X i.val) :=
      { toFun := fun f i ↦ f (eAX i), invFun := fun g i ↦ g (eAX.symm i)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcompX : projX = reidx ∘ fun h₁ i ↦ (h₁ i).1 := rfl
    rw [hcompX, ← PMF.map_comp, pmf_map_pi_dep]; simp_rw [map_fst_channelJointPMF]
    ext z; rw [pmf_map_equiv_apply, PMF.pi_apply, PMF.pi_apply]
    exact (Fintype.prod_equiv eAX _ _ fun _ ↦ rfl).symm
  have hp2 : (PMF.pi fun i : {i : relayNodes d // i.val ∈ AY} ↦
      PMF.pi fun kP : Fin (L i.val) ↦ dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
        (kept.2.1 i.val ⟨kP, fun h ↦ Finset.disjoint_left.mp hdisj h.1 i.property⟩)).map projY =
      PMF.pi (fun i : {i : relayNodes d // i.val ∈ AY} ↦
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val) (kept.2.1 i.val
          ⟨kPrevFun i.val, fun h ↦ Finset.disjoint_left.mp hdisj h.1 i.property⟩)) := by
    refine (pmf_map_pi_dep
      (fun i : {i : relayNodes d // i.val ∈ AY} ↦ PMF.pi fun kP : Fin (L i.val) ↦
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
          (kept.2.1 i.val ⟨kP, fun h ↦ Finset.disjoint_left.mp hdisj h.1 i.property⟩))
      (fun i g ↦ g (kPrevFun i.val))).trans ?_
    congr 1; funext i; exact pmf_map_eval_pi _ (kPrevFun i.val)
  rw [hcomp, ← PMF.map_comp, heldBlockPMF, channelJointPMF_map_prod, hp1, hp2, pmf_map_equiv_apply,
    channelJointPMF_apply, PMF.pi_apply, PMF.pi_apply]; rfl

end BlockSplitPMFs

end PrivateBlockSplit

/-! #### Private multi-block split and wave-$w$ factoring theorem -/

section PrivateMultiBlockSplit

private lemma stageOf_le_of_mem_prefixParts {d : ℕ} (P : OrderedRelayPartition d) {w : ℕ}
    {S : Finset (Fin d)} (hS : S ⊆ P.prefixParts (w : ℤ)) {i : relayNodes d} (hiS : i.val ∈ S) :
    (stageOf P i).val ≤ w := by
  have hiP := hS hiS; rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion] at hiP
  rcases hiP with ⟨q, hqIcc, hiq⟩
  have hq : q = ((stageOf P i).val : ℤ) := (mem_partSet_iff P i q).mp hiq
  have hqle : q ≤ (w : ℤ) := (Finset.mem_Icc.mp hqIcc).2
  omega

private lemma mem_activeSet_stage_eq {d : ℕ} (P : OrderedRelayPartition d) (S : Finset (Fin d))
    (l : ℤ) (i : relayNodes d) :
    i.val ∈ P.activeSet S l ↔ i.val ∈ S ∧ l = ((stageOf P i).val : ℤ) := by
  rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter, mem_partSet_iff P]

private lemma prod_I_w_eq_prod_univ {T : ℕ} (w : ℕ) (hw : w + 1 < T) (K : ℕ)
    (f : (l : ℤ) → 0 ≤ l → l ≤ (w : ℤ) + 1 → ℝ) :
    (∏ l ∈ Finset.Icc (0 : ℤ) (min (K : ℤ) ((w : ℤ) + 1)),
      if hl : 0 ≤ l ∧ l ≤ (w : ℤ) + 1 then f l hl.1 hl.2 else 1) =
    ∏ b : Fin T,
      if hb : (w : ℤ) + 1 - (b.val : ℤ) ∈ Finset.Icc (0 : ℤ) (min (K : ℤ) ((w : ℤ) + 1)) then
        f ((w : ℤ) + 1 - (b.val : ℤ)) (Finset.mem_Icc.mp hb).1
          (le_trans (Finset.mem_Icc.mp hb).2 (min_le_right _ _))
      else 1 := by
  let I_w := Finset.Icc (0 : ℤ) (min (K : ℤ) ((w : ℤ) + 1))
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun b : Fin T ↦ (w : ℤ) + 1 - (b.val : ℤ) ∈ I_w)]
  have hrest : (∏ b ∈ Finset.univ.filter (fun b : Fin T ↦ ¬((w : ℤ) + 1 - (b.val : ℤ) ∈ I_w)),
      if hb : (w : ℤ) + 1 - (b.val : ℤ) ∈ I_w then
        f ((w : ℤ) + 1 - (b.val : ℤ)) (Finset.mem_Icc.mp hb).1
          (le_trans (Finset.mem_Icc.mp hb).2 (min_le_right _ _))
      else 1) = 1 :=
    Finset.prod_eq_one fun _ hb ↦ by
      have hnb := (Finset.mem_filter.mp hb).2; simp only [hnb, ↓reduceDIte]
  rw [hrest, mul_one]
  refine Finset.prod_bij
    (fun l hl ↦ waveStageBlock w hw l (Finset.mem_Icc.mp hl).1
      (le_trans (Finset.mem_Icc.mp hl).2 (min_le_right _ _))) ?_ ?_ ?_ ?_
  · intro l hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := (Finset.mem_Icc.mp hl).1; have := le_trans (Finset.mem_Icc.mp hl).2 (min_le_right _ _)
    have hlEq : (w : ℤ) + 1 - ((waveStageBlock w hw l ‹_› ‹_›).val : ℤ) = l := by
      simp only [waveStageBlock_val]; omega
    rwa [hlEq]
  · intro l₁ hl₁ l₂ hl₂ heq
    have hval := congrArg Fin.val heq; simp only [waveStageBlock_val] at hval
    have := (Finset.mem_Icc.mp hl₁).1; have := le_trans (Finset.mem_Icc.mp hl₁).2 (min_le_right _ _)
    have := (Finset.mem_Icc.mp hl₂).1; have := le_trans (Finset.mem_Icc.mp hl₂).2 (min_le_right _ _)
    omega
  · intro b hb
    have hbi : (w : ℤ) + 1 - (b.val : ℤ) ∈ I_w := (Finset.mem_filter.mp hb).2
    refine ⟨(w : ℤ) + 1 - (b.val : ℤ), hbi, Fin.ext ?_⟩
    simp only [waveStageBlock_val]
    have := (Finset.mem_Icc.mp hbi).1; have := le_trans (Finset.mem_Icc.mp hbi).2 (min_le_right _ _)
    omega
  · intro l hl
    have hl0 : 0 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlw : l ≤ (w : ℤ) + 1 := le_trans (Finset.mem_Icc.mp hl).2 (min_le_right _ _)
    have hlEq : (w : ℤ) + 1 - ((waveStageBlock w hw l hl0 hlw).val : ℤ) = l := by
      simp only [waveStageBlock_val]; omega
    have hbIn : (w : ℤ) + 1 - ((waveStageBlock w hw l hl0 hlw).val : ℤ) ∈
        Finset.Icc (0 : ℤ) (min (K : ℤ) ((w : ℤ) + 1)) := hlEq.symm ▸ hl
    simp only [hl0, hlw, and_self, hbIn, ↓reduceDIte]
    have hcongr : ∀ {l₁ l₂ : ℤ} (h1 : 0 ≤ l₁) (h2 : l₁ ≤ (w : ℤ) + 1)
        (h3 : 0 ≤ l₂) (h4 : l₂ ≤ (w : ℤ) + 1), l₁ = l₂ → f l₁ h1 h2 = f l₂ h3 h4 := by
      rintro l₁ _ _ _ _ _ rfl; rfl
    exact hcongr hl0 hlw _ _ hlEq.symm

private lemma waveBlock_inner_sum_eq {d T n M₁ : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Yhat i)] [Unique (X (destNode d hd))]
    {L : relayNodes d → ℕ} (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (P : OrderedRelayPartition d) (w : ℕ) (S : Finset (Fin d))
    (k' : ∀ i : relayNodes d, Fin (L i)) (hL : ∀ i, 0 < L i)
    (skip : CFCompressRule X Y Yhat T n L) (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i)
    (b : Fin T)
    (kept : KeptBlock hd X Yhat n M₁ L k'
      (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ))) (P.activeSet S ((w : ℤ) - (b.val : ℤ))))
    (C₀ : CFMultiBlockCodebook hd X Yhat T n M₁ L)
    (hC₀_rx : ∀ (i : {i : relayNodes d // i.val ∈ P.activeSet S ((w : ℤ) - (b.val : ℤ))}),
      (C₀ b).relayX i.val (cfBlockPrevIdx C₀ hL skip yBlk b i.val) =
      kept.2.1 i.val ⟨cfBlockPrevIdx C₀ hL skip yBlk b i.val,
        fun h ↦ Finset.disjoint_left.mp (activeSet_disjoint P S
          (l₁ := (w : ℤ) + 1 - (b.val : ℤ)) (l₂ := (w : ℤ) - (b.val : ℤ)) (by omega))
          h.1 i.property⟩)
    (hF : (Fin n → (∀ i : ↥(P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ))), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (((w : ℤ) + 1 - (b.val : ℤ)) - 1)},
          Yhat i.val.val)) → ℝ) :
    let l : ℤ := (w : ℤ) + 1 - (b.val : ℤ)
    let hdisj : Disjoint (P.activeSet S l) (P.activeSet S ((w : ℤ) - (b.val : ℤ))) :=
      activeSet_disjoint P S (by omega)
    (∑ h : HeldBlock X Yhat n L (P.activeSet S l) (P.activeSet S ((w : ℤ) - (b.val : ℤ))),
      (heldBlockPMF hd pX1 pX pYhat W k' hdisj kept h).toReal *
        hF (fun t ↦
          (fun i ↦ (h.1 ⟨⟨i.val, activeSet_subset_relay P S l i.property⟩, i.property⟩).1 t,
           fun i ↦ h.2
             ⟨i.val, by rw [show (w : ℤ) - (b.val : ℤ) = l - 1 by omega]; exact i.property⟩
             (cfBlockPrevIdx C₀ hL skip yBlk b i.val) t))) =
      ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
        (∏ i : ↥(P.activeSet S l),
            (PMF.pi (fun _ : Fin n ↦ pX ⟨i.val, activeSet_subset_relay P S l i.property⟩)
              (fun t ↦ (u t).1 i)).toReal) *
          (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
            (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
              (fun t ↦ (cfWaveCondTuple P S l C₀ hL skip yBlk b t).1
                ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
              (fun t ↦ (u t).2 i)).toReal) *
          hF u := by
  intro l hdisj
  have hl2 : (w : ℤ) - (b.val : ℤ) = l - 1 := by omega
  let AY := P.activeSet S ((w : ℤ) - (b.val : ℤ))
  have hAY_eq : AY = P.activeSet S (l - 1) := by simp only [AY, hl2]
  have hAX_sub : P.activeSet S l ⊆ relayNodes d := activeSet_subset_relay P S l
  let eU : (Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ AY}, Yhat i.val.val)) ≃
      (Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) :=
    { toFun := fun u t ↦ ((u t).1, fun i ↦ (u t).2 ⟨i.val, hAY_eq.symm ▸ i.property⟩)
      invFun := fun u t ↦ ((u t).1, fun i ↦ (u t).2 ⟨i.val, hAY_eq ▸ i.property⟩)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  change (∑ h : HeldBlock X Yhat n L (P.activeSet S l) AY,
      (heldBlockPMF hd pX1 pX pYhat W k' hdisj kept h).toReal *
        hF (eU (heldExtract hAX_sub (cfBlockPrevIdx C₀ hL skip yBlk b) h))) = _
  rw [sum_toReal_map _ (heldExtract hAX_sub (cfBlockPrevIdx C₀ hL skip yBlk b)) (fun u ↦ hF (eU u)),
    ← Equiv.sum_comp eU.symm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Equiv.apply_symm_apply, heldBlockPMF_map_heldExtract, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1; congr 1
  let e2 : {i : relayNodes d // i.val ∈ AY} ≃ {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)} :=
    { toFun := fun i ↦ ⟨i.val, hAY_eq ▸ i.property⟩
      invFun := fun i ↦ ⟨i.val, hAY_eq.symm ▸ i.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Fintype.prod_equiv e2 _ _ fun i ↦ ?_
  have hrx : (fun t ↦ (cfWaveCondTuple P S l C₀ hL skip yBlk b t).1
        ⟨i.val.val, activeSet_pred_subset_condSet P S l (e2 i).property⟩) =
      kept.2.1 i.val ⟨cfBlockPrevIdx C₀ hL skip yBlk b i.val,
        fun h ↦ Finset.disjoint_left.mp hdisj h.1 i.property⟩ := by
    refine Eq.trans ?_ (hC₀_rx i)
    funext t; simp only [cfWaveCondTuple_def]
  dsimp only [eU, e2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [← hrx]

section MainWaveTheorem

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)] in
private lemma multiBlockSplit_skip_invariance {T n M₁ B : ℕ} {L : relayNodes d → ℕ}
    (P : OrderedRelayPartition d) (w : ℕ) (S : Finset (Fin d))
    (hS : S ⊆ P.prefixParts (w : ℤ)) (hL2 : ∀ i, 2 ≤ L i)
    (k' : ∀ i : relayNodes d, Fin (L i)) (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (δcov : ℝ)
    (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i)
    (Ckept : ∀ b : Fin T, KeptBlock hd X Yhat n M₁ L k'
      (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ))) (P.activeSet S ((w : ℤ) - (b.val : ℤ))))
    (Cheld₁ Cheld₂ : ∀ b : Fin T, HeldBlock X Yhat n L
      (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ))) (P.activeSet S ((w : ℤ) - (b.val : ℤ)))) :
    let hL : ∀ i, 0 < L i := fun i ↦ by have := hL2 i; omega
    let skip : CFCompressRule X Y Yhat T n L :=
      cfSkipCompressRule hd pX1 pX pYhat W P w S k' hL2 δcov
    let hdisj : ∀ b : Fin T, Disjoint (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
        (P.activeSet S ((w : ℤ) - (b.val : ℤ))) := fun b ↦ activeSet_disjoint P S (by omega)
    let C₁ : CFMultiBlockCodebook hd X Yhat T n M₁ L :=
      fun b ↦ (blockSplitEquiv hd k' (hdisj b)).symm (Ckept b, Cheld₁ b)
    let C₂ : CFMultiBlockCodebook hd X Yhat T n M₁ L :=
      fun b ↦ (blockSplitEquiv hd k' (hdisj b)).symm (Ckept b, Cheld₂ b)
    (∀ b i, cfBlockPrevIdx C₁ hL skip yBlk b i = cfBlockPrevIdx C₂ hL skip yBlk b i) ∧
    cfBlockTrajectoryPMF hd W C₁ hL skip hM₁ m yBlk =
      cfBlockTrajectoryPMF hd W C₂ hL skip hM₁ m yBlk ∧
    (∀ l b, cfWaveCondTuple P S l C₁ hL skip yBlk b = cfWaveCondTuple P S l C₂ hL skip yBlk b) := by
  intro hL skip hdisj C₁ C₂
  have hnotX_prev : ∀ (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (b : Fin T) (i : relayNodes d),
      ¬(i.val ∈ P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)) ∧
        cfBlockPrevIdx C hL skip yBlk b i = k' i) := fun C b i ⟨hiX, hkeq⟩ ↦ by
    rw [mem_activeSet_stage_eq] at hiX
    have hst : (stageOf P i).val ≤ w := stageOf_le_of_mem_prefixParts P hS hiX.1
    have hbEq : b = ⟨b.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hbEq, cfBlockPrevIdx_succ, cfBlockCurrIdx_def] at hkeq
    have hcond : i.val ∈ S ∧ (b.val - 1) + (stageOf P i).val = w := ⟨hiX.1, by omega⟩
    simp only [skip, cfSkipCompressRule_apply, hcond, and_self, ↓reduceIte] at hkeq
    exact cfRelayCompressIdxSkip_ne hd pX1 pX pYhat W i (hL2 i) (k' i) δcov _ _ _ hkeq
  have hnotY_curr : ∀ (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (b : Fin T) (i : relayNodes d),
      ¬(i.val ∈ P.activeSet S ((w : ℤ) - (b.val : ℤ)) ∧
        cfBlockCurrIdx C hL skip yBlk b i = k' i) := fun C b i ⟨hiY, hkeq⟩ ↦ by
    rw [mem_activeSet_stage_eq] at hiY
    have hcond : i.val ∈ S ∧ b.val + (stageOf P i).val = w := ⟨hiY.1, by omega⟩
    rw [cfBlockCurrIdx_def] at hkeq
    simp only [skip, cfSkipCompressRule_apply, hcond, and_self, ↓reduceIte] at hkeq
    exact cfRelayCompressIdxSkip_ne hd pX1 pX pYhat W i (hL2 i) (k' i) δcov _ _ _ hkeq
  have hrx_eq : ∀ (b : Fin T) (i : relayNodes d) (k : Fin (L i)),
      ¬(i.val ∈ P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)) ∧ k = k' i) →
      (C₁ b).relayX i k = (C₂ b).relayX i k := fun _ _ _ hk ↦ by
    simp only [C₁, C₂, blockSplitEquiv, Equiv.coe_fn_symm_mk, hk, ↓reduceDIte]
  have hry_eq : ∀ (b : Fin T) (i : relayNodes d) (kP kC : Fin (L i)),
      ¬(i.val ∈ P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)) ∧ kP = k' i) →
      ¬(i.val ∈ P.activeSet S ((w : ℤ) - (b.val : ℤ)) ∧ kC = k' i) →
      (C₁ b).relayYhat i kP kC = (C₂ b).relayYhat i kP kC := fun _ _ _ _ hkP hkC ↦ by
    simp only [C₁, C₂, blockSplitEquiv, Equiv.coe_fn_symm_mk, hkP, hkC, ↓reduceDIte]
  have hstep : ∀ (b : Fin T) (i : relayNodes d),
      cfBlockPrevIdx C₁ hL skip yBlk b i = cfBlockPrevIdx C₂ hL skip yBlk b i →
      cfBlockCurrIdx C₁ hL skip yBlk b i = cfBlockCurrIdx C₂ hL skip yBlk b i := fun b i hprev ↦ by
    have hkP := hnotX_prev C₁ b i
    rw [cfBlockCurrIdx_def, cfBlockCurrIdx_def, ← hprev, hrx_eq b i _ hkP]
    simp only [skip, cfSkipCompressRule_apply]
    split_ifs with hcond
    · exact cfRelayCompressIdxSkip_congr hd pX1 pX pYhat W i (hL2 i) (k' i) δcov _ _
        fun j hj ↦ hry_eq b i _ j hkP (fun h ↦ hj h.2)
    · have hnotY : i.val ∉ P.activeSet S ((w : ℤ) - (b.val : ℤ)) := by
        rw [mem_activeSet_stage_eq]; intro ⟨hiS, heq⟩; exact hcond ⟨hiS, by omega⟩
      rw [show (C₁ b).relayYhat i (cfBlockPrevIdx C₁ hL skip yBlk b i) =
          (C₂ b).relayYhat i (cfBlockPrevIdx C₁ hL skip yBlk b i) from
        funext fun j ↦ hry_eq b i _ j hkP (fun h ↦ hnotY h.1)]
  obtain ⟨hprev, hcurr⟩ := cfBlockIdx_eq_of_step hL yBlk hstep
  have hyhat : ∀ b, cfBlockYhat C₁ hL skip yBlk b = cfBlockYhat C₂ hL skip yBlk b := fun b ↦
    funext fun s ↦ funext fun i ↦ by
      rw [cfBlockYhat_def, cfBlockYhat_def, ← hprev b i, ← hcurr b i]
      exact congrFun (hry_eq b i _ _ (hnotX_prev C₁ b i) (hnotY_curr C₁ b i)) s
  have hinput : ∀ b, cfBlockInput hd C₁ hL skip hM₁ m yBlk b =
      cfBlockInput hd C₂ hL skip hM₁ m yBlk b := fun b ↦
    funext fun s ↦ funext fun i ↦ by
      rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hR | rfl
      · simp only [cfBlockInput_source]; rfl
      · simp only [cfBlockInput_relay, hR, ← hprev b ⟨i, hR⟩]
        exact congrFun (hrx_eq b ⟨i, hR⟩ _ (hnotX_prev C₁ b ⟨i, hR⟩)) s
      · simp
  refine ⟨hprev, by rw [cfBlockTrajectoryPMF_apply, cfBlockTrajectoryPMF_apply]
                    exact Finset.prod_congr rfl fun b _ ↦ by rw [hinput b],
          fun l b ↦ funext fun t ↦ Prod.ext (funext fun i ↦ by
            let r : relayNodes d := ⟨i.val, condSet_subset_relay P S l i.property⟩
            simp only [cfWaveCondTuple_def]; rw [← hprev b r]
            exact congrFun (hrx_eq b r _ (hnotX_prev C₁ b r)) t)
            (Prod.ext (funext fun _ ↦ by simp only [cfWaveCondTuple_def, hyhat b]) rfl)⟩

/-- **Wave-$w$ leave-$k'_S$-out ensemble factoring and conditional stage independence**:
under `cfRealCompressRule`, if every stagewise wrong-codeword product expectation (conditioned on
any conditioning tuple family `v`) over `l ∈ [0, min(P.numStages, w + 1)]` is at most `B_bound`,
then the multi-block ensemble expectation of the product of nonnegative stage observables
restricted to the event that every relay `i ∈ S` avoids `k' i` at its wave-$w$ block
`w - (stageOf P i).val` is at most `B_bound`. -/
theorem cfEnsemble_wave_leaveOneOut_le {T n M₁ B : ℕ} {L : relayNodes d → ℕ}
    (P : OrderedRelayPartition d) (w : ℕ) (hw : w + 1 < T) (S : Finset (Fin d))
    (hS : S ⊆ P.prefixParts (w : ℤ)) (hL2 : ∀ i, 2 ≤ L i)
    (k' : ∀ i : relayNodes d, Fin (L i)) (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (δcov : ℝ)
    (F : ∀ l : ℤ,
      (Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val)) →
      (Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
        Y (destNode d hd)) → ℝ)
    (hF0 : ∀ l u v, 0 ≤ F l u v) {B_bound : ℝ}
    (hB : ∀ v : ∀ l : ℤ,
        Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
          Y (destNode d hd),
      (∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)),
        ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
            (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
          (∏ i : ↥(P.activeSet S l),
              (PMF.pi (fun _ : Fin n ↦ pX ⟨i.val, activeSet_subset_relay P S l i.property⟩)
                (fun t ↦ (u t).1 i)).toReal) *
            (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
              (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
                (fun t ↦ (v l t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
                (fun t ↦ (u t).2 i)).toReal) *
            F l u (v l)) ≤ B_bound) :
    let hL : ∀ i, 0 < L i := fun i ↦ by have := hL2 i; omega
    let real := cfRealCompressRule hd pX1 pX pYhat W hL δcov
    let I_w := Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1))
    (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        if ∀ i : relayNodes d, i.val ∈ S →
            cfBlockCurrIdx C hL real yBlk ⟨w - (stageOf P i).val, by omega⟩ i ≠ k' i then
          (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
            (cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk).toReal *
              ∏ l ∈ I_w,
                if hl : 0 ≤ l ∧ l ≤ (w : ℤ) + 1 then
                  F l (cfWaveActiveTuple P S l C hL real yBlk k'
                        (waveStageBlock w hw l hl.1 hl.2))
                      (cfWaveCondTuple P S l C hL real yBlk
                        (waveStageBlock w hw l hl.1 hl.2))
                else 1
        else 0) ≤ B_bound := by
  intro hL real I_w
  let skip : CFCompressRule X Y Yhat T n L := cfSkipCompressRule hd pX1 pX pYhat W P w S k' hL2 δcov
  let pC (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) : ℝ :=
    (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal
  let pY (comp : CFCompressRule X Y Yhat T n L) (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
      (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) : ℝ :=
    (cfBlockTrajectoryPMF hd W C hL comp hM₁ m yBlk).toReal
  let hdisj : ∀ b : Fin T, Disjoint (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
      (P.activeSet S ((w : ℤ) - (b.val : ℤ))) := fun b ↦ activeSet_disjoint P S (by omega)
  let stageProd (comp : CFCompressRule X Y Yhat T n L)
      (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) :
      ℝ :=
    ∏ l ∈ I_w, if hl : 0 ≤ l ∧ l ≤ (w : ℤ) + 1 then
      F l (cfWaveActiveTuple P S l C hL comp yBlk k' (waveStageBlock w hw l hl.1 hl.2))
          (cfWaveCondTuple P S l C hL comp yBlk (waveStageBlock w hw l hl.1 hl.2))
    else 1
  have hdrop : (∑ C, ∑ yBlk,
      if ∀ i : relayNodes d, i.val ∈ S →
          cfBlockCurrIdx C hL real yBlk ⟨w - (stageOf P i).val, by omega⟩ i ≠ k' i then
        pC C * pY real C yBlk * stageProd real C yBlk else 0) ≤
      ∑ yBlk, ∑ C, pC C * pY skip C yBlk * stageProd skip C yBlk := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun yBlk _ ↦ Finset.sum_le_sum fun C _ ↦ ?_
    split_ifs with hgood
    · obtain ⟨hprev, _, hyhat, _, htraj⟩ :=
        cfBlock_real_eq_skip_of_ne hd pX1 pX pYhat W P (Nat.lt_of_succ_lt hw) S k' hL2 δcov
          hM₁ m C yBlk (fun i hiS _ ↦ hgood i hiS)
      have hact : ∀ l b, cfWaveActiveTuple P S l C hL real yBlk k' b =
          cfWaveActiveTuple P S l C hL skip yBlk k' b := fun l b ↦
        funext fun t ↦ Prod.ext rfl (funext fun i ↦ by
          simp only [cfWaveActiveTuple_def, real, skip]; rw [hprev b i.val])
      have hcond : ∀ l b, cfWaveCondTuple P S l C hL real yBlk b =
          cfWaveCondTuple P S l C hL skip yBlk b := fun l b ↦
        funext fun t ↦ Prod.ext (funext fun i ↦ by
          simp only [cfWaveCondTuple_def, real, skip]
          rw [hprev b ⟨i.val, condSet_subset_relay P S l i.property⟩])
          (Prod.ext (funext fun _ ↦ by simp only [cfWaveCondTuple_def, real, skip]; rw [hyhat b])
            rfl)
      have hpY : pY real C yBlk = pY skip C yBlk := congrArg ENNReal.toReal htraj
      rw [hpY]
      exact le_of_eq (congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by
        split_ifs <;> simp [hact, hcond]))
    · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Finset.prod_nonneg fun l _ ↦ ?_)
      split_ifs
      · exact hF0 l _ _
      · exact zero_le_one
  let KeptAll := ∀ b : Fin T, KeptBlock hd X Yhat n M₁ L k'
    (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ))) (P.activeSet S ((w : ℤ) - (b.val : ℤ)))
  have _ : Fintype KeptAll := by classical exact Fintype.ofFinite KeptAll
  let HeldAll := ∀ b : Fin T, HeldBlock X Yhat n L
    (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ))) (P.activeSet S ((w : ℤ) - (b.val : ℤ)))
  let eAll : CFMultiBlockCodebook hd X Yhat T n M₁ L ≃ KeptAll × HeldAll :=
    { toFun := fun C ↦
        (fun b ↦ (blockSplitEquiv hd k' (hdisj b) (C b)).1,
         fun b ↦ (blockSplitEquiv hd k' (hdisj b) (C b)).2)
      invFun := fun p b ↦ (blockSplitEquiv hd k' (hdisj b)).symm (p.1 b, p.2 b)
      left_inv := fun C ↦ funext fun b ↦ (blockSplitEquiv hd k' (hdisj b)).left_inv (C b)
      right_inv := fun p ↦ Prod.ext
        (funext fun b ↦ congrArg Prod.fst ((blockSplitEquiv hd k' (hdisj b)).right_inv (p.1 b,
          p.2 b)))
        (funext fun b ↦ congrArg Prod.snd ((blockSplitEquiv hd k' (hdisj b)).right_inv (p.1 b,
          p.2 b))) }
  have hrecomb : ∀ (Ckept : KeptAll) (Cheld : HeldAll) (b : Fin T),
      eAll.symm (Ckept, Cheld) b = (blockSplitEquiv hd k' (hdisj b)).symm (Ckept b, Cheld b) :=
    fun _ _ _ ↦ rfl
  have hpmf_split : ∀ (Ckept : KeptAll) (Cheld : HeldAll),
      pC (eAll.symm (Ckept, Cheld)) =
        (∏ b : Fin T, keptBlockWeight hd pX1 pX pYhat W k'
          (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
          (P.activeSet S ((w : ℤ) - (b.val : ℤ))) (Ckept b)).toReal *
        (PMF.pi (fun b : Fin T ↦ heldBlockPMF hd pX1 pX pYhat W k' (hdisj b) (Ckept b))
          Cheld).toReal := fun Ckept Cheld ↦ by
    dsimp only [pC]
    rw [← ENNReal.toReal_mul, cfMultiBlockPMF_apply, PMF.pi_apply, ← Finset.prod_mul_distrib]
    exact congrArg ENNReal.toReal (Finset.prod_congr rfl fun b _ ↦ by
      rw [hrecomb, cfBlockCodebookPMF_blockSplitEquiv])
  let ω₀ := (cfJointPMF hd pX1 pX pYhat W).support_nonempty.some
  have hinner_le : ∀ (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (Ckept : KeptAll),
      (∑ Cheld : HeldAll, pC (eAll.symm (Ckept, Cheld)) * pY skip (eAll.symm (Ckept, Cheld)) yBlk *
          stageProd skip (eAll.symm (Ckept, Cheld)) yBlk) ≤
      (∑ Cheld : HeldAll, pC (eAll.symm (Ckept, Cheld)) * pY skip (eAll.symm (Ckept, Cheld)) yBlk) *
        B_bound := by
    intro yBlk Ckept
    let μHeld : PMF HeldAll :=
      PMF.pi fun b : Fin T ↦ heldBlockPMF hd pX1 pX pYhat W k' (hdisj b) (Ckept b)
    let Cheld₀ : HeldAll := μHeld.support_nonempty.some
    let C₀ : CFMultiBlockCodebook hd X Yhat T n M₁ L := eAll.symm (Ckept, Cheld₀)
    let wK : ℝ := (∏ b : Fin T, keptBlockWeight hd pX1 pX pYhat W k'
      (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
      (P.activeSet S ((w : ℤ) - (b.val : ℤ))) (Ckept b)).toReal
    have hinv : ∀ Cheld : HeldAll,
        (∀ b i, cfBlockPrevIdx (eAll.symm (Ckept, Cheld)) hL skip yBlk b i =
            cfBlockPrevIdx C₀ hL skip yBlk b i) ∧
        pY skip (eAll.symm (Ckept, Cheld)) yBlk = pY skip C₀ yBlk ∧
        (∀ l b, cfWaveCondTuple P S l (eAll.symm (Ckept, Cheld)) hL skip yBlk b =
            cfWaveCondTuple P S l C₀ hL skip yBlk b) := fun Cheld ↦ by
      obtain ⟨hp, ht, hc⟩ := multiBlockSplit_skip_invariance hd pX1 pX pYhat W P w S hS hL2 k'
        hM₁ m δcov yBlk Ckept Cheld Cheld₀
      exact ⟨hp, congrArg ENNReal.toReal ht, hc⟩
    have hrhs_norm : (∑ Cheld : HeldAll,
        pC (eAll.symm (Ckept, Cheld)) * pY skip (eAll.symm (Ckept, Cheld)) yBlk) =
        wK * pY skip C₀ yBlk := by
      have hterm : ∀ Cheld : HeldAll,
          pC (eAll.symm (Ckept, Cheld)) * pY skip (eAll.symm (Ckept, Cheld)) yBlk =
          (wK * pY skip C₀ yBlk) * (μHeld Cheld).toReal := fun Cheld ↦ by
        rw [hpmf_split Ckept Cheld, (hinv Cheld).2.1]; ring
      simp_rw [hterm, ← Finset.mul_sum, μHeld.sum_toReal_eq_one, mul_one]
    let g : ∀ b : Fin T, HeldBlock X Yhat n L (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
        (P.activeSet S ((w : ℤ) - (b.val : ℤ))) → ℝ := fun b h ↦
      if _ : (w : ℤ) + 1 - (b.val : ℤ) ∈ I_w then
        let l : ℤ := (w : ℤ) + 1 - (b.val : ℤ)
        F l (fun t ↦
          (fun i : ↥(P.activeSet S l) ↦
             (h.1 ⟨⟨i.val, activeSet_subset_relay P S l i.property⟩, i.property⟩).1 t,
           fun i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)} ↦ h.2
             ⟨i.val, by rw [show (w : ℤ) - (b.val : ℤ) = l - 1 by omega]; exact i.property⟩
             (cfBlockPrevIdx C₀ hL skip yBlk b i.val) t))
          (cfWaveCondTuple P S l C₀ hL skip yBlk b)
      else 1
    have hprod_eq : ∀ Cheld : HeldAll,
        stageProd skip (eAll.symm (Ckept, Cheld)) yBlk = ∏ b : Fin T, g b (Cheld b) :=
      fun Cheld ↦ by
        dsimp only [stageProd, I_w]
        rw [prod_I_w_eq_prod_univ w hw P.numStages (fun l hl0 hlw ↦
          F l (cfWaveActiveTuple P S l (eAll.symm (Ckept, Cheld)) hL skip yBlk k'
                (waveStageBlock w hw l hl0 hlw))
              (cfWaveCondTuple P S l (eAll.symm (Ckept, Cheld)) hL skip yBlk
                (waveStageBlock w hw l hl0 hlw)))]
        refine Finset.prod_congr rfl fun b _ ↦ ?_; dsimp only [g, I_w]; split_ifs with hb
        · have hl0 : 0 ≤ (w : ℤ) + 1 - (b.val : ℤ) := (Finset.mem_Icc.mp hb).1
          have hlw : (w : ℤ) + 1 - (b.val : ℤ) ≤ (w : ℤ) + 1 :=
            le_trans (Finset.mem_Icc.mp hb).2 (min_le_right _ _)
          have hbEq : waveStageBlock w hw ((w : ℤ) + 1 - (b.val : ℤ)) hl0 hlw = b :=
            Fin.ext (by simp only [waveStageBlock_val]; omega)
          rw [hbEq, (hinv Cheld).2.2 ((w : ℤ) + 1 - (b.val : ℤ)) b]; congr 1; funext t
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · simp only [cfWaveActiveTuple_def, hrecomb, blockSplitEquiv, Equiv.coe_fn_symm_mk]
            have hiX : i.val ∈ P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)) := i.property; simp [hiX]
          · simp only [cfWaveActiveTuple_def, hrecomb, blockSplitEquiv, Equiv.coe_fn_symm_mk,
              (hinv Cheld).1 b i.val]
            have hiY : i.val.val ∈ P.activeSet S ((w : ℤ) - (b.val : ℤ)) := by
              have : (w : ℤ) - (b.val : ℤ) = (w : ℤ) + 1 - (b.val : ℤ) - 1 := by omega
              rw [this]; exact i.property
            have hnotX : ¬(i.val.val ∈ P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)) ∧
                cfBlockPrevIdx C₀ hL skip yBlk b i.val = k' i.val) :=
              fun h ↦ Finset.disjoint_left.mp (hdisj b) h.1 hiY
            simp [hnotX, hiY]
        · rfl
    have hlhs_eq : (∑ Cheld : HeldAll, pC (eAll.symm (Ckept, Cheld)) *
          pY skip (eAll.symm (Ckept, Cheld)) yBlk *
            stageProd skip (eAll.symm (Ckept, Cheld)) yBlk) =
        (wK * pY skip C₀ yBlk) * ∏ b : Fin T,
          ∑ h : HeldBlock X Yhat n L (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
              (P.activeSet S ((w : ℤ) - (b.val : ℤ))),
            (heldBlockPMF hd pX1 pX pYhat W k' (hdisj b) (Ckept b) h).toReal * g b h := by
      have hterm : ∀ Cheld : HeldAll, pC (eAll.symm (Ckept, Cheld)) *
            pY skip (eAll.symm (Ckept, Cheld)) yBlk *
              stageProd skip (eAll.symm (Ckept, Cheld)) yBlk =
          (wK * pY skip C₀ yBlk) * ((μHeld Cheld).toReal * ∏ b : Fin T, g b (Cheld b)) :=
        fun Cheld ↦ by rw [hpmf_split Ckept Cheld, (hinv Cheld).2.1, hprod_eq Cheld]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact congrArg _ (pmf_pi_sum_toReal_mul_prod
        (fun b : Fin T ↦ heldBlockPMF hd pX1 pX pYhat W k' (hdisj b) (Ckept b)) g)
    let v : ∀ l : ℤ, Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) × Y (destNode d hd)
      := fun l ↦ if hl : 0 ≤ l ∧ l ≤ (w : ℤ) + 1 then
          cfWaveCondTuple P S l C₀ hL skip yBlk (waveStageBlock w hw l hl.1 hl.2)
        else fun _ ↦ (fun i ↦ ω₀.1 i.val, fun i ↦ ω₀.2.2 i.val, ω₀.2.1 (destNode d hd))
    let stageSum (l : ℤ) : ℝ :=
      ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
          (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
        (∏ i : ↥(P.activeSet S l), (PMF.pi (fun _ : Fin n ↦
            pX ⟨i.val, activeSet_subset_relay P S l i.property⟩) (fun t ↦ (u t).1 i)).toReal) *
          (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
            (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
              (fun t ↦ (v l t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
              (fun t ↦ (u t).2 i)).toReal) * F l u (v l)
    have hprod_le : (∏ b : Fin T,
        ∑ h : HeldBlock X Yhat n L (P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)))
            (P.activeSet S ((w : ℤ) - (b.val : ℤ))),
          (heldBlockPMF hd pX1 pX pYhat W k' (hdisj b) (Ckept b) h).toReal * g b h) ≤ B_bound := by
      refine le_trans (le_of_eq ?_) (hB v)
      have hIw_eq : (∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)), stageSum l) =
          ∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)),
            if _ : 0 ≤ l ∧ l ≤ (w : ℤ) + 1 then stageSum l else 1 :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hl0 := (Finset.mem_Icc.mp hl).1
          have hlw := le_trans (Finset.mem_Icc.mp hl).2 (min_le_right _ _)
          simp only [hl0, hlw, and_self, ↓reduceDIte]
      change _ = ∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)), stageSum l
      rw [hIw_eq, prod_I_w_eq_prod_univ w hw P.numStages (fun l _ _ ↦ stageSum l)]
      refine Finset.prod_congr rfl fun b _ ↦ ?_; split_ifs with hb
      · have hl0 : 0 ≤ (w : ℤ) + 1 - (b.val : ℤ) := (Finset.mem_Icc.mp hb).1
        have hlw : (w : ℤ) + 1 - (b.val : ℤ) ≤ (w : ℤ) + 1 :=
          le_trans (Finset.mem_Icc.mp hb).2 (min_le_right _ _)
        have hbEq : waveStageBlock w hw ((w : ℤ) + 1 - (b.val : ℤ)) hl0 hlw = b :=
          Fin.ext (by simp only [waveStageBlock_val]; omega)
        have hv_l : v ((w : ℤ) + 1 - (b.val : ℤ)) =
            cfWaveCondTuple P S ((w : ℤ) + 1 - (b.val : ℤ)) C₀ hL skip yBlk b := by
          simp only [v, hl0, hlw, and_self, ↓reduceDIte, hbEq]
        have hC₀_rx : ∀ (i : {i : relayNodes d // i.val ∈ P.activeSet S ((w : ℤ) - (b.val : ℤ))}),
            (C₀ b).relayX i.val (cfBlockPrevIdx C₀ hL skip yBlk b i.val) =
            (Ckept b).2.1 i.val ⟨cfBlockPrevIdx C₀ hL skip yBlk b i.val,
              fun h ↦ Finset.disjoint_left.mp (activeSet_disjoint P S
                (l₁ := (w : ℤ) + 1 - (b.val : ℤ)) (l₂ := (w : ℤ) - (b.val : ℤ))
                (by omega)) h.1 i.property⟩ := fun i ↦ by
          have hnotX : ¬(i.val.val ∈ P.activeSet S ((w : ℤ) + 1 - (b.val : ℤ)) ∧
              cfBlockPrevIdx C₀ hL skip yBlk b i.val = k' i.val) :=
            fun h ↦ Finset.disjoint_left.mp (hdisj b) h.1 i.property
          simp only [C₀, hrecomb, blockSplitEquiv, Equiv.coe_fn_symm_mk, hnotX, ↓reduceDIte]
        dsimp only [stageSum]
        rw [hv_l, ← waveBlock_inner_sum_eq hd pX1 pX pYhat W P w S k' hL skip yBlk b (Ckept b)
          C₀ hC₀_rx (fun u ↦ F ((w : ℤ) + 1 - (b.val : ℤ)) u
            (cfWaveCondTuple P S ((w : ℤ) + 1 - (b.val : ℤ)) C₀ hL skip yBlk b))]
        exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (by simp only [g, I_w, hb, ↓reduceDIte])
      · simp only [g, I_w, hb, ↓reduceDIte, mul_one,
          (heldBlockPMF hd pX1 pX pYhat W k' (hdisj b) (Ckept b)).sum_toReal_eq_one]
    rw [hlhs_eq, hrhs_norm]
    exact mul_le_mul_of_nonneg_left hprod_le
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  calc _ ≤ ∑ yBlk, ∑ C, pC C * pY skip C yBlk * stageProd skip C yBlk := hdrop
    _ = ∑ yBlk, ∑ Ckept : KeptAll, ∑ Cheld : HeldAll,
          pC (eAll.symm (Ckept, Cheld)) * pY skip (eAll.symm (Ckept, Cheld)) yBlk *
            stageProd skip (eAll.symm (Ckept, Cheld)) yBlk :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
    _ ≤ ∑ yBlk, ∑ Ckept : KeptAll,
          (∑ Cheld : HeldAll,
            pC (eAll.symm (Ckept, Cheld)) * pY skip (eAll.symm (Ckept, Cheld)) yBlk) * B_bound :=
        Finset.sum_le_sum fun yBlk _ ↦ Finset.sum_le_sum fun Ckept _ ↦ hinner_le yBlk Ckept
    _ = (∑ C, ∑ yBlk, pC C * pY skip C yBlk) * B_bound := by
        simp_rw [← Finset.sum_mul]
        refine congrArg (· * B_bound) ?_
        symm; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Equiv.sum_comp eAll.symm,
          Fintype.sum_prod_type]
    _ = B_bound := by rw [cfEnsemble_total_prob_eq_one, one_mul]

end MainWaveTheorem

end PrivateMultiBlockSplit

end WaveCoupling

/-! ### 4. Phase-2 unused-source-codeword independence -/

section UnusedSourceIndependence

/-- Tuple of all relay inputs, selected relay compression codewords, and destination outputs
available in block `b` during Phase-2 source decoding. -/
def cfSrcKnownTuple {d T n M₁ : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    {L : relayNodes d → ℕ} (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
    (hL : ∀ i, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) :
    Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd) :=
  fun t ↦ (fun i ↦ (C b).relayX ⟨i.val, i.property⟩
      (cfBlockPrevIdx C hL compress yBlk b ⟨i.val, i.property⟩) t,
    fun i ↦ cfBlockYhat C hL compress yBlk b t i.val, yBlk b t (destNode d hd))

/-- Definitional unfolding of `cfSrcKnownTuple`. -/
lemma cfSrcKnownTuple_def {d T n M₁ : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    {L : relayNodes d → ℕ} (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
    (hL : ∀ i, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) (b : Fin T) :
    cfSrcKnownTuple hd C hL compress yBlk b =
      fun t ↦
        (fun i : ↥(relayNodes d) ↦ (C b).relayX ⟨i.val, i.property⟩
            (cfBlockPrevIdx C hL compress yBlk b ⟨i.val, i.property⟩) t,
         fun i : {i : relayNodes d // i.val ∈ relayNodes d} ↦
            cfBlockYhat C hL compress yBlk b t i.val, yBlk b t (destNode d hd)) := by rfl

private abbrev SrcRest {d : ℕ} (hd : 3 ≤ d) (X Yhat : Fin d → Type*) (T n M₁ : ℕ)
    (L : relayNodes d → ℕ) (bT : Fin T) (m' : Fin M₁) :=
  ({b : Fin T // b ≠ bT} → CFBlockCodebook hd X Yhat n M₁ L) ×
  ({m₀ : Fin M₁ // m₀ ≠ m'} → Fin n → X (sourceNode d hd)) ×
  (∀ i : relayNodes d, Fin (L i) → Fin n → X i.val) ×
  (∀ i : relayNodes d, Fin (L i) → Fin (L i) → Fin n → Yhat i.val)

private def multiBlockSplitSrcEquiv {d T n M₁ : ℕ} (hd : 3 ≤ d) {X Yhat : Fin d → Type*}
    {L : relayNodes d → ℕ} (bT : Fin T) (m' : Fin M₁) :
    CFMultiBlockCodebook hd X Yhat T n M₁ L ≃
      (Fin n → X (sourceNode d hd)) × SrcRest hd X Yhat T n M₁ L bT m' where
  toFun C := ((C bT).src m', (fun b ↦ C b.val, fun m₀ ↦ (C bT).src m₀.val, (C bT).relayX,
    (C bT).relayYhat))
  invFun p b :=
    if hb : b = bT then
      { src := fun m₀ ↦ if hm : m₀ = m' then p.1 else p.2.2.1 ⟨m₀, hm⟩
        relayX := p.2.2.2.1, relayYhat := p.2.2.2.2 }
    else p.2.1 ⟨b, hb⟩
  left_inv C := funext fun b ↦ by
    dsimp only; split_ifs with hb
    · subst hb; ext m₀ t
      · dsimp only; split_ifs with hm
        · rw [hm]
        · rfl
      · rfl
      · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨x₀, ⟨Cother, srcOther, rx, ry⟩⟩
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by simp) (by simp))))
    · funext ⟨b, hb⟩; simp [hb]
    · funext ⟨m₀, hm₀⟩; simp [hm₀]

section WrongSourceTheorems

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- **Phase-2 unused-source-codeword independence**: for any active block `b₀ : Fin B` with
`b₀.val < T`, any wrong message `m' ≠ m b₀`, and any observable `G` of `(C ⟨b₀.val, hb₀⟩).src m'`
and `cfSrcKnownTuple`, the multi-block ensemble expectation equals the expectation after averaging
the wrong source codeword independently over `PMF.pi (fun _ ↦ pX1)`. -/
theorem cfEnsemble_wrongSource_eq {T n M₁ B : ℕ} {L : relayNodes d → ℕ}
    (hL : ∀ i, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (b₀ : Fin B) (hb₀ : b₀.val < T)
    (m' : Fin M₁) (hm' : m' ≠ m b₀)
    (G : (Fin n → X (sourceNode d hd)) →
      (Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd)) → ℝ) :
    (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal *
            G ((C ⟨b₀.val, hb₀⟩).src m')
              (cfSrcKnownTuple hd C hL compress yBlk ⟨b₀.val, hb₀⟩)) =
    (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal *
            ∑ x₀ : Fin n → X (sourceNode d hd),
              (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal *
                G x₀ (cfSrcKnownTuple hd C hL compress yBlk ⟨b₀.val, hb₀⟩)) := by
  let bT : Fin T := ⟨b₀.val, hb₀⟩
  let e := multiBlockSplitSrcEquiv (n := n) (X := X) (Yhat := Yhat) (L := L) hd bT m'
  let pC (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) : ℝ :=
    (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal
  let pY (C : CFMultiBlockCodebook hd X Yhat T n M₁ L)
      (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i) : ℝ :=
    (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal
  let restWeight : SrcRest hd X Yhat T n M₁ L bT m' → ℝ≥0∞ := fun rest ↦
    (∏ b : {b : Fin T // b ≠ bT}, cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L (rest.1 b)) *
      ((∏ m₀ : {m₀ : Fin M₁ // m₀ ≠ m'}, PMF.pi (fun _ : Fin n ↦ pX1) (rest.2.1 m₀)) *
        (∏ i : relayNodes d, ∏ kP : Fin (L i),
          PMF.pi (fun _ : Fin n ↦ pX i) (rest.2.2.1 i kP) *
            ∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
              (rest.2.2.1 i kP) (rest.2.2.2 i kP kC)))
  have hpmf : ∀ (x₀ : Fin n → X (sourceNode d hd)) (rest : SrcRest hd X Yhat T n M₁ L bT m'),
      pC (e.symm (x₀, rest)) =
        (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal * (restWeight rest).toReal := fun x₀ rest ↦ by
    dsimp only [pC]; rw [← ENNReal.toReal_mul]; congr 1
    rw [cfMultiBlockPMF_apply, prod_univ_split_point bT]
    have hother : (∏ b : {b : Fin T // b ≠ bT},
        cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L (e.symm (x₀, rest) b.val)) =
        ∏ b : {b : Fin T // b ≠ bT}, cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L (rest.1 b) :=
      Finset.prod_congr rfl fun b _ ↦ by
        simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk, b.property, ↓reduceDIte]
    have hbt : cfBlockCodebookPMF hd pX1 pX pYhat W n M₁ L (e.symm (x₀, rest) bT) =
        PMF.pi (fun _ : Fin n ↦ pX1) x₀ *
          ((∏ m₀ : {m₀ : Fin M₁ // m₀ ≠ m'}, PMF.pi (fun _ : Fin n ↦ pX1) (rest.2.1 m₀)) *
            (∏ i : relayNodes d, ∏ kP : Fin (L i), PMF.pi (fun _ : Fin n ↦ pX i) (rest.2.2.1 i kP) *
              ∏ kC : Fin (L i), dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
                (rest.2.2.1 i kP) (rest.2.2.2 i kP kC))) := by
      rw [cfBlockCodebookPMF_apply, prod_univ_split_point m']
      have hsrc1 : (∏ m₀ : {m₀ : Fin M₁ // m₀ ≠ m'},
          PMF.pi (fun _ : Fin n ↦ pX1) ((e.symm (x₀, rest) bT).src m₀.val)) =
          ∏ m₀ : {m₀ : Fin M₁ // m₀ ≠ m'}, PMF.pi (fun _ : Fin n ↦ pX1) (rest.2.1 m₀) :=
        Finset.prod_congr rfl fun m₀ _ ↦ by
          simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, m₀.property]
      rw [hsrc1]; simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]; ac_rfl
    rw [hother, hbt]; dsimp only [restWeight]; ac_rfl
  have hinv : ∀ (x₁ x₂ : Fin n → X (sourceNode d hd)) (rest : SrcRest hd X Yhat T n M₁ L bT m')
      (yBlk : Fin T → Fin n → ∀ i : Fin d, Y i),
      pY (e.symm (x₁, rest)) yBlk = pY (e.symm (x₂, rest)) yBlk ∧
      cfSrcKnownTuple hd (e.symm (x₁, rest)) hL compress yBlk bT =
        cfSrcKnownTuple hd (e.symm (x₂, rest)) hL compress yBlk bT := fun x₁ x₂ rest yBlk ↦ by
    have hX : ∀ b, (e.symm (x₁, rest) b).relayX = (e.symm (x₂, rest) b).relayX := fun _ ↦ by
      simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
    have hYh : ∀ b, (e.symm (x₁, rest) b).relayYhat = (e.symm (x₂, rest) b).relayYhat := fun _ ↦ by
      simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
    obtain ⟨hprev, hcurr⟩ := cfBlockIdx_eq_of_step (C₁ := e.symm (x₁, rest))
      (C₂ := e.symm (x₂, rest)) (c₁ := compress) (c₂ := compress) hL yBlk fun b i hp ↦ by
        rw [cfBlockCurrIdx_def, cfBlockCurrIdx_def, hp, hX, hYh]
    have hinput : ∀ b, cfBlockInput hd (e.symm (x₁, rest)) hL compress hM₁ m yBlk b =
        cfBlockInput hd (e.symm (x₂, rest)) hL compress hM₁ m yBlk b := fun b ↦
      funext fun _ ↦ funext fun i ↦ by
        rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hR | rfl
        · simp only [cfBlockInput_source]
          by_cases hb : b = bT
          · subst hb
            have hne : (if hb' : bT.val < B then m ⟨bT.val, hb'⟩ else ⟨0, hM₁⟩) ≠ m' := by
              simp only [show bT.val < B from b₀.isLt, ↓reduceDIte]; exact hm'.symm
            simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, hne]
          · simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk, hb, ↓reduceDIte]
        · simp only [cfBlockInput_relay, hR, hX b, hprev b ⟨i, hR⟩]
        · simp
    refine ⟨congrArg ENNReal.toReal (by
              rw [cfBlockTrajectoryPMF_apply, cfBlockTrajectoryPMF_apply]
              exact Finset.prod_congr rfl fun b _ ↦ by rw [hinput b]),
            funext fun _ ↦ Prod.ext
              (funext fun i ↦ by
                simp only [cfSrcKnownTuple_def, hX bT, hprev bT ⟨i.val, i.property⟩])
              (Prod.ext (funext fun i ↦ by
                simp only [cfSrcKnownTuple_def, cfBlockYhat_def, hYh bT, hprev bT i.val,
                  hcurr bT i.val]) rfl)⟩
  change (∑ C, ∑ yBlk, pC C * pY C yBlk * G ((C bT).src m')
      (cfSrcKnownTuple hd C hL compress yBlk bT)) =
    ∑ C, ∑ yBlk, pC C * pY C yBlk * ∑ x₀, (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal *
      G x₀ (cfSrcKnownTuple hd C hL compress yBlk bT)
  rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
  refine Finset.sum_congr rfl fun yBlk _ ↦ ?_
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  symm; rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]; symm
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  let x₀Def : Fin n → X (sourceNode d hd) := (PMF.pi fun _ : Fin n ↦ pX1).support_nonempty.some
  let wRest : ℝ := (restWeight rest).toReal * pY (e.symm (x₀Def, rest)) yBlk
  let vRest := cfSrcKnownTuple hd (e.symm (x₀Def, rest)) hL compress yBlk bT
  trans wRest * ∑ x₀, (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal * G x₀ vRest
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    obtain ⟨ht, hk⟩ := hinv x₀ x₀Def rest yBlk
    have hsrc_at : (e.symm (x₀, rest) bT).src m' = x₀ := by
      simp only [e, multiBlockSplitSrcEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    rw [hpmf x₀ rest, ht, hk, hsrc_at]; dsimp only [wRest, vRest]; ring
  · symm
    have hterm : ∀ x₀, pC (e.symm (x₀, rest)) * pY (e.symm (x₀, rest)) yBlk *
          (∑ x₀', (PMF.pi (fun _ : Fin n ↦ pX1) x₀').toReal *
            G x₀' (cfSrcKnownTuple hd (e.symm (x₀, rest)) hL compress yBlk bT)) =
        (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal *
          (wRest * ∑ x₀', (PMF.pi (fun _ : Fin n ↦ pX1) x₀').toReal * G x₀' vRest) := fun x₀ ↦ by
      obtain ⟨ht, hk⟩ := hinv x₀ x₀Def rest yBlk
      rw [hpmf x₀ rest, ht, hk]; dsimp only [wRest, vRest]; ring
    simp_rw [hterm, ← Finset.sum_mul, (PMF.pi fun _ : Fin n ↦ pX1).sum_toReal_eq_one, one_mul]

/-- Upper-bound corollary of `cfEnsemble_wrongSource_eq`: if the independent `pX1^n`-average of
`G · v` is at most `B_bound` for every conditioning tuple `v`, then the multi-block ensemble
expectation of `G ((C ⟨b₀.val, hb₀⟩).src m') (cfSrcKnownTuple ...)` is at most `B_bound`. -/
theorem cfEnsemble_wrongSource_le {T n M₁ B : ℕ} {L : relayNodes d → ℕ}
    (hL : ∀ i, 0 < L i) (compress : CFCompressRule X Y Yhat T n L)
    (hM₁ : 0 < M₁) (m : Fin B → Fin M₁) (b₀ : Fin B) (hb₀ : b₀.val < T)
    (m' : Fin M₁) (hm' : m' ≠ m b₀)
    (G : (Fin n → X (sourceNode d hd)) →
      (Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd)) → ℝ)
    {B_bound : ℝ}
    (hG : ∀ v : Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd),
      (∑ x₀ : Fin n → X (sourceNode d hd),
        (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal * G x₀ v) ≤ B_bound) :
    (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal *
            G ((C ⟨b₀.val, hb₀⟩).src m')
              (cfSrcKnownTuple hd C hL compress yBlk ⟨b₀.val, hb₀⟩)) ≤ B_bound := by
  rw [cfEnsemble_wrongSource_eq hd pX1 pX pYhat W hL compress hM₁ m b₀ hb₀ m' hm' G]
  have hle : (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
      ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
        (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
          (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal *
            ∑ x₀, (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal *
              G x₀ (cfSrcKnownTuple hd C hL compress yBlk ⟨b₀.val, hb₀⟩)) ≤
      (∑ C : CFMultiBlockCodebook hd X Yhat T n M₁ L,
        ∑ yBlk : Fin T → Fin n → ∀ i : Fin d, Y i,
          (cfMultiBlockPMF hd pX1 pX pYhat W T n M₁ L C).toReal *
            (cfBlockTrajectoryPMF hd W C hL compress hM₁ m yBlk).toReal) * B_bound := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_left (hG _) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simpa only [cfEnsemble_total_prob_eq_one, one_mul] using hle

end WrongSourceTheorems
end UnusedSourceIndependence
end PaperLib.InformationTheory
end
