module

public import PaperLib.InformationTheory.Entropy.StrongTypicalityCovering
public import PaperLib.InformationTheory.ChannelCapacity.Relay.LayeredPartitionEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Block Multivariate Markov Covering for Compress-Forward Relay Networks

Single-block random covering selector, leave-one-out coupling, single-block compress-forward
outcome distribution, and the multivariate Markov covering lemma for $d$-node discrete memoryless
relay networks ($3 \le d$), proved under standard Lean axioms.

## Main declarations

- `PaperLib.InformationTheory.cfRelayCompressIdx`,
  `PaperLib.InformationTheory.cfRelayCompressIdx_def`,
  `PaperLib.InformationTheory.cfRelayCompressIdxSkip`,
  `PaperLib.InformationTheory.cfRelayCompressIdxSkip_def`,
  `PaperLib.InformationTheory.cfRelayCompressIdxSkip_ne`,
  `PaperLib.InformationTheory.cfRelayCompressIdxSkip_congr`,
  `PaperLib.InformationTheory.cfRelayCompressIdx_eq_cfRelayCompressIdxSkip`.
- `PaperLib.InformationTheory.cfSingleBlockOutcomePMF`,
  `PaperLib.InformationTheory.cfSingleBlockOutcomePMF_def`,
  `PaperLib.InformationTheory.cfSingleBlockOutcomePMF_map_xy`,
  `PaperLib.InformationTheory.cfSingleBlockNotTypicalProb`,
  `PaperLib.InformationTheory.cfSingleBlockNotTypicalProb_def`,
  `PaperLib.InformationTheory.cfSingleBlockNotTypicalProb_nonneg`.
- `PaperLib.InformationTheory.cf_singleBlock_not_strongTypical_tendsto_zero`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Set Filter Topology

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Relay covering selector and leave-one-out variant -/

section RelaySelector

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd)))
  (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- First compression codebook index `k : Fin L` at relay `i` whose codeword `c k` is jointly
`δcov`-strongly typical with `(x, y)` under the relay triple marginal of `cfJointPMF`. -/
def cfRelayCompressIdx (i : relayNodes d) {n L : ℕ} (hL : 0 < L) (δcov : ℝ)
    (x : Fin n → X i.val) (y : Fin n → Y i.val) (c : Fin L → Fin n → Yhat i.val) : Fin L := by
  classical
  exact firstMatchIdx hL (fun k : Fin L ↦
    (fun t : Fin n ↦ (x t, y t, c k t)) ∈
      strongTypicalSet
        ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov)

/-- Definitional unfolding of `cfRelayCompressIdx`. -/
lemma cfRelayCompressIdx_def (i : relayNodes d) {n L : ℕ} (hL : 0 < L) (δcov : ℝ)
    (x : Fin n → X i.val) (y : Fin n → Y i.val) (c : Fin L → Fin n → Yhat i.val)
    [DecidablePred fun k : Fin L ↦
      (fun t : Fin n ↦ (x t, y t, c k t)) ∈
        strongTypicalSet
          ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov] :
    cfRelayCompressIdx hd pX1 pX pYhat W i hL δcov x y c =
      firstMatchIdx hL (fun k : Fin L ↦
        (fun t : Fin n ↦ (x t, y t, c k t)) ∈
          strongTypicalSet
            ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
                (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov) := by
  unfold cfRelayCompressIdx
  congr!

/-- Leave-one-out variant of `cfRelayCompressIdx` skipping codebook index `k'`. -/
def cfRelayCompressIdxSkip (i : relayNodes d) {n L : ℕ} (hL : 2 ≤ L) (k' : Fin L) (δcov : ℝ)
    (x : Fin n → X i.val) (y : Fin n → Y i.val) (c : Fin L → Fin n → Yhat i.val) : Fin L := by
  classical
  exact firstMatchIdxSkip hL k' (fun k : Fin L ↦
    (fun t : Fin n ↦ (x t, y t, c k t)) ∈
      strongTypicalSet
        ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov)

/-- Definitional unfolding of `cfRelayCompressIdxSkip`. -/
lemma cfRelayCompressIdxSkip_def (i : relayNodes d) {n L : ℕ} (hL : 2 ≤ L) (k' : Fin L)
    (δcov : ℝ) (x : Fin n → X i.val) (y : Fin n → Y i.val) (c : Fin L → Fin n → Yhat i.val)
    [DecidablePred fun k : Fin L ↦
      (fun t : Fin n ↦ (x t, y t, c k t)) ∈
        strongTypicalSet
          ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov] :
    cfRelayCompressIdxSkip hd pX1 pX pYhat W i hL k' δcov x y c =
      firstMatchIdxSkip hL k' (fun k : Fin L ↦
        (fun t : Fin n ↦ (x t, y t, c k t)) ∈
          strongTypicalSet
            ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
                (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov) := by
  unfold cfRelayCompressIdxSkip
  congr!

/-- `cfRelayCompressIdxSkip` never selects the skipped index `k'`. -/
@[simp] theorem cfRelayCompressIdxSkip_ne (i : relayNodes d) {n L : ℕ} (hL : 2 ≤ L) (k' : Fin L)
    (δcov : ℝ) (x : Fin n → X i.val) (y : Fin n → Y i.val) (c : Fin L → Fin n → Yhat i.val) :
    cfRelayCompressIdxSkip hd pX1 pX pYhat W i hL k' δcov x y c ≠ k' := by
  classical
  rw [cfRelayCompressIdxSkip_def]
  exact firstMatchIdxSkip_ne hL k' _

/-- `cfRelayCompressIdxSkip` agrees on any two codebooks `c` and `c'` that coincide away from
`k'`. -/
theorem cfRelayCompressIdxSkip_congr (i : relayNodes d) {n L : ℕ} (hL : 2 ≤ L) (k' : Fin L)
    (δcov : ℝ) (x : Fin n → X i.val) (y : Fin n → Y i.val)
    {c c' : Fin L → Fin n → Yhat i.val} (h : ∀ j : Fin L, j ≠ k' → c j = c' j) :
    cfRelayCompressIdxSkip hd pX1 pX pYhat W i hL k' δcov x y c =
      cfRelayCompressIdxSkip hd pX1 pX pYhat W i hL k' δcov x y c' := by
  classical
  rw [cfRelayCompressIdxSkip_def, cfRelayCompressIdxSkip_def]
  exact firstMatchIdxSkip_congr hL k' _ _ fun j hj ↦ by rw [h j hj]

/-- Leave-one-out coupling: whenever `cfRelayCompressIdx` avoids `k'`, it coincides with
`cfRelayCompressIdxSkip`. -/
theorem cfRelayCompressIdx_eq_cfRelayCompressIdxSkip (i : relayNodes d) {n L : ℕ} (hL : 2 ≤ L)
    (k' : Fin L) (δcov : ℝ) (x : Fin n → X i.val) (y : Fin n → Y i.val)
    (c : Fin L → Fin n → Yhat i.val)
    (hne : cfRelayCompressIdx hd pX1 pX pYhat W i (by omega) δcov x y c ≠ k') :
    cfRelayCompressIdx hd pX1 pX pYhat W i (by omega) δcov x y c =
      cfRelayCompressIdxSkip hd pX1 pX pYhat W i hL k' δcov x y c := by
  classical
  rw [cfRelayCompressIdx_def] at hne ⊢
  rw [cfRelayCompressIdxSkip_def]
  exact firstMatchIdx_eq_firstMatchIdxSkip hL k' _ hne

end RelaySelector

/-! ### Single-block compress-forward outcome distribution and atypicality probability -/

section SingleBlockOutcome

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd)))
  (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- Single-block compress-forward joint outcome distribution generated by independent length-`n`
draws of `(X, Y)` followed by independent per-relay compression codebooks drawn from
`cfYhatGivenX` and selected via `cfRelayCompressIdx`. -/
def cfSingleBlockOutcomePMF {n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i) (δcov : ℝ) :
    PMF (Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :=
  (PMF.pi fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W).bind fun xy ↦
    (PMF.pi fun i : relayNodes d ↦
      PMF.pi fun _ : Fin (L i) ↦
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)).map fun c t ↦
      ((xy t).1, (xy t).2, fun i ↦
        c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
          (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)

/-- Definitional unfolding of `cfSingleBlockOutcomePMF`. -/
lemma cfSingleBlockOutcomePMF_def {n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i) (δcov : ℝ) :
    cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov =
      (PMF.pi fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W).bind fun xy ↦
        (PMF.pi fun i : relayNodes d ↦
          PMF.pi fun _ : Fin (L i) ↦
            dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)).map fun c t ↦
          ((xy t).1, (xy t).2, fun i ↦
            c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
              (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t) := by rfl

/-- Projecting `cfSingleBlockOutcomePMF` onto `(X, Y)` recovers the length-`n` i.i.d. distribution
`PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W)`. -/
@[simp] theorem cfSingleBlockOutcomePMF_map_xy {n : ℕ} {L : relayNodes d → ℕ}
    (hL : ∀ i, 0 < L i) (δcov : ℝ) :
    (cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov).map
      (fun ω t ↦ ((ω t).1, (ω t).2.1)) =
      PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) := by
  rw [cfSingleBlockOutcomePMF_def, PMF.map_bind]
  have h1 : (fun xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ↦
      ((PMF.pi fun i : relayNodes d ↦
        PMF.pi fun _ : Fin (L i) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)).map
        fun c t ↦ ((xy t).1, (xy t).2, fun i ↦
          c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
            (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)).map
        (fun ω t ↦ ((ω t).1, (ω t).2.1))) = PMF.pure := by
    funext xy; rw [PMF.map_comp]; exact PMF.map_const _ xy
  rw [h1, PMF.bind_pure]

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

/-- Probability that the single-block compress-forward outcome fails to lie in
`strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout`. -/
def cfSingleBlockNotTypicalProb {n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i)
    (δcov δout : ℝ) : ℝ := by
  classical
  exact ∑ ω : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val),
    if ω ∉ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then
      (cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov ω).toReal
    else 0

/-- Definitional unfolding of `cfSingleBlockNotTypicalProb`. -/
lemma cfSingleBlockNotTypicalProb_def {n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i)
    (δcov δout : ℝ)
    [DecidablePred (· ∈ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout)] :
    cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) hL δcov δout =
      ∑ ω : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val),
        if ω ∉ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then
          (cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov ω).toReal
        else 0 := by
  unfold cfSingleBlockNotTypicalProb
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ω ∈ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout <;> simp [h]

/-- `cfSingleBlockNotTypicalProb` is nonnegative. -/
theorem cfSingleBlockNotTypicalProb_nonneg {n : ℕ} {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i)
    (δcov δout : ℝ) :
    0 ≤ cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) hL δcov δout := by
  classical
  rw [cfSingleBlockNotTypicalProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

end SingleBlockOutcome

/-! ### Private helper lemmas for finite PMF expectations and prefix factorizations -/

section PrivatePMFHelpers

private lemma sum_toReal_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  have hterm : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma sum_toReal_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hterm : ∀ b : β, ((p.map f) b).toReal =
      ∑ a : α, if b = f a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs <;> simp [PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pmf_map_apply_equiv {α β : Type*} (p : PMF α) (e : α ≃ β) (a : α) :
    p.map e (e a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [e.injective.ne ha'.symm]

private def piFinSnocEquiv {k : ℕ} {α : Fin (k + 1) → Type*} :
    (∀ j : Fin (k + 1), α j) ≃ (∀ j : Fin k, α j.castSucc) × α (Fin.last k) where
  toFun f := (fun j ↦ f j.castSucc, f (Fin.last k))
  invFun p j := Fin.lastCases p.2 p.1 j
  left_inv f := funext fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (by simp)

private lemma sum_toReal_pi_fin_snoc {k : ℕ} {α : Fin (k + 1) → Type*} [∀ j, Fintype (α j)]
    (μ : ∀ j : Fin (k + 1), PMF (α j)) (g : (∀ j : Fin (k + 1), α j) → ℝ) :
    ∑ c : ∀ j : Fin (k + 1), α j, (PMF.pi μ c).toReal * g c =
      ∑ c0 : ∀ j : Fin k, α j.castSucc,
        (PMF.pi (fun j : Fin k ↦ μ j.castSucc) c0).toReal *
          ∑ c1 : α (Fin.last k),
            (μ (Fin.last k) c1).toReal * g (piFinSnocEquiv.symm (c0, c1)) := by
  rw [← Equiv.sum_comp piFinSnocEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c0 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c1 _ ↦ ?_
  have hpi : PMF.pi μ (piFinSnocEquiv.symm (c0, c1)) =
      PMF.pi (fun j : Fin k ↦ μ j.castSucc) c0 * μ (Fin.last k) c1 := by
    rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun _ _ ↦ by simp [piFinSnocEquiv]
    · simp [piFinSnocEquiv]
  rw [hpi, ENNReal.toReal_mul, mul_assoc]

private lemma sum_toReal_pi_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {α : ι₂ → Type*} [∀ i, Fintype (α i)]
    (e : ι₁ ≃ ι₂) (μ : ∀ i : ι₂, PMF (α i)) (g : (∀ i : ι₂, α i) → ℝ) :
    ∑ c : ∀ i : ι₂, α i, (PMF.pi μ c).toReal * g c =
      ∑ c' : ∀ j : ι₁, α (e j),
        (PMF.pi (fun j : ι₁ ↦ μ (e j)) c').toReal *
          g ((Equiv.piCongrLeft' α e.symm).symm c') := by
  let eqv : (∀ j : ι₁, α (e j)) ≃ (∀ i : ι₂, α i) := (Equiv.piCongrLeft' α e.symm).symm
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  have hpi : PMF.pi μ (eqv c') = PMF.pi (fun j : ι₁ ↦ μ (e j)) c' := by
    rw [PMF.pi_apply, PMF.pi_apply]
    refine (Equiv.prod_comp e _).symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
    have h1 : eqv c' (e j) = c' j := by
      have h2 := Equiv.piCongrLeft'_apply α e.symm (eqv c') j
      have h3 : Equiv.piCongrLeft' α e.symm (eqv c') = c' :=
        (Equiv.piCongrLeft' α e.symm).apply_symm_apply c'
      rw [h3] at h2
      simpa using h2.symm
    rw [h1]
  rw [hpi]

private lemma pmf_pi_map_prefix {ι : Type*} [Fintype ι] {m k : ℕ}
    (e : Fin m ≃ ι) (hk : k ≤ m) {α : ι → Type*} (μ : ∀ i : ι, PMF (α i))
    (z : ∀ j : Fin k, α (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) :
    ((PMF.pi μ).map fun f (j : Fin k) ↦ f (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) z =
      ∏ j : Fin k, μ (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) (z j) := by
  classical
  let P : ι → Prop := fun i ↦ (e.symm i).val < k
  rw [PMF.map_apply]
  trans ∑' p : (∀ i : {i // P i}, α i.val) × (∀ i : {i // ¬P i}, α i.val),
      if z = (fun j : Fin k ↦ p.1 ⟨e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [P]⟩) then
        PMF.pi (fun i : {i // P i} ↦ μ i.val) p.1 * PMF.pi (fun i : {i // ¬P i} ↦ μ i.val) p.2
      else 0
  · refine (Equiv.tsum_eq (piSubtypeSplitEquiv P).symm _).symm.trans (tsum_congr fun p ↦ ?_)
    have hfun : (fun j : Fin k ↦ (piSubtypeSplitEquiv P).symm p
        (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) =
        (fun j : Fin k ↦ p.1 ⟨e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [P]⟩) :=
      funext fun j ↦ piSubtypeSplitEquiv_symm_apply_pos P p (by simp [P])
    rw [hfun]
    split_ifs with hz
    · rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Fintype.prod_subtype_mul_prod_subtype (p := P)]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr (by ext x; simp) fun i _ ↦ piSubtypeSplitEquiv_symm_apply_pos P p
            i.property ▸
          rfl)
        (Finset.prod_congr (by ext x; simp) fun i _ ↦ piSubtypeSplitEquiv_symm_apply_neg P p
            i.property ▸
          rfl)
    · rfl
  · refine (tsum_prod (f := fun u v ↦
      if z = (fun j : Fin k ↦ u ⟨e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [P]⟩) then
        PMF.pi (fun i : {i // P i} ↦ μ i.val) u * PMF.pi (fun i : {i // ¬P i} ↦ μ i.val) v
      else 0)).trans ?_
    trans ∑' u : ∀ i : {i // P i}, α i.val,
        if z = (fun j : Fin k ↦ u ⟨e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [P]⟩) then
          PMF.pi (fun i : {i // P i} ↦ μ i.val) u
        else 0
    · refine tsum_congr fun u ↦ ?_
      split_ifs with hz
      · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      · simp
    · let eqv : Fin k ≃ {i : ι // P i} :=
        { toFun := fun j ↦ ⟨e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [P]⟩
          invFun := fun i ↦ ⟨(e.symm i.val).val, i.property⟩
          left_inv := fun j ↦ Fin.ext (by simp)
          right_inv := fun i ↦ Subtype.ext (by simp) }
      let eqvPi : (∀ j : Fin k, α (eqv j).val) ≃ (∀ i : {i // P i}, α i.val) :=
        (Equiv.piCongrLeft' (fun i : {i // P i} ↦ α i.val) eqv.symm).symm
      let u₀ : ∀ i : {i // P i}, α i.val := eqvPi z
      have hu₀ : ∀ j : Fin k, u₀ (eqv j) = z j := fun j ↦ by
        have h1 := Equiv.piCongrLeft'_apply (fun i : {i // P i} ↦ α i.val) eqv.symm u₀ j
        have h2 : Equiv.piCongrLeft' (fun i : {i // P i} ↦ α i.val) eqv.symm u₀ = z :=
          (Equiv.piCongrLeft' (fun i : {i // P i} ↦ α i.val) eqv.symm).apply_symm_apply z
        rw [h2] at h1; simpa using h1.symm
      rw [tsum_eq_single u₀]
      · have hz : z = (fun j : Fin k ↦ u₀ ⟨e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [P]⟩) :=
          funext fun j ↦ (hu₀ j).symm
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), PMF.pi_apply]
        refine (Equiv.prod_comp eqv _).symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
        exact congrArg _ (hu₀ j)
      · intro u hu
        split_ifs with hz
        · refine False.elim (hu (funext fun i ↦ ?_))
          have hi : eqv (eqv.symm i) = i := eqv.right_inv i
          generalize hj : eqv.symm i = j
          rw [hj] at hi
          subst hi
          rw [hu₀ j]
          exact (congrFun hz j).symm
        · rfl

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, add_zero] using h1.add h2

private lemma tendsto_exp_neg_mul_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * r)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ -(n : ℝ) * r) atTop atBot :=
    (Tendsto.atTop_mul_const_of_neg (by linarith : -r < 0) tendsto_natCast_atTop_atTop).congr
      fun _ ↦ by ring
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_exp_neg_half_two_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * r))) atTop (nhds 0) := by
  have hb : (1 : ℝ) < (2 : ℝ) ^ r := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * r)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).congr fun n ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ r) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hpow)

end PrivatePMFHelpers

/-! ### Prefix state space, marginal factorization, and covering step -/

section MarkovCoveringCore

variable {d m : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd)))
  (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

private abbrev PrefixState (e : Fin m ≃ relayNodes d) (k : ℕ) (hk : k ≤ m) :=
  (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
    (∀ j : Fin k, Yhat (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)

private def prefixProj (e : Fin m ≃ relayNodes d) (k : ℕ) (hk : k ≤ m)
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k hk :=
  (ω.1, ω.2.1, fun j : Fin k ↦ ω.2.2 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))

private def prefixStepEquiv (e : Fin m ≃ relayNodes d) {k : ℕ} (hk : k < m) :
    Yhat (e ⟨k, hk⟩).val × PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk) ≃
      PrefixState (X := X) (Y := Y) (Yhat := Yhat) e (k + 1) hk where
  toFun p :=
    (p.2.1, p.2.2.1, fun j : Fin (k + 1) ↦
      if h : j.val < k then p.2.2.2 ⟨j.val, h⟩
      else
        (show (⟨k, hk⟩ : Fin m) = ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ from
          Fin.ext (by dsimp only; have := j.isLt; omega)) ▸ p.1)
  invFun s :=
    (s.2.2 ⟨k, Nat.lt_succ_self k⟩, (s.1, s.2.1, fun j : Fin k ↦ s.2.2 j.castSucc))
  left_inv p := by
    rcases p with ⟨u, x, y, z⟩
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_)))
    · simp only [lt_irrefl, ↓reduceDIte]
    · simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
  right_inv s := by
    rcases s with ⟨x, y, w⟩
    refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
    dsimp only
    split_ifs with h
    · rfl
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      subst hj; rfl

private lemma prefixMarginal_apply (e : Fin m ≃ relayNodes d) (k : ℕ) (hk : k ≤ m)
    (s : PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k hk) :
    ((cfJointPMF hd pX1 pX pYhat W).map (prefixProj e k hk)) s =
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1, ω.2.1))) (s.1, s.2.1) *
        ∏ j : Fin k, pYhat (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
          (s.1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val, s.2.1
              (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
          (s.2.2 j) := by
  classical
  rcases s with ⟨x, y, z⟩
  rw [cfJointPMF_map_xy, cfJointPMF_def, PMF.map_bind, PMF.bind_apply, tsum_eq_single (x, y)]
  · congr 1
    rw [PMF.map_comp]
    have hmap : ((PMF.pi fun i : relayNodes d ↦ pYhat i (x i.val, y i.val)).map
        (prefixProj e k hk ∘ fun yhat ↦ (x, y, yhat))) (x, y, z) =
        ((PMF.pi fun i : relayNodes d ↦ pYhat i (x i.val, y i.val)).map
          (fun yhat (j : Fin k) ↦ yhat (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))) z := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun yhat ↦ ?_
      by_cases hz : z = fun j : Fin k ↦ yhat (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
      · simp [prefixProj, hz]
      · simp [prefixProj, hz]
    rw [hmap, pmf_pi_map_prefix e hk]
  · rintro ⟨x', y'⟩ hxy
    rw [PMF.map_comp, PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro yhat
    split_ifs with h
    · exact False.elim (hxy (Prod.ext (congrArg (fun p ↦ p.1) h).symm
        (congrArg (fun p ↦ p.2.1) h).symm))
    · rfl

private lemma prefixStep_cond_factor (e : Fin m ≃ relayNodes d) {k : ℕ} (hk : k < m) :
    let Q := cfJointPMF hd pX1 pX pYhat W
    let Qstep := (Q.map (prefixProj e (k + 1) hk)).map (prefixStepEquiv e hk).symm
    let Kstep : DiscreteChannel
        (PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk))
        (Yhat (e ⟨k, hk⟩).val) :=
      fun s ↦ pYhat (e ⟨k, hk⟩) (s.1 (e ⟨k, hk⟩).val, s.2.1 (e ⟨k, hk⟩).val)
    Qstep.map Prod.snd = Q.map (prefixProj e k (le_of_lt hk)) ∧
      ∀ (u : Yhat (e ⟨k, hk⟩).val)
        (s : PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)),
        Qstep.map Prod.snd s * Kstep s u = Qstep (u, s) := by
  intro Q Qstep Kstep
  have hsnd : Qstep.map Prod.snd = Q.map (prefixProj e k (le_of_lt hk)) := by
    dsimp only [Qstep]; rw [PMF.map_comp, PMF.map_comp]; rfl
  refine ⟨hsnd, fun u s ↦ ?_⟩
  rw [hsnd]
  have hQstep : Qstep (u, s) =
      (Q.map (prefixProj e (k + 1) hk)) (prefixStepEquiv e hk (u, s)) := by
    have h1 := pmf_map_apply_equiv (Q.map (prefixProj e (k + 1) hk))
      (prefixStepEquiv e hk).symm (prefixStepEquiv e hk (u, s))
    simpa only [Equiv.symm_apply_apply] using h1
  rw [hQstep, prefixMarginal_apply hd pX1 pX pYhat W e (k + 1) hk,
    prefixMarginal_apply hd pX1 pX pYhat W e k (le_of_lt hk)]
  rcases s with ⟨x, y, z⟩
  dsimp only [prefixStepEquiv, Equiv.coe_fn_mk, Kstep]
  rw [Fin.prod_univ_castSucc, mul_assoc]
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
  · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]

private def relayTripleEquiv {α β γ : Type*} : (α × β × γ) ≃ (γ × (α × β)) where
  toFun t := (t.2.2, (t.1, t.2.1))
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma relay_q2_cond_factor (i : relayNodes d) :
    let Q := cfJointPMF hd pX1 pX pYhat W
    let Q₂ := Q.map fun ω ↦ (ω.2.2 i, (ω.1 i.val, ω.2.1 i.val))
    ∀ (a : Yhat i.val) (b : X i.val × Y i.val), Q₂.map Prod.snd b * pYhat i b a = Q₂ (a, b) := by
  intro Q Q₂ a ⟨x₀, y₀⟩
  have hsnd : Q₂.map Prod.snd = Q.map fun ω ↦ (ω.1 i.val, ω.2.1 i.val) := by
    dsimp only [Q₂]; rw [PMF.map_comp]; rfl
  have hQ₂ : Q₂ (a, (x₀, y₀)) =
      (Q.map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) (x₀, y₀, a) := by
    have hcomp : Q₂ = (Q.map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)).map relayTripleEquiv := by
      dsimp only [Q₂]; rw [PMF.map_comp]; rfl
    rw [hcomp]
    exact pmf_map_apply_equiv _ relayTripleEquiv (x₀, y₀, a)
  rw [hsnd, hQ₂]
  exact (cfJointPMF_map_relay_triple hd pX1 pX pYhat W i x₀ y₀ a).symm

private lemma relay_q1_cond_factor (i : relayNodes d) :
    let Q := cfJointPMF hd pX1 pX pYhat W
    let Q₁ := Q.map fun ω ↦ (ω.2.2 i, ω.1 i.val)
    ∀ (a : Yhat i.val) (b : X i.val),
      Q₁.map Prod.snd b * cfYhatGivenX hd pX1 pX pYhat W i b a = Q₁ (a, b) := by
  intro Q Q₁ a b
  have hsnd : Q₁.map Prod.snd = pX i := by
    dsimp only [Q₁]; rw [PMF.map_comp]; exact cfJointPMF_map_x_relay hd pX1 pX pYhat W i
  have hQ₁ : Q₁ (a, b) = (Q.map fun ω ↦ (ω.1 i.val, ω.2.2 i)) (b, a) := by
    have hcomp : Q₁ = (Q.map fun ω ↦ (ω.1 i.val, ω.2.2 i)).map (Equiv.prodComm _ _) := by
      dsimp only [Q₁]; rw [PMF.map_comp]; rfl
    rw [hcomp]
    exact pmf_map_apply_equiv _ (Equiv.prodComm _ _) (b, a)
  rw [hsnd, hQ₁]
  exact cfYhatGivenX_mul_pX hd pX1 pX pYhat W i b a

section FiniteCovering

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

private def relaySensitivityConst (i : relayNodes d) : ℝ :=
  let Q := cfJointPMF hd pX1 pX pYhat W
  (Fintype.card (X i.val × Y i.val × Yhat i.val) : ℝ) *
      condLogConst (Q.map fun ω ↦ (ω.2.2 i, ω.1 i.val)) (cfYhatGivenX hd pX1 pX pYhat W i) +
    condLogConst (Q.map fun ω ↦ (ω.2.2 i, (ω.1 i.val, ω.2.1 i.val))) (pYhat i)

private lemma relaySensitivityConst_nonneg (i : relayNodes d) :
    0 ≤ relaySensitivityConst hd pX1 pX pYhat W i :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (condLogConst_nonneg _ _))
    (condLogConst_nonneg _ _)

variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]

private lemma relay_likelihood_ratio_bounds (i : relayNodes d) {n : ℕ} (hn : 1 ≤ n)
    {δcov : ℝ} {x : Fin n → X i.val} {y : Fin n → Y i.val} {u : Fin n → Yhat i.val}
    (hu : (fun t ↦ (x t, y t, u t)) ∈
      strongTypicalSet
        ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)) n δcov) :
    let Q := cfJointPMF hd pX1 pX pYhat W
    let Ii := relayCondMI Q i
    let Ci := relaySensitivityConst hd pX1 pX pYhat W i
    (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) *
        (dmcExtend n (pYhat i) (fun t ↦ (x t, y t)) u).toReal ≤
      (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x u).toReal ∧
    (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x u).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (Ii - Ci * δcov)) *
        (dmcExtend n (pYhat i) (fun t ↦ (x t, y t)) u).toReal := by
  intro Q Ii Ci
  let Qtr := Q.map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)
  let Q₁ := Q.map fun ω ↦ (ω.2.2 i, ω.1 i.val)
  let Q₂ := Q.map fun ω ↦ (ω.2.2 i, (ω.1 i.val, ω.2.1 i.val))
  let ci : ℝ := (Fintype.card (X i.val × Y i.val × Yhat i.val) : ℝ)
  have hQ₁_map : Qtr.map (fun t : X i.val × Y i.val × Yhat i.val ↦ (t.2.2, t.1)) = Q₁ := by
    dsimp only [Qtr, Q₁]; rw [PMF.map_comp]; rfl
  have hQ₂_map : Qtr.map relayTripleEquiv = Q₂ := by
    dsimp only [Qtr, Q₂]; rw [PMF.map_comp]; rfl
  have hu₁ : (fun t ↦ (u t, x t)) ∈ strongTypicalSet Q₁ n (ci * δcov) := by
    rw [← hQ₁_map]; exact strongTypicalSet_map hu (fun t ↦ (t.2.2, t.1))
  have hu₂ : (fun t ↦ (u t, (x t, y t))) ∈ strongTypicalSet Q₂ n δcov := by
    rw [← hQ₂_map]; exact (strongTypicalSet_comp_equiv Qtr n δcov relayTripleEquiv _).mpr hu
  have hb₁ := dmcExtend_toReal_bounds_of_mem_strongTypicalSet Q₁
    (cfYhatGivenX hd pX1 pX pYhat W i)
    (fun a b _ ↦ relay_q1_cond_factor hd pX1 pX pYhat W i a b)
    hn hu₁
  have hb₂ := dmcExtend_toReal_bounds_of_mem_strongTypicalSet Q₂ (pYhat i)
    (fun a b _ ↦ relay_q2_cond_factor hd pX1 pX pYhat W i a b) hn hu₂
  have hH₁ : condEntropyRVBits Q₁ Prod.fst Prod.snd =
      condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.val) := by
    rw [condEntropyRVBits_def, condEntropyRVBits_def]
    have hmap : Q₁.map (fun p : Yhat i.val × X i.val ↦ (p.1, p.2)) = Q₁ := PMF.map_id Q₁
    rw [hmap]
  have hH₂ : condEntropyRVBits Q₂ Prod.fst Prod.snd =
      condEntropyRVBits Q (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.1 i.val, ω.2.1 i.val)) := by
    rw [condEntropyRVBits_def, condEntropyRVBits_def]
    have hmap : Q₂.map (fun p : Yhat i.val × (X i.val × Y i.val) ↦ (p.1, p.2)) = Q₂ := PMF.map_id Q₂
    rw [hmap]
  have hIi : Ii = condEntropyRVBits Q₁ Prod.fst Prod.snd - condEntropyRVBits Q₂ Prod.fst Prod.snd :=
    by rw [hH₁, hH₂]; exact relayCondMI_eq_condEntropy_sub Q i
  have hCi : Ci = ci * condLogConst Q₁ (cfYhatGivenX hd pX1 pX pYhat W i) +
      condLogConst Q₂ (pYhat i) := rfl
  constructor
  · calc (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) *
            (dmcExtend n (pYhat i) (fun t ↦ (x t, y t)) u).toReal
        ≤ (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) *
            (2 : ℝ) ^ (-(n : ℝ) *
              (condEntropyRVBits Q₂ Prod.fst Prod.snd - condLogConst Q₂ (pYhat i) * δcov)) :=
          mul_le_mul_of_nonneg_left hb₂.2 (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ (-(n : ℝ) *
            (condEntropyRVBits Q₁ Prod.fst Prod.snd +
              condLogConst Q₁ (cfYhatGivenX hd pX1 pX pYhat W i) * (ci * δcov))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hIi, hCi]; congr 1; ring
      _ ≤ (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x u).toReal := hb₁.1
  · calc (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) x u).toReal
        ≤ (2 : ℝ) ^ (-(n : ℝ) *
            (condEntropyRVBits Q₁ Prod.fst Prod.snd -
              condLogConst Q₁ (cfYhatGivenX hd pX1 pX pYhat W i) * (ci * δcov))) := hb₁.2
      _ = (2 : ℝ) ^ (-(n : ℝ) * (Ii - Ci * δcov)) *
            (2 : ℝ) ^ (-(n : ℝ) *
              (condEntropyRVBits Q₂ Prod.fst Prod.snd + condLogConst Q₂ (pYhat i) * δcov)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hIi, hCi]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (Ii - Ci * δcov)) *
            (dmcExtend n (pYhat i) (fun t ↦ (x t, y t)) u).toReal :=
          mul_le_mul_of_nonneg_left hb₂.1 (Real.rpow_pos_of_pos (by norm_num) _).le

private def prefixStepBound (e : Fin m ≃ relayNodes d) (n : ℕ) (gap Δ : ℝ) (j : Fin m) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * gap)) +
    4 * (Fintype.card (Yhat (e j).val ×
      PrefixState (X := X) (Y := Y) (Yhat := Yhat) e j.val (le_of_lt j.isLt)) : ℝ) *
      Real.exp (-(n : ℝ) * (hoeffdingRate Δ / 2))

private lemma single_relay_step_bound (e : Fin m ≃ relayNodes d) {k : ℕ} (hk : k < m)
    {n L : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    {Rhat_i gap δcov δ₀ ηk ηk1 : ℝ}
    (hδcov : 0 < δcov) (_hδ₀ : 0 ≤ δ₀)
    (hcard_δ₀ : (Fintype.card ((∀ j : Fin d, X j) × (∀ j : Fin d, Y j)) : ℝ) * δ₀ ≤ δcov / 2)
    (hηk : 0 ≤ ηk) (hη_lt : ηk < ηk1)
    (hL_ge : (2 : ℝ) ^ ((n : ℝ) * Rhat_i) ≤ (L : ℝ))
    (hgap_le : gap ≤ Rhat_i - relayCondMI (cfJointPMF hd pX1 pX pYhat W) (e ⟨k, hk⟩) -
      relaySensitivityConst hd pX1 pX pYhat W (e ⟨k, hk⟩) * δcov)
    (hmarkov_gap : 2 * Real.log 2 * relaySensitivityConst hd pX1 pX pYhat W (e ⟨k, hk⟩) * δcov ≤
      hoeffdingRate (ηk1 - ηk) / 2)
    (htail : 2 * (Fintype.card (Yhat (e ⟨k, hk⟩).val × (X (e ⟨k, hk⟩).val × Y
        (e ⟨k, hk⟩).val)) : ℝ) *
        Real.exp (-(n : ℝ) * hoeffdingRate (δcov / 2)) ≤ 1 / 2)
    (xy : Fin n → (∀ j : Fin d, X j) × (∀ j : Fin d, Y j))
    (hxy : xy ∈ strongTypicalSet
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1, ω.2.1))) n δ₀)
    (v : Fin n → PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk))
    (hv_x : ∀ t, (v t).1 = (xy t).1) (hv_y : ∀ t, (v t).2.1 = (xy t).2)
    (hv : v ∈ strongTypicalSet ((cfJointPMF hd pX1 pX pYhat W).map (prefixProj e k (le_of_lt hk)))
      n ηk)
    [DecidablePred (· ∈ strongTypicalSet
      ((cfJointPMF hd pX1 pX pYhat W).map (prefixProj e (k + 1) hk)) n ηk1)] :
    let i := e ⟨k, hk⟩
    let Q := cfJointPMF hd pX1 pX pYhat W
    (∑ c : Fin L → Fin n → Yhat i.val,
      (PMF.pi (fun _ : Fin L ↦ dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i)
          (fun t ↦ (xy t).1 i.val)) c).toReal *
        (if (fun t ↦ prefixStepEquiv e hk
              (c (cfRelayCompressIdx hd pX1 pX pYhat W i hL δcov
                (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) c) t, v t)) ∉
            strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n ηk1 then (1 : ℝ) else 0)) ≤
      prefixStepBound (X := X) (Y := Y) (Yhat := Yhat) e n gap (ηk1 - ηk) ⟨k, hk⟩ := by
  classical
  intro i Q
  let xi : Fin n → X i.val := fun t ↦ (xy t).1 i.val
  let yi : Fin n → Y i.val := fun t ↦ (xy t).2 i.val
  let Qtr := Q.map fun ω ↦ (ω.1 i.val, ω.2.1 i.val, ω.2.2 i)
  let Q₂ := Q.map fun ω ↦ (ω.2.2 i, (ω.1 i.val, ω.2.1 i.val))
  let A : Set (Fin n → Yhat i.val) :=
      {u | (fun t ↦ (xi t, yi t, u t)) ∈ strongTypicalSet Qtr n δcov}
  let μ : PMF (Fin n → Yhat i.val) := dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) xi
  let ν : PMF (Fin n → Yhat i.val) := dmcExtend n (pYhat i) (fun t ↦ (xi t, yi t))
  let Ii : ℝ := relayCondMI Q i
  let Ci : ℝ := relaySensitivityConst hd pX1 pX pYhat W i
  let qA : ℝ := ∑ u : Fin n → Yhat i.val, if u ∈ A then (μ u).toReal else 0
  let pA : ℝ := ∑ u : Fin n → Yhat i.val, if u ∈ A then (ν u).toReal else 0
  have hxy_i : (fun t ↦ (xi t, yi t)) ∈ strongTypicalSet (Q₂.map Prod.snd) n (δcov / 2) := by
    have hmap_snd : (Q.map (fun ω ↦ (ω.1, ω.2.1))).map (fun p ↦ (p.1 i.val, p.2 i.val)) =
        Q₂.map Prod.snd := by dsimp only [Q₂]; rw [PMF.map_comp, PMF.map_comp]; rfl
    have h1 := strongTypicalSet_map hxy (fun p ↦ (p.1 i.val, p.2 i.val))
    rw [hmap_snd] at h1
    exact strongTypicalSet_mono _ n hcard_δ₀ h1
  have hA_iff : ∀ u : Fin n → Yhat i.val,
      u ∈ A ↔ (fun t ↦ (u t, (xi t, yi t))) ∈ strongTypicalSet Q₂ n δcov := fun u ↦ by
    have hQ₂_map : Qtr.map relayTripleEquiv = Q₂ := by dsimp only [Qtr, Q₂]; rw [PMF.map_comp]; rfl
    change (fun t ↦ (xi t, yi t, u t)) ∈ strongTypicalSet Qtr n δcov ↔ _
    rw [← hQ₂_map]; exact (strongTypicalSet_comp_equiv Qtr n δcov relayTripleEquiv _).symm
  have hpA_compl : (∑ u : Fin n → Yhat i.val, if u ∉ A then (ν u).toReal else 0) ≤ 1 / 2 := by
    have hbd := dmcExtend_not_mem_strongTypicalSet_le_exp Q₂ (pYhat i)
      (relay_q2_cond_factor hd pX1 pX pYhat W i) hn (by positivity : (0 : ℝ) ≤ δcov / 2)
      (by linarith : δcov / 2 < δcov) hxy_i
    rw [show δcov - δcov / 2 = δcov / 2 by ring] at hbd
    calc (∑ u : Fin n → Yhat i.val, if u ∉ A then (ν u).toReal else 0)
        = ∑ u : Fin n → Yhat i.val, if (fun t ↦ (u t, (xi t, yi t))) ∉ strongTypicalSet Q₂ n δcov
            then (ν u).toReal else 0 := Finset.sum_congr rfl fun u _ ↦ by simp only [hA_iff u]
      _ ≤ 2 * (Fintype.card (Yhat i.val × (X i.val × Y i.val)) : ℝ) *
            Real.exp (-(n : ℝ) * hoeffdingRate (δcov / 2)) := hbd
      _ ≤ 1 / 2 := htail
  have hpA_ge : (1 / 2 : ℝ) ≤ pA := by
    have hsum1 : pA + (∑ u : Fin n → Yhat i.val, if u ∉ A then (ν u).toReal else 0) = 1 := by
      dsimp only [pA]; rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ A <;> simp [hu]).trans
        ν.sum_toReal_eq_one
    linarith
  have hqA_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) ≤ qA := by
    have hstep : (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) * pA ≤ qA := by
      dsimp only [pA, qA]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      split_ifs with hu
      · exact (relay_likelihood_ratio_bounds hd pX1 pX pYhat W i hn hu).1
      · rw [mul_zero]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov))
        = (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) * pA :=
          mul_le_mul_of_nonneg_left hpA_ge (Real.rpow_pos_of_pos (by norm_num) _).le
      _ ≤ qA := hstep
  have hqA_pos : 0 < qA :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hqA_ge
  have hqA_le1 : qA ≤ 1 := by
    calc qA ≤ ∑ u : Fin n → Yhat i.val, (μ u).toReal :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := μ.sum_toReal_eq_one
  let badSet : Set (Fin n → Yhat i.val) :=
    {u | (fun t ↦ prefixStepEquiv e hk (u t, v t)) ∉
      strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n ηk1}
  let g : (Fin n → Yhat i.val) → ℝ := fun u ↦ if u ∈ A ∧ u ∈ badSet then 1 else 0
  have hsplit : ∀ c : Fin L → Fin n → Yhat i.val,
      (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
        (if (fun t ↦ prefixStepEquiv e hk
              (c (cfRelayCompressIdx hd pX1 pX pYhat W i hL δcov xi yi c) t, v t)) ∉
            strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n ηk1 then (1 : ℝ) else 0) ≤
      (if ∀ r : Fin L, c r ∉ A then (PMF.pi (fun _ : Fin L ↦ μ) c).toReal else 0) +
      (if ∃ r : Fin L, c r ∈ A then
        (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          g (c (firstMatchIdx hL (fun r ↦ c r ∈ A))) else 0) := fun c ↦ by
    by_cases hex : ∃ r : Fin L, c r ∈ A
    · have hnotall : ¬∀ r : Fin L, c r ∉ A := fun hall ↦ let ⟨r, hr⟩ := hex; hall r hr
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnotall h).elim), zero_add,
        ite_eq_left_iff.mpr (fun h ↦ (h hex).elim)]
      have hidx : cfRelayCompressIdx hd pX1 pX pYhat W i hL δcov xi yi c =
          firstMatchIdx hL (fun r ↦ c r ∈ A) := by rw [cfRelayCompressIdx_def]; rfl
      rw [hidx]
      have hmem : c (firstMatchIdx hL (fun r ↦ c r ∈ A)) ∈ A :=
        firstMatchIdx_spec hL (fun r ↦ c r ∈ A) hex
      dsimp only [g, badSet]
      simp only [hmem, true_and, Set.mem_ofPred_eq]
      exact le_rfl
    · have hall : ∀ r : Fin L, c r ∉ A := fun r hr ↦ hex ⟨r, hr⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hall).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hex h).elim), add_zero]
      split_ifs <;> linarith [ENNReal.toReal_nonneg (a := PMF.pi (fun _ : Fin L ↦ μ) c)]
  have hcov_bd : (∑ c : Fin L → Fin n → Yhat i.val,
      if ∀ r : Fin L, c r ∉ A then (PMF.pi (fun _ : Fin L ↦ μ) c).toReal else 0) ≤
      Real.exp (-(1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * gap)) := by
    rw [sum_pi_forall_notMem_eq μ A L]
    have hpow : (1 - qA) ^ L ≤ Real.exp (-(L : ℝ) * qA) := by
      calc (1 - qA) ^ L ≤ (Real.exp (-qA)) ^ L :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-qA)]) L
        _ = Real.exp ((L : ℝ) * (-qA)) := (Real.exp_natCast_mul L (-qA)).symm
        _ = Real.exp (-(L : ℝ) * qA) := by congr 1; ring
    have hexp_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * gap) ≤ (L : ℝ) * qA := by
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * gap)
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (Rhat_i - Ii - Ci * δcov)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg n))) (by norm_num)
        _ = (2 : ℝ) ^ ((n : ℝ) * Rhat_i) *
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov))) := by
            rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
        _ ≤ (L : ℝ) * qA :=
            mul_le_mul hL_ge hqA_ge
              (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).le)
              (Nat.cast_nonneg L)
    exact hpow.trans (Real.exp_le_exp.mpr (by linarith))
  have hmarkov_bd : (∑ c : Fin L → Fin n → Yhat i.val,
      if ∃ r : Fin L, c r ∈ A then
        (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          g (c (firstMatchIdx hL (fun r ↦ c r ∈ A))) else 0) ≤
      4 * (Fintype.card (Yhat i.val ×
          PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)) : ℝ) *
        Real.exp (-(n : ℝ) * (hoeffdingRate (ηk1 - ηk) / 2)) := by
    have hgeom := sum_pi_firstMatchIdx_mul_le μ A hL g
      (fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num)
      (fun _ hu ↦ by dsimp only [g]; simp [hu]) hqA_pos
    have hnum : (∑ u : Fin n → Yhat i.val, if u ∈ A then (μ u).toReal * g u else 0) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (Ii - Ci * δcov)) *
          (∑ u : Fin n → Yhat i.val, if u ∈ badSet then (ν u).toReal else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases huA : u ∈ A
      · by_cases huB : u ∈ badSet
        · simp only [huA, huB, g, and_self, ↓reduceIte, mul_one]
          exact (relay_likelihood_ratio_bounds hd pX1 pX pYhat W i hn huA).2
        · simp only [huA, huB, g, and_false, ↓reduceIte, mul_zero, le_rfl]
      · simp only [huA, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le ENNReal.toReal_nonneg
        · rw [mul_zero]
    let Qstep := (Q.map (prefixProj e (k + 1) hk)).map (prefixStepEquiv e hk).symm
    let Kstep : DiscreteChannel
        (PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)) (Yhat i.val) :=
      fun s ↦ pYhat i (s.1 i.val, s.2.1 i.val)
    have hstep_fac := prefixStep_cond_factor hd pX1 pX pYhat W e hk
    have hKstep_eq : dmcExtend n Kstep v = ν := by
      ext u; dsimp only [ν]
      rw [dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply]
      exact Finset.prod_congr rfl fun t _ ↦ by dsimp only [Kstep, xi, yi]; rw [hv_x t, hv_y t]
    have hbad_iff : ∀ u : Fin n → Yhat i.val,
        u ∈ badSet ↔ (fun t ↦ (u t, v t)) ∉ strongTypicalSet Qstep n ηk1 := fun u ↦ by
      have hmap_back : Qstep.map (prefixStepEquiv e hk) = Q.map (prefixProj e (k + 1) hk) := by
        dsimp only [Qstep]; rw [PMF.map_comp]
        have hid : (prefixStepEquiv (X := X) (Y := Y) (Yhat := Yhat) e hk ∘
            (prefixStepEquiv (X := X) (Y := Y) (Yhat := Yhat) e hk).symm) = id :=
          funext fun s ↦ (prefixStepEquiv (X := X) (Y := Y) (Yhat := Yhat) e hk).apply_symm_apply s
        rw [hid, PMF.map_id]
      change (fun t ↦ prefixStepEquiv e hk (u t, v t)) ∉
          strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n ηk1 ↔ _
      rw [← hmap_back, strongTypicalSet_comp_equiv Qstep n ηk1 (prefixStepEquiv e hk)
        (fun t ↦ (u t, v t))]
    have hnu_bad : (∑ u : Fin n → Yhat i.val, if u ∈ badSet then (ν u).toReal else 0) ≤
        2 * (Fintype.card (Yhat i.val ×
          PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)) : ℝ) *
          Real.exp (-(n : ℝ) * hoeffdingRate (ηk1 - ηk)) := by
      have hbd := dmcExtend_not_mem_strongTypicalSet_le_exp Qstep Kstep hstep_fac.2 hn hηk
        hη_lt (by rw [hstep_fac.1]; exact hv)
      rw [hKstep_eq] at hbd
      calc (∑ u : Fin n → Yhat i.val, if u ∈ badSet then (ν u).toReal else 0)
          = ∑ u : Fin n → Yhat i.val, if (fun t ↦ (u t, v t)) ∉ strongTypicalSet Qstep n ηk1
              then (ν u).toReal else 0 := Finset.sum_congr rfl fun u _ ↦ by simp only [hbad_iff u]
        _ ≤ _ := hbd
    have hratio : (2 : ℝ) ^ (-(n : ℝ) * (Ii - Ci * δcov)) /
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov))) =
        2 * Real.exp ((n : ℝ) * (2 * Real.log 2 * Ci * δcov)) := by
      rw [div_mul_eq_div_div, div_div_eq_mul_div, mul_comm _ (2 : ℝ), div_one, mul_div_assoc,
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hdenom_pos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov)) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    calc (∑ c : Fin L → Fin n → Yhat i.val,
            if ∃ r : Fin L, c r ∈ A then
              (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
                g (c (firstMatchIdx hL (fun r ↦ c r ∈ A))) else 0)
        ≤ (∑ u : Fin n → Yhat i.val, if u ∈ A then (μ u).toReal * g u else 0) / qA := hgeom
      _ ≤ ((2 : ℝ) ^ (-(n : ℝ) * (Ii - Ci * δcov)) *
            (∑ u : Fin n → Yhat i.val, if u ∈ badSet then (ν u).toReal else 0)) /
            ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Ii + Ci * δcov))) :=
          div_le_div₀ (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
            hnum hdenom_pos hqA_ge
      _ = 2 * Real.exp ((n : ℝ) * (2 * Real.log 2 * Ci * δcov)) *
            (∑ u : Fin n → Yhat i.val, if u ∈ badSet then (ν u).toReal else 0) := by
          rw [mul_div_right_comm, hratio]
      _ ≤ 2 * Real.exp ((n : ℝ) * (2 * Real.log 2 * Ci * δcov)) *
            (2 * (Fintype.card (Yhat i.val ×
              PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)) : ℝ) *
              Real.exp (-(n : ℝ) * hoeffdingRate (ηk1 - ηk))) :=
          mul_le_mul_of_nonneg_left hnu_bad (by positivity)
      _ = 4 * (Fintype.card (Yhat i.val ×
            PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)) : ℝ) *
            Real.exp ((n : ℝ) * (2 * Real.log 2 * Ci * δcov) +
              -(n : ℝ) * hoeffdingRate (ηk1 - ηk)) := by rw [Real.exp_add]; ring
      _ ≤ 4 * (Fintype.card (Yhat i.val ×
            PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk)) : ℝ) *
            Real.exp (-(n : ℝ) * (hoeffdingRate (ηk1 - ηk) / 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith [mul_le_mul_of_nonneg_left hmarkov_gap (Nat.cast_nonneg n)]
  dsimp only [prefixStepBound]
  calc (∑ c : Fin L → Fin n → Yhat i.val,
          (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            (if (fun t ↦ prefixStepEquiv e hk
                  (c (cfRelayCompressIdx hd pX1 pX pYhat W i hL δcov xi yi c) t, v t)) ∉
                strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n ηk1 then (1 : ℝ) else 0))
      ≤ (∑ c : Fin L → Fin n → Yhat i.val,
            if ∀ r : Fin L, c r ∉ A then (PMF.pi (fun _ : Fin L ↦ μ) c).toReal else 0) +
        (∑ c : Fin L → Fin n → Yhat i.val,
            if ∃ r : Fin L, c r ∈ A then
              (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
                g (c (firstMatchIdx hL (fun r ↦ c r ∈ A))) else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun c _ ↦ hsplit c
    _ ≤ _ := add_le_add hcov_bd hmarkov_bd

private def prefixNotTypProb (e : Fin m ≃ relayNodes d) {n : ℕ}
    {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i) (δcov : ℝ)
    (xy : Fin n → (∀ j : Fin d, X j) × (∀ j : Fin d, Y j))
    (k : ℕ) (hk : k ≤ m) (ηk : ℝ) : ℝ := by
  classical
  exact ∑ c : ∀ j : Fin k, Fin (L (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) → Fin n →
        Yhat (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val,
    (PMF.pi (fun j : Fin k ↦
      PMF.pi fun _ : Fin (L (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) ↦
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))
          (fun t ↦ (xy t).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)) c).toReal *
    (if (fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin k ↦
          c j (cfRelayCompressIdx hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
            (hL _) δcov (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
            (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val) (c j)) t)) ∉
        strongTypicalSet ((cfJointPMF hd pX1 pX pYhat W).map (prefixProj e k hk)) n ηk
      then (1 : ℝ) else 0)

private lemma prefix_atypical_prob_induction (e : Fin m ≃ relayNodes d)
    {n : ℕ} (hn : 1 ≤ n) {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i)
    {Rhat : relayNodes d → ℝ} {gap δcov δ₀ δout : ℝ}
    (hδcov : 0 < δcov) (hδ₀ : 0 ≤ δ₀) (hδout : 0 < δout)
    (hδ₀_le : δ₀ ≤ δout / ((m : ℝ) + 1))
    (hcard_δ₀ : (Fintype.card ((∀ j : Fin d, X j) × (∀ j : Fin d, Y j)) : ℝ) * δ₀ ≤ δcov / 2)
    (hL_ge : ∀ i : relayNodes d, (2 : ℝ) ^ ((n : ℝ) * Rhat i) ≤ (L i : ℝ))
    (hgap_le : ∀ i : relayNodes d,
      gap ≤ Rhat i - relayCondMI (cfJointPMF hd pX1 pX pYhat W) i -
        relaySensitivityConst hd pX1 pX pYhat W i * δcov)
    (hmarkov_gap : ∀ i : relayNodes d,
      2 * Real.log 2 * relaySensitivityConst hd pX1 pX pYhat W i * δcov ≤
        hoeffdingRate (δout / ((m : ℝ) + 1)) / 2)
    (htail : ∀ i : relayNodes d,
      2 * (Fintype.card (Yhat i.val × (X i.val × Y i.val)) : ℝ) *
        Real.exp (-(n : ℝ) * hoeffdingRate (δcov / 2)) ≤ 1 / 2)
    (xy : Fin n → (∀ j : Fin d, X j) × (∀ j : Fin d, Y j))
    (hxy : xy ∈ strongTypicalSet
      ((cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1, ω.2.1))) n δ₀) :
    ∀ (k : ℕ) (hk : k ≤ m),
      prefixNotTypProb hd pX1 pX pYhat W e hL δcov xy k hk
        (((k : ℝ) + 1) / ((m : ℝ) + 1) * δout) ≤
      ∑ j : Fin k,
        prefixStepBound (X := X) (Y := Y) (Yhat := Yhat) e n gap (δout / ((m : ℝ) + 1))
          ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  classical
  let Q := cfJointPMF hd pX1 pX pYhat W
  let η : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((m : ℝ) + 1) * δout
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    unfold prefixNotTypProb
    let eqv0 : ((∀ j : Fin d, X j) × (∀ j : Fin d, Y j)) ≃
        PrefixState (X := X) (Y := Y) (Yhat := Yhat) e 0 hk :=
      { toFun := fun p ↦ (p.1, p.2, fun j ↦ Fin.elim0 j)
        invFun := fun s ↦ (s.1, s.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ Fin.elim0 j)) }
    have hQ0 : (Q.map (fun ω ↦ (ω.1, ω.2.1))).map eqv0 = Q.map (prefixProj e 0 hk) := by
      rw [PMF.map_comp]; congr 1; funext ω
      exact Prod.ext rfl (Prod.ext rfl (funext fun j ↦ Fin.elim0 j))
    have hη0 : δ₀ ≤ η 0 := hδ₀_le.trans_eq (by dsimp only [η]; ring)
    have hxy0 : (fun t ↦ eqv0 (xy t)) ∈ strongTypicalSet (Q.map (prefixProj e 0 hk)) n (η 0) := by
      rw [← hQ0]
      exact (strongTypicalSet_comp_equiv _ n (η 0) eqv0 xy).mpr
        (strongTypicalSet_mono _ n hη0 hxy)
    refine le_of_eq (Finset.sum_eq_zero fun c _ ↦ ?_)
    have hfun : (fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin 0 ↦
          c j (cfRelayCompressIdx hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
            (hL _) δcov (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
            (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val) (c j)) t)) =
        (fun t ↦ eqv0 (xy t)) :=
      funext fun _ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ Fin.elim0 j))
    rw [hfun, ite_eq_right_iff.mpr (fun h ↦ (h hxy0).elim), mul_zero]
  | succ k ih =>
    intro hk
    unfold prefixNotTypProb
    let αk : Fin (k + 1) → Type _ := fun j ↦
      Fin (L (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) → Fin n →
        Yhat (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val
    let μk : ∀ j : Fin (k + 1), PMF (αk j) := fun j ↦
      PMF.pi fun _ : Fin (L (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) ↦
        dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))
          (fun t ↦ (xy t).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
    rw [sum_toReal_pi_fin_snoc (α := αk) μk]
    have hη_diff : η (k + 1) - η k = δout / ((m : ℝ) + 1) := by dsimp only [η]; push_cast; ring
    have hη_pos : 0 ≤ η k := by dsimp only [η]; positivity
    have hη_lt : η k < η (k + 1) := by
      have hΔ : 0 < δout / ((m : ℝ) + 1) := by positivity
      linarith
    let st := prefixStepBound (X := X) (Y := Y) (Yhat := Yhat) e n gap (δout / ((m : ℝ) + 1))
      ⟨k, hk⟩
    have hinner : ∀ c0 : ∀ j : Fin k, αk j.castSucc,
        (∑ c1 : αk (Fin.last k),
          (μk (Fin.last k) c1).toReal *
            (if (fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin (k + 1) ↦
                  (piFinSnocEquiv (α := αk).symm (c0, c1) j)
                    (cfRelayCompressIdx hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
                      (hL _) δcov (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
                      (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
                      (piFinSnocEquiv (α := αk).symm (c0, c1) j)) t)) ∉
                strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n (η (k + 1))
              then (1 : ℝ) else 0)) ≤
        (if (fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin k ↦
              c0 j (cfRelayCompressIdx hd pX1 pX pYhat W
                (e ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩) (hL _) δcov
                (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩).val)
                (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩).val)
                    (c0 j)) t)) ∉
            strongTypicalSet (Q.map (prefixProj e k (le_of_lt hk))) n (η k)
          then (1 : ℝ) else 0) + st := fun c0 ↦ by
      let v : Fin n → PrefixState (X := X) (Y := Y) (Yhat := Yhat) e k (le_of_lt hk) :=
        fun t ↦ ((xy t).1, (xy t).2, fun j : Fin k ↦
          c0 j (cfRelayCompressIdx hd pX1 pX pYhat W
            (e ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩) (hL _) δcov
            (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩).val)
            (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩).val) (c0 j)) t)
      by_cases hv : v ∈ strongTypicalSet (Q.map (prefixProj e k (le_of_lt hk))) n (η k)
      · change _ ≤ (if v ∉ strongTypicalSet (Q.map (prefixProj e k (le_of_lt hk))) n (η k)
          then (1 : ℝ) else 0) + st
        rw [ite_eq_right_iff.mpr (fun h ↦ (h hv).elim), zero_add]
        have hstep_eq : ∀ c1 : αk (Fin.last k),
            (fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin (k + 1) ↦
                (piFinSnocEquiv (α := αk).symm (c0, c1) j)
                  (cfRelayCompressIdx hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
                    (hL _) δcov (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
                    (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
                    (piFinSnocEquiv (α := αk).symm (c0, c1) j)) t)) =
            (fun t : Fin n ↦ prefixStepEquiv e hk
              (c1 (cfRelayCompressIdx hd pX1 pX pYhat W (e ⟨k, hk⟩) (hL _) δcov
                (fun s ↦ (xy s).1 (e ⟨k, hk⟩).val) (fun s ↦ (xy s).2 (e ⟨k, hk⟩).val) c1) t,
                v t)) := fun c1 ↦ funext fun t ↦ by
          refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
          refine Fin.lastCases ?_ ?_ j
          · simp only [piFinSnocEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last, prefixStepEquiv,
              Equiv.coe_fn_mk, Fin.val_last, lt_irrefl, ↓reduceDIte]
          · intro j'
            simp only [piFinSnocEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
              prefixStepEquiv, Equiv.coe_fn_mk, Fin.val_castSucc, j'.isLt, ↓reduceDIte]
            rfl
        simp_rw [hstep_eq]
        have hbd := single_relay_step_bound hd pX1 pX pYhat W e hk hn (hL (e ⟨k, hk⟩))
          hδcov hδ₀ hcard_δ₀ hη_pos hη_lt (hL_ge (e ⟨k, hk⟩)) (hgap_le (e ⟨k, hk⟩))
          (by rw [hη_diff]; exact hmarkov_gap (e ⟨k, hk⟩)) (htail (e ⟨k, hk⟩))
          xy hxy v (fun _ ↦ rfl) (fun _ ↦ rfl) hv
        rwa [hη_diff] at hbd
      · change _ ≤ (if v ∉ strongTypicalSet (Q.map (prefixProj e k (le_of_lt hk))) n (η k)
          then (1 : ℝ) else 0) + st
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
        have hle1 : (∑ c1 : αk (Fin.last k), (μk (Fin.last k) c1).toReal *
            (if (fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin (k + 1) ↦
                  (piFinSnocEquiv (α := αk).symm (c0, c1) j)
                    (cfRelayCompressIdx hd pX1 pX pYhat W (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
                      (hL _) δcov (fun s ↦ (xy s).1 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
                      (fun s ↦ (xy s).2 (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val)
                      (piFinSnocEquiv (α := αk).symm (c0, c1) j)) t)) ∉
                strongTypicalSet (Q.map (prefixProj e (k + 1) hk)) n (η (k + 1))
              then (1 : ℝ) else 0)) ≤ 1 := by
          calc _ ≤ ∑ c1 : αk (Fin.last k), (μk (Fin.last k) c1).toReal * 1 :=
                Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
                  (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
            _ = 1 := by simp only [mul_one]; exact (μk (Fin.last k)).sum_toReal_eq_one
        have hst_nn : 0 ≤ st := by dsimp only [st, prefixStepBound]; positivity
        linarith
    have hmul_le := Finset.sum_le_sum fun c0 (_ : c0 ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hinner c0)
        (ENNReal.toReal_nonneg (a := PMF.pi (fun j : Fin k ↦ μk j.castSucc) c0))
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul] at hmul_le
    rw [Fin.sum_univ_castSucc]
    exact hmul_le.trans (add_le_add (ih (le_of_lt hk)) le_rfl)

private lemma singleBlockNotTypicalProb_eq_sum_xy {n : ℕ} {L : relayNodes d → ℕ}
    (hL : ∀ i, 0 < L i) (δcov δout : ℝ)
    [DecidablePred (· ∈ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout)] :
    cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) hL δcov δout =
      ∑ xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i),
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) xy).toReal *
        ∑ c : ∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val,
          (PMF.pi (fun i : relayNodes d ↦
            PMF.pi fun _ : Fin (L i) ↦
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)) c).toReal *
          (if (fun t ↦ ((xy t).1, (xy t).2, fun i ↦
              c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
                (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)) ∉
              strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then (1 : ℝ) else 0) := by
  rw [cfSingleBlockNotTypicalProb_def, cfSingleBlockOutcomePMF_def]
  trans ∑ ω : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val),
      (cfSingleBlockOutcomePMF hd pX1 pX pYhat W hL δcov ω).toReal *
      (if ω ∉ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [cfSingleBlockOutcomePMF_def]; split_ifs <;> simp
  · rw [cfSingleBlockOutcomePMF_def, sum_toReal_bind_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (sum_toReal_map_mul _ _ _)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
private lemma inner_sum_eq_prefixNotTypProb_top (e : Fin m ≃ relayNodes d) {n : ℕ}
    {L : relayNodes d → ℕ} (hL : ∀ i, 0 < L i) (δcov δout : ℝ)
    (xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i))
    [DecidablePred (· ∈ strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout)] :
    (∑ c : ∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val,
      (PMF.pi (fun i : relayNodes d ↦
        PMF.pi fun _ : Fin (L i) ↦
          dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)) c).toReal *
      (if (fun t ↦ ((xy t).1, (xy t).2, fun i ↦
          c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
            (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)) ∉
          strongTypicalSet (cfJointPMF hd pX1 pX pYhat W) n δout then (1 : ℝ) else 0)) =
      prefixNotTypProb hd pX1 pX pYhat W e hL δcov xy m le_rfl δout := by
  classical
  let Q := cfJointPMF hd pX1 pX pYhat W
  rw [sum_toReal_pi_reindex e]
  unfold prefixNotTypProb
  let eqvY : (∀ j : Fin m, Yhat (e j).val) ≃ (∀ i : relayNodes d, Yhat i.val) :=
    (Equiv.piCongrLeft' (fun i : relayNodes d ↦ Yhat i.val) e.symm).symm
  let eqvC : (∀ j : Fin m, Fin (L (e j)) → Fin n → Yhat (e j).val) ≃
      (∀ i : relayNodes d, Fin (L i) → Fin n → Yhat i.val) :=
    (Equiv.piCongrLeft' (fun i : relayNodes d ↦ Fin (L i) → Fin n → Yhat i.val) e.symm).symm
  have heqvY_e : ∀ z j, eqvY z (e j) = z j := fun z j ↦ by
    have h1 := Equiv.piCongrLeft'_apply (fun i : relayNodes d ↦ Yhat i.val) e.symm (eqvY z) j
    have h2 : Equiv.piCongrLeft' (fun i : relayNodes d ↦ Yhat i.val) e.symm (eqvY z) = z :=
      (Equiv.piCongrLeft' (fun i : relayNodes d ↦ Yhat i.val) e.symm).apply_symm_apply z
    rw [h2] at h1; simpa using h1.symm
  have heqvC_e : ∀ c' j, eqvC c' (e j) = c' j := fun c' j ↦ by
    have h1 := Equiv.piCongrLeft'_apply
      (fun i : relayNodes d ↦ Fin (L i) → Fin n → Yhat i.val) e.symm (eqvC c') j
    have h2 : Equiv.piCongrLeft'
        (fun i : relayNodes d ↦ Fin (L i) → Fin n → Yhat i.val) e.symm (eqvC c') = c' :=
      (Equiv.piCongrLeft'
        (fun i : relayNodes d ↦ Fin (L i) → Fin n → Yhat i.val) e.symm).apply_symm_apply c'
    rw [h2] at h1; simpa using h1.symm
  let eqvFull : PrefixState (X := X) (Y := Y) (Yhat := Yhat) e m le_rfl ≃
      (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val) :=
    { toFun := fun s ↦ (s.1, s.2.1, eqvY s.2.2)
      invFun := prefixProj e m le_rfl
      left_inv := fun ⟨_, _, z⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ heqvY_e z j))
      right_inv := fun ⟨_, _, w⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun i ↦ by
        have hi : e (e.symm i) = i := e.apply_symm_apply i
        generalize hj : e.symm i = j
        rw [hj] at hi
        subst hi
        exact heqvY_e (fun j' ↦ w (e j')) j)) }
  have hQm : (Q.map (prefixProj e m le_rfl)).map eqvFull = Q := by
    rw [PMF.map_comp]
    have hid : eqvFull ∘ prefixProj e m le_rfl = id := funext eqvFull.right_inv
    rw [hid, PMF.map_id]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  congr 1
  have hfun : (fun t ↦ ((xy t).1, (xy t).2, fun i : relayNodes d ↦
      (eqvC c' i) (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
        (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (eqvC c' i)) t)) =
      (fun t ↦ eqvFull ((xy t).1, (xy t).2, fun j : Fin m ↦
        c' j (cfRelayCompressIdx hd pX1 pX pYhat W (e j) (hL (e j)) δcov
          (fun s ↦ (xy s).1 (e j).val) (fun s ↦ (xy s).2 (e j).val) (c' j)) t)) := by
    funext t
    refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
    have hi : e (e.symm i) = i := e.apply_symm_apply i
    generalize hj : e.symm i = j
    rw [hj] at hi
    subst hi
    dsimp only [eqvFull, Equiv.coe_fn_mk]
    rw [heqvC_e c' j, heqvY_e _ j]
  have hiff : ((fun t ↦ ((xy t).1, (xy t).2, fun i : relayNodes d ↦
      (eqvC c' i) (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
        (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (eqvC c' i)) t)) ∈
        strongTypicalSet Q n δout) ↔
      ((fun t : Fin n ↦ ((xy t).1, (xy t).2, fun j : Fin m ↦
        c' j (cfRelayCompressIdx hd pX1 pX pYhat W (e j) (hL (e j)) δcov
          (fun s ↦ (xy s).1 (e j).val) (fun s ↦ (xy s).2 (e j).val) (c' j)) t)) ∈
        strongTypicalSet (Q.map (prefixProj e m le_rfl)) n δout) := by
    conv_lhs =>
      rw [hfun, ← hQm, strongTypicalSet_comp_equiv (Q.map (prefixProj e m le_rfl)) n δout eqvFull]
  change (if (fun t ↦ ((xy t).1, (xy t).2, fun i : relayNodes d ↦
      (eqvC c' i) (cfRelayCompressIdx hd pX1 pX pYhat W i (hL i) δcov
        (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (eqvC c' i)) t)) ∉
        strongTypicalSet Q n δout then (1 : ℝ) else 0) = _
  simp only [hiff, Fin.eta]
  dsimp only [Q]

end FiniteCovering

end MarkovCoveringCore

/-! ### Main single-block multivariate Markov covering theorem -/

section MainCoveringTheorem

/-- **Single-block multivariate Markov covering lemma** for compress-forward relay networks: if
every relay's compression rate `Rhat i` strictly exceeds its conditional mutual information
`relayCondMI (cfJointPMF hd pX1 pX pYhat W) i` and the codebook sizes satisfy
`2 ^ (n * Rhat i) ≤ L n i`, then for any output tolerance `δout > 0` there exists a covering
tolerance `0 < δcov < δout` such that the probability that the single-block outcome fails to be
`δout`-strongly typical under `cfJointPMF` tends to `0` as `n → ∞`. -/
theorem cf_singleBlock_not_strongTypical_tendsto_zero {d : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (Rhat : relayNodes d → ℝ)
    (hcov : ∀ i : relayNodes d, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i)
    (L : ℕ → relayNodes d → ℕ)
    (hL_pos : ∀ n i, 0 < L n i)
    (hL_ge : ∀ n : ℕ, 1 ≤ n → ∀ i : relayNodes d, (2 : ℝ) ^ ((n : ℝ) * Rhat i) ≤ (L n i : ℝ))
    {δout : ℝ} (hδout : 0 < δout) :
    ∃ δcov : ℝ, 0 < δcov ∧ δcov < δout ∧
      Filter.Tendsto
        (fun n ↦ cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout)
        Filter.atTop (nhds 0) := by
  classical
  let Q := cfJointPMF hd pX1 pX pYhat W
  let m : ℕ := Fintype.card (relayNodes d)
  let e : Fin m ≃ relayNodes d := (Fintype.equivFin (relayNodes d)).symm
  let Δ : ℝ := δout / ((m : ℝ) + 1)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hrate_Δ : 0 < hoeffdingRate Δ := hoeffdingRate_pos hΔ_pos
  have hgap_ex : ∃ gap : ℝ, 0 < gap ∧
      ∀ i : relayNodes d, gap ≤ (Rhat i - relayCondMI Q i) / 2 := by
    by_cases hne : (Finset.univ : Finset (relayNodes d)).Nonempty
    · refine ⟨Finset.univ.inf' hne (fun i ↦ (Rhat i - relayCondMI Q i) / 2), ?_,
        fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
      rw [Finset.lt_inf'_iff]; intro i _; linarith [hcov i]
    · exact ⟨1, one_pos, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨gap, hgap_pos, hgap_le_half⟩ := hgap_ex
  let Chi : ℝ := 1 + ∑ i : relayNodes d, relaySensitivityConst hd pX1 pX pYhat W i
  have hChi_pos : 0 < Chi := by
    have hnn : 0 ≤ ∑ i : relayNodes d, relaySensitivityConst hd pX1 pX pYhat W i :=
      Finset.sum_nonneg fun i _ ↦ relaySensitivityConst_nonneg hd pX1 pX pYhat W i
    dsimp only [Chi]; linarith
  have hCi_le : ∀ i : relayNodes d, relaySensitivityConst hd pX1 pX pYhat W i ≤ Chi := fun i ↦ by
    dsimp only [Chi]
    have hle := Finset.single_le_sum
      (f := fun j : relayNodes d ↦ relaySensitivityConst hd pX1 pX pYhat W j)
      (fun j _ ↦ relaySensitivityConst_nonneg hd pX1 pX pYhat W j) (Finset.mem_univ i)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δcov : ℝ := min (δout / 2)
    (min (gap / (2 * Chi)) (hoeffdingRate Δ / (4 * Real.log 2 * Chi)))
  have hδcov_pos : 0 < δcov :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδcov_lt : δcov < δout := by
    have hle : δcov ≤ δout / 2 := min_le_left _ _
    linarith
  have hgap_i : ∀ i : relayNodes d,
      gap ≤ Rhat i - relayCondMI Q i - relaySensitivityConst hd pX1 pX pYhat W i * δcov := fun i ↦
    by
    have h1 : δcov ≤ gap / (2 * Chi) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : relaySensitivityConst hd pX1 pX pYhat W i * δcov ≤ gap / 2 :=
      (mul_le_mul (hCi_le i) h1 hδcov_pos.le hChi_pos.le).trans_eq (by field_simp [hChi_pos.ne'])
    linarith [hgap_le_half i]
  have hmarkov_i : ∀ i : relayNodes d,
      2 * Real.log 2 * relaySensitivityConst hd pX1 pX pYhat W i * δcov ≤
        hoeffdingRate Δ / 2 := fun i ↦ by
    have h1 : δcov ≤ hoeffdingRate Δ / (4 * Real.log 2 * Chi) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * Real.log 2 * relaySensitivityConst hd pX1 pX pYhat W i ≤
        2 * Real.log 2 * Chi := mul_le_mul_of_nonneg_left (hCi_le i) (by positivity)
    exact (mul_le_mul h2 h1 hδcov_pos.le (by positivity)).trans_eq
      (by field_simp [hlog2_pos.ne', hChi_pos.ne']; ring)
  let cardXY : ℝ := (Fintype.card ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i)) : ℝ)
  let δ₀ : ℝ := min Δ (δcov / (2 * (cardXY + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hΔ_pos (by positivity)
  have hcard_δ₀ : cardXY * δ₀ ≤ δcov / 2 := by
    have hpos : (0 : ℝ) < cardXY + 1 := by positivity
    calc cardXY * δ₀ ≤ cardXY * (δcov / (2 * (cardXY + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ (cardXY + 1) * (δcov / (2 * (cardXY + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δcov / 2 := by field_simp [hpos.ne']
  let B : ℕ → ℝ := fun n ↦
    2 * cardXY * Real.exp (-(n : ℝ) * hoeffdingRate δ₀) +
      ∑ j : Fin m, prefixStepBound (X := X) (Y := Y) (Yhat := Yhat) e n gap Δ j
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * cardXY * Real.exp (-(n : ℝ) * hoeffdingRate δ₀))
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_exp_neg_mul_zero (hoeffdingRate_pos hδ₀_pos)).const_mul (2 * cardXY)
    have h2 : Tendsto (fun n : ℕ ↦ ∑ j : Fin m,
        prefixStepBound (X := X) (Y := Y) (Yhat := Yhat) e n gap Δ j) atTop (nhds 0) :=
      tendsto_sum_finset_zero Finset.univ _ fun j _ ↦ by
        dsimp only [prefixStepBound]
        have ha := tendsto_exp_neg_half_two_rpow_zero hgap_pos
        have hb : Tendsto (fun n : ℕ ↦ 4 * (Fintype.card (Yhat (e j).val ×
            PrefixState (X := X) (Y := Y) (Yhat := Yhat) e j.val (le_of_lt j.isLt)) : ℝ) *
            Real.exp (-(n : ℝ) * (hoeffdingRate Δ / 2))) atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_exp_neg_mul_zero (by positivity : 0 < hoeffdingRate Δ / 2)).const_mul _
        simpa only [add_zero] using ha.add hb
    simpa only [add_zero] using h1.add h2
  let maxCard : ℝ := ∑ i : relayNodes d, (Fintype.card (Yhat i.val × (X i.val × Y i.val)) : ℝ)
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      2 * maxCard * Real.exp (-(n : ℝ) * hoeffdingRate (δcov / 2)) ≤ 1 / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * maxCard * Real.exp (-(n : ℝ) * hoeffdingRate (δcov / 2)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_exp_neg_mul_zero (hoeffdingRate_pos (by positivity : 0 < δcov / 2))).const_mul _
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hle_B : ∀ᶠ n : ℕ in atTop,
      cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout ≤ B n := by
    filter_upwards [Filter.eventually_ge_atTop 1, htail_ev] with n hn htail_all
    have htail_i : ∀ i : relayNodes d,
        2 * (Fintype.card (Yhat i.val × (X i.val × Y i.val)) : ℝ) *
          Real.exp (-(n : ℝ) * hoeffdingRate (δcov / 2)) ≤ 1 / 2 := fun i ↦ by
      have hcard_le : (Fintype.card (Yhat i.val × (X i.val × Y i.val)) : ℝ) ≤ maxCard :=
        Finset.single_le_sum
          (f := fun j : relayNodes d ↦ (Fintype.card (Yhat j.val × (X j.val × Y j.val)) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) (Real.exp_pos _).le).trans htail_all
    rw [singleBlockNotTypicalProb_eq_sum_xy]
    let stepSum : ℝ := ∑ j : Fin m, prefixStepBound (X := X) (Y := Y) (Yhat := Yhat) e n gap Δ j
    have hxy_inner : ∀ xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i),
        (∑ c : ∀ i : relayNodes d, Fin (L n i) → Fin n → Yhat i.val,
          (PMF.pi (fun i : relayNodes d ↦
            PMF.pi fun _ : Fin (L n i) ↦
              dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)) c).toReal *
          (if (fun t ↦ ((xy t).1, (xy t).2, fun i ↦
              c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL_pos n i) δcov
                (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)) ∉
              strongTypicalSet Q n δout then (1 : ℝ) else 0)) ≤
        (if xy ∉ strongTypicalSet (Q.map (fun ω ↦ (ω.1, ω.2.1))) n δ₀ then (1 : ℝ) else 0) +
          stepSum := fun xy ↦ by
      by_cases hxy : xy ∈ strongTypicalSet (Q.map (fun ω ↦ (ω.1, ω.2.1))) n δ₀
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h hxy).elim), zero_add,
          inner_sum_eq_prefixNotTypProb_top hd pX1 pX pYhat W e (hL_pos n) δcov δout xy]
        have hηm : ((m : ℝ) + 1) / ((m : ℝ) + 1) * δout = δout := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm1]
        have hind := prefix_atypical_prob_induction hd pX1 pX pYhat W e hn (hL_pos n)
          hδcov_pos hδ₀_pos.le hδout (min_le_left _ _) hcard_δ₀ (hL_ge n hn) hgap_i hmarkov_i
          htail_i xy hxy m le_rfl
        rwa [hηm] at hind
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim)]
        have hle1 : (∑ c : ∀ i : relayNodes d, Fin (L n i) → Fin n → Yhat i.val,
            (PMF.pi (fun i : relayNodes d ↦
              PMF.pi fun _ : Fin (L n i) ↦
                dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)) c).toReal *
            (if (fun t ↦ ((xy t).1, (xy t).2, fun i ↦
                c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL_pos n i) δcov
                  (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)) ∉
                strongTypicalSet Q n δout then (1 : ℝ) else 0)) ≤ 1 := by
          calc _ ≤ ∑ c, (PMF.pi (fun i : relayNodes d ↦
                PMF.pi fun _ : Fin (L n i) ↦
                  dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)) c).toReal
                  * 1 := Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
                    (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
            _ = 1 := by simp only [mul_one]; exact PMF.sum_toReal_eq_one _
        have hss_nn : 0 ≤ stepSum :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp only [prefixStepBound]; positivity
        linarith
    have houter :
        (∑ xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i),
          (PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) xy).toReal *
          ∑ c : ∀ i : relayNodes d, Fin (L n i) → Fin n → Yhat i.val,
            (PMF.pi (fun i : relayNodes d ↦
              PMF.pi fun _ : Fin (L n i) ↦
                dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i) (fun t ↦ (xy t).1 i.val)) c).toReal *
            (if (fun t ↦ ((xy t).1, (xy t).2, fun i ↦
                c i (cfRelayCompressIdx hd pX1 pX pYhat W i (hL_pos n i) δcov
                  (fun s ↦ (xy s).1 i.val) (fun s ↦ (xy s).2 i.val) (c i)) t)) ∉
                strongTypicalSet Q n δout then (1 : ℝ) else 0)) ≤
        (∑ xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i),
          if xy ∉ strongTypicalSet (Q.map (fun ω ↦ (ω.1, ω.2.1))) n δ₀ then
            (PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) xy).toReal
          else 0) + stepSum := by
      have h1 := Finset.sum_le_sum fun xy (_ : xy ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hxy_inner xy)
          (ENNReal.toReal_nonneg
            (a := PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) xy))
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
        one_mul] at h1
      exact h1.trans_eq (congrArg (· + stepSum) (Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> simp))
    have hQxy : Q.map (fun ω ↦ (ω.1, ω.2.1)) = channelJointPMF (cfInputPMF hd pX1 pX) W :=
      cfJointPMF_map_xy hd pX1 pX pYhat W
    have hxy_tail : (∑ xy : Fin n → (∀ i : Fin d, X i) × (∀ i : Fin d, Y i),
        if xy ∉ strongTypicalSet (Q.map (fun ω ↦ (ω.1, ω.2.1))) n δ₀ then
          (PMF.pi (fun _ : Fin n ↦ channelJointPMF (cfInputPMF hd pX1 pX) W) xy).toReal
        else 0) ≤ 2 * cardXY * Real.exp (-(n : ℝ) * hoeffdingRate δ₀) := by
      have hbd := pi_not_mem_strongTypicalSet_le_exp
        (channelJointPMF (cfInputPMF hd pX1 pX) W) hn hδ₀_pos
      refine (Finset.sum_congr rfl fun xy _ ↦ ?_).trans_le hbd
      simp only [hQxy]
    exact houter.trans (add_le_add hxy_tail le_rfl)
  exact ⟨δcov, hδcov_pos, hδcov_lt, squeeze_zero'
    (Filter.Eventually.of_forall fun n ↦
      cfSingleBlockNotTypicalProb_nonneg hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout)
    hle_B hB_tendsto⟩

end MainCoveringTheorem

end PaperLib.InformationTheory

end
