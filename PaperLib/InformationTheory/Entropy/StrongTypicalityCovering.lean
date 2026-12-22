module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.CodingTools
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.StrongTypicality

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strong Typicality, Log-Likelihood Bounds, Concentration, and Random Covering

Paper-independent finite-alphabet tools for channel coding and random covering under standard
Lean axioms:

1. **Strong typicality sets**: `[Fintype]`-free `Set` formulation `strongTypicalSet` (matching the
   canonical `Finset` carrier `strongTypicalFinset` for all finite alphabets and `1 ≤ n` via
   `mem_strongTypicalSet_iff_mem_strongTypicalFinset`), monotonicity, pushforward
   (`strongTypicalSet_map`), and equivalence invariance (`strongTypicalSet_comp_equiv`).
2. **Conditional channel extraction**: `condChannelOfPMF` and its product rule
   `condChannelOfPMF_mul_snd`.
3. **Log-product likelihood bounds**: two-sided base-`2` exponential bounds on
   `strongTypicalSet` for `dmcExtend` (`dmcExtend_toReal_bounds_of_mem_strongTypicalSet`) and
   `PMF.pi` (`pmf_pi_toReal_bounds_of_mem_strongTypicalSet`).
4. **Change-of-measure packing bound**: `sum_dmcExtend_strongTypicalSet_le`.
5. **Finite Chernoff--Hoeffding concentration on `PMF.pi`**: `hoeffdingRate`,
   `pi_abs_sum_sub_mean_ge_le_exp`, `pi_not_mem_strongTypicalSet_le_exp`, and
   `dmcExtend_not_mem_strongTypicalSet_le_exp`.
6. **First-match random covering selector and leave-one-out coupling**: `firstMatchIdx`,
   `firstMatchIdxSkip`, `sum_pi_firstMatchIdx_mul_le`, and `sum_pi_forall_notMem_eq`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Set

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Strong typicality sets -/

section StrongTypicalSet

/-- Set of length-`n` tuples over `α` that are `δ`-strongly typical with respect to `Q`. -/
def strongTypicalSet {α : Type*} [DecidableEq α] (Q : PMF α) (n : ℕ) (δ : ℝ) :
    Set (Fin n → α) :=
  {x | (∀ a : α, |(empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal| ≤ δ) ∧
    (∀ a : α, Q a = 0 → empiricalCount x a = 0)}

/-- Definitional unfolding of `strongTypicalSet`. -/
lemma strongTypicalSet_def {α : Type*} [DecidableEq α] (Q : PMF α) (n : ℕ) (δ : ℝ) :
    strongTypicalSet Q n δ =
      {x | (∀ a : α, |(empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal| ≤ δ) ∧
        (∀ a : α, Q a = 0 → empiricalCount x a = 0)} := by rfl

/-- Membership characterization for `strongTypicalSet`. -/
@[grind =] theorem mem_strongTypicalSet_iff {α : Type*} [DecidableEq α]
    {Q : PMF α} {n : ℕ} {δ : ℝ} {x : Fin n → α} :
    x ∈ strongTypicalSet Q n δ ↔
      (∀ a : α, |(empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal| ≤ δ) ∧
        (∀ a : α, Q a = 0 → empiricalCount x a = 0) := Iff.rfl

/-- For finite alphabets and block length `1 ≤ n`, membership in `strongTypicalSet Q n δ`
coincides with membership in the canonical `Finset` carrier `strongTypicalFinset n Q δ`. -/
theorem mem_strongTypicalSet_iff_mem_strongTypicalFinset {α : Type*} [Fintype α] [DecidableEq α]
    {Q : PMF α} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {x : Fin n → α} :
    x ∈ strongTypicalSet Q n δ ↔ x ∈ strongTypicalFinset n Q δ := by
  rw [mem_strongTypicalSet_iff, mem_strongTypicalFinset_iff hn]
  constructor
  · rintro ⟨hfreq, hzero⟩
    refine ⟨fun a hQa ↦ ?_, fun a _ ↦ ?_⟩
    · simpa only [empiricalCount_def] using hzero a hQa
    · simpa only [empiricalCount_def] using hfreq a
  · rintro ⟨hzero, hfreq⟩
    obtain ⟨a₀, ha₀⟩ := Q.support_nonempty
    have hQa₀ : Q a₀ ≠ 0 := (Q.mem_support_iff a₀).mp ha₀
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hfreq a₀ hQa₀)
    refine ⟨fun a ↦ ?_, fun a hQa ↦ ?_⟩
    · by_cases hQa : Q a = 0
      · have hc : empiricalCount x a = 0 := by simpa only [empiricalCount_def] using hzero a hQa
        simp [hc, hQa, hδ]
      · simpa only [empiricalCount_def] using hfreq a hQa
    · simpa only [empiricalCount_def] using hzero a hQa

/-- Strong typicality is monotone in the tolerance parameter `δ`. -/
theorem strongTypicalSet_mono {α : Type*} [DecidableEq α] (Q : PMF α) (n : ℕ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    strongTypicalSet Q n δ₁ ⊆ strongTypicalSet Q n δ₂ := fun _ hx ↦
  ⟨fun a ↦ (hx.1 a).trans hδ, hx.2⟩

private lemma empiricalCount_comp_eq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] {n : ℕ} (x : Fin n → α) (f : α → β) (b : β) :
    (empiricalCount (fun t ↦ f (x t)) b : ℝ) =
      ∑ a : α, if f a = b then (empiricalCount x a : ℝ) else 0 := by
  have h1 : (empiricalCount (fun t ↦ f (x t)) b : ℝ) =
      ∑ t : Fin n, if f (x t) = b then (1 : ℝ) else 0 := by simp [empiricalCount_def]
  rw [h1, sum_comp_eq_sum_empiricalCount x (fun a ↦ if f a = b then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

private lemma toReal_pmf_map_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (Q : PMF α) (f : α → β) (b : β) :
    (Q.map f b).toReal = ∑ a : α, if f a = b then (Q a).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = f a
  · simp [h]
  · simp [h, Ne.symm h]

/-- Strong typicality is preserved under pushforward by `f : α → β`, scaling `δ` by
`Fintype.card α`. -/
theorem strongTypicalSet_map {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] {Q : PMF α} {n : ℕ} {δ : ℝ} {x : Fin n → α}
    (hx : x ∈ strongTypicalSet Q n δ) (f : α → β) :
    (fun t ↦ f (x t)) ∈ strongTypicalSet (Q.map f) n ((Fintype.card α : ℝ) * δ) := by
  rw [mem_strongTypicalSet_iff] at hx ⊢
  refine ⟨fun b ↦ ?_, fun b hb ↦ ?_⟩
  · have hdiff : (empiricalCount (fun t ↦ f (x t)) b : ℝ) / (n : ℝ) - (Q.map f b).toReal =
        ∑ a : α, if f a = b then ((empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal) else 0 := by
      rw [empiricalCount_comp_eq_sum, toReal_pmf_map_eq_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hdiff]
    calc |∑ a : α, if f a = b then
            ((empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal) else 0|
        ≤ ∑ a : α, |if f a = b then
            ((empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : α, δ := Finset.sum_le_sum fun a _ ↦ by
          split_ifs
          · exact hx.1 a
          · rw [abs_zero]; exact (abs_nonneg _).trans (hx.1 a)
      _ = (Fintype.card α : ℝ) * δ := by simp
  · have hsum0 : (∑ a : α, if b = f a then Q a else 0) = 0 := by
      rw [PMF.map_apply, tsum_fintype] at hb
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hb
      by_cases h : b = f a <;> simp [h]
    refine Nat.cast_eq_zero.mp (by
      rw [empiricalCount_comp_eq_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with hfa
      · have hQa : Q a = 0 := by
          simpa [hfa] using (Finset.sum_eq_zero_iff.mp hsum0) a (Finset.mem_univ a)
        simp [hx.2 a hQa]
      · rfl)

/-- Strong typicality is invariant under relabeling the alphabet by an equivalence `e : α ≃ β`. -/
theorem strongTypicalSet_comp_equiv {α β : Type*} [DecidableEq α]
    [DecidableEq β] (Q : PMF α) (n : ℕ) (δ : ℝ) (e : α ≃ β) (x : Fin n → α) :
    (fun t ↦ e (x t)) ∈ strongTypicalSet (Q.map e) n δ ↔ x ∈ strongTypicalSet Q n δ := by
  have hcount : ∀ a : α, empiricalCount (fun t ↦ e (x t)) (e a) = empiricalCount x a := fun a ↦ by
    simp [empiricalCount_def, e.injective.eq_iff]
  have hmap : ∀ a : α, Q.map e (e a) = Q a := fun a ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [e.injective.ne ha'.symm]
  simp only [mem_strongTypicalSet_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun a ↦ by simpa [hcount a, hmap a] using h1 (e a),
        fun a ha ↦ by simpa [hcount a] using h2 (e a) (by simpa [hmap a] using ha)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun b ↦ ?_, fun b hb ↦ ?_⟩⟩
  · have hc : empiricalCount (fun t ↦ e (x t)) b = empiricalCount x (e.symm b) := by
      simpa using hcount (e.symm b)
    have hm : Q.map e b = Q (e.symm b) := by simpa using hmap (e.symm b)
    rw [hc, hm]; exact h1 (e.symm b)
  · have hc : empiricalCount (fun t ↦ e (x t)) b = empiricalCount x (e.symm b) := by
      simpa using hcount (e.symm b)
    have hm : Q.map e b = Q (e.symm b) := by simpa using hmap (e.symm b)
    rw [hc]; exact h2 (e.symm b) (hm ▸ hb)

end StrongTypicalSet

/-! ### Conditional channel extraction -/

section CondChannel

/-- Conditional discrete channel `β → PMF α` extracted from a joint distribution `Q : PMF (α × β)`,
defaulting to a point mass on zero-probability fibers. -/
def condChannelOfPMF {α β : Type*} [Fintype α] [Nonempty α] (Q : PMF (α × β)) :
    DiscreteChannel β α := fun b ↦ by
  classical
  exact if h : Q.map Prod.snd b ≠ 0 then
    PMF.ofFintype (fun a ↦ Q (a, b) / Q.map Prod.snd b) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← PMF.map_snd_apply_fintype,
        ENNReal.mul_inv_cancel h (PMF.apply_ne_top _ _)])
  else
    PMF.pure (Classical.arbitrary α)

/-- Definitional unfolding of `condChannelOfPMF`. -/
lemma condChannelOfPMF_def {α β : Type*} [Fintype α] [Nonempty α] (Q : PMF (α × β)) (b : β)
    [Decidable (Q.map Prod.snd b ≠ 0)] :
    condChannelOfPMF Q b =
      if h : Q.map Prod.snd b ≠ 0 then
        PMF.ofFintype (fun a ↦ Q (a, b) / Q.map Prod.snd b) (by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← PMF.map_snd_apply_fintype,
            ENNReal.mul_inv_cancel h (PMF.apply_ne_top _ _)])
      else
        PMF.pure (Classical.arbitrary α) := by
  unfold condChannelOfPMF
  split_ifs <;> rfl

/-- Evaluation of `condChannelOfPMF Q b a` when the marginal `Q.map Prod.snd b` is nonzero. -/
theorem condChannelOfPMF_apply_of_ne_zero {α β : Type*} [Fintype α] [Nonempty α]
    (Q : PMF (α × β)) {b : β} (hb : Q.map Prod.snd b ≠ 0) (a : α) :
    condChannelOfPMF Q b a = Q (a, b) / Q.map Prod.snd b := by
  classical
  rw [condChannelOfPMF_def]
  split_ifs
  exact PMF.ofFintype_apply _ a

/-- Product rule: multiplying the second marginal of `Q` by `condChannelOfPMF Q` recovers `Q`. -/
theorem condChannelOfPMF_mul_snd {α β : Type*} [Fintype α] [Nonempty α] (Q : PMF (α × β))
    (a : α) (b : β) :
    Q.map Prod.snd b * condChannelOfPMF Q b a = Q (a, b) := by
  by_cases hb : Q.map Prod.snd b = 0
  · have hsum : ∑ a' : α, Q (a', b) = 0 := by rw [← PMF.map_snd_apply_fintype, hb]
    have hQ : Q (a, b) = 0 := (Finset.sum_eq_zero_iff.mp hsum) a (Finset.mem_univ a)
    simp [hb, hQ]
  · rw [condChannelOfPMF_apply_of_ne_zero Q hb a,
      ENNReal.mul_div_cancel hb (PMF.apply_ne_top _ _)]

end CondChannel

/-! ### Log-product likelihood bounds on `strongTypicalSet` -/

section LogLikelihoodBounds

/-- Sensitivity constant controlling the base-`2` log-likelihood deviation of `K` on
`strongTypicalSet Q n δ`. -/
def condLogConst {α β : Type*} [Fintype α] [Fintype β] (Q : PMF (α × β))
    (K : DiscreteChannel β α) : ℝ := by
  classical
  exact ∑ z : α × β, if Q z ≠ 0 then |Real.logb 2 (K z.2 z.1).toReal| else 0

/-- Definitional unfolding of `condLogConst`. -/
lemma condLogConst_def {α β : Type*} [Fintype α] [Fintype β] (Q : PMF (α × β))
    (K : DiscreteChannel β α) [DecidablePred fun z : α × β ↦ Q z ≠ 0] :
    condLogConst Q K =
      ∑ z : α × β, if Q z ≠ 0 then |Real.logb 2 (K z.2 z.1).toReal| else 0 := by
  unfold condLogConst
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : Q z ≠ 0 <;> simp [h]

/-- `condLogConst Q K` is nonnegative. -/
theorem condLogConst_nonneg {α β : Type*} [Fintype α] [Fintype β] (Q : PMF (α × β))
    (K : DiscreteChannel β α) : 0 ≤ condLogConst Q K := by
  classical
  rw [condLogConst_def]
  exact Finset.sum_nonneg fun z _ ↦ by split_ifs <;> positivity

/-- Sensitivity constant controlling the base-`2` log-likelihood deviation of `p` on
`strongTypicalSet p n δ`. -/
def marginalLogConst {α : Type*} [Fintype α] (p : PMF α) : ℝ := by
  classical
  exact ∑ a : α, if p a ≠ 0 then |Real.logb 2 (p a).toReal| else 0

/-- Definitional unfolding of `marginalLogConst`. -/
lemma marginalLogConst_def {α : Type*} [Fintype α] (p : PMF α)
    [DecidablePred fun a : α ↦ p a ≠ 0] :
    marginalLogConst p = ∑ a : α, if p a ≠ 0 then |Real.logb 2 (p a).toReal| else 0 := by
  unfold marginalLogConst
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : p a ≠ 0 <;> simp [h]

/-- `marginalLogConst p` is nonnegative. -/
theorem marginalLogConst_nonneg {α : Type*} [Fintype α] (p : PMF α) :
    0 ≤ marginalLogConst p := by
  classical
  rw [marginalLogConst_def]
  exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity

private lemma neg_condEntropyRVBits_eq_sum_logb {α β : Type*} [Fintype α] [Fintype β]
    (Q : PMF (α × β)) (K : DiscreteChannel β α) [DecidablePred fun z : α × β ↦ Q z ≠ 0]
    (hK : ∀ a b, Q (a, b) ≠ 0 → Q.map Prod.snd b * K b a = Q (a, b)) :
    -condEntropyRVBits Q Prod.fst Prod.snd =
      ∑ z : α × β,
        if Q z ≠ 0 then (Q z).toReal * Real.logb 2 (K z.2 z.1).toReal else 0 := by
  classical
  have hmap : (Q.map fun ω : α × β ↦ (ω.1, ω.2)) = Q := PMF.map_id Q
  rw [condEntropyRVBits_def, hmap, pmfCondEntropyReal_def, Fintype.sum_prod_type_right,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hQ : Q (a, b) = 0
  · simp [hQ]
  · have hmul : (Q.map Prod.snd b).toReal * (K b a).toReal = (Q (a, b)).toReal := by
      have h1 := congrArg ENNReal.toReal (hK a b hQ); rwa [ENNReal.toReal_mul] at h1
    have hQpos : 0 < (Q (a, b)).toReal := ENNReal.toReal_pos hQ (PMF.apply_ne_top _ _)
    have hSpos : (Q.map Prod.snd b).toReal ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; linarith
    have hdiv : (Q.map Prod.snd b).toReal / (Q (a, b)).toReal = ((K b a).toReal)⁻¹ := by
      rw [← hmul, div_mul_eq_div_div, div_self hSpos, one_div]
    rw [ite_eq_left hQ, hdiv, Real.log_inv, mul_neg, neg_div, neg_neg, mul_div_assoc]; rfl

/-- Two-sided base-`2` exponential likelihood bounds for `dmcExtend n K v u` whenever `(u, v)`
lies in `strongTypicalSet Q n δ` and `K` is consistent with `Q` on its support. -/
theorem dmcExtend_toReal_bounds_of_mem_strongTypicalSet {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Q : PMF (α × β)) (K : DiscreteChannel β α)
    (hK : ∀ a b, Q (a, b) ≠ 0 → Q.map Prod.snd b * K b a = Q (a, b))
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {u : Fin n → α} {v : Fin n → β}
    (huv : (fun t ↦ (u t, v t)) ∈ strongTypicalSet Q n δ) :
    (2 : ℝ) ^ (-(n : ℝ) * (condEntropyRVBits Q Prod.fst Prod.snd + condLogConst Q K * δ)) ≤
        (dmcExtend n K v u).toReal ∧
      (dmcExtend n K v u).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (condEntropyRVBits Q Prod.fst Prod.snd - condLogConst Q K * δ)) := by
  let z : Fin n → α × β := fun t ↦ (u t, v t)
  rw [mem_strongTypicalSet_iff] at huv
  have hKpos : ∀ t : Fin n, 0 < (K (v t) (u t)).toReal := fun t ↦ by
    have hcnt : 0 < empiricalCount z (u t, v t) :=
      (empiricalCount_pos_iff z (u t, v t)).mpr ⟨t, rfl⟩
    have hQne : Q (u t, v t) ≠ 0 := fun h0 ↦ by
      have h0' : empiricalCount z (u t, v t) = 0 := huv.2 _ h0
      omega
    have hKne : K (v t) (u t) ≠ 0 := fun h0 ↦ by
      have := hK (u t) (v t) hQne; rw [h0, mul_zero] at this; exact hQne this.symm
    exact ENNReal.toReal_pos hKne (PMF.apply_ne_top _ _)
  have hdmc : (dmcExtend n K v u).toReal =
      (2 : ℝ) ^ (∑ t : Fin n, Real.logb 2 (K (v t) (u t)).toReal) := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_congr rfl fun t _ ↦
      (Real.rpow_logb (by norm_num) (by norm_num) (hKpos t)).symm
  let S : ℝ := ∑ t : Fin n, Real.logb 2 (K (v t) (u t)).toReal
  have hS_eq : S = ∑ p : α × β,
      if Q p ≠ 0 then (empiricalCount z p : ℝ) * Real.logb 2 (K p.2 p.1).toReal else 0 := by
    change ∑ t : Fin n, Real.logb 2 (K (z t).2 (z t).1).toReal = _
    rw [sum_comp_eq_sum_empiricalCount z (fun p ↦ Real.logb 2 (K p.2 p.1).toReal)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hQ : Q p = 0
    · rw [huv.2 p hQ]; simp [hQ]
    · simp [hQ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |S - (-(n : ℝ) * condEntropyRVBits Q Prod.fst Prod.snd)| ≤
      (n : ℝ) * (condLogConst Q K * δ) := by
    have hsub : S - (-(n : ℝ) * condEntropyRVBits Q Prod.fst Prod.snd) =
        ∑ p : α × β, if Q p ≠ 0 then
          ((empiricalCount z p : ℝ) - (n : ℝ) * (Q p).toReal) *
            Real.logb 2 (K p.2 p.1).toReal else 0 := by
      have hH := neg_condEntropyRVBits_eq_sum_logb Q K hK
      have hmul : -(n : ℝ) * condEntropyRVBits Q Prod.fst Prod.snd =
          (n : ℝ) * (-condEntropyRVBits Q Prod.fst Prod.snd) := by ring
      rw [hS_eq, hmul, hH, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
    rw [hsub]
    calc |∑ p : α × β, if Q p ≠ 0 then
            ((empiricalCount z p : ℝ) - (n : ℝ) * (Q p).toReal) *
              Real.logb 2 (K p.2 p.1).toReal else 0|
        ≤ ∑ p : α × β, |if Q p ≠ 0 then
            ((empiricalCount z p : ℝ) - (n : ℝ) * (Q p).toReal) *
              Real.logb 2 (K p.2 p.1).toReal else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : α × β, if Q p ≠ 0 then
            ((n : ℝ) * δ) * |Real.logb 2 (K p.2 p.1).toReal| else 0 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h2 : (empiricalCount z p : ℝ) - (n : ℝ) * (Q p).toReal =
                (n : ℝ) * ((empiricalCount z p : ℝ) / (n : ℝ) - (Q p).toReal) := by
              field_simp [ne_of_gt hn_pos]
            rw [h2, abs_mul, abs_of_pos hn_pos]
            exact mul_le_mul_of_nonneg_left (huv.1 p) hn_pos.le
          · simp
      _ = (n : ℝ) * (condLogConst Q K * δ) := by
          rw [condLogConst_def, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hbounds := abs_le.mp habs
  rw [hdmc]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩

/-- Two-sided base-`2` exponential likelihood bounds for `PMF.pi (fun _ : Fin n ↦ p)` on
`strongTypicalSet p n δ`. -/
theorem pmf_pi_toReal_bounds_of_mem_strongTypicalSet {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {x : Fin n → α}
    (hx : x ∈ strongTypicalSet p n δ) :
    (2 : ℝ) ^ (-(n : ℝ) * (entropyRVBits p id + marginalLogConst p * δ)) ≤
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (entropyRVBits p id - marginalLogConst p * δ)) := by
  let e : α ≃ α × Unit := (Equiv.prodPUnit α).symm
  let Q : PMF (α × Unit) := p.map e
  let K : DiscreteChannel Unit α := fun _ ↦ p
  have hQ_apply : ∀ a : α, Q (a, ()) = p a := fun a ↦ by
    change p.map e (e a) = p a
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [e.injective.ne ha'.symm]
  have hK : ∀ (a : α) (b : Unit), Q (a, b) ≠ 0 → Q.map Prod.snd b * K b a = Q (a, b) := by
    intro a b _; cases b
    have hsnd : Q.map Prod.snd () = 1 := by
      have hsum : ∑ _u : Unit, Q.map Prod.snd _u = 1 :=
        PMF.tsum_coe (Q.map Prod.snd) ▸ (tsum_fintype _).symm
      simpa using hsum
    simp [K, hsnd, hQ_apply a]
  have hmain := dmcExtend_toReal_bounds_of_mem_strongTypicalSet Q K hK hn
    ((strongTypicalSet_comp_equiv p n δ e x).mpr hx)
  have hH : condEntropyRVBits Q Prod.fst Prod.snd = entropyRVBits p id := by
    rw [condEntropyRVBits_of_subsingleton_right, entropyRVBits_def, entropyRVBits_def]
    have hfst : Q.map Prod.fst = p.map id := by rw [PMF.map_comp]; rfl
    rw [hfst]
  have hC : condLogConst Q K = marginalLogConst p := by
    rw [condLogConst_def, marginalLogConst_def, Fintype.sum_prod_type_right]
    simp [K, hQ_apply]
  have hdmc : dmcExtend n K (fun _ ↦ ()) x = PMF.pi (fun _ : Fin n ↦ p) x := rfl
  rwa [hH, hC, hdmc] at hmain

end LogLikelihoodBounds

/-! ### Generic change-of-measure packing bound -/

section ChangeOfMeasurePacking

/-- **Change-of-measure packing bound**: if `Kwrong` assigns probability at most `2 ^ (-n * E)`
to every `u` jointly `δ`-strongly typical with `v` under `Q`, then the total `Kwrong`-probability
of the typical fiber is at most `2 ^ (-n * (E - H(X | Y) - C(Q, K_Q) * δ))`. -/
theorem sum_dmcExtend_strongTypicalSet_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] (Q : PMF (α × β))
    (Kwrong : DiscreteChannel β α) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (E : ℝ)
    (v : Fin n → β) [DecidablePred (· ∈ strongTypicalSet Q n δ)]
    (hwrong : ∀ u : Fin n → α, (fun t ↦ (u t, v t)) ∈ strongTypicalSet Q n δ →
      (dmcExtend n Kwrong v u).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * E)) :
    (∑ u : Fin n → α, if (fun t ↦ (u t, v t)) ∈ strongTypicalSet Q n δ then
        (dmcExtend n Kwrong v u).toReal else 0) ≤
      (2 : ℝ) ^ (-(n : ℝ) * (E - condEntropyRVBits Q Prod.fst Prod.snd -
        condLogConst Q (condChannelOfPMF Q) * δ)) := by
  classical
  let K₀ : DiscreteChannel β α := condChannelOfPMF Q
  let A : ℝ := condEntropyRVBits Q Prod.fst Prod.snd + condLogConst Q K₀ * δ
  have hK₀ : ∀ a b, Q (a, b) ≠ 0 → Q.map Prod.snd b * K₀ b a = Q (a, b) :=
    fun a b _ ↦ condChannelOfPMF_mul_snd Q a b
  have hpoint : ∀ u : Fin n → α,
      (if (fun t ↦ (u t, v t)) ∈ strongTypicalSet Q n δ then
          (dmcExtend n Kwrong v u).toReal else 0) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - A)) * (dmcExtend n K₀ v u).toReal := fun u ↦ by
    split_ifs with hu
    · have hlo : (2 : ℝ) ^ (-(n : ℝ) * A) ≤ (dmcExtend n K₀ v u).toReal :=
        (dmcExtend_toReal_bounds_of_mem_strongTypicalSet Q K₀ hK₀ hn hu).1
      calc (dmcExtend n Kwrong v u).toReal
          ≤ (2 : ℝ) ^ (-(n : ℝ) * E) := hwrong u hu
        _ = (2 : ℝ) ^ (-(n : ℝ) * (E - A)) * (2 : ℝ) ^ (-(n : ℝ) * A) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - A)) * (dmcExtend n K₀ v u).toReal :=
            mul_le_mul_of_nonneg_left hlo (Real.rpow_pos_of_pos (by norm_num) _).le
    · exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le ENNReal.toReal_nonneg
  calc (∑ u : Fin n → α, if (fun t ↦ (u t, v t)) ∈ strongTypicalSet Q n δ then
          (dmcExtend n Kwrong v u).toReal else 0)
      ≤ ∑ u : Fin n → α, (2 : ℝ) ^ (-(n : ℝ) * (E - A)) * (dmcExtend n K₀ v u).toReal :=
        Finset.sum_le_sum fun u _ ↦ hpoint u
    _ = (2 : ℝ) ^ (-(n : ℝ) * (E - A)) * ∑ u : Fin n → α, (dmcExtend n K₀ v u).toReal := by
        rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ (-(n : ℝ) * (E - A)) := by
        rw [(dmcExtend n K₀ v).sum_toReal_eq_one, mul_one]
    _ = (2 : ℝ) ^ (-(n : ℝ) * (E - condEntropyRVBits Q Prod.fst Prod.snd -
          condLogConst Q (condChannelOfPMF Q) * δ)) := by
        congr 1; dsimp [A, K₀]; ring

end ChangeOfMeasurePacking

/-! ### Finite Chernoff--Hoeffding concentration on `PMF.pi` -/

section Concentration

/-- Exponential rate function `min (η / 2) (η ^ 2 / 4)` in the finite Chernoff--Hoeffding bound. -/
def hoeffdingRate (η : ℝ) : ℝ := min (η / 2) (η ^ 2 / 4)

/-- Definitional unfolding of `hoeffdingRate`. -/
lemma hoeffdingRate_def (η : ℝ) : hoeffdingRate η = min (η / 2) (η ^ 2 / 4) := by rfl

/-- `hoeffdingRate η` is strictly positive whenever `0 < η`. -/
lemma hoeffdingRate_pos {η : ℝ} (hη : 0 < η) : 0 < hoeffdingRate η := by
  rw [hoeffdingRate_def]; exact lt_min (by positivity) (by positivity)

private lemma pi_sum_centered_ge_le_exp {α : Type*} [Fintype α] {n : ℕ}
    (μ : Fin n → PMF α) (g : Fin n → α → ℝ)
    (hg1 : ∀ t a, |g t a| ≤ 1) (hg0 : ∀ t, ∑ a : α, (μ t a).toReal * g t a = 0)
    {η : ℝ} (hη : 0 < η) :
    (∑ w : Fin n → α, if (n : ℝ) * η ≤ ∑ t : Fin n, g t (w t) then
        (PMF.pi μ w).toReal else 0) ≤ Real.exp (-(n : ℝ) * hoeffdingRate η) := by
  let lam : ℝ := min 1 (η / 2)
  have hlam_pos : 0 < lam := lt_min one_pos (by linarith)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have hmgf : ∀ t : Fin n, ∑ a : α, (μ t a).toReal * Real.exp (lam * g t a) ≤
      Real.exp (lam ^ 2) := fun t ↦ by
    have hpt : ∀ a : α, Real.exp (lam * g t a) ≤ 1 + lam * g t a + lam ^ 2 := fun a ↦ by
      have hx : lam * g t a ≤ 1 := by
        have h1 : lam * g t a ≤ lam * |g t a| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
        have h2 : lam * |g t a| ≤ 1 * 1 :=
          mul_le_mul hlam_le1 (hg1 t a) (abs_nonneg _) zero_le_one
        linarith
      have hquad := Real.exp_le_one_add_add_sq_div_of_le hx zero_le_one (by norm_num : (1 : ℝ) < 3)
      have hgsq : (g t a) ^ 2 ≤ 1 := by nlinarith [(abs_le.mp (hg1 t a)).1, (abs_le.mp (hg1 t a)).2]
      have hsq : (lam * g t a) ^ 2 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam]
      have hdiv : (lam * g t a) ^ 2 / (2 * (1 - 1 / 3 : ℝ)) ≤ (lam * g t a) ^ 2 :=
        div_le_self (sq_nonneg _) (by norm_num)
      linarith
    calc ∑ a : α, (μ t a).toReal * Real.exp (lam * g t a)
        ≤ ∑ a : α, (μ t a).toReal * (1 + lam * g t a + lam ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg
      _ = (∑ a : α, (μ t a).toReal) + lam * (∑ a : α, (μ t a).toReal * g t a) +
            lam ^ 2 * (∑ a : α, (μ t a).toReal) := by
          have hterm : ∀ a : α, (μ t a).toReal * (1 + lam * g t a + lam ^ 2) =
              (μ t a).toReal + lam * ((μ t a).toReal * g t a) +
                lam ^ 2 * (μ t a).toReal := fun a ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = lam ^ 2 + 1 := by rw [(μ t).sum_toReal_eq_one, hg0 t]; ring
      _ ≤ Real.exp (lam ^ 2) := Real.add_one_le_exp (lam ^ 2)
  have hmarkov : Real.exp (lam * ((n : ℝ) * η)) *
      (∑ w : Fin n → α, if (n : ℝ) * η ≤ ∑ t : Fin n, g t (w t) then
        (PMF.pi μ w).toReal else 0) ≤ Real.exp ((n : ℝ) * lam ^ 2) := by
    rw [Finset.mul_sum]
    calc (∑ w : Fin n → α, Real.exp (lam * ((n : ℝ) * η)) *
            if (n : ℝ) * η ≤ ∑ t : Fin n, g t (w t) then (PMF.pi μ w).toReal else 0)
        ≤ ∑ w : Fin n → α, (PMF.pi μ w).toReal * ∏ t : Fin n, Real.exp (lam * g t (w t)) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          split_ifs with hw
          · rw [← Real.exp_sum, ← Finset.mul_sum, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hlam_pos.le))
              ENNReal.toReal_nonneg
          · rw [mul_zero]
            exact mul_nonneg ENNReal.toReal_nonneg
              (Finset.prod_nonneg fun t _ ↦ (Real.exp_pos _).le)
      _ = ∏ t : Fin n, ∑ a : α, (μ t a).toReal * Real.exp (lam * g t a) :=
          sum_toReal_pi_mul_prod μ (fun t a ↦ Real.exp (lam * g t a))
      _ ≤ ∏ _t : Fin n, Real.exp (lam ^ 2) := by
          gcongr with t _
          exact hmgf t
      _ = Real.exp ((n : ℝ) * lam ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
  have hexp_le : (n : ℝ) * lam ^ 2 - lam * ((n : ℝ) * η) ≤ -(n : ℝ) * hoeffdingRate η := by
    have hrate : lam ^ 2 - lam * η ≤ -hoeffdingRate η := by
      rw [hoeffdingRate_def]
      by_cases h : η / 2 ≤ 1
      · rw [show lam = η / 2 from min_eq_right h]
        linarith [min_le_right (η / 2) (η ^ 2 / 4)]
      · rw [show lam = 1 from min_eq_left (le_of_not_ge h)]
        linarith [min_le_left (η / 2) (η ^ 2 / 4)]
    have hfac : (n : ℝ) * lam ^ 2 - lam * ((n : ℝ) * η) = (n : ℝ) * (lam ^ 2 - lam * η) := by ring
    rw [hfac]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv := (le_div_iff₀' (Real.exp_pos (lam * ((n : ℝ) * η)))).mpr hmarkov
  rw [← Real.exp_sub] at hdiv
  exact hdiv.trans (Real.exp_le_exp.mpr hexp_le)

/-- **Two-sided finite Chernoff--Hoeffding bound on `PMF.pi`**: for independent `[0, 1]`-valued
observables `f t`, `P(|∑ t, (f t (w t) - m t)| ≥ n * η) ≤ 2 * Real.exp (-n * hoeffdingRate η)`. -/
theorem pi_abs_sum_sub_mean_ge_le_exp {α : Type*} [Fintype α] {n : ℕ}
    (μ : Fin n → PMF α) (f : Fin n → α → ℝ)
    (hf : ∀ t a, 0 ≤ f t a ∧ f t a ≤ 1) {η : ℝ} (hη : 0 < η) :
    (∑ w : Fin n → α, if (n : ℝ) * η ≤
        |∑ t : Fin n, (f t (w t) - ∑ a : α, (μ t a).toReal * f t a)| then
        (PMF.pi μ w).toReal else 0) ≤
      2 * Real.exp (-(n : ℝ) * hoeffdingRate η) := by
  let m : Fin n → ℝ := fun t ↦ ∑ a : α, (μ t a).toReal * f t a
  have hm0 : ∀ t, 0 ≤ m t := fun t ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf t a).1
  have hm1 : ∀ t, m t ≤ 1 := fun t ↦
    (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hf t a).2 ENNReal.toReal_nonneg).trans_eq
      (by simp [(μ t).sum_toReal_eq_one])
  let g : Fin n → α → ℝ := fun t a ↦ f t a - m t
  have hg1 : ∀ t a, |g t a| ≤ 1 := fun t a ↦ abs_le.mpr ⟨by linarith [(hf t a).1, hm1 t],
    by linarith [(hf t a).2, hm0 t]⟩
  have hg0 : ∀ t, ∑ a : α, (μ t a).toReal * g t a = 0 := fun t ↦ by
    have hterm : ∀ a : α, (μ t a).toReal * (f t a - m t) =
        (μ t a).toReal * f t a - (μ t a).toReal * m t := fun a ↦ by ring
    simp_rw [g, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, (μ t).sum_toReal_eq_one, one_mul]
    exact sub_self (m t)
  have hpos := pi_sum_centered_ge_le_exp μ g hg1 hg0 hη
  have hneg := pi_sum_centered_ge_le_exp μ (fun t a ↦ -g t a)
    (fun t a ↦ by simpa using hg1 t a)
    (fun t ↦ by simp [mul_neg, Finset.sum_neg_distrib, hg0 t]) hη
  have hsplit : ∀ w : Fin n → α,
      (if (n : ℝ) * η ≤ |∑ t : Fin n, g t (w t)| then (PMF.pi μ w).toReal else 0) ≤
        (if (n : ℝ) * η ≤ ∑ t : Fin n, g t (w t) then (PMF.pi μ w).toReal else 0) +
        (if (n : ℝ) * η ≤ ∑ t : Fin n, -g t (w t) then (PMF.pi μ w).toReal else 0) := fun w ↦ by
    rw [Finset.sum_neg_distrib]
    by_cases h1 : (n : ℝ) * η ≤ ∑ t : Fin n, g t (w t)
    · split_ifs <;> linarith [ENNReal.toReal_nonneg (a := PMF.pi μ w)]
    · by_cases h2 : (n : ℝ) * η ≤ -(∑ t : Fin n, g t (w t))
      · split_ifs <;> linarith [ENNReal.toReal_nonneg (a := PMF.pi μ w)]
      · have habs : ¬((n : ℝ) * η ≤ |∑ t : Fin n, g t (w t)|) := fun h ↦
          (le_abs.mp h).elim h1 h2
        simp [habs, h1, h2]
  calc (∑ w : Fin n → α, if (n : ℝ) * η ≤ |∑ t : Fin n, g t (w t)| then
          (PMF.pi μ w).toReal else 0)
      ≤ (∑ w : Fin n → α, if (n : ℝ) * η ≤ ∑ t : Fin n, g t (w t) then
            (PMF.pi μ w).toReal else 0) +
        (∑ w : Fin n → α, if (n : ℝ) * η ≤ ∑ t : Fin n, -g t (w t) then
            (PMF.pi μ w).toReal else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun w _ ↦ hsplit w
    _ ≤ Real.exp (-(n : ℝ) * hoeffdingRate η) + Real.exp (-(n : ℝ) * hoeffdingRate η) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-(n : ℝ) * hoeffdingRate η) := by ring

/-- Exponential atypicality upper bound for i.i.d. draws from `Q : PMF α`. -/
theorem pi_not_mem_strongTypicalSet_le_exp {α : Type*} [Fintype α] [DecidableEq α]
    (Q : PMF α) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    [DecidablePred (· ∈ strongTypicalSet Q n δ)] :
    (∑ x : Fin n → α, if x ∉ strongTypicalSet Q n δ then
        (PMF.pi (fun _ : Fin n ↦ Q) x).toReal else 0) ≤
      2 * (Fintype.card α : ℝ) * Real.exp (-(n : ℝ) * hoeffdingRate δ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : α → Fin n → α → ℝ := fun a _ y ↦ if y = a then 1 else 0
  have hpoint : ∀ x : Fin n → α,
      (if x ∉ strongTypicalSet Q n δ then (PMF.pi (fun _ : Fin n ↦ Q) x).toReal else 0) ≤
        ∑ a : α, if (n : ℝ) * δ ≤
            |∑ t : Fin n, (f a t (x t) - ∑ y : α, (Q y).toReal * f a t y)| then
            (PMF.pi (fun _ : Fin n ↦ Q) x).toReal else 0 := fun x ↦ by
    by_cases hx : x ∈ strongTypicalSet Q n δ
    · simp only [hx, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      by_cases hsupp : ∀ a : α, Q a = 0 → empiricalCount x a = 0
      · have hex : ∃ a : α, δ < |(empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal| := by
          by_contra hall; push Not at hall
          exact hx (mem_strongTypicalSet_iff.mpr ⟨hall, hsupp⟩)
        obtain ⟨a, ha⟩ := hex
        have hge : (n : ℝ) * δ ≤
            |∑ t : Fin n, (f a t (x t) - ∑ y : α, (Q y).toReal * f a t y)| := by
          have hm : ∀ t : Fin n, ∑ y : α, (Q y).toReal * f a t y = (Q a).toReal := fun _ ↦ by
            simp [f]
          have hsum : ∑ t : Fin n, (f a t (x t) - (Q a).toReal) =
              (n : ℝ) * ((empiricalCount x a : ℝ) / (n : ℝ) - (Q a).toReal) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, show ∑ t : Fin n, f a t (x t) = (empiricalCount x a : ℝ) by
                simp [f, empiricalCount_def]]
            field_simp [ne_of_gt hn_pos]
          simp_rw [hm]; rw [hsum, abs_mul, abs_of_pos hn_pos]
          exact mul_le_mul_of_nonneg_left ha.le hn_pos.le
        have hle := Finset.single_le_sum (f := fun a : α ↦
            if (n : ℝ) * δ ≤
              |∑ t : Fin n, (f a t (x t) - ∑ y : α, (Q y).toReal * f a t y)| then
              (PMF.pi (fun _ : Fin n ↦ Q) x).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ a)
        simpa only [hge, ↓reduceIte] using hle
      · push Not at hsupp
        obtain ⟨a, hQa, hcnt⟩ := hsupp
        obtain ⟨t, ht⟩ := (empiricalCount_pos_iff x a).mp (Nat.pos_of_ne_zero hcnt)
        have hpi0 : PMF.pi (fun _ : Fin n ↦ Q) x = 0 := by
          rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, hQa])
        rw [hpi0, ENNReal.toReal_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  calc (∑ x : Fin n → α, if x ∉ strongTypicalSet Q n δ then
          (PMF.pi (fun _ : Fin n ↦ Q) x).toReal else 0)
      ≤ ∑ a : α, ∑ x : Fin n → α, if (n : ℝ) * δ ≤
            |∑ t : Fin n, (f a t (x t) - ∑ y : α, (Q y).toReal * f a t y)| then
            (PMF.pi (fun _ : Fin n ↦ Q) x).toReal else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_le_sum fun x _ ↦ hpoint x
    _ ≤ ∑ _a : α, 2 * Real.exp (-(n : ℝ) * hoeffdingRate δ) :=
        Finset.sum_le_sum fun a _ ↦
          pi_abs_sum_sub_mean_ge_le_exp (fun _ ↦ Q) (f a) (fun _ y ↦ by
            dsimp [f]; split_ifs <;> norm_num) hδ
    _ = 2 * (Fintype.card α : ℝ) * Real.exp (-(n : ℝ) * hoeffdingRate δ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Exponential conditional atypicality bound for `dmcExtend n K v` given a `δ₀`-strongly typical
`v` under `Q.map Prod.snd` (`δ₀ < δ`). -/
theorem dmcExtend_not_mem_strongTypicalSet_le_exp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Q : PMF (α × β)) (K : DiscreteChannel β α)
    (hK : ∀ a b, Q.map Prod.snd b * K b a = Q (a, b))
    {n : ℕ} (hn : 1 ≤ n) {δ₀ δ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ < δ)
    {v : Fin n → β} (hv : v ∈ strongTypicalSet (Q.map Prod.snd) n δ₀)
    [DecidablePred (· ∈ strongTypicalSet Q n δ)] :
    (∑ u : Fin n → α, if (fun t ↦ (u t, v t)) ∉ strongTypicalSet Q n δ then
        (dmcExtend n K v u).toReal else 0) ≤
      2 * (Fintype.card (α × β) : ℝ) * Real.exp (-(n : ℝ) * hoeffdingRate (δ - δ₀)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη : 0 < δ - δ₀ := sub_pos.mpr hδ
  rw [mem_strongTypicalSet_iff] at hv
  let μ : Fin n → PMF α := fun t ↦ K (v t)
  let f : α × β → Fin n → α → ℝ := fun p t x ↦ if x = p.1 ∧ v t = p.2 then 1 else 0
  have hpoint : ∀ u : Fin n → α,
      (if (fun t ↦ (u t, v t)) ∉ strongTypicalSet Q n δ then (PMF.pi μ u).toReal else 0) ≤
        ∑ p : α × β, if (n : ℝ) * (δ - δ₀) ≤
            |∑ t : Fin n, (f p t (u t) - ∑ x : α, (μ t x).toReal * f p t x)| then
            (PMF.pi μ u).toReal else 0 := fun u ↦ by
    by_cases hu : (fun t ↦ (u t, v t)) ∈ strongTypicalSet Q n δ
    · simp only [hu, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · simp only [hu, not_false_eq_true, ↓reduceIte]
      by_cases hsupp : ∀ p : α × β, Q p = 0 → empiricalCount (fun t ↦ (u t, v t)) p = 0
      · have hex : ∃ p : α × β,
            δ < |(empiricalCount (fun t ↦ (u t, v t)) p : ℝ) / (n : ℝ) - (Q p).toReal| := by
          by_contra hall; push Not at hall
          exact hu (mem_strongTypicalSet_iff.mpr ⟨hall, hsupp⟩)
        obtain ⟨⟨a, b⟩, hab⟩ := hex
        have hm : ∀ t : Fin n, ∑ x : α, (μ t x).toReal * f (a, b) t x =
            if v t = b then (K b a).toReal else 0 := fun t ↦ by
          by_cases hvt : v t = b <;> simp [f, μ, hvt]
        have hsum_f : ∑ t : Fin n, f (a, b) t (u t) =
            (empiricalCount (fun t ↦ (u t, v t)) (a, b) : ℝ) := by
          simp [f, empiricalCount_def, Prod.mk.injEq]
        have hsum_m : ∑ t : Fin n, (if v t = b then (K b a).toReal else 0) =
            (empiricalCount v b : ℝ) * (K b a).toReal := by
          simp [empiricalCount_def, Finset.sum_ite]
        have hQab : (Q (a, b)).toReal = (Q.map Prod.snd b).toReal * (K b a).toReal := by
          have := congrArg ENNReal.toReal (hK a b); rw [ENNReal.toReal_mul] at this; exact this.symm
        have hKle : (K b a).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (K b) a)
        have htri : |(empiricalCount (fun t ↦ (u t, v t)) (a, b) : ℝ) / (n : ℝ) -
              (Q (a, b)).toReal| ≤
            |(∑ t : Fin n, (f (a, b) t (u t) - ∑ x : α, (μ t x).toReal * f (a, b) t x)) /
              (n : ℝ)| + δ₀ := by
          have hid : (empiricalCount (fun t ↦ (u t, v t)) (a, b) : ℝ) / (n : ℝ) -
                (Q (a, b)).toReal =
              (∑ t : Fin n, (f (a, b) t (u t) - ∑ x : α, (μ t x).toReal * f (a, b) t x)) /
                (n : ℝ) +
              ((empiricalCount v b : ℝ) / (n : ℝ) - (Q.map Prod.snd b).toReal) *
                (K b a).toReal := by
            simp_rw [hm]; rw [Finset.sum_sub_distrib, hsum_f, hsum_m, hQab]
            field_simp [ne_of_gt hn_pos]; ring
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          gcongr
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          calc |(empiricalCount v b : ℝ) / (n : ℝ) - (Q.map Prod.snd b).toReal| *
                (K b a).toReal
              ≤ δ₀ * 1 := mul_le_mul (hv.1 b) hKle ENNReal.toReal_nonneg hδ₀
            _ = δ₀ := mul_one δ₀
        have hge : (n : ℝ) * (δ - δ₀) ≤
            |∑ t : Fin n, (f (a, b) t (u t) - ∑ x : α, (μ t x).toReal * f (a, b) t x)| := by
          rw [abs_div, abs_of_pos hn_pos] at htri
          exact (le_div_iff₀' hn_pos).mp (by linarith)
        have hle := Finset.single_le_sum (f := fun p : α × β ↦
            if (n : ℝ) * (δ - δ₀) ≤
              |∑ t : Fin n, (f p t (u t) - ∑ x : α, (μ t x).toReal * f p t x)| then
              (PMF.pi μ u).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (a, b))
        simpa only [hge, ↓reduceIte] using hle
      · push Not at hsupp
        obtain ⟨⟨a, b⟩, hQ0, hcnt⟩ := hsupp
        obtain ⟨t, ht⟩ := (empiricalCount_pos_iff (fun t ↦ (u t, v t)) (a, b)).mp
          (Nat.pos_of_ne_zero hcnt)
        have hvt : v t = b := congrArg Prod.snd ht
        have hut : u t = a := congrArg Prod.fst ht
        have hsnd_ne : Q.map Prod.snd b ≠ 0 := fun hs0 ↦ by
          have hc0 := hv.2 b hs0
          have hcpos : 0 < empiricalCount v b := (empiricalCount_pos_iff v b).mpr ⟨t, hvt⟩
          omega
        have hK0 : K b a = 0 := by
          have := hK a b; rw [hQ0] at this; exact (mul_eq_zero.mp this).resolve_left hsnd_ne
        have hpi0 : PMF.pi μ u = 0 := by
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [μ, hvt, hut, hK0])
        rw [hpi0, ENNReal.toReal_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  calc (∑ u : Fin n → α, if (fun t ↦ (u t, v t)) ∉ strongTypicalSet Q n δ then
          (dmcExtend n K v u).toReal else 0)
      ≤ ∑ p : α × β, ∑ u : Fin n → α, if (n : ℝ) * (δ - δ₀) ≤
            |∑ t : Fin n, (f p t (u t) - ∑ x : α, (μ t x).toReal * f p t x)| then
            (PMF.pi μ u).toReal else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_le_sum fun u _ ↦ hpoint u
    _ ≤ ∑ _p : α × β, 2 * Real.exp (-(n : ℝ) * hoeffdingRate (δ - δ₀)) :=
        Finset.sum_le_sum fun p _ ↦
          pi_abs_sum_sub_mean_ge_le_exp μ (f p) (fun _ x ↦ by
            dsimp [f]; split_ifs <;> norm_num) hη
    _ = 2 * (Fintype.card (α × β) : ℝ) * Real.exp (-(n : ℝ) * hoeffdingRate (δ - δ₀)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Concentration

/-! ### First-match random covering selector and leave-one-out coupling -/

section FirstMatchCovering

/-- Smallest index `k : Fin L` satisfying `P k`, defaulting to `⟨0, hL⟩` if none exists. -/
def firstMatchIdx {L : ℕ} (hL : 0 < L) (P : Fin L → Prop) [DecidablePred P] : Fin L :=
  if h : ∃ k : Fin L, P k then Fin.find P h else ⟨0, hL⟩

/-- Definitional unfolding of `firstMatchIdx`. -/
lemma firstMatchIdx_def {L : ℕ} (hL : 0 < L) (P : Fin L → Prop) [DecidablePred P] :
    firstMatchIdx hL P = if h : ∃ k : Fin L, P k then Fin.find P h else ⟨0, hL⟩ := by rfl

/-- If some index satisfies `P`, then `firstMatchIdx hL P` satisfies `P`. -/
theorem firstMatchIdx_spec {L : ℕ} (hL : 0 < L) (P : Fin L → Prop) [DecidablePred P]
    (h : ∃ k : Fin L, P k) : P (firstMatchIdx hL P) := by
  simp only [firstMatchIdx_def, h, ↓reduceDIte]
  exact Fin.find_spec h

/-- `firstMatchIdx hL P = k₀` together with existence of a match holds if and only if `k₀` is the
least index satisfying `P`. -/
theorem firstMatchIdx_eq_iff {L : ℕ} (hL : 0 < L) (P : Fin L → Prop) [DecidablePred P]
    (k₀ : Fin L) :
    ((∃ k : Fin L, P k) ∧ firstMatchIdx hL P = k₀) ↔
      (P k₀ ∧ ∀ j : Fin L, j < k₀ → ¬P j) := by
  rw [firstMatchIdx_def]
  constructor
  · rintro ⟨hex, heq⟩
    simp only [hex, ↓reduceDIte] at heq
    subst heq
    exact ⟨Fin.find_spec hex, fun j hj ↦ Fin.find_min hex hj⟩
  · rintro ⟨hk₀, hmin⟩
    have hex : ∃ k : Fin L, P k := ⟨k₀, hk₀⟩
    refine ⟨hex, ?_⟩
    simp only [hex, ↓reduceDIte]
    rcases lt_trichotomy (Fin.find P hex) k₀ with hlt | heq | hgt
    · exact (hmin _ hlt (Fin.find_spec hex)).elim
    · exact heq
    · exact (Fin.find_min hex hgt hk₀).elim

/-- Leave-one-out variant of `firstMatchIdx`: smallest index `k ≠ k'` satisfying `P k`, defaulting
to an index distinct from `k'` when none exists. -/
def firstMatchIdxSkip {L : ℕ} (hL : 2 ≤ L) (k' : Fin L) (P : Fin L → Prop) [DecidablePred P] :
    Fin L :=
  if h : ∃ k : Fin L, k ≠ k' ∧ P k then Fin.find (fun k : Fin L ↦ k ≠ k' ∧ P k) h
  else if k'.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Definitional unfolding of `firstMatchIdxSkip`. -/
lemma firstMatchIdxSkip_def {L : ℕ} (hL : 2 ≤ L) (k' : Fin L) (P : Fin L → Prop)
    [DecidablePred P] :
    firstMatchIdxSkip hL k' P =
      if h : ∃ k : Fin L, k ≠ k' ∧ P k then Fin.find (fun k : Fin L ↦ k ≠ k' ∧ P k) h
      else if k'.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by rfl

/-- `firstMatchIdxSkip hL k' P` never returns the skipped index `k'`. -/
theorem firstMatchIdxSkip_ne {L : ℕ} (hL : 2 ≤ L) (k' : Fin L) (P : Fin L → Prop)
    [DecidablePred P] : firstMatchIdxSkip hL k' P ≠ k' := by
  rw [firstMatchIdxSkip_def]
  split_ifs with h h0
  · exact (Fin.find_spec h).1
  · intro heq; have hval : (1 : ℕ) = k'.val := congrArg Fin.val heq; omega
  · intro heq; have hval : (0 : ℕ) = k'.val := congrArg Fin.val heq; omega

/-- `firstMatchIdxSkip` depends only on the values of `P` away from `k'`. -/
theorem firstMatchIdxSkip_congr {L : ℕ} (hL : 2 ≤ L) (k' : Fin L) (P P' : Fin L → Prop)
    [DecidablePred P] [DecidablePred P'] (h : ∀ j : Fin L, j ≠ k' → (P j ↔ P' j)) :
    firstMatchIdxSkip hL k' P = firstMatchIdxSkip hL k' P' := by
  have hiff : ∀ k : Fin L, (k ≠ k' ∧ P k) ↔ (k ≠ k' ∧ P' k) := fun k ↦
    ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, (h k hne).mp hp⟩, fun ⟨hne, hp⟩ ↦ ⟨hne, (h k hne).mpr hp⟩⟩
  rw [firstMatchIdxSkip_def, firstMatchIdxSkip_def]
  by_cases hex : ∃ k : Fin L, k ≠ k' ∧ P k
  · have hex' : ∃ k : Fin L, k ≠ k' ∧ P' k := by obtain ⟨k, hk⟩ := hex; exact ⟨k, (hiff k).mp hk⟩
    simp only [hex, hex', ↓reduceDIte]
    rcases lt_trichotomy (Fin.find _ hex) (Fin.find _ hex') with hlt | heq | hgt
    · exact (Fin.find_min hex' hlt ((hiff _).mp (Fin.find_spec hex))).elim
    · exact heq
    · exact (Fin.find_min hex hgt ((hiff _).mpr (Fin.find_spec hex'))).elim
  · have hex' : ¬∃ k : Fin L, k ≠ k' ∧ P' k := fun ⟨k, hk⟩ ↦ hex ⟨k, (hiff k).mpr hk⟩
    simp only [hex, hex', ↓reduceDIte]

/-- Leave-one-out coupling: whenever `firstMatchIdx` avoids `k'`, it agrees with
`firstMatchIdxSkip`. -/
theorem firstMatchIdx_eq_firstMatchIdxSkip {L : ℕ} (hL : 2 ≤ L) (k' : Fin L)
    (P : Fin L → Prop) [DecidablePred P]
    (hne : firstMatchIdx (by omega) P ≠ k') :
    firstMatchIdx (by omega) P = firstMatchIdxSkip hL k' P := by
  by_cases hex : ∃ k : Fin L, P k
  · let k₀ : Fin L := firstMatchIdx (by omega) P
    have hk₀ := (firstMatchIdx_eq_iff (by omega) P k₀).mp ⟨hex, rfl⟩
    have hex' : ∃ k : Fin L, k ≠ k' ∧ P k := ⟨k₀, hne, hk₀.1⟩
    rw [firstMatchIdxSkip_def]
    simp only [hex', ↓reduceDIte]
    rcases lt_trichotomy k₀ (Fin.find _ hex') with hlt | heq | hgt
    · exact (Fin.find_min hex' hlt ⟨hne, hk₀.1⟩).elim
    · exact heq
    · exact (hk₀.2 _ hgt (Fin.find_spec hex').2).elim
  · have hex' : ¬∃ k : Fin L, k ≠ k' ∧ P k := fun ⟨k, _, hk⟩ ↦ hex ⟨k, hk⟩
    rw [firstMatchIdx_def] at hne ⊢
    rw [firstMatchIdxSkip_def]
    simp only [hex, hex', ↓reduceDIte] at hne ⊢
    have hk'0 : k'.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0.symm)
    simp only [hk'0, ↓reduceIte]

/-- **Geometric-series expectation bound for the first-match selector**: under `L` i.i.d. draws
from `μ`, the expected value of a nonnegative function `g` supported on `A` evaluated at the
first draw hitting `A` is bounded by `(∑ a ∈ A, μ(a) g(a)) / μ(A)`. -/
theorem sum_pi_firstMatchIdx_mul_le {α : Type*} [Fintype α] (μ : PMF α) (A : Set α)
    [DecidablePred (· ∈ A)] {L : ℕ} (hL : 0 < L) (g : α → ℝ)
    (hg0 : ∀ a : α, 0 ≤ g a) (hgA : ∀ a : α, a ∉ A → g a = 0)
    (hqA : 0 < ∑ a : α, if a ∈ A then (μ a).toReal else 0) :
    (∑ c : Fin L → α, if ∃ k : Fin L, c k ∈ A then
        (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          g (c (firstMatchIdx hL (fun k ↦ c k ∈ A))) else 0) ≤
      (∑ a : α, if a ∈ A then (μ a).toReal * g a else 0) /
        (∑ a : α, if a ∈ A then (μ a).toReal else 0) := by
  let qA : ℝ := ∑ a : α, if a ∈ A then (μ a).toReal else 0
  let M : ℝ := ∑ a : α, if a ∈ A then (μ a).toReal * g a else 0
  have hcomp : (∑ a : α, if a ∉ A then (μ a).toReal else 0) = 1 - qA := by
    have hadd : qA + (∑ a : α, if a ∉ A then (μ a).toReal else 0) = 1 := by
      dsimp [qA]; rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]).trans
        μ.sum_toReal_eq_one
    linarith
  have h1qA_nn : 0 ≤ 1 - qA := by
    rw [← hcomp]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (hg0 a); rfl]
  let h : Fin L → Fin L → α → ℝ := fun k₀ j a ↦
    if j < k₀ then (if a ∉ A then 1 else 0) else if j = k₀ then g a else 1
  have hpart : ∀ c : Fin L → α,
      (if ∃ k : Fin L, c k ∈ A then
          (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            g (c (firstMatchIdx hL (fun k ↦ c k ∈ A))) else 0) =
        ∑ k₀ : Fin L, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * ∏ j : Fin L, h k₀ j (c j) := by
    intro c
    have hprod : ∀ k₀ : Fin L, ∏ j : Fin L, h k₀ j (c j) =
        if c k₀ ∈ A ∧ ∀ j : Fin L, j < k₀ → c j ∉ A then g (c k₀) else 0 := fun k₀ ↦ by
      by_cases hcond : c k₀ ∈ A ∧ ∀ j : Fin L, j < k₀ → c j ∉ A
      · rw [ite_eq_left hcond]
        rw [Finset.prod_eq_single k₀]
        · simp [h]
        · intro j _ hne
          by_cases hlt : j < k₀ <;> simp [h, hlt, hne, hcond.2]
        · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
      · rw [ite_eq_right hcond]
        by_cases hc : c k₀ ∈ A
        · have hex : ∃ j : Fin L, j < k₀ ∧ c j ∈ A := by
            by_contra hall; push Not at hall; exact hcond ⟨hc, hall⟩
          obtain ⟨j, hjlt, hjA⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hjlt, hjA])
        · exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [h, hgA (c k₀) hc])
    simp_rw [hprod]
    by_cases hex : ∃ k : Fin L, c k ∈ A
    · rw [ite_eq_left hex]
      let k₁ := firstMatchIdx hL (fun k ↦ c k ∈ A)
      have hk₁ : c k₁ ∈ A ∧ ∀ j : Fin L, j < k₁ → c j ∉ A :=
        (firstMatchIdx_eq_iff hL (fun k ↦ c k ∈ A) k₁).mp ⟨hex, rfl⟩
      rw [Finset.sum_eq_single k₁]
      · rw [ite_eq_left hk₁]
      · intro k₀ _ hne
        have hnot : ¬(c k₀ ∈ A ∧ ∀ j : Fin L, j < k₀ → c j ∉ A) := fun hc ↦
          hne ((firstMatchIdx_eq_iff hL (fun k ↦ c k ∈ A) k₀).mpr hc).2.symm
        rw [ite_eq_right hnot, mul_zero]
      · intro hk₁'; exact (hk₁' (Finset.mem_univ k₁)).elim
    · rw [ite_eq_right hex]; symm
      refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
      have hnot : ¬(c k₀ ∈ A ∧ ∀ j : Fin L, j < k₀ → c j ∉ A) := fun hc ↦ hex ⟨k₀, hc.1⟩
      rw [ite_eq_right hnot, mul_zero]
  have hterm : ∀ k₀ : Fin L,
      (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * ∏ j : Fin L, h k₀ j (c j)) =
        (1 - qA) ^ k₀.val * M := fun k₀ ↦ by
    rw [sum_toReal_pi_mul_prod (fun _ : Fin L ↦ μ) (h k₀)]
    have hfac : ∀ j : Fin L, ∑ a : α, (μ a).toReal * h k₀ j a =
        if j < k₀ then 1 - qA else if j = k₀ then M else 1 := fun j ↦ by
      by_cases hlt : j < k₀
      · simp only [h, hlt, ↓reduceIte, mul_ite, mul_one, mul_zero]; exact hcomp
      · by_cases heq : j = k₀
        · subst heq; simp only [h, lt_irrefl, ↓reduceIte]
          exact Finset.sum_congr rfl fun a _ ↦ by
            by_cases ha : a ∈ A <;> simp [ha, hgA]
        · simp only [h, hlt, heq, ↓reduceIte, mul_one]; exact μ.sum_toReal_eq_one
    simp_rw [hfac]
    have hsplit : Finset.univ = insert k₀ ((Finset.univ.filter fun j : Fin L ↦ j < k₀) ∪
          (Finset.univ.filter fun j : Fin L ↦ k₀ < j)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j k₀ with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    have hcard : (Finset.univ.filter fun j : Fin L ↦ j < k₀).card = k₀.val := by
      have hbij : (Finset.univ.filter fun j : Fin L ↦ j < k₀).image Fin.val =
          Finset.range k₀.val := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨j, hj, hm⟩ ↦ hm ▸ hj, fun hm ↦ ⟨⟨m, lt_trans hm k₀.isLt⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_union (by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact (lt_asymm h1 h2).elim)]
    have hmid : (if k₀ < k₀ then 1 - qA else if k₀ = k₀ then M else 1) = M := by simp
    have hlt_prod : (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ j < k₀),
        if j < k₀ then 1 - qA else if j = k₀ then M else 1) = (1 - qA) ^ k₀.val := by
      trans ∏ _j ∈ Finset.univ.filter (fun j : Fin L ↦ j < k₀), (1 - qA)
      · exact Finset.prod_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_filter.mp hj).2
      · rw [Finset.prod_const, hcard]
    have hgt_prod : (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ k₀ < j),
        if j < k₀ then 1 - qA else if j = k₀ then M else 1) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hgt : k₀ < j := (Finset.mem_filter.mp hj).2
        simp [not_lt_of_gt hgt, ne_of_gt hgt]
    rw [hmid, hlt_prod, hgt_prod, mul_one, mul_comm]
  have hgeom : (∑ k₀ : Fin L, (1 - qA) ^ k₀.val) ≤ 1 / qA := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 - qA) ^ k) L, le_div_iff₀' hqA]
    have hmul : qA * ∑ k ∈ Finset.range L, (1 - qA) ^ k = 1 - (1 - qA) ^ L := by
      have h := mul_geom_sum (1 - qA) L; linarith
    rw [hmul]; linarith [pow_nonneg h1qA_nn L]
  calc (∑ c : Fin L → α, if ∃ k : Fin L, c k ∈ A then
          (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            g (c (firstMatchIdx hL (fun k ↦ c k ∈ A))) else 0)
      = ∑ k₀ : Fin L, ∑ c : Fin L → α,
          (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * ∏ j : Fin L, h k₀ j (c j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ hpart c
    _ = (∑ k₀ : Fin L, (1 - qA) ^ k₀.val) * M := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k₀ _ ↦ hterm k₀
    _ ≤ (1 / qA) * M := mul_le_mul_of_nonneg_right hgeom hM_nn
    _ = M / qA := by rw [one_div, inv_mul_eq_div]

/-- **Exact covering failure probability**: under `L` i.i.d. draws from `μ`, the probability that
no draw falls in `A` equals `(1 - μ(A)) ^ L`. -/
theorem sum_pi_forall_notMem_eq {α : Type*} [Fintype α] (μ : PMF α) (A : Set α)
    [DecidablePred (· ∈ A)] (L : ℕ) :
    (∑ c : Fin L → α, if ∀ k : Fin L, c k ∉ A then
        (PMF.pi (fun _ : Fin L ↦ μ) c).toReal else 0) =
      (1 - ∑ a : α, if a ∈ A then (μ a).toReal else 0) ^ L := by
  let h : Fin L → α → ℝ := fun _ a ↦ if a ∉ A then 1 else 0
  have hprod : ∀ c : Fin L → α,
      (if ∀ k : Fin L, c k ∉ A then (PMF.pi (fun _ : Fin L ↦ μ) c).toReal else 0) =
        (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * ∏ k : Fin L, h k (c k) := fun c ↦ by
    by_cases hc : ∀ k : Fin L, c k ∉ A
    · rw [ite_eq_left hc, Finset.prod_eq_one (fun k _ ↦ by simp [h, hc k]), mul_one]
    · rw [ite_eq_right hc]; push Not at hc
      obtain ⟨k, hk⟩ := hc
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h, hk]), mul_zero]
  have hcomp : (∑ a : α, (μ a).toReal * if a ∉ A then (1 : ℝ) else 0) =
      1 - ∑ a : α, if a ∈ A then (μ a).toReal else 0 := by
    have hadd : (∑ a : α, if a ∈ A then (μ a).toReal else 0) +
        (∑ a : α, (μ a).toReal * if a ∉ A then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]).trans
        μ.sum_toReal_eq_one
    linarith
  calc (∑ c : Fin L → α, if ∀ k : Fin L, c k ∉ A then
          (PMF.pi (fun _ : Fin L ↦ μ) c).toReal else 0)
      = ∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * ∏ k : Fin L, h k (c k) :=
        Finset.sum_congr rfl fun c _ ↦ hprod c
    _ = ∏ _k : Fin L, ∑ a : α, (μ a).toReal * if a ∉ A then (1 : ℝ) else 0 :=
        sum_toReal_pi_mul_prod (fun _ : Fin L ↦ μ) h
    _ = (1 - ∑ a : α, if a ∈ A then (μ a).toReal else 0) ^ L := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcomp]

end FirstMatchCovering

end PaperLib.InformationTheory
