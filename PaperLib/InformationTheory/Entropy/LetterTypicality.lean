module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding

import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Letter-Typical Sets, Asymptotic Equipartition Property, and Joint Packing

Letter-typical (strongly frequency-typical) sets for finite-alphabet memoryless product
distributions `PMF.pi (fun _ : Fin n ↦ p)`, exact algebraic AEP probability and cardinality
bounds in base $2$, exponential concentration of the atypical probability mass via McDiarmid's
bounded-differences inequality, joint letter-typicality with exact marginal projections, the
independent-product joint typicality packing bound, and the base-$2$ channel mutual-information
bridge.

## Main declarations

- `InformationTheory.letterCount`, `InformationTheory.letterCount_def`,
  `InformationTheory.letterCount_eq_card_filter`, `InformationTheory.sum_letterCount`.
- `InformationTheory.letterTypicalSet`, `InformationTheory.letterTypicalSet_def`,
  `InformationTheory.mem_letterTypicalSet_iff`,
  `InformationTheory.mem_letterTypicalSet_iff_filter`,
  `InformationTheory.letterTypicalSet_mono`,
  `InformationTheory.apply_mem_support_of_mem_letterTypicalSet`.
- `InformationTheory.toReal_pmf_pi_const_eq_prod_pow`,
  `InformationTheory.le_mem_letterTypicalSet_pi`,
  `InformationTheory.mem_letterTypicalSet_pi_le`,
  `InformationTheory.ncard_letterTypicalSet_le`,
  `InformationTheory.prob_letterTypicalSet_mul_pow_le_ncard`.
- `InformationTheory.prob_not_mem_letterTypicalSet_le_sum`,
  `InformationTheory.prob_not_mem_letterTypicalSet_le_exp`,
  `InformationTheory.tendsto_prob_not_mem_letterTypicalSet_zero`.
- `InformationTheory.jointLetterTypicalSet`, `InformationTheory.jointLetterTypicalSet_def`,
  `InformationTheory.mem_jointLetterTypicalSet_iff`,
  `InformationTheory.fst_mem_letterTypicalSet_of_mem_jointLetterTypicalSet`,
  `InformationTheory.snd_mem_letterTypicalSet_of_mem_jointLetterTypicalSet`,
  `InformationTheory.ncard_jointLetterTypicalSet_le`,
  `InformationTheory.prob_not_mem_jointLetterTypicalSet_le_exp`,
  `InformationTheory.tendsto_prob_not_mem_jointLetterTypicalSet_zero`,
  `InformationTheory.indep_mem_jointLetterTypicalSet_prob_le`,
  `InformationTheory.sum_sum_indep_mem_jointLetterTypicalSet_le`,
  `InformationTheory.pmfEntropyBase_add_sub_eq_channelMutualInfo`,
  `InformationTheory.indep_mem_jointLetterTypicalSet_channelJointPMF_prob_le`.
- `InformationTheory.exists_bool_uniform_letterTypical_witness`,
  `InformationTheory.exists_bsc_jointTypical_witness`.

## References

* Sidong Guo, Tyler Kann, Teodora Baluta, Matthieu R. Bloch, *Covert Multi-bit LLM Watermarking:
  An Information Theory and Coding Approach*, arXiv:2605.16709 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Empirical Counts and Letter-Typical Sets -/

section LetterTypicalSet

variable {α : Type*}

/-- Empirical count `N(a | x)` of symbol `a : α` in the length-`n` block `x : Fin n → α`. -/
def letterCount (n : ℕ) (x : Fin n → α) (a : α) : ℕ :=
  ({i : Fin n | x i = a}).ncard

/-- Definitional unfolding of `letterCount`. -/
lemma letterCount_def (n : ℕ) (x : Fin n → α) (a : α) :
    letterCount n x a = ({i : Fin n | x i = a}).ncard := by rfl

/-- On types with `[DecidableEq α]`, `letterCount n x a` equals the filtered `Finset.card`. -/
lemma letterCount_eq_card_filter [DecidableEq α] (n : ℕ) (x : Fin n → α) (a : α) :
    letterCount n x a = (Finset.univ.filter fun i : Fin n ↦ x i = a).card := by
  rw [letterCount_def,
    show {i : Fin n | x i = a} = ((Finset.univ.filter fun i : Fin n ↦ x i = a : Finset _) : Set _)
      from by ext i; simp,
    Set.ncard_coe_finset]

/-- In an empty block (`n = 0`), every symbol has empirical count `0`. -/
@[simp, grind =]
lemma letterCount_zero (x : Fin 0 → α) (a : α) : letterCount 0 x a = 0 := by
  have hempty : ({i : Fin 0 | x i = a} : Set (Fin 0)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
  simp [letterCount_def, hempty]

/-- The empirical count of any symbol in a length-`n` block is at most `n`. -/
lemma letterCount_le (n : ℕ) (x : Fin n → α) (a : α) : letterCount n x a ≤ n := by
  classical
  rw [letterCount_eq_card_filter]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)

/-- The empirical counts of all symbols in a finite alphabet sum to the block length `n`. -/
theorem sum_letterCount [Fintype α] (n : ℕ) (x : Fin n → α) :
    ∑ a : α, letterCount n x a = n := by
  classical
  simp_rw [letterCount_eq_card_filter]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    hab (h1.symm.trans h2))]
  have huniv : Finset.univ.biUnion (fun a : α ↦ Finset.univ.filter fun i : Fin n ↦ x i = a) =
      Finset.univ := by
    ext i; simp
  rw [huniv, Finset.card_fin]

/-- Real-valued empirical count expressed as a sum of coordinate singleton indicators. -/
lemma letterCount_eq_sum_indicator (n : ℕ) (x : Fin n → α) (a : α) :
    (letterCount n x a : ℝ) = ∑ i : Fin n, ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
  classical
  rw [letterCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]

/-- Marginal count projection onto the first coordinate of a paired block `z : Fin n → U × X`. -/
lemma letterCount_fst_eq_sum {U X : Type*} [Fintype X] (n : ℕ) (z : Fin n → U × X) (u : U) :
    letterCount n (fun i ↦ (z i).1) u = ∑ x : X, letterCount n z (u, x) := by
  classical
  simp_rw [letterCount_eq_card_filter]
  rw [← Finset.card_biUnion (fun x _ y _ hxy ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    hxy (congrArg Prod.snd (h1.symm.trans h2)))]
  congr 1; ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Prod.ext_iff]
  exact ⟨fun h ↦ ⟨(z i).2, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- Marginal count projection onto the second coordinate of a paired block `z : Fin n → U × X`. -/
lemma letterCount_snd_eq_sum {U X : Type*} [Fintype U] (n : ℕ) (z : Fin n → U × X) (x : X) :
    letterCount n (fun i ↦ (z i).2) x = ∑ u : U, letterCount n z (u, x) := by
  classical
  simp_rw [letterCount_eq_card_filter]
  rw [← Finset.card_biUnion (fun u _ v _ huv ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    huv (congrArg Prod.fst (h1.symm.trans h2)))]
  congr 1; ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Prod.ext_iff]
  exact ⟨fun h ↦ ⟨(z i).1, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Letter-typical (strong frequency-typical) set $T_\varepsilon^n(p)$ of length-`n` sequences
`x : Fin n → α` satisfying $|N(a \mid x) - n\,p(a)| \le \varepsilon\,n\,p(a)$ for all `a : α`. -/
def letterTypicalSet (n : ℕ) (p : PMF α) (ε : ℝ) : Set (Fin n → α) :=
  {x | ∀ a : α, |(letterCount n x a : ℝ) - (n : ℝ) * (p a).toReal| ≤
    ε * (n : ℝ) * (p a).toReal}

/-- Definitional unfolding of `letterTypicalSet`. -/
lemma letterTypicalSet_def (n : ℕ) (p : PMF α) (ε : ℝ) :
    letterTypicalSet n p ε =
      {x | ∀ a : α, |(letterCount n x a : ℝ) - (n : ℝ) * (p a).toReal| ≤
        ε * (n : ℝ) * (p a).toReal} := by rfl

/-- Membership characterization of `letterTypicalSet`. -/
@[simp, grind =]
theorem mem_letterTypicalSet_iff {n : ℕ} {p : PMF α} {ε : ℝ} {x : Fin n → α} :
    x ∈ letterTypicalSet n p ε ↔
      ∀ a : α, |(letterCount n x a : ℝ) - (n : ℝ) * (p a).toReal| ≤
        ε * (n : ℝ) * (p a).toReal := by rfl

/-- Membership characterization of `letterTypicalSet` in terms of `Finset.filter` under
`[DecidableEq α]`. -/
theorem mem_letterTypicalSet_iff_filter [DecidableEq α] {n : ℕ} {p : PMF α} {ε : ℝ}
    {x : Fin n → α} :
    x ∈ letterTypicalSet n p ε ↔
      ∀ a : α, |((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) -
        (n : ℝ) * (p a).toReal| ≤ ε * (n : ℝ) * (p a).toReal := by
  simp only [mem_letterTypicalSet_iff, letterCount_eq_card_filter]

/-- Monotonicity of `letterTypicalSet` in the tolerance parameter `ε`. -/
theorem letterTypicalSet_mono (n : ℕ) (p : PMF α) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    letterTypicalSet n p ε₁ ⊆ letterTypicalSet n p ε₂ := fun _ hx a ↦
  (hx a).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)) ENNReal.toReal_nonneg)

/-- Any zero-probability symbol has empirical count `0` in every letter-typical sequence. -/
theorem letterCount_eq_zero_of_mem_letterTypicalSet {n : ℕ} {p : PMF α} {ε : ℝ}
    {x : Fin n → α} (hx : x ∈ letterTypicalSet n p ε) {a : α} (ha : p a = 0) :
    letterCount n x a = 0 := by
  have h := hx a
  simp only [ha, ENNReal.toReal_zero, mul_zero, sub_zero, abs_nonpos_iff, Nat.cast_eq_zero] at h
  exact h

/-- Every coordinate of a letter-typical sequence lies in the support `p.support`. -/
theorem apply_mem_support_of_mem_letterTypicalSet {n : ℕ} {p : PMF α} {ε : ℝ} {x : Fin n → α}
    (hx : x ∈ letterTypicalSet n p ε) (i : Fin n) : x i ∈ p.support := by
  classical
  rw [PMF.mem_support_iff]
  intro h0
  have hcount : letterCount n x (x i) = 0 :=
    letterCount_eq_zero_of_mem_letterTypicalSet hx h0
  rw [letterCount_eq_card_filter, Finset.card_eq_zero] at hcount
  have himem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j = x i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  rw [hcount] at himem
  exact Finset.notMem_empty i himem

/-- Lower empirical-count bound `(1 - ε) * n * p(a) ≤ N(a | x)` for `x ∈ letterTypicalSet n p ε`. -/
theorem one_sub_mul_le_letterCount_of_mem_letterTypicalSet {n : ℕ} {p : PMF α} {ε : ℝ}
    {x : Fin n → α} (hx : x ∈ letterTypicalSet n p ε) (a : α) :
    (1 - ε) * (n : ℝ) * (p a).toReal ≤ (letterCount n x a : ℝ) := by
  have h := (abs_le.mp (hx a)).1; linarith

/-- Upper empirical-count bound `N(a | x) ≤ (1 + ε) * n * p(a)` for `x ∈ letterTypicalSet n p ε`. -/
theorem letterCount_le_one_add_mul_of_mem_letterTypicalSet {n : ℕ} {p : PMF α} {ε : ℝ}
    {x : Fin n → α} (hx : x ∈ letterTypicalSet n p ε) (a : α) :
    (letterCount n x a : ℝ) ≤ (1 + ε) * (n : ℝ) * (p a).toReal := by
  have h := (abs_le.mp (hx a)).2; linarith

end LetterTypicalSet

/-! ### 2. AEP Probability Bounds and Cardinality of Letter-Typical Sets -/

section AEPBounds

variable {α : Type*} [Fintype α]

private lemma set_ncard_eq_toFinset_card {β : Type*} [Finite β] (S : Set β) :
    S.ncard = (Set.toFinite S).toFinset.card := by
  classical
  rw [← Set.ncard_coe_finset (Set.toFinite S).toFinset]
  congr 1; ext x; simp

private lemma sum_indicator_eq_sum_toFinset {β : Type*} [Fintype β] (S : Set β) (f : β → ℝ) :
    ∑ x : β, S.indicator f x = ∑ x ∈ (Set.toFinite S).toFinset, f x := by
  classical
  simp_rw [Set.indicator_apply]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Exact empirical-count factorization of the i.i.d. product mass `(PMF.pi (fun _ ↦ p) x).toReal`
as `∏ a : α, (p a).toReal ^ letterCount n x a`. -/
theorem toReal_pmf_pi_const_eq_prod_pow (n : ℕ) (p : PMF α) (x : Fin n → α) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal = ∏ a : α, (p a).toReal ^ letterCount n x a := by
  classical
  rw [PMF.pi_apply, ENNReal.toReal_prod,
    ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := x)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [letterCount_eq_card_filter, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

private lemma toReal_pmf_pi_eq_exp_of_mem_letterTypicalSet {n : ℕ} {p : PMF α} {ε : ℝ}
    {x : Fin n → α} (hx : x ∈ letterTypicalSet n p ε) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
      Real.exp (∑ a : α, if p a = 0 then 0 else (letterCount n x a : ℝ) *
        Real.log (p a).toReal) := by
  rw [toReal_pmf_pi_const_eq_prod_pow, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha, letterCount_eq_zero_of_mem_letterTypicalSet hx ha]
  · have hpa_pos : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
    simp only [ha, ↓reduceIte]
    conv_lhs => rw [← Real.exp_log hpa_pos, ← Real.exp_natCast_mul]

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma neg_mul_log_sum_eq (p : PMF α) :
    ∑ a : α, Real.negMulLog (p a).toReal = pmfEntropyBase 2 p * Real.log 2 := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, div_mul_cancel₀ _ log_two_pos.ne']

private lemma rpow_neg_mul_le_exp_sum {n : ℕ} {p : PMF α} {ε c : ℝ} {x : Fin n → α}
    (hx : x ∈ letterTypicalSet n p ε)
    (hcnt : ∀ a : α, p a ≠ 0 → (letterCount n x a : ℝ) ≤ c * (n : ℝ) * (p a).toReal) :
    (2 : ℝ) ^ (-(n : ℝ) * c * pmfEntropyBase 2 p) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
  rw [toReal_pmf_pi_eq_exp_of_mem_letterTypicalSet hx,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hsum : Real.log 2 * (-(n : ℝ) * c * pmfEntropyBase 2 p) =
      ∑ a : α, -c * (n : ℝ) * Real.negMulLog (p a).toReal := by
    rw [← Finset.mul_sum, neg_mul_log_sum_eq]; ring
  rw [hsum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hpa_pos : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
    have hlog_np : Real.log (p a).toReal ≤ 0 :=
      Real.log_nonpos hpa_pos.le (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))
    simp only [ha, ↓reduceIte]
    have hmul := mul_le_mul_of_nonpos_right (hcnt a ha) hlog_np
    rw [Real.negMulLog_def]; linarith

private lemma exp_sum_le_rpow_neg_mul {n : ℕ} {p : PMF α} {ε c : ℝ} {x : Fin n → α}
    (hx : x ∈ letterTypicalSet n p ε)
    (hcnt : ∀ a : α, p a ≠ 0 → c * (n : ℝ) * (p a).toReal ≤ (letterCount n x a : ℝ)) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * c * pmfEntropyBase 2 p) := by
  rw [toReal_pmf_pi_eq_exp_of_mem_letterTypicalSet hx,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hsum : Real.log 2 * (-(n : ℝ) * c * pmfEntropyBase 2 p) =
      ∑ a : α, -c * (n : ℝ) * Real.negMulLog (p a).toReal := by
    rw [← Finset.mul_sum, neg_mul_log_sum_eq]; ring
  rw [hsum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hpa_pos : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
    have hlog_np : Real.log (p a).toReal ≤ 0 :=
      Real.log_nonpos hpa_pos.le (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))
    simp only [ha, ↓reduceIte]
    have hmul := mul_le_mul_of_nonpos_right (hcnt a ha) hlog_np
    rw [Real.negMulLog_def]; linarith

/-- **AEP probability lower bound** for letter-typical sequences: every `x ∈ letterTypicalSet n p ε`
satisfies `2 ^ (-n * (1 + ε) * H_2(p)) ≤ (p^⊗n(x)).toReal`. -/
theorem le_mem_letterTypicalSet_pi {n : ℕ} {p : PMF α} {ε : ℝ} {x : Fin n → α}
    (hx : x ∈ letterTypicalSet n p ε) :
    (2 : ℝ) ^ (-(n : ℝ) * (1 + ε) * pmfEntropyBase 2 p) ≤
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
  rpow_neg_mul_le_exp_sum hx fun a _ ↦ letterCount_le_one_add_mul_of_mem_letterTypicalSet hx a

/-- **AEP probability upper bound** for letter-typical sequences: every `x ∈ letterTypicalSet n p ε`
satisfies `(p^⊗n(x)).toReal ≤ 2 ^ (-n * (1 - ε) * H_2(p))`. -/
theorem mem_letterTypicalSet_pi_le {n : ℕ} {p : PMF α} {ε : ℝ} {x : Fin n → α}
    (hx : x ∈ letterTypicalSet n p ε) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * pmfEntropyBase 2 p) :=
  exp_sum_le_rpow_neg_mul hx fun a _ ↦ one_sub_mul_le_letterCount_of_mem_letterTypicalSet hx a

/-- **AEP cardinality upper bound** for letter-typical sets:
`(letterTypicalSet n p ε).ncard ≤ 2 ^ (n * (1 + ε) * H_2(p))`. -/
theorem ncard_letterTypicalSet_le (n : ℕ) (p : PMF α) (ε : ℝ) :
    ((letterTypicalSet n p ε).ncard : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 + ε) * pmfEntropyBase 2 p) := by
  let S : Finset (Fin n → α) := (Set.toFinite (letterTypicalSet n p ε)).toFinset
  have hsum_le :
      (S.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 + ε) * pmfEntropyBase 2 p) ≤ 1 := by
    calc
      (S.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 + ε) * pmfEntropyBase 2 p)
        = ∑ _x ∈ S, (2 : ℝ) ^ (-(n : ℝ) * (1 + ε) * pmfEntropyBase 2 p) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
            Finset.sum_le_sum fun x hx ↦
              le_mem_letterTypicalSet_pi ((Set.Finite.mem_toFinset _).mp hx)
      _ ≤ ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ = 1 := (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (1 + ε) * pmfEntropyBase 2 p) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hsum_le hpow_pos.le
  rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  have hexp : -(n : ℝ) * (1 + ε) * pmfEntropyBase 2 p +
      (n : ℝ) * (1 + ε) * pmfEntropyBase 2 p = 0 := by ring
  rw [hexp, Real.rpow_zero, mul_one] at hmul
  simpa [set_ncard_eq_toFinset_card, S] using hmul

/-- **AEP cardinality lower bound** scaled by typical probability mass:
`P(T_ε^n(p)) * 2 ^ (n * (1 - ε) * H_2(p)) ≤ (letterTypicalSet n p ε).ncard`. -/
theorem prob_letterTypicalSet_mul_pow_le_ncard (n : ℕ) (p : PMF α) (ε : ℝ) :
    (∑ x : Fin n → α,
        (letterTypicalSet n p ε).indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x) *
      (2 : ℝ) ^ ((n : ℝ) * (1 - ε) * pmfEntropyBase 2 p) ≤
      ((letterTypicalSet n p ε).ncard : ℝ) := by
  let S : Finset (Fin n → α) := (Set.toFinite (letterTypicalSet n p ε)).toFinset
  have hsum_le :
      ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (S.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * pmfEntropyBase 2 p) := by
    calc
      ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        ≤ ∑ _x ∈ S, (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * pmfEntropyBase 2 p) :=
            Finset.sum_le_sum fun x hx ↦
              mem_letterTypicalSet_pi_le ((Set.Finite.mem_toFinset _).mp hx)
      _ = (S.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * pmfEntropyBase 2 p) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [sum_indicator_eq_sum_toFinset]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (1 - ε) * pmfEntropyBase 2 p) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hsum_le hpow_pos.le
  rw [mul_assoc (S.card : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  have hexp : -(n : ℝ) * (1 - ε) * pmfEntropyBase 2 p +
      (n : ℝ) * (1 - ε) * pmfEntropyBase 2 p = 0 := by ring
  rw [hexp, Real.rpow_zero, mul_one] at hmul
  simpa [set_ncard_eq_toFinset_card, S] using hmul

end AEPBounds

/-! ### 3. Exponential Concentration of Letter-Typicality via McDiarmid's Inequality -/

section Concentration

variable {α : Type*}

private lemma tendsto_const_mul_exp_neg_atTop {C c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ C * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp hlin)

private lemma piSplit_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ p) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (p a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ p) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.val = rest k := by simp [eqv, k.property]
  change (p (eqv (a, rest) k.val)).toReal = (p (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul [Fintype α] (n : ℕ) (p : PMF α) (g : α → ℝ) (i : Fin n) :
    (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * g (x i)) =
      ∑ b : α, (p b).toReal * g b := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (b : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ p) (eqv (b, rest))).toReal * g (eqv (b, rest) i) =
        ((p b).toReal * g b) * (PMF.pi (fun _ : {k // k ≠ i} ↦ p) rest).toReal := fun b rest ↦ by
    have hi : eqv (b, rest) i = b := by simp [eqv]
    rw [hi, piSplit_toReal p i b rest]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ p)).sum_toReal_eq_one,
    mul_one]

/-- Expected empirical count of symbol `a` under `PMF.pi (fun _ : Fin n ↦ p)` equals
`(n : ℝ) * (p a).toReal`. -/
theorem sum_pmf_pi_mul_letterCount [Fintype α] (n : ℕ) (p : PMF α) (a : α) :
    (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * (letterCount n x a : ℝ)) =
      (n : ℝ) * (p a).toReal := by
  simp_rw [letterCount_eq_sum_indicator, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin n,
      (∑ x : Fin n → α,
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
          ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (x i)) = (p a).toReal := fun i ↦ by
    rw [sum_pi_eval_mul n p (({a} : Set α).indicator (fun _ ↦ (1 : ℝ))) i]
    classical
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma pi_toMeasure_real_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (p : PMF α) (x : Fin n → α) :
    (Measure.pi fun _ : Fin n ↦ p.toMeasure).real {x} =
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
  rw [Measure.real, Measure.pi_singleton, PMF.pi_apply]
  simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]

private lemma pi_toMeasure_real_eq_sum [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (p : PMF α) (S : Set (Fin n → α)) :
    (Measure.pi fun _ : Fin n ↦ p.toMeasure).real S =
      ∑ x : Fin n → α, S.indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x := by
  classical
  let s : Finset (Fin n → α) := Finset.univ.filter (· ∈ S)
  have hs : (s : Set (Fin n → α)) = S := by ext x; simp [s]
  rw [← hs, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun x _ ↦ measure_ne_top _ _]
  have hterm : ∀ x ∈ s, ((Measure.pi fun _ : Fin n ↦ p.toMeasure) {x}).toReal =
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal := fun x _ ↦ pi_toMeasure_real_singleton n p x
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [s, hx]

private lemma integral_pi_toMeasure_letterCount [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (p : PMF α) (a : α) :
    (∫ x : Fin n → α, (letterCount n x a : ℝ)
      ∂(Measure.pi fun _ : Fin n ↦ p.toMeasure)) = (n : ℝ) * (p a).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, pi_toMeasure_real_singleton]
  exact sum_pmf_pi_mul_letterCount n p a

private lemma hasBoundedDifferences_letterCount (n : ℕ) (a : α) :
    HasBoundedDifferences (fun x : Fin n → α ↦ (letterCount n x a : ℝ))
      (fun _ : Fin n ↦ (1 : ℝ)) := by
  have heq : (fun x : Fin n → α ↦ (letterCount n x a : ℝ)) =
      fun x : Fin n → α ↦ ∑ i : Fin n, ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
    funext fun x ↦ letterCount_eq_sum_indicator n x a
  rw [heq]
  refine hasBoundedDifferences_sum_coord fun _ y y' ↦ ?_
  classical
  by_cases hy : y = a <;> by_cases hy' : y' = a <;> simp [hy, hy']

/-- **Non-asymptotic exponential letter-typicality concentration** via McDiarmid's
bounded-differences inequality: for every `n : ℕ`, `p : PMF α`, and `ε ≥ 0`, the atypical
probability mass is bounded by `∑ a ∈ p.support, 2 * exp (-2 * ε ^ 2 * p(a) ^ 2 * n)`. -/
theorem prob_not_mem_letterTypicalSet_le_sum [Fintype α] (n : ℕ) (p : PMF α) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (∑ x : Fin n → α,
      (letterTypicalSet n p ε)ᶜ.indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x) ≤
      ∑ a : α, Set.indicator p.support
        (fun a ↦ 2 * Real.exp (-2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ))) a := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ p.toMeasure
  let supp : Finset α := Finset.univ.filter (· ∈ p.support)
  let E : α → Set (Fin n → α) := fun a ↦
    {x | ε * (n : ℝ) * (p a).toReal ≤ |(letterCount n x a : ℝ) - (n : ℝ) * (p a).toReal|}
  have hsub : (letterTypicalSet n p ε)ᶜ ∩ (PMF.pi (fun _ : Fin n ↦ p)).support ⊆
      ⋃ a ∈ supp, E a := by
    rintro x ⟨hx_not, hx_supp⟩
    rw [Set.mem_compl_iff, mem_letterTypicalSet_iff, not_forall] at hx_not
    obtain ⟨a, ha⟩ := hx_not; rw [not_le] at ha
    have ha_supp : a ∈ supp := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
      by_contra ha0; rw [PMF.mem_support_iff, not_not] at ha0
      have hcnt0 : letterCount n x a = 0 := by
        rw [letterCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hpi := (PMF.support_pi (fun _ : Fin n ↦ p) ▸ hx_supp) i (Set.mem_univ i)
        rw [PMF.mem_support_iff, (Finset.mem_filter.mp hi).2] at hpi
        exact hpi ha0
      simp only [ha0, ENNReal.toReal_zero, hcnt0, Nat.cast_zero, mul_zero, sub_zero, abs_zero] at ha
      exact lt_irrefl 0 ha
    exact Set.mem_iUnion₂.mpr ⟨a, ha_supp, ha.le⟩
  have hsum_inter :
      (∑ x : Fin n → α,
        (letterTypicalSet n p ε)ᶜ.indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x) =
      P.real ((letterTypicalSet n p ε)ᶜ ∩ (PMF.pi (fun _ : Fin n ↦ p)).support) := by
    rw [pi_toMeasure_real_eq_sum n p _]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx1 : x ∈ (letterTypicalSet n p ε)ᶜ
    · by_cases hx2 : x ∈ (PMF.pi (fun _ : Fin n ↦ p)).support
      · simp only [Set.mem_inter_iff, hx1, hx2, and_self, Set.indicator_of_mem]
      · have h0_pmf : PMF.pi (fun _ : Fin n ↦ p) x = 0 := by
          rw [PMF.mem_support_iff, not_not] at hx2; exact hx2
        have h0 : (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 0 := by
          rw [h0_pmf, ENNReal.toReal_zero]
        simp only [Set.mem_inter_iff, hx1, hx2, and_false, Set.indicator_of_mem,
          Set.indicator_of_notMem, not_false_eq_true, h0]
    · simp only [Set.mem_inter_iff, hx1, false_and, Set.indicator_of_notMem, not_false_eq_true]
  have hbound_a : ∀ a : α, P.real (E a) ≤
      2 * Real.exp (-2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ)) := fun a ↦ by
    let f : (Fin n → α) → ℝ := fun x ↦ (letterCount n x a : ℝ)
    have hf_meas : Measurable f := by
      rw [show f = fun x ↦ ∑ i : Fin n, ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (x i) from
        funext fun x ↦ letterCount_eq_sum_indicator n x a]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_from_top (f := ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)))).comp
          (measurable_pi_apply i)
    have hmc := (hasBoundedDifferences_letterCount n a).measureReal_abs_sub_integral_ge_le
      (fun _ : Fin n ↦ p.toMeasure) hf_meas (ε := ε * (n : ℝ) * (p a).toReal)
      (mul_nonneg (mul_nonneg hε (Nat.cast_nonneg n)) ENNReal.toReal_nonneg)
    change P.real {x | ε * (n : ℝ) * (p a).toReal ≤ |f x - ∫ y, f y ∂P|} ≤ _ at hmc
    rw [integral_pi_toMeasure_letterCount n p a] at hmc
    refine hmc.trans_eq ?_
    congr 2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one]
    by_cases hn0 : n = 0
    · simp [hn0]
    · field_simp [Nat.cast_ne_zero.mpr hn0]
  calc
    (∑ x : Fin n → α,
      (letterTypicalSet n p ε)ᶜ.indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x)
      = P.real ((letterTypicalSet n p ε)ᶜ ∩ (PMF.pi (fun _ : Fin n ↦ p)).support) := hsum_inter
    _ ≤ P.real (⋃ a ∈ supp, E a) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ a ∈ supp, P.real (E a) := measureReal_biUnion_finset_le supp E
    _ ≤ ∑ a ∈ supp, 2 * Real.exp (-2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ hbound_a a
    _ = ∑ a : α, Set.indicator p.support
          (fun a ↦ 2 * Real.exp (-2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ))) a := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ p.support <;> simp [ha]

/-- **Uniform exponential rate for letter-typicality concentration**: for any `p : PMF α` and
`ε > 0`, there exists `c > 0` such that the atypical probability mass is at most
`2 * (Fintype.card α : ℝ) * Real.exp (-c * n)` for every `n : ℕ`. -/
theorem prob_not_mem_letterTypicalSet_le_exp [Fintype α] (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ n : ℕ,
      (∑ x : Fin n → α,
        (letterTypicalSet n p ε)ᶜ.indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x) ≤
        2 * (Fintype.card α : ℝ) * Real.exp (-c * (n : ℝ)) := by
  classical
  let supp : Finset α := Finset.univ.filter (· ∈ p.support)
  have hsupp_ne : supp.Nonempty :=
    let ⟨a, ha⟩ := p.support_nonempty; ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let pmin : ℝ := supp.inf' hsupp_ne fun a ↦ (p a).toReal
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff hsupp_ne).mpr fun a ha ↦
    ENNReal.toReal_pos ((p.mem_support_iff a).mp (Finset.mem_filter.mp ha).2) (p.apply_ne_top a)
  refine ⟨2 * ε ^ 2 * pmin ^ 2, by positivity, fun n ↦ ?_⟩
  refine (prob_not_mem_letterTypicalSet_le_sum n p hε.le).trans ?_
  have hterm : ∀ a : α,
      Set.indicator p.support (fun a ↦ 2 * Real.exp (-2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ))) a ≤
        2 * Real.exp (-(2 * ε ^ 2 * pmin ^ 2) * (n : ℝ)) := fun a ↦ by
    by_cases ha : a ∈ p.support
    · simp only [ha, Set.indicator_of_mem]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hle : pmin ≤ (p a).toReal :=
        Finset.inf'_le (fun b ↦ (p b).toReal) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      have hsq : pmin ^ 2 ≤ (p a).toReal ^ 2 := sq_le_sq' (by linarith [hpmin_pos]) hle
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul : 2 * ε ^ 2 * pmin ^ 2 * (n : ℝ) ≤ 2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hnn
      linarith
    · simp only [ha, Set.indicator_of_notMem, not_false_eq_true]; positivity
  calc
    ∑ a : α, Set.indicator p.support
        (fun a ↦ 2 * Real.exp (-2 * ε ^ 2 * (p a).toReal ^ 2 * (n : ℝ))) a
      ≤ ∑ _a : α, 2 * Real.exp (-(2 * ε ^ 2 * pmin ^ 2) * (n : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ hterm a
    _ = 2 * (Fintype.card α : ℝ) * Real.exp (-(2 * ε ^ 2 * pmin ^ 2) * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Asymptotic letter-typicality theorem (weak law for empirical frequencies)**: for any
`p : PMF α` and `ε > 0`, the atypical probability mass vanishes as `n → ∞`. -/
theorem tendsto_prob_not_mem_letterTypicalSet_zero [Fintype α] (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ x : Fin n → α,
        (letterTypicalSet n p ε)ᶜ.indicator (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x)
      Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hbound⟩ := prob_not_mem_letterTypicalSet_le_exp p hε
  exact squeeze_zero (fun n ↦ Finset.sum_nonneg fun x _ ↦
    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x) hbound
    (tendsto_const_mul_exp_neg_atTop hc)

end Concentration

/-! ### 4. Joint Letter-Typicality, Marginal Projection, and Packing Lemma -/

section JointTypicality

/-- Jointly letter-typical set $T_\varepsilon^n(p_{UX})$ of pairs
`(u, x) : (Fin n → U) × (Fin n → X)` whose coordinatewise pairing `i ↦ (u i, x i)` belongs to
`letterTypicalSet n pUX ε`. -/
def jointLetterTypicalSet {U X : Type*} (n : ℕ) (pUX : PMF (U × X)) (ε : ℝ) :
    Set ((Fin n → U) × (Fin n → X)) :=
  {z | (fun i ↦ (z.1 i, z.2 i)) ∈ letterTypicalSet n pUX ε}

/-- Definitional unfolding of `jointLetterTypicalSet`. -/
lemma jointLetterTypicalSet_def {U X : Type*} (n : ℕ) (pUX : PMF (U × X)) (ε : ℝ) :
    jointLetterTypicalSet n pUX ε = {z | (fun i ↦ (z.1 i, z.2 i)) ∈ letterTypicalSet n pUX ε} := by
  rfl

/-- Membership characterization of `jointLetterTypicalSet`. -/
@[simp, grind =]
theorem mem_jointLetterTypicalSet_iff {U X : Type*} {n : ℕ} {pUX : PMF (U × X)} {ε : ℝ}
    {z : (Fin n → U) × (Fin n → X)} :
    z ∈ jointLetterTypicalSet n pUX ε ↔ (fun i ↦ (z.1 i, z.2 i)) ∈ letterTypicalSet n pUX ε := by
      rfl

/-- Product-pair membership characterization of `jointLetterTypicalSet`. -/
theorem mem_jointLetterTypicalSet_prod_iff {U X : Type*} {n : ℕ} {pUX : PMF (U × X)} {ε : ℝ}
    {u : Fin n → U} {x : Fin n → X} :
    (u, x) ∈ jointLetterTypicalSet n pUX ε ↔
      ∀ (a : U) (b : X),
        |(letterCount n (fun i ↦ (u i, x i)) (a, b) : ℝ) - (n : ℝ) * (pUX (a, b)).toReal| ≤
          ε * (n : ℝ) * (pUX (a, b)).toReal := by
  simp [mem_jointLetterTypicalSet_iff, mem_letterTypicalSet_iff, Prod.forall]

/-- **First marginal projection**: if `(u, x) ∈ jointLetterTypicalSet n pUX ε`, then
`u ∈ letterTypicalSet n (pUX.map Prod.fst) ε`. -/
theorem fst_mem_letterTypicalSet_of_mem_jointLetterTypicalSet {U X : Type*} [Finite X] {n : ℕ}
    {pUX : PMF (U × X)} {ε : ℝ} {z : (Fin n → U) × (Fin n → X)}
    (hz : z ∈ jointLetterTypicalSet n pUX ε) :
    z.1 ∈ letterTypicalSet n (pUX.map Prod.fst) ε := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [mem_letterTypicalSet_iff]; rw [mem_jointLetterTypicalSet_iff, mem_letterTypicalSet_iff] at hz
  intro u
  have hcnt : (letterCount n z.1 u : ℝ) =
      ∑ x : X, (letterCount n (fun i ↦ (z.1 i, z.2 i)) (u, x) : ℝ) := by
    exact_mod_cast letterCount_fst_eq_sum n (fun i ↦ (z.1 i, z.2 i)) u
  have hpmf : (pUX.map Prod.fst u).toReal = ∑ x : X, (pUX (u, x)).toReal := by
    rw [pUX.map_fst_apply_fintype, ENNReal.toReal_sum fun x _ ↦ pUX.apply_ne_top (u, x)]
  rw [hcnt, hpmf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  simpa [mul_assoc] using hz (u, x)

/-- **Second marginal projection**: if `(u, x) ∈ jointLetterTypicalSet n pUX ε`, then
`x ∈ letterTypicalSet n (pUX.map Prod.snd) ε`. -/
theorem snd_mem_letterTypicalSet_of_mem_jointLetterTypicalSet {U X : Type*} [Finite U] {n : ℕ}
    {pUX : PMF (U × X)} {ε : ℝ} {z : (Fin n → U) × (Fin n → X)}
    (hz : z ∈ jointLetterTypicalSet n pUX ε) :
    z.2 ∈ letterTypicalSet n (pUX.map Prod.snd) ε := by
  let _ : Fintype U := Fintype.ofFinite U
  rw [mem_letterTypicalSet_iff]; rw [mem_jointLetterTypicalSet_iff, mem_letterTypicalSet_iff] at hz
  intro x
  have hcnt : (letterCount n z.2 x : ℝ) =
      ∑ u : U, (letterCount n (fun i ↦ (z.1 i, z.2 i)) (u, x) : ℝ) := by
    exact_mod_cast letterCount_snd_eq_sum n (fun i ↦ (z.1 i, z.2 i)) x
  have hpmf : (pUX.map Prod.snd x).toReal = ∑ u : U, (pUX (u, x)).toReal := by
    rw [pUX.map_snd_apply_fintype, ENNReal.toReal_sum fun u _ ↦ pUX.apply_ne_top (u, x)]
  rw [hcnt, hpmf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  simpa [mul_assoc] using hz (u, x)

private def prodPiEquiv (n : ℕ) (U X : Type*) :
    ((Fin n → U) × (Fin n → X)) ≃ (Fin n → U × X) where
  toFun z i := (z.1 i, z.2 i)
  invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality upper bound for `jointLetterTypicalSet`:
`(jointLetterTypicalSet n pUX ε).ncard ≤ 2 ^ (n * (1 + ε) * H_2(pUX))`. -/
theorem ncard_jointLetterTypicalSet_le {U X : Type*} [Fintype U] [Fintype X] (n : ℕ)
    (pUX : PMF (U × X)) (ε : ℝ) :
    ((jointLetterTypicalSet n pUX ε).ncard : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 + ε) * pmfEntropyBase 2 pUX) := by
  have him : prodPiEquiv n U X '' jointLetterTypicalSet n pUX ε = letterTypicalSet n pUX ε := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨(prodPiEquiv n U X).symm w, hw, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩; exact hz
  rw [← Set.ncard_image_of_injective (jointLetterTypicalSet n pUX ε) (prodPiEquiv n U X).injective,
    him]
  exact ncard_letterTypicalSet_le n pUX ε

/-- Uniform exponential concentration bound for `jointLetterTypicalSet` under
`PMF.pi (fun _ ↦ pUX)`. -/
theorem prob_not_mem_jointLetterTypicalSet_le_exp {U X : Type*} [Fintype U] [Fintype X]
    (pUX : PMF (U × X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ n : ℕ,
      (∑ z : (Fin n → U) × (Fin n → X),
        (jointLetterTypicalSet n pUX ε)ᶜ.indicator
          (fun z ↦ (PMF.pi (fun _ : Fin n ↦ pUX) (fun i ↦ (z.1 i, z.2 i))).toReal) z) ≤
        2 * ((Fintype.card U : ℝ) * (Fintype.card X : ℝ)) * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := prob_not_mem_letterTypicalSet_le_exp pUX hε
  refine ⟨c, hc, fun n ↦ ?_⟩
  have hsum :
      (∑ z : (Fin n → U) × (Fin n → X),
        (jointLetterTypicalSet n pUX ε)ᶜ.indicator
          (fun z ↦ (PMF.pi (fun _ : Fin n ↦ pUX) (fun i ↦ (z.1 i, z.2 i))).toReal) z) =
      ∑ w : Fin n → U × X,
        (letterTypicalSet n pUX ε)ᶜ.indicator
          (fun w ↦ (PMF.pi (fun _ : Fin n ↦ pUX) w).toReal) w := by
    rw [← (prodPiEquiv n U X).symm.sum_comp]
    exact Finset.sum_congr rfl fun w _ ↦ by
      by_cases hw : w ∈ letterTypicalSet n pUX ε <;> simp [prodPiEquiv, hw]
  rw [hsum]; simpa [Fintype.card_prod, Nat.cast_mul] using hbound n

/-- **Asymptotic joint typicality theorem**: under i.i.d. draws from `pUX`, the probability of
falling outside `jointLetterTypicalSet n pUX ε` tends to `0` as `n → ∞` for every `ε > 0`. -/
theorem tendsto_prob_not_mem_jointLetterTypicalSet_zero {U X : Type*} [Fintype U] [Fintype X]
    (pUX : PMF (U × X)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ z : (Fin n → U) × (Fin n → X),
        (jointLetterTypicalSet n pUX ε)ᶜ.indicator
          (fun z ↦ (PMF.pi (fun _ : Fin n ↦ pUX) (fun i ↦ (z.1 i, z.2 i))).toReal) z)
      Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hbound⟩ := prob_not_mem_jointLetterTypicalSet_le_exp pUX hε
  exact squeeze_zero (fun n ↦ Finset.sum_nonneg fun z _ ↦
    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) z) hbound
    (tendsto_const_mul_exp_neg_atTop hc)

/-- **Joint typicality packing lemma**: for an independent pair `(u, x)` drawn from the marginal
product `(p_U^⊗n).prod (p_X^⊗n)`, the probability of belonging to `jointLetterTypicalSet n pUX ε` is
at most `2 ^ (-n * (H_2(p_U) + H_2(p_X) - H_2(pUX) - ε * (H_2(p_U) + H_2(p_X) + H_2(pUX))))`. -/
theorem indep_mem_jointLetterTypicalSet_prob_le {U X : Type*} [Fintype U] [Fintype X]
    (n : ℕ) (pUX : PMF (U × X)) (ε : ℝ) :
    (∑ z : (Fin n → U) × (Fin n → X),
      (jointLetterTypicalSet n pUX ε).indicator
        (fun z ↦ ((PMF.pi (fun _ : Fin n ↦ pUX.map Prod.fst)).prod
          (PMF.pi fun _ : Fin n ↦ pUX.map Prod.snd) z).toReal) z) ≤
      (2 : ℝ) ^ (-(n : ℝ) *
        (pmfEntropyBase 2 (pUX.map Prod.fst) + pmfEntropyBase 2 (pUX.map Prod.snd) -
          pmfEntropyBase 2 pUX -
          ε * (pmfEntropyBase 2 (pUX.map Prod.fst) + pmfEntropyBase 2 (pUX.map Prod.snd) +
            pmfEntropyBase 2 pUX))) := by
  let pU := pUX.map Prod.fst; let pX := pUX.map Prod.snd
  let S : Finset ((Fin n → U) × (Fin n → X)) :=
    (Set.toFinite (jointLetterTypicalSet n pUX ε)).toFinset
  have hterm_le : ∀ z ∈ S,
      ((PMF.pi (fun _ : Fin n ↦ pU)).prod (PMF.pi fun _ : Fin n ↦ pX) z).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX)) := by
    intro z hz
    have hz_mem : z ∈ jointLetterTypicalSet n pUX ε := (Set.Finite.mem_toFinset _).mp hz
    have hz1 :=
      mem_letterTypicalSet_pi_le (fst_mem_letterTypicalSet_of_mem_jointLetterTypicalSet hz_mem)
    have hz2 :=
      mem_letterTypicalSet_pi_le (snd_mem_letterTypicalSet_of_mem_jointLetterTypicalSet hz_mem)
    rw [PMF.prod_apply, ENNReal.toReal_mul]
    calc
      (PMF.pi (fun _ : Fin n ↦ pU) z.1).toReal * (PMF.pi (fun _ : Fin n ↦ pX) z.2).toReal
        ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * pmfEntropyBase 2 pU) *
            (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * pmfEntropyBase 2 pX) :=
          mul_le_mul hz1 hz2 ENNReal.toReal_nonneg (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hcard_le : (S.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ε) * pmfEntropyBase 2 pUX) := by
    simpa [set_ncard_eq_toFinset_card, S] using ncard_jointLetterTypicalSet_le n pUX ε
  rw [sum_indicator_eq_sum_toFinset]
  calc
    ∑ z ∈ S, ((PMF.pi (fun _ : Fin n ↦ pU)).prod (PMF.pi fun _ : Fin n ↦ pX) z).toReal
      ≤ ∑ _z ∈ S,
          (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX)) :=
          Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ε) * pmfEntropyBase 2 pUX) *
          (2 : ℝ) ^ (-(n : ℝ) * (1 - ε) * (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX)) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(n : ℝ) *
          (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX - pmfEntropyBase 2 pUX -
            ε * (pmfEntropyBase 2 pU + pmfEntropyBase 2 pX + pmfEntropyBase 2 pUX))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

/-- Double-sum formulation of the joint typicality packing bound over `(u : Fin n → U)` and
`(x : Fin n → X)`. -/
theorem sum_sum_indep_mem_jointLetterTypicalSet_le {U X : Type*} [Fintype U] [Fintype X]
    (n : ℕ) (pUX : PMF (U × X)) (ε : ℝ) :
    (∑ u : Fin n → U, ∑ x : Fin n → X,
      (jointLetterTypicalSet n pUX ε).indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ pUX.map Prod.fst) z.1).toReal *
          (PMF.pi (fun _ : Fin n ↦ pUX.map Prod.snd) z.2).toReal) (u, x)) ≤
      (2 : ℝ) ^ (-(n : ℝ) *
        (pmfEntropyBase 2 (pUX.map Prod.fst) + pmfEntropyBase 2 (pUX.map Prod.snd) -
          pmfEntropyBase 2 pUX -
          ε * (pmfEntropyBase 2 (pUX.map Prod.fst) + pmfEntropyBase 2 (pUX.map Prod.snd) +
            pmfEntropyBase 2 pUX))) := by
  have hsum :
      (∑ u : Fin n → U, ∑ x : Fin n → X,
        (jointLetterTypicalSet n pUX ε).indicator
          (fun z ↦ (PMF.pi (fun _ : Fin n ↦ pUX.map Prod.fst) z.1).toReal *
            (PMF.pi (fun _ : Fin n ↦ pUX.map Prod.snd) z.2).toReal) (u, x)) =
      ∑ z : (Fin n → U) × (Fin n → X),
        (jointLetterTypicalSet n pUX ε).indicator
          (fun z ↦ ((PMF.pi (fun _ : Fin n ↦ pUX.map Prod.fst)).prod
            (PMF.pi fun _ : Fin n ↦ pUX.map Prod.snd) z).toReal) z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp [PMF.prod_apply, ENNReal.toReal_mul]
  rw [hsum]
  exact indep_mem_jointLetterTypicalSet_prob_le n pUX ε

/-- **Base-$2$ mutual information bridge** for a discrete channel `W : DiscreteChannel U X` and
input distribution `p : PMF U`: `H_2(p) + H_2(p W) - H_2(p ⋉ W) = I(p, W)`. -/
theorem pmfEntropyBase_add_sub_eq_channelMutualInfo {U X : Type*} [Fintype U] [Fintype X]
    (p : PMF U) (W : DiscreteChannel U X) :
    pmfEntropyBase 2 p + pmfEntropyBase 2 (channelOutputPMF p W) -
        pmfEntropyBase 2 (channelJointPMF p W) =
      channelMutualInfo p W := by
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_channelJointPMF, channelMutualInfo_def]
  ring

/-- **Channel packing specialization**: for input `p : PMF U` and channel `W : DiscreteChannel U X`,
the independent-product probability of `jointLetterTypicalSet n (channelJointPMF p W) ε` is at most
`2 ^ (-n * (I(p, W) - ε * (H_2(p) + H_2(p W) + H_2(p ⋉ W))))`. -/
theorem indep_mem_jointLetterTypicalSet_channelJointPMF_prob_le {U X : Type*} [Fintype U]
    [Fintype X]
    (n : ℕ) (p : PMF U) (W : DiscreteChannel U X) (ε : ℝ) :
    (∑ z : (Fin n → U) × (Fin n → X),
      (jointLetterTypicalSet n (channelJointPMF p W) ε).indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ p) z.1).toReal *
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal) z) ≤
      (2 : ℝ) ^ (-(n : ℝ) * (channelMutualInfo p W -
        ε * (pmfEntropyBase 2 p + pmfEntropyBase 2 (channelOutputPMF p W) +
          pmfEntropyBase 2 (channelJointPMF p W)))) := by
  have h := indep_mem_jointLetterTypicalSet_prob_le n (channelJointPMF p W) ε
  simp only [map_fst_channelJointPMF, map_snd_channelJointPMF, PMF.prod_apply,
    ENNReal.toReal_mul] at h
  rwa [pmfEntropyBase_add_sub_eq_channelMutualInfo] at h

end JointTypicality

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete non-vacuity and separation witness for letter-typicality on `Fin 2 → Bool` under
`PMF.uniformFintype Bool`: the balanced sequence `(true, false)` is `0`-typical and attains
`2 ^ (-2 * H_2(uniform)) = 1 / 4`, whereas the constant sequence `(true, true)` is not
`(1 / 2)`-typical. -/
theorem exists_bool_uniform_letterTypical_witness :
    ∃ x₀ x₁ : Fin 2 → Bool,
      x₀ ∈ letterTypicalSet 2 (PMF.uniformFintype Bool) 0 ∧
      x₁ ∉ letterTypicalSet 2 (PMF.uniformFintype Bool) (1 / 2) ∧
      (PMF.pi (fun _ : Fin 2 ↦ PMF.uniformFintype Bool) x₀).toReal =
        (2 : ℝ) ^ (-(2 : ℝ) * pmfEntropyBase 2 (PMF.uniformFintype Bool)) := by
  let p := PMF.uniformFintype Bool
  let x₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let x₁ : Fin 2 → Bool := fun _ ↦ true
  have hp : ∀ b : Bool, (p b).toReal = 1 / 2 := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv]; norm_num
  have hx₀ : x₀ ∈ letterTypicalSet 2 p 0 := by
    rw [mem_letterTypicalSet_iff_filter]
    intro b; cases b
    · have hc : (Finset.univ.filter fun i : Fin 2 ↦ x₀ i = false).card = 1 := by decide
      rw [hc, hp false]; norm_num
    · have hc : (Finset.univ.filter fun i : Fin 2 ↦ x₀ i = true).card = 1 := by decide
      rw [hc, hp true]; norm_num
  have hx₁ : x₁ ∉ letterTypicalSet 2 p (1 / 2) := by
    rw [mem_letterTypicalSet_iff_filter]
    intro h; have hfalse := h false
    have hc : (Finset.univ.filter fun i : Fin 2 ↦ x₁ i = false).card = 0 := by decide
    rw [hc, hp false] at hfalse; norm_num at hfalse
  have hent : pmfEntropyBase 2 p = 1 := by
    rw [pmfEntropyBase_def, Fintype.sum_bool, hp true, hp false]
    simp only [Real.negMulLog_def, Nat.cast_ofNat, one_div, Real.log_inv]
    field_simp [log_two_pos.ne']; ring
  have hpi :
      (PMF.pi (fun _ : Fin 2 ↦ p) x₀).toReal =
        (2 : ℝ) ^ (-(2 : ℝ) * pmfEntropyBase 2 p) := by
    rw [hent, PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, hp, hp]; norm_num
  exact ⟨x₀, x₁, hx₀, hx₁, hpi⟩

/-- Concrete non-vacuity and separation witness for joint letter-typicality on the correlated
`BSC(1 / 4)` channel with uniform Boolean input (`n = 8`): `0 < I(uniform, BSC(1 / 4))`,
there exists an exact `0`-joint-typical pair `(u₀, x₀)`, and the mismatched constant pair
`(false^8, true^8)` fails `(1 / 2)`-joint-typicality. -/
theorem exists_bsc_jointTypical_witness :
    ∃ (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1)
      (z₀ z₁ : (Fin 8 → Bool) × (Fin 8 → Bool)),
      0 < channelMutualInfo (PMF.uniformFintype Bool) (binarySymmetricChannel (1 / 4) h0 h1) ∧
      z₀ ∈ jointLetterTypicalSet 8
        (channelJointPMF (PMF.uniformFintype Bool) (binarySymmetricChannel (1 / 4) h0 h1)) 0 ∧
      z₁ ∉ jointLetterTypicalSet 8
        (channelJointPMF (PMF.uniformFintype Bool) (binarySymmetricChannel (1 / 4) h0 h1))
          (1 / 2) := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  let p := PMF.uniformFintype Bool
  let W := binarySymmetricChannel (1 / 4) h0 h1
  let u₀ : Fin 8 → Bool := fun i ↦ decide (i.val < 4)
  let x₀ : Fin 8 → Bool := fun i ↦ if i.val = 0 ∨ i.val = 4 then !(u₀ i) else u₀ i
  let u₁ : Fin 8 → Bool := fun _ ↦ false
  let x₁ : Fin 8 → Bool := fun _ ↦ true
  have hmi : 0 < channelMutualInfo p W := by
    rw [channelMutualInfo_uniformFintype_binarySymmetricChannel]
    have hlog2 : 0 < Real.log (2 : ℝ) := log_two_pos
    have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h89
    have hq : Real.qaryEntropyBase 2 (1 / 4) = 2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
      rw [Real.qaryEntropyBase_eq_logb]
      simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
        show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num]
      have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
      have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
        rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
          show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
      rw [hl4, hl34]; field_simp [hlog2.ne']; ring
    linarith [(lt_div_iff₀ hlog2).mpr (by linarith : (3 / 2 : ℝ) * Real.log 2 < Real.log 3)]
  have hp : ∀ b : Bool, (p b).toReal = 1 / 2 := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv]; norm_num
  have hpux : ∀ a b : Bool,
      (channelJointPMF p W (a, b)).toReal = if b = a then 3 / 8 else 1 / 8 := fun a b ↦ by
    rw [channelJointPMF_apply, ENNReal.toReal_mul, hp a, toReal_binarySymmetricChannel_apply]
    split_ifs <;> norm_num
  have hz₀ : (u₀, x₀) ∈ jointLetterTypicalSet 8 (channelJointPMF p W) 0 := by
    rw [mem_jointLetterTypicalSet_prod_iff]
    intro a b; rw [letterCount_eq_card_filter, hpux a b]
    cases a <;> cases b
    · have hc : (Finset.univ.filter fun i : Fin 8 ↦ (u₀ i, x₀ i) = (false, false)).card = 3 := by
        decide
      rw [hc]; norm_num
    · have hc : (Finset.univ.filter fun i : Fin 8 ↦ (u₀ i, x₀ i) = (false, true)).card = 1 := by
        decide
      rw [hc]; norm_num
    · have hc : (Finset.univ.filter fun i : Fin 8 ↦ (u₀ i, x₀ i) = (true, false)).card = 1 := by
        decide
      rw [hc]; norm_num
    · have hc : (Finset.univ.filter fun i : Fin 8 ↦ (u₀ i, x₀ i) = (true, true)).card = 3 := by
        decide
      rw [hc]; norm_num
  have hz₁ : (u₁, x₁) ∉ jointLetterTypicalSet 8 (channelJointPMF p W) (1 / 2) := by
    rw [mem_jointLetterTypicalSet_prod_iff]
    intro h; have hft := h false true
    rw [letterCount_eq_card_filter, hpux false true] at hft
    have hc : (Finset.univ.filter fun i : Fin 8 ↦ (u₁ i, x₁ i) = (false, true)).card = 8 := by
      decide
    rw [hc] at hft; norm_num at hft
  exact ⟨h0, h1, (u₀, x₀), (u₁, x₁), hmi, hz₀, hz₁⟩

end Witnesses

end InformationTheory

end
