module

public import PaperLib.Combinatorics.SetFamily.FractionalTransversal
public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.SetFamily.DoubleSamplingTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epsilon-Nets and the Haussler–Welzl Transversal Theorem

This module builds on `PaperLib.Combinatorics.SetFamily.FractionalTransversal`,
`PaperLib.Combinatorics.SetFamily.PoissonChernoff`,
`PaperLib.Combinatorics.SetFamily.DoubleSamplingTail`, and
`PaperLib.Combinatorics.SetFamily.Trace` to prove under standard Lean axioms the
**Haussler–Welzl $\varepsilon$-net theorem** (1987) and its fractional-to-integral transversal bound
for set systems of bounded Vapnik–Chervonenkis dimension:

1. **$\varepsilon$-nets (`Finset.IsEpsNet`)**: hitting every `F ∈ ℋ` of `w`-weight at least `ε`,
   monotonicity and superset closure, and reduction to transversals.
2. **Double-sampling symmetrization (`exists_finset_isEpsNet_of_bound`)**: reduces the existence
   of an `ε`-net of cardinality at most `m` to the combinatorial/Poisson–Chernoff inequality on
   `Fin (m + k) → α` using `Finset.card_trace_le_sum_of_vcDim_le`.
3. **Haussler–Welzl $\varepsilon$-net and transversal theorems**: proves that every probability
   weight `w` on a finite type `α` and every `ℋ : Finset (Finset α)` with `ℋ.vcDim ≤ d` (`1 ≤ d`)
   admits an `ε`-net of cardinality at most `⌊2 * d / ε * Real.log (11 / ε)⌋`, yielding
   `(ℋ.transversalNatNum : ℝ) ≤
     2 * d * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum)`
   whenever every member of `ℋ` is nonempty.
4. **Concrete witnesses and sharpness obstructions**: verifies the exact triangle witness on
   `Fin 3`, the `d = 0` singleton obstruction `{{0, 1}}` on `Fin 2`, and the `∅ ∈ ℋ` obstruction
   `{∅}` on `Fin 1`.

## Main declarations

- `Finset.IsEpsNet`, `Finset.isEpsNet_def`, `Finset.isEpsNet_iff`,
  `Finset.isEpsNet_empty`, `Finset.IsEpsNet.superset`, `Finset.IsEpsNet.mono`,
  `Finset.IsEpsNet.isTransversal_of_le`.
- `Finset.exists_finset_isEpsNet_le`,
  `Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log`,
  `Finset.transversalNatNum_le_two_mul_max_vcDim_one_mul_fracTransversalNum_log`.
- `Finset.exists_nontrivial_transversal_witness_fin_three`,
  `Finset.exists_counterexample_transversal_vcDim_zero`,
  `Finset.exists_transversalENum_empty_mem`.

## References

* Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou, *Piercing Independent Sets in Graphs without
  Large Induced Matching*, arXiv:2403.19737 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace Finset

open SetFamily

/-! ### 1. Epsilon-Net Definition and Basic Properties -/

section EpsNetDefs

variable {α : Type*} [DecidableEq α]

/-- A subset `N : Finset α` is an `ε`-net for `(ℋ, w)` if `N` hits every set `F ∈ ℋ` of total
`w`-weight at least `ε`. -/
def IsEpsNet (ℋ : Finset (Finset α)) (w : α → ℝ) (ε : ℝ) (N : Finset α) : Prop :=
  ∀ F ∈ ℋ, ε ≤ ∑ v ∈ F, w v → (N ∩ F).Nonempty

/-- Definitional unfolding of `Finset.IsEpsNet`. -/
lemma isEpsNet_def (ℋ : Finset (Finset α)) (w : α → ℝ) (ε : ℝ) (N : Finset α) :
    ℋ.IsEpsNet w ε N = ∀ F ∈ ℋ, ε ≤ ∑ v ∈ F, w v → (N ∩ F).Nonempty := by
  rfl

/-- Logical characterization of `Finset.IsEpsNet`. -/
@[simp, grind =]
theorem isEpsNet_iff {ℋ : Finset (Finset α)} {w : α → ℝ} {ε : ℝ} {N : Finset α} :
    ℋ.IsEpsNet w ε N ↔ ∀ F ∈ ℋ, ε ≤ ∑ v ∈ F, w v → (N ∩ F).Nonempty := by
  rfl

/-- The empty family trivially admits every set `N` as an `ε`-net. -/
theorem isEpsNet_empty (w : α → ℝ) (ε : ℝ) (N : Finset α) :
    (∅ : Finset (Finset α)).IsEpsNet w ε N := by
  simp [isEpsNet_iff]

/-- Any superset of an `ε`-net for `(ℋ, w)` is also an `ε`-net for `(ℋ, w)`. -/
theorem IsEpsNet.superset {ℋ : Finset (Finset α)} {w : α → ℝ} {ε : ℝ} {N N' : Finset α}
    (hN : ℋ.IsEpsNet w ε N) (hsub : N ⊆ N') : ℋ.IsEpsNet w ε N' := by
  exact fun F hF hsum ↦ (hN F hF hsum).mono (inter_subset_inter hsub Subset.rfl)

/-- Monotonicity of `IsEpsNet` in the set family and threshold `ε`. -/
theorem IsEpsNet.mono {ℋ₁ ℋ₂ : Finset (Finset α)} {w : α → ℝ} {ε₁ ε₂ : ℝ} {N : Finset α}
    (hN : ℋ₂.IsEpsNet w ε₁ N) (hsub : ℋ₁ ⊆ ℋ₂) (hε : ε₁ ≤ ε₂) : ℋ₁.IsEpsNet w ε₂ N := by
  exact fun F hF hsum ↦ hN F (hsub hF) (hε.trans hsum)

/-- Any `ε`-net for `(ℋ, w)` when every `F ∈ ℋ` has `w`-weight at least `ε` is a transversal. -/
theorem IsEpsNet.isTransversal_of_le {ℋ : Finset (Finset α)} {w : α → ℝ} {ε : ℝ} {N : Finset α}
    (hN : ℋ.IsEpsNet w ε N) (hF : ∀ F ∈ ℋ, ε ≤ ∑ v ∈ F, w v) : ℋ.IsTransversal N := by
  exact fun F hmem ↦ hN F hmem (hF F hmem)

end EpsNetDefs

/-! ### 2. Double-Sampling Symmetrization -/

section DoubleSampling

private lemma sum_prod_weight_eq_one {α : Type*} [Fintype α] (n : ℕ) (w : α → ℝ)
    (hw1 : ∑ v : α, w v = 1) : ∑ z : Fin n → α, ∏ i : Fin n, w (z i) = 1 := by
  rw [← Fintype.prod_sum (fun _ v ↦ w v), prod_const, hw1, one_pow]

/-- Symmetrization identity over a fixed `m`-coordinate subset `I` of `Fin (m + k)`. -/
private lemma sum_prod_symm_coord {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} {ℋ : Finset (Finset α)} {m k t : ℕ}
    (I : Finset (Fin (m + k))) (hI : I.card = m) :
    ∑ x : Fin m → α, ∑ y : Fin k → α,
        ((∏ a : Fin m, w (x a)) * ∏ b : Fin k, w (y b)) *
          (if ∃ F ∈ ℋ, (∀ a : Fin m, x a ∉ F) ∧ t ≤ #{b : Fin k | y b ∈ F} then (1 : ℝ) else 0) =
      ∑ z : Fin (m + k) → α, (∏ i : Fin (m + k), w (z i)) *
        (if ∃ F ∈ ℋ, (∀ i ∈ I, z i ∉ F) ∧ t ≤ #{j ∈ Iᶜ | z j ∈ F} then (1 : ℝ) else 0) := by
  classical
  have hc : Fintype.card ↥(Iᶜ : Finset (Fin (m + k))) = k := by
    rw [Fintype.card_coe, card_compl, Fintype.card_fin, hI]; omega
  let e1 : ↥I ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI])
  let e2 : ↥(Iᶜ : Finset (Fin (m + k))) ≃ Fin k := Fintype.equivFinOfCardEq hc
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) :=
    (Equiv.sumCongr e1 e2).symm.trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : i ∈ I then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, mem_compl.mpr hi⟩
        left_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · simp [mem_compl.mp hi]
        right_inv := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi] }
  have he_inl : ∀ a : Fin m, e (Sum.inl a) ∈ I := fun a ↦ (e1.symm a).property
  have he_inr : ∀ b : Fin k, e (Sum.inr b) ∈ Iᶜ := fun b ↦ (e2.symm b).property
  let Φ : (Fin m → α) × (Fin k → α) ≃ (Fin (m + k) → α) :=
    { toFun := fun xy i ↦ Sum.elim xy.1 xy.2 (e.symm i)
      invFun := fun z ↦ (fun a ↦ z (e (Sum.inl a)), fun b ↦ z (e (Sum.inr b)))
      left_inv := fun ⟨x, y⟩ ↦ by ext a <;> simp
      right_inv := fun z ↦ by
        ext i
        rcases h : e.symm i with a | b
        · have hi : i = e (Sum.inl a) := (Equiv.symm_apply_eq e).mp h; simp [hi]
        · have hi : i = e (Sum.inr b) := (Equiv.symm_apply_eq e).mp h; simp [hi] }
  let L : (Fin m → α) × (Fin k → α) → ℝ := fun xy ↦
    ((∏ a : Fin m, w (xy.1 a)) * ∏ b : Fin k, w (xy.2 b)) *
      (if ∃ F ∈ ℋ, (∀ a : Fin m, xy.1 a ∉ F) ∧ t ≤ #{b : Fin k | xy.2 b ∈ F} then 1 else 0)
  let R : (Fin (m + k) → α) → ℝ := fun z ↦
    (∏ i : Fin (m + k), w (z i)) *
      (if ∃ F ∈ ℋ, (∀ i ∈ I, z i ∉ F) ∧ t ≤ #{j ∈ Iᶜ | z j ∈ F} then 1 else 0)
  rw [← Fintype.sum_prod_type' (fun x y ↦ L (x, y))]
  refine Fintype.sum_equiv Φ L R fun ⟨x, y⟩ ↦ ?_
  have hprod : ∏ i : Fin (m + k), w (Φ (x, y) i) =
      (∏ a : Fin m, w (x a)) * ∏ b : Fin k, w (y b) := by
    rw [← Fintype.prod_equiv e (fun s ↦ w (Sum.elim x y s)) (fun i ↦ w (Φ (x, y) i))
      fun s ↦ by simp [Φ]]
    exact Fintype.prod_sum_type (fun s ↦ w (Sum.elim x y s))
  have hiff : (∃ F ∈ ℋ, (∀ a : Fin m, x a ∉ F) ∧ t ≤ #{b : Fin k | y b ∈ F}) ↔
      (∃ F ∈ ℋ, (∀ i ∈ I, Φ (x, y) i ∉ F) ∧ t ≤ #{j ∈ Iᶜ | Φ (x, y) j ∈ F}) := by
    refine exists_congr fun F ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
    · constructor
      · intro hmiss i hi
        rcases h : e.symm i with a | b
        · have hi' : i = e (Sum.inl a) := (Equiv.symm_apply_eq e).mp h
          simpa [Φ, hi'] using hmiss a
        · exfalso
          have hi' : i = e (Sum.inr b) := (Equiv.symm_apply_eq e).mp h
          exact (mem_compl.mp (hi' ▸ he_inr b)) hi
      · intro hmiss a
        simpa [Φ] using hmiss (e (Sum.inl a)) (he_inl a)
    · have heqcard : #{b : Fin k | y b ∈ F} = #{j ∈ Iᶜ | Φ (x, y) j ∈ F} := by
        refine card_bij (fun b _ ↦ e (Sum.inr b)) ?_ ?_ ?_
        · intro b hb
          simp only [mem_filter, mem_univ, true_and] at hb
          simp only [mem_filter]
          refine ⟨he_inr b, ?_⟩
          simpa [Φ] using hb
        · intro b₁ _ b₂ _ heq
          exact Sum.inr.inj (e.injective heq)
        · intro j hj
          simp only [mem_filter, mem_compl] at hj
          rcases h : e.symm j with a | b
          · exact absurd ((Equiv.symm_apply_eq e).mp h ▸ he_inl a) hj.1
          · have hj' : e (Sum.inr b) = j := ((Equiv.symm_apply_eq e).mp h).symm
            have hj2 : Φ (x, y) (e (Sum.inr b)) ∈ F := hj' ▸ hj.2
            exact ⟨b, mem_filter.mpr ⟨mem_univ b, by simpa [Φ] using hj2⟩, hj'⟩
      rw [heqcard]
  dsimp [L, R]
  rw [hprod]
  congr 1
  exact if_congr hiff rfl rfl

/-- **Abstract double-sampling ε-net criterion.** If the combinatorial/Poisson–Chernoff upper bound
is strictly below `1`, then there exists an `ε`-net of cardinality at most `m`. -/
private lemma exists_finset_isEpsNet_of_bound {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v : α, w v = 1)
    {ℋ : Finset (Finset α)} {d m k t : ℕ} (hvc : ℋ.vcDim ≤ d)
    {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hℋ : ∀ F ∈ ℋ, ε ≤ ∑ v ∈ F, w v) (ht1 : 1 ≤ t) (ht_k : t ≤ k)
    (ht_le : (t : ℝ) ≤ θ * (k : ℝ) * ε)
    (hbound : (∑ i ∈ Iic d, (m + k).choose i : ℝ) *
        (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) +
        Real.exp (-(k : ℝ) * ε * (θ * Real.log θ + 1 - θ)) < 1) :
    ∃ N : Finset α, N.card ≤ m ∧ ℋ.IsEpsNet w ε N := by
  classical
  by_contra hno
  push Not at hno
  have hbad₁ : ∀ x : Fin m → α, ∃ F ∈ ℋ, ∀ a : Fin m, x a ∉ F := fun x ↦ by
    have hcard : (univ.image x).card ≤ m := (card_image_le).trans (by simp)
    have hnot := hno (univ.image x) hcard
    rw [isEpsNet_iff] at hnot
    push Not at hnot
    obtain ⟨F, hF, _, hdisj⟩ := hnot
    refine ⟨F, hF, fun a ha ↦ ?_⟩
    have hne : ((univ.image x) ∩ F).Nonempty :=
      ⟨x a, mem_inter.mpr ⟨mem_image_of_mem x (mem_univ a), ha⟩⟩
    exact absurd hne (not_nonempty_iff_eq_empty.mpr hdisj)
  let Bad₂ : (Fin m → α) → (Fin k → α) → Prop :=
    fun x y ↦ ∃ F ∈ ℋ, (∀ a : Fin m, x a ∉ F) ∧ t ≤ #{b : Fin k | y b ∈ F}
  let expTail : ℝ := Real.exp (-(k : ℝ) * ε * (θ * Real.log θ + 1 - θ))
  have h_lower : 1 - expTail ≤ ∑ x : Fin m → α, ∑ y : Fin k → α,
      ((∏ a : Fin m, w (x a)) * (∏ b : Fin k, w (y b))) * (if Bad₂ x y then 1 else 0) := by
    have h_inner : ∀ x : Fin m → α, 1 - expTail ≤
        ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) * (if Bad₂ x y then 1 else 0) := by
      intro x
      obtain ⟨Fx, hFx_mem, hFx_miss⟩ := hbad₁ x
      have hchern := binomial_poisson_chernoff_lt (k := k) (t := t) hw0 hw1 hε hθ0 hθ1
        (hℋ Fx hFx_mem) ht1 ht_le
      have htot : ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) = 1 :=
        sum_prod_weight_eq_one k w hw1
      have hge_hits : 1 - expTail ≤ ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) *
          (if t ≤ #{b : Fin k | y b ∈ Fx} then 1 else 0) := by
        have hsplit : ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) *
              (if #{b : Fin k | y b ∈ Fx} < t then 1 else 0) +
            ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) *
              (if t ≤ #{b : Fin k | y b ∈ Fx} then 1 else 0) = 1 := by
          calc ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) *
                  (if #{b : Fin k | y b ∈ Fx} < t then 1 else 0) +
                ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) *
                  (if t ≤ #{b : Fin k | y b ∈ Fx} then 1 else 0)
              = ∑ y : Fin k → α, ((∏ b : Fin k, w (y b)) *
                  (if #{b : Fin k | y b ∈ Fx} < t then 1 else 0) +
                  (∏ b : Fin k, w (y b)) *
                    (if t ≤ #{b : Fin k | y b ∈ Fx} then 1 else 0)) := sum_add_distrib.symm
            _ = ∑ y : Fin k → α, ∏ b : Fin k, w (y b) := by
                refine sum_congr rfl fun y _ ↦ ?_
                by_cases hlt : #{b : Fin k | y b ∈ Fx} < t
                · have hn : ¬ t ≤ #{b : Fin k | y b ∈ Fx} := by omega
                  simp [hlt, hn]
                · have hge : t ≤ #{b : Fin k | y b ∈ Fx} := by omega
                  simp [hlt, hge]
            _ = 1 := htot
        linarith [hsplit, hchern]
      refine hge_hits.trans (sum_le_sum fun y _ ↦ ?_)
      have hwy : 0 ≤ ∏ b : Fin k, w (y b) := prod_nonneg fun b _ ↦ hw0 (y b)
      split_ifs with h1 h2
      · rfl
      · exact absurd ⟨Fx, hFx_mem, hFx_miss, h1⟩ h2
      · exact mul_le_mul_of_nonneg_left zero_le_one hwy
      · rfl
    calc 1 - expTail = (∑ x : Fin m → α, ∏ a : Fin m, w (x a)) * (1 - expTail) := by
          rw [sum_prod_weight_eq_one m w hw1, one_mul]
      _ = ∑ x : Fin m → α, (∏ a : Fin m, w (x a)) * (1 - expTail) := sum_mul _ _ _
      _ ≤ ∑ x : Fin m → α, (∏ a : Fin m, w (x a)) *
            ∑ y : Fin k → α, (∏ b : Fin k, w (y b)) * (if Bad₂ x y then 1 else 0) := by
          refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h_inner x)
            (prod_nonneg fun a _ ↦ hw0 (x a))
      _ = ∑ x : Fin m → α, ∑ y : Fin k → α,
            ((∏ a : Fin m, w (x a)) * (∏ b : Fin k, w (y b))) *
              (if Bad₂ x y then 1 else 0) := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ by ring
  let BadAt : (Fin (m + k) → α) → Finset (Fin (m + k)) → Prop :=
    fun z I ↦ ∃ F ∈ ℋ, (∀ i ∈ I, z i ∉ F) ∧ t ≤ #{j ∈ Iᶜ | z j ∈ F}
  let N := (m + k).choose m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ m + k)
  have hsum_I : (N : ℝ) * (1 - expTail) ≤
      ∑ z : Fin (m + k) → α, (∏ i : Fin (m + k), w (z i)) *
        ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m, (if BadAt z I then 1 else 0) := by
    calc (N : ℝ) * (1 - expTail)
        ≤ ∑ _I ∈ (univ : Finset (Fin (m + k))).powersetCard m,
            ∑ x : Fin m → α, ∑ y : Fin k → α,
              ((∏ a : Fin m, w (x a)) * (∏ b : Fin k, w (y b))) *
                (if Bad₂ x y then 1 else 0) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left h_lower hN_pos.le
      _ = ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m,
            ∑ z : Fin (m + k) → α,
              (∏ i : Fin (m + k), w (z i)) * (if BadAt z I then 1 else 0) :=
          sum_congr rfl fun I hI ↦ sum_prod_symm_coord I (mem_powersetCard.mp hI).2
      _ = ∑ z : Fin (m + k) → α,
            ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m,
              (∏ i : Fin (m + k), w (z i)) * (if BadAt z I then 1 else 0) := sum_comm
      _ = ∑ z : Fin (m + k) → α, (∏ i : Fin (m + k), w (z i)) *
            ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m,
              (if BadAt z I then 1 else 0) := sum_congr rfl fun z _ ↦ by rw [mul_sum]
  have htrace_bound : ∀ z : Fin (m + k) → α,
      ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m, (if BadAt z I then (1 : ℝ) else 0) ≤
        (∑ i ∈ Iic d, (m + k).choose i : ℝ) * ((m + k - t).choose m : ℝ) := by
    intro z
    let Sz : Finset α := univ.image z
    have hSz_card : Sz.card ≤ m + k := (card_image_le).trans (by simp)
    let goodT : Finset (Finset α) := (ℋ.trace Sz).filter fun T ↦ t ≤ #{j : Fin (m + k) | z j ∈ T}
    let cover : Finset (Finset (Fin (m + k))) :=
      goodT.biUnion fun T ↦ (univ \ univ.filter fun j : Fin (m + k) ↦ z j ∈ T).powersetCard m
    have hsub : ((univ : Finset (Fin (m + k))).powersetCard m).filter (BadAt z) ⊆ cover := by
      intro I hI
      rw [mem_filter] at hI
      obtain ⟨hImem, F, hF, hmiss, hhits⟩ := hI
      have hIcard : I.card = m := (mem_powersetCard.mp hImem).2
      let T : Finset α := Sz ∩ F
      have hT_trace : T ∈ ℋ.trace Sz := mem_trace.mpr ⟨F, hF, rfl⟩
      have hmem_iff : ∀ j : Fin (m + k), z j ∈ T ↔ z j ∈ F := fun j ↦ by simp [T, Sz]
      have hhits_T : t ≤ #{j : Fin (m + k) | z j ∈ T} := by
        refine hhits.trans (card_le_card fun j hj ↦ ?_)
        rw [mem_filter] at hj ⊢
        exact ⟨mem_univ j, (hmem_iff j).mpr hj.2⟩
      refine mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT_trace, hhits_T⟩,
        mem_powersetCard.mpr ⟨fun i hi ↦ ?_, hIcard⟩⟩
      rw [mem_sdiff, mem_filter]
      exact ⟨mem_univ i, fun ⟨_, hzT⟩ ↦ hmiss i hi ((hmem_iff i).mp hzT)⟩
    have hcard_cover : cover.card ≤ (∑ i ∈ Iic d, (m + k).choose i) * ((m + k - t).choose m) := by
      calc cover.card
          ≤ ∑ T ∈ goodT, ((univ \ univ.filter fun j : Fin (m + k) ↦ z j ∈ T).powersetCard m).card :=
            card_biUnion_le
        _ ≤ ∑ _T ∈ goodT, (m + k - t).choose m := by
            refine sum_le_sum fun T hT ↦ ?_
            rw [card_powersetCard]
            refine Nat.choose_le_choose m ?_
            have hT_t : t ≤ #{j : Fin (m + k) | z j ∈ T} := (mem_filter.mp hT).2
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            omega
        _ = goodT.card * (m + k - t).choose m := by rw [sum_const, smul_eq_mul]
        _ ≤ (ℋ.trace Sz).card * (m + k - t).choose m :=
            Nat.mul_le_mul_right _ (card_filter_le _ _)
        _ ≤ (∑ i ∈ Iic d, Sz.card.choose i) * (m + k - t).choose m :=
            Nat.mul_le_mul_right _ (card_trace_le_sum_of_vcDim_le hvc Sz)
        _ ≤ (∑ i ∈ Iic d, (m + k).choose i) * (m + k - t).choose m :=
            Nat.mul_le_mul_right _ (sum_le_sum fun i _ ↦ Nat.choose_le_choose i hSz_card)
    have hsum_eq : ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m,
          (if BadAt z I then (1 : ℝ) else 0) =
        (((univ : Finset (Fin (m + k))).powersetCard m).filter (BadAt z)).card := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    exact_mod_cast (card_le_card hsub).trans hcard_cover
  have h_upper : (N : ℝ) * (1 - expTail) ≤
      (∑ i ∈ Iic d, (m + k).choose i : ℝ) * ((m + k - t).choose m : ℝ) := by
    calc (N : ℝ) * (1 - expTail)
        ≤ ∑ z : Fin (m + k) → α, (∏ i : Fin (m + k), w (z i)) *
            ∑ I ∈ (univ : Finset (Fin (m + k))).powersetCard m,
              (if BadAt z I then 1 else 0) := hsum_I
      _ ≤ ∑ z : Fin (m + k) → α, (∏ i : Fin (m + k), w (z i)) *
            ((∑ i ∈ Iic d, (m + k).choose i : ℝ) * ((m + k - t).choose m : ℝ)) :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (htrace_bound z)
            (prod_nonneg fun i _ ↦ hw0 (z i))
      _ = (∑ z : Fin (m + k) → α, ∏ i : Fin (m + k), w (z i)) *
            ((∑ i ∈ Iic d, (m + k).choose i : ℝ) * ((m + k - t).choose m : ℝ)) :=
          (sum_mul _ _ _).symm
      _ = (∑ i ∈ Iic d, (m + k).choose i : ℝ) * ((m + k - t).choose m : ℝ) := by
          rw [sum_prod_weight_eq_one (m + k) w hw1, one_mul]
  have hfinal : 1 - expTail ≤ (∑ i ∈ Iic d, (m + k).choose i : ℝ) *
      (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) := by
    calc 1 - expTail
        ≤ ((∑ i ∈ Iic d, (m + k).choose i : ℝ) * ((m + k - t).choose m : ℝ)) / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos]
          linarith [h_upper]
      _ = (∑ i ∈ Iic d, (m + k).choose i : ℝ) *
            (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) := by ring
  linarith

end DoubleSampling

/-! ### 3. Haussler–Welzl Theorems and Concrete Witnesses -/

section MainTheorems

/-- **Haussler–Welzl $\varepsilon$-net theorem.** Every probability weight `w : α → ℝ` on a finite
type `α` and every finite set family `ℋ : Finset (Finset α)` with `ℋ.vcDim ≤ d` (`1 ≤ d`)
admits for every `ε ∈ (0, 1]` an `ε`-net of cardinality at most
`⌊(2 * d / ε) * Real.log (11 / ε)⌋`. -/
theorem exists_finset_isEpsNet_le {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v : α, w v = 1)
    {ℋ : Finset (Finset α)} {d : ℕ} (hd : 1 ≤ d) (hvc : ℋ.vcDim ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset α, N.card ≤ Nat.floor ((2 * (d : ℝ) / ε) * Real.log (11 / ε)) ∧
      ℋ.IsEpsNet w ε N := by
  classical
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt1
  · have hex : ∃ v₀ : α, 0 < w v₀ := by
      by_contra hno
      push Not at hno
      have hle : ∑ v : α, w v ≤ 0 := sum_nonpos fun v _ ↦ hno v
      linarith
    obtain ⟨v₀, hv₀⟩ := hex
    refine ⟨{v₀}, ?_, fun F _ hF ↦ ?_⟩
    · rw [card_singleton]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h11 : (2397894 / 10 ^ 6 : ℝ) ≤ Real.log 11 := log_eleven_bounds.1
      have h1_le : ((1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) / 1 * Real.log (11 / 1) := by
        rw [div_one, div_one]; norm_num; nlinarith
      exact Nat.le_floor h1_le
    · by_cases hv_mem : v₀ ∈ F
      · exact ⟨v₀, mem_inter.mpr ⟨mem_singleton_self v₀, hv_mem⟩⟩
      · exfalso
        have hsub : F ⊆ univ.erase v₀ := subset_erase.mpr ⟨subset_univ F, hv_mem⟩
        have hsum_le : ∑ v ∈ F, w v ≤ ∑ v ∈ univ.erase v₀, w v :=
          sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hw0 v
        have her : ∑ v ∈ univ.erase v₀, w v + w v₀ = ∑ v : α, w v :=
          sum_erase_add univ w (mem_univ v₀)
        linarith
  · let ℋε : Finset (Finset α) := ℋ.filter fun F ↦ ε ≤ ∑ v ∈ F, w v
    have hvc_ε : ℋε.vcDim ≤ d := (vcDim_mono (filter_subset _ ℋ)).trans hvc
    have hℋε : ∀ F ∈ ℋε, ε ≤ ∑ v ∈ F, w v := fun F hF ↦ (mem_filter.mp hF).2
    let T : ℝ := 1 / ε
    have hT1 : 1 < T := (one_lt_div hε0).mpr hε_lt1
    let m : ℕ := Nat.floor (2 * (d : ℝ) * T * Real.log (11 * T))
    have hT_inv : 1 / T = ε := by dsimp [T]; rw [one_div_one_div]
    have hfl : ∀ θ : ℝ, 0 ≤ θ → ∀ k : ℕ, (Nat.floor (θ * (k : ℝ) / T) : ℝ) ≤ θ * (k : ℝ) * ε :=
      fun θ hθ k ↦ (Nat.floor_le (by positivity)).trans_eq (by rw [div_eq_mul_one_div, hT_inv])
    have hm_eq : 2 * (d : ℝ) * T * Real.log (11 * T) =
        (2 * (d : ℝ) / ε) * Real.log (11 / ε) := by
      have h11 : 11 * T = 11 / ε := by dsimp [T]; ring
      rw [h11, show 2 * (d : ℝ) * T = 2 * (d : ℝ) / ε by dsimp [T]; ring]
    suffices hnet : ∃ N : Finset α, N.card ≤ m ∧ ℋε.IsEpsNet w ε N by
      obtain ⟨N, hN_card, hN⟩ := hnet
      refine ⟨N, hm_eq ▸ hN_card, fun F hF hsum ↦ hN F (mem_filter.mpr ⟨hF, hsum⟩) hsum⟩
    by_cases hd1 : d = 1
    · subst hd1
      have hm4 : 4 ≤ m := (m_lower_bound (d := 1) (by omega) hT1).1
      have hm_d1 : m = Nat.floor (2 * T * Real.log (11 * T)) := by
        simp only [m, Nat.cast_one, mul_one]
      by_cases hT6 : 6 ≤ T
      · by_cases hT27 : T ≤ 27
        · obtain ⟨ht1, htk, hbd⟩ := d1_mid_T_bound hT6 hT27 hm_d1
          rw [hT_inv] at hbd
          exact exists_finset_isEpsNet_of_bound (θ := 7 / 8) hw0 hw1 hvc_ε hε0 (by norm_num)
            (by norm_num) hℋε ht1 htk (hfl _ (by norm_num) _) hbd
        · obtain ⟨ht1, htk, hbd⟩ := d1_large_T_bound (le_of_not_ge hT27) hm_d1
          rw [hT_inv] at hbd
          exact exists_finset_isEpsNet_of_bound (θ := 7 / 8) hw0 hw1 hvc_ε hε0 (by norm_num)
            (by norm_num) hℋε ht1 htk (hfl _ (by norm_num) _) hbd
      · have hT_lt6 : T ≤ 6 := le_of_not_ge hT6
        have hm50 : m ≤ 50 := by
          have hmono := T_mul_log_strictMonoOn.monotoneOn hT1.le (by norm_num) hT_lt6
          have hlog66 : Real.log (11 * 6) = Real.log 2 + Real.log 3 + Real.log 11 := by
            rw [show (11 * 6 : ℝ) = 2 * 3 * 11 by norm_num,
              Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
          have hlt51 : 2 * T * Real.log (11 * T) < 51 := by
            linarith [hmono, hlog66, Real.log_two_lt_d9, Real.log_three_lt_d9, log_eleven_bounds.2]
          have hlog_pos : 0 < Real.log (11 * T) := Real.log_pos (by linarith)
          have hlt51' : 2 * T * Real.log (11 * T) < ((51 : ℕ) : ℝ) := by norm_num; exact hlt51
          rw [hm_d1]
          exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt51')
        obtain ⟨ht1, htk, hbd⟩ := d1_small_m_bound hT1 hm_d1 hm4 hm50
        rw [hT_inv] at hbd
        exact exists_finset_isEpsNet_of_bound (θ := 7 / 8) hw0 hw1 hvc_ε hε0 (by norm_num)
          (by norm_num) hℋε ht1 htk (hfl _ (by norm_num) _) hbd
    · have hd2 : 2 ≤ d := by omega
      have hm_d2 : m = Nat.floor (2 * (d : ℝ) * T * Real.log (11 * T)) := rfl
      by_cases hT27 : T ≤ 27
      · obtain ⟨ht1, htk, hbd⟩ := d2_mid_T_bound hd2 hT1 hT27 hm_d2
        rw [hT_inv] at hbd
        exact exists_finset_isEpsNet_of_bound (θ := 9 / 10) hw0 hw1 hvc_ε hε0 (by norm_num)
          (by norm_num) hℋε ht1 htk (hfl _ (by norm_num) _) hbd
      · obtain ⟨ht1, htk, hbd⟩ := d2_large_T_bound hd2 (le_of_not_ge hT27) hm_d2
        rw [hT_inv] at hbd
        exact exists_finset_isEpsNet_of_bound (θ := 9 / 10) hw0 hw1 hvc_ε hε0 (by norm_num)
          (by norm_num) hℋε ht1 htk (hfl _ (by norm_num) _) hbd

/-- **Haussler–Welzl fractional-to-integral transversal theorem** (explicit dimension parameter
`1 ≤ d` with `ℋ.vcDim ≤ d`): for any finite set family `ℋ` whose members are all nonempty,
`(ℋ.transversalNatNum : ℝ) ≤
  2 * d * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum)`. -/
theorem transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log
    {α : Type*} [Fintype α] [DecidableEq α]
    {ℋ : Finset (Finset α)} (hne : ∀ F ∈ ℋ, F.Nonempty)
    {d : ℕ} (hd : 1 ≤ d) (hvc : ℋ.vcDim ≤ d) :
    (ℋ.transversalNatNum : ℝ) ≤
      2 * (d : ℝ) * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum) := by
  by_cases hℋ : ℋ = ∅
  · subst hℋ; simp
  · have hℋne : ℋ.Nonempty := ne_empty_iff_nonempty.mp hℋ
    obtain ⟨g, hg, hg_sum⟩ := IsFracTransversal.exists_min hne
    obtain ⟨hg1, hg2⟩ := isFracTransversal_iff.mp hg
    have htau_ge1 : 1 ≤ ℋ.fracTransversalNum := one_le_fracTransversalNum hℋne hne
    have htau_pos : 0 < ℋ.fracTransversalNum := by linarith
    let ε : ℝ := 1 / ℋ.fracTransversalNum
    let w : α → ℝ := fun v ↦ g v / ℋ.fracTransversalNum
    have hw0 : ∀ v, 0 ≤ w v := fun v ↦ div_nonneg (hg1 v).1 htau_pos.le
    have hw1 : ∑ v : α, w v = 1 := by
      simp only [w, div_eq_mul_inv, ← sum_mul, hg_sum, mul_inv_cancel₀ htau_pos.ne']
    have hε0 : 0 < ε := div_pos zero_lt_one htau_pos
    have hε1 : ε ≤ 1 := (div_le_one htau_pos).mpr htau_ge1
    obtain ⟨N, hN_card, hN_net⟩ := exists_finset_isEpsNet_le hw0 hw1 hd hvc hε0 hε1
    have hN_tr : ℋ.IsTransversal N := hN_net.isTransversal_of_le fun F hF ↦ by
      simp only [w, div_eq_mul_inv, ← sum_mul, ε]
      simpa using mul_le_mul_of_nonneg_right (hg2 F hF) (inv_nonneg.mpr htau_pos.le)
    have h11_ge : 1 ≤ 11 / ε := by
      rw [show (11 : ℝ) / ε = 11 * ℋ.fracTransversalNum by dsimp [ε]; rw [one_div, div_inv_eq_mul]]
      linarith
    have hlog_nn : 0 ≤ Real.log (11 / ε) := Real.log_nonneg h11_ge
    have hfloor : (N.card : ℝ) ≤ (2 * (d : ℝ) / ε) * Real.log (11 / ε) :=
      (Nat.cast_le.mpr hN_card).trans (Nat.floor_le (by positivity))
    have htau_le : (ℋ.transversalNatNum : ℝ) ≤ (N.card : ℝ) :=
      Nat.cast_le.mpr hN_tr.transversalNatNum_le_card
    have heq : (2 * (d : ℝ) / ε) * Real.log (11 / ε) =
        2 * (d : ℝ) * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum) := by
      dsimp [ε]; field_simp
    exact htau_le.trans (hfloor.trans_eq heq)

/-- **Haussler–Welzl fractional-to-integral transversal theorem** (unconditional `max ℋ.vcDim 1`
form): for any finite set family `ℋ` whose members are all nonempty,
`(ℋ.transversalNatNum : ℝ) ≤
  2 * (max ℋ.vcDim 1 : ℕ) * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum)`. -/
theorem transversalNatNum_le_two_mul_max_vcDim_one_mul_fracTransversalNum_log
    {α : Type*} [Fintype α] [DecidableEq α]
    {ℋ : Finset (Finset α)} (hne : ∀ F ∈ ℋ, F.Nonempty) :
    (ℋ.transversalNatNum : ℝ) ≤
      2 * (max ℋ.vcDim 1 : ℕ) * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum) :=
  transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log hne (le_max_right _ _)
    (le_max_left _ _)

/-- Concrete positive witness on `Fin 3`: the triangle edge family `{{0, 1}, {0, 2}, {1, 2}}`
has VC-dimension `1`, transversal number `2`, and fractional transversal number `3 / 2`. -/
theorem exists_nontrivial_transversal_witness_fin_three :
    ∃ ℋ : Finset (Finset (Fin 3)),
      (∀ F ∈ ℋ, F.Nonempty) ∧
      ℋ.vcDim = 1 ∧ ℋ.transversalNatNum = 2 ∧
      ℋ.fracTransversalNum = 3 / 2 ∧
      (ℋ.transversalNatNum : ℝ) ≤
        2 * (ℋ.vcDim : ℝ) * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum) := by
  let ℋ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  have hne_all : ∀ F ∈ ℋ, F.Nonempty := by
    rintro F hF
    simp only [ℋ, mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl | rfl <;> simp
  have hℋ_card : #ℋ = 3 := by decide
  have hvc : ℋ.vcDim = 1 := by
    apply le_antisymm
    · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim (⟨{0, 1}, by simp [ℋ]⟩ : ℋ.Nonempty)
      have htr := shatters_iff_card_trace_eq.mp hS
      have hle := card_trace_le_card ℋ S
      rw [hScard] at htr
      rw [hℋ_card] at hle
      by_contra hgt; push Not at hgt
      have h4 : 2 ^ 2 ≤ 2 ^ ℋ.vcDim := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    · have hsh : ℋ.Shatters ({0} : Finset (Fin 3)) := by
        intro S' hS'
        rw [subset_singleton_iff] at hS'
        rcases hS' with rfl | rfl
        · exact ⟨{1, 2}, by simp [ℋ], by decide⟩
        · exact ⟨{0, 1}, by simp [ℋ], by decide⟩
      simpa using hsh.card_le_vcDim
  have htr : ℋ.transversalNatNum = 2 := by
    apply le_antisymm
    · have h01 : ℋ.IsTransversal {0, 1} := by
        intro F hF
        simp only [ℋ, mem_insert, mem_singleton] at hF
        rcases hF with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      exact (card_pair (by decide : (0 : Fin 3) ≠ 1)).symm ▸ h01.transversalNatNum_le_card
    · obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq (ℋ := ℋ) hne_all
      rw [← hcard]
      by_contra hlt; push Not at hlt
      have hsub := card_le_one.mp (Nat.lt_succ_iff.mp (by omega : T.card < 2))
      obtain ⟨a, ha⟩ := hT {1, 2} (by simp [ℋ])
      obtain ⟨b, hb⟩ := hT {0, 2} (by simp [ℋ])
      obtain ⟨c, hc⟩ := hT {0, 1} (by simp [ℋ])
      rw [mem_inter] at ha hb hc
      have hab : a = b := hsub a ha.1 b hb.1
      have hac : a = c := hsub a ha.1 c hc.1
      subst hab hac
      simp only [mem_insert, mem_singleton] at ha hb hc
      rcases ha.2 with rfl | rfl
      · rcases hb.2 with h | h <;> exact absurd h (by decide)
      · rcases hc.2 with h | h <;> exact absurd h (by decide)
  have hfrac : ℋ.fracTransversalNum = 3 / 2 := by
    apply le_antisymm
    · have hg : ℋ.IsFracTransversal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := by
        rw [isFracTransversal_iff]; refine ⟨fun _ ↦ by norm_num, fun F hF ↦ ?_⟩
        simp only [ℋ, mem_insert, mem_singleton] at hF
        rcases hF with rfl | rfl | rfl <;> norm_num
      have hsum_half : ∑ _ : Fin 3, (1 / 2 : ℝ) = 3 / 2 := by rw [Fin.sum_univ_three]; norm_num
      exact hg.fracTransversalNum_le_sum.trans_eq hsum_half
    · obtain ⟨g, hg, hsum⟩ := IsFracTransversal.exists_min (ℋ := ℋ) hne_all
      obtain ⟨_, hg2⟩ := isFracTransversal_iff.mp hg
      have h01 : 1 ≤ g 0 + g 1 := by
        simpa [sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hg2 {0, 1} (by simp [ℋ])
      have h02 : 1 ≤ g 0 + g 2 := by
        simpa [sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hg2 {0, 2} (by simp [ℋ])
      have h12 : 1 ≤ g 1 + g 2 := by
        simpa [sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hg2 {1, 2} (by simp [ℋ])
      have hfin : ∑ v : Fin 3, g v = g 0 + g 1 + g 2 := by rw [Fin.sum_univ_three]
      linarith only [hsum, hfin, h01, h02, h12]
  refine ⟨ℋ, hne_all, hvc, htr, hfrac, ?_⟩
  rw [hvc, htr, hfrac]
  have hlog : (2 : ℝ) ≤ Real.log (11 * (3 / 2)) :=
    (by norm_num : (2 : ℝ) ≤ 2397894 / 10 ^ 6).trans
      (log_eleven_bounds.1.trans (Real.log_le_log (by norm_num) (by norm_num)))
  norm_num
  linarith only [hlog]

/-- Sharpness obstruction showing `1 ≤ d` cannot be dropped: `{{0, 1}}` on `Fin 2` has nonempty
members, `vcDim = 0`, `transversalNatNum = 1`, `fracTransversalNum = 1`, while the RHS is
`0 < 1`. -/
theorem exists_counterexample_transversal_vcDim_zero :
    ∃ ℋ : Finset (Finset (Fin 2)),
      ℋ.Nonempty ∧ (∀ F ∈ ℋ, F.Nonempty) ∧
      ℋ.vcDim = 0 ∧ ℋ.transversalNatNum = 1 ∧ ℋ.fracTransversalNum = 1 ∧
      2 * (ℋ.vcDim : ℝ) * ℋ.fracTransversalNum * Real.log (11 * ℋ.fracTransversalNum) <
        (ℋ.transversalNatNum : ℝ) := by
  let ℋ : Finset (Finset (Fin 2)) := {{0, 1}}
  have hne : ∀ F ∈ ℋ, F.Nonempty := by
    rintro F hF; simp only [ℋ, mem_singleton] at hF; subst hF; simp
  have hvc : ℋ.vcDim = 0 := vcDim_singleton _
  have htr : ℋ.transversalNatNum = 1 := by
    have h0 : ℋ.IsTransversal {0} := fun F hF ↦ by
      simp only [ℋ, mem_singleton] at hF; subst hF; exact ⟨0, by simp⟩
    exact le_antisymm ((card_singleton (0 : Fin 2)).symm ▸ h0.transversalNatNum_le_card)
      (one_le_transversalNatNum (by simp [ℋ]) hne)
  have hfrac : ℋ.fracTransversalNum = 1 :=
    le_antisymm ((fracTransversalNum_le_transversalNatNum hne).trans (by rw [htr]; norm_num))
      (one_le_fracTransversalNum (by simp [ℋ]) hne)
  refine ⟨ℋ, by simp [ℋ], hne, hvc, htr, hfrac, ?_⟩
  rw [hvc, htr, hfrac]
  norm_num

/-- Sharpness obstruction showing `∅ ∉ ℋ` cannot be dropped: `{∅}` on `Fin 1` admits no
transversal (`transversalENum = ⊤`) and no fractional transversal. -/
theorem exists_transversalENum_empty_mem :
    ∃ ℋ : Finset (Finset (Fin 1)),
      ℋ.Nonempty ∧ ∅ ∈ ℋ ∧ ℋ.transversalENum = ⊤ ∧
        {g : Fin 1 → ℝ | ℋ.IsFracTransversal g} = ∅ := by
  let ℋ : Finset (Finset (Fin 1)) := {∅}
  refine ⟨ℋ, by simp [ℋ], by simp [ℋ], transversalENum_eq_top_of_empty_mem (by simp [ℋ]), ?_⟩
  ext g
  simp only [ℋ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hg
  have := (isFracTransversal_iff.mp hg).2 ∅ (by simp)
  simp at this
  linarith

end MainTheorems

end Finset
