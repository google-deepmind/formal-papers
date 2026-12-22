module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cooperative Coalition Derivatives, Harsanyi Dividends, and Shapley/Banzhaf Interaction Indices

This module develops the Möbius-transform theory of transferable-utility cooperative games
`v : Finset ι → ℝ` over universe-polymorphic player types `ι` under standard Lean axioms, covering
unanimity games, Harsanyi dividends, higher-order discrete coalition derivatives, Banzhaf values and
interaction indices, and Shapley values and interaction indices.

## Main declarations

- `GameTheory.Coalition.unanimityGame`, `GameTheory.Coalition.harsanyiDividend`,
  `GameTheory.Coalition.sum_harsanyiDividend_powerset`,
  `GameTheory.Coalition.eq_harsanyiDividend_of_forall_sum_powerset`,
  `GameTheory.Coalition.harsanyiDividend_unanimityGame`,
  `GameTheory.Coalition.harsanyiLinearEquiv`, `GameTheory.Coalition.unanimityBasis`.
- `GameTheory.Coalition.coalitionDeriv`, `GameTheory.Coalition.coalitionDeriv_singleton`,
  `GameTheory.Coalition.coalitionDeriv_empty_right`,
  `GameTheory.Coalition.coalitionDeriv_eq_sum_harsanyiDividend`.
- `GameTheory.Coalition.banzhafInteraction`, `GameTheory.Coalition.banzhafValue`,
  `GameTheory.Coalition.banzhafInteraction_singleton`,
  `GameTheory.Coalition.banzhafInteraction_eq_sum_harsanyiDividend`,
  `GameTheory.Coalition.banzhafValue_eq_sum_harsanyiDividend`,
  `GameTheory.Coalition.banzhafInteraction_unanimityGame`,
  `GameTheory.Coalition.banzhafValue_unanimityGame`.
- `GameTheory.Coalition.shapleyWeight`, `GameTheory.Coalition.shapleyInteraction`,
  `GameTheory.Coalition.shapleyValue`, `GameTheory.Coalition.shapleyInteraction_singleton`,
  `GameTheory.Coalition.shapleyInteraction_eq_sum_harsanyiDividend`,
  `GameTheory.Coalition.shapleyValue_eq_sum_harsanyiDividend`,
  `GameTheory.Coalition.sum_shapleyValue`,
  `GameTheory.Coalition.shapleyValue_eq_zero_of_forall_insert_eq`,
  `GameTheory.Coalition.shapleyValue_comp_equiv`,
  `GameTheory.Coalition.shapleyValue_ne_banzhafValue_fin_three`.

## References

* Justin Singh Kang, Landon Butler, Abhineet Agarwal, Yigit Efe Erginbas, Ramtin Pedarsani, et
  al., *SPEX: Scaling Feature Interaction Explanations for LLMs*, arXiv:2502.13870 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GameTheory.Coalition

private lemma sum_powerset_filter_subset {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    {A B : Finset ι} (hAB : A ⊆ B) (f : Finset ι → M) :
    ∑ T ∈ B.powerset with A ⊆ T, f T = ∑ W ∈ (B \ A).powerset, f (A ∪ W) := by
  symm
  refine Finset.sum_nbij (fun W ↦ A ∪ W) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun W hW ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hAB ((Finset.mem_powerset.mp hW).trans Finset.sdiff_subset)),
      Finset.subset_union_left⟩
  · intro W₁ hW₁ W₂ hW₂ hEq; dsimp only at hEq
    rw [← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right
      (Finset.mem_powerset.mp hW₁)), hEq, Finset.union_sdiff_cancel_left
      (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW₂))]
  · intro T hT
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hT) with ⟨hTB, hAT⟩
    exact ⟨T \ A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hTB) le_rfl)),
      Finset.union_sdiff_of_subset hAT⟩

private lemma sum_powerset_neg_one_pow_card {ι : Type*} [DecidableEq ι] (D : Finset ι) :
    ∑ W ∈ D.powerset, (-1 : ℝ) ^ W.card = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    have hne : insert a D ≠ ∅ := (Finset.insert_nonempty a D).ne_empty
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun W hW hWa ↦ by
        rcases Finset.mem_image.mp hWa with ⟨V, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hW (Finset.mem_insert_self a V))),
      Finset.sum_image fun V₁ hV₁ V₂ hV₂ hEq ↦ by
        have h1 : a ∉ V₁ := fun h ↦ ha (Finset.mem_powerset.mp hV₁ h)
        have h2 : a ∉ V₂ := fun h ↦ ha (Finset.mem_powerset.mp hV₂ h)
        simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun S ↦ S.erase a) hEq]
    have hneg : ∑ V ∈ D.powerset, (-1 : ℝ) ^ (insert a V).card =
        -(∑ V ∈ D.powerset, (-1 : ℝ) ^ V.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun V hV ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hV h)), pow_succ]; ring
    linarith

private lemma sum_powerset_neg_one_pow_sub {ι : Type*} [DecidableEq ι] (D : Finset ι) :
    ∑ W ∈ D.powerset, (-1 : ℝ) ^ (D.card - W.card) = if D = ∅ then 1 else 0 := by
  rw [← sum_powerset_neg_one_pow_card D]
  refine Finset.sum_nbij (fun W ↦ D \ W)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset) ?_ ?_ fun W hW ↦ ?_
  · intro W₁ hW₁ W₂ hW₂ hEq; dsimp only at hEq
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW₁), hEq,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW₂)]
  · exact fun W hW ↦ ⟨D \ W, Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.sdiff_subset),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_coe.mp hW))⟩
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hW)]

private lemma sum_interval_neg_one_pow_sub_left {ι : Type*} [DecidableEq ι]
    {A B : Finset ι} (hAB : A ⊆ B) :
    ∑ T ∈ B.powerset with A ⊆ T, (-1 : ℝ) ^ (T.card - A.card) = if A = B then 1 else 0 := by
  rw [sum_powerset_filter_subset hAB]
  have hc : ∑ W ∈ (B \ A).powerset, (-1 : ℝ) ^ ((A ∪ W).card - A.card) =
      ∑ W ∈ (B \ A).powerset, (-1 : ℝ) ^ W.card :=
    Finset.sum_congr rfl fun W hW ↦ by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW)), Nat.add_sub_cancel_left]
  rw [hc, sum_powerset_neg_one_pow_card]
  by_cases h : A = B
  · subst h; simp
  · have hne : B \ A ≠ ∅ := fun he ↦
      h (Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp he))
    simp [h, hne]

private lemma sum_interval_neg_one_pow_sub_right {ι : Type*} [DecidableEq ι]
    {A B : Finset ι} (hAB : A ⊆ B) :
    ∑ T ∈ B.powerset with A ⊆ T, (-1 : ℝ) ^ (B.card - T.card) = if A = B then 1 else 0 := by
  rw [sum_powerset_filter_subset hAB]
  have hc : ∑ W ∈ (B \ A).powerset, (-1 : ℝ) ^ (B.card - (A ∪ W).card) =
      ∑ W ∈ (B \ A).powerset, (-1 : ℝ) ^ ((B \ A).card - W.card) :=
    Finset.sum_congr rfl fun W hW ↦ by
      have hB : (B \ A).card = B.card - A.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW)), hB, Nat.sub_sub]
  rw [hc, sum_powerset_neg_one_pow_sub]
  by_cases h : A = B
  · subst h; simp
  · have hne : B \ A ≠ ∅ := fun he ↦
      h (Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp he))
    simp [h, hne]

private lemma sum_powerset_card_weight {ι : Type*} (D : Finset ι) (g : ℕ → ℝ) :
    ∑ W ∈ D.powerset, g W.card =
      ∑ j ∈ Finset.range (D.card + 1), (D.card.choose j : ℝ) * g j := by
  have hmaps : ∀ W ∈ D.powerset, W.card ∈ Finset.range (D.card + 1) := fun W hW ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hW)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ∑ W ∈ D.powerset.filter (fun W ↦ W.card = j), g W.card =
      ∑ _W ∈ D.powersetCard j, g j := by
    rw [Finset.powersetCard_eq_filter]
    exact Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2]
  rw [hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma hockey_stick_choose (k r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (k + j).choose k = (k + r + 1).choose (k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (r + 1) = k + r + 1 := by omega
    rw [h1]
    exact (add_comm _ _).trans (Nat.choose_succ_succ (k + r + 1) k).symm

private lemma factorial_beta_sum (k r : ℕ) :
    (k + 1) * ∑ j ∈ Finset.range (r + 1), r.choose j * (k + j).factorial * (r - j).factorial =
      (k + r + 1).factorial := by
  have hterm : ∀ j ∈ Finset.range (r + 1),
      r.choose j * (k + j).factorial * (r - j).factorial =
        r.factorial * k.factorial * (k + j).choose k := fun j hj ↦ by
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkj : (k + j).choose k * k.factorial * j.factorial = (k + j).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    calc
      r.choose j * (k + j).factorial * (r - j).factorial
          = (r.choose j * j.factorial * (r - j).factorial) * k.factorial * (k + j).choose k := by
            rw [← hkj]; ring
      _ = r.factorial * k.factorial * (k + j).choose k := by
            rw [Nat.choose_mul_factorial_mul_factorial hjr]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hockey_stick_choose]
  have hsub : k + r + 1 - (k + 1) = r := by omega
  have hkr : (k + r + 1).choose (k + 1) * (k + 1).factorial * r.factorial =
      (k + r + 1).factorial := by
    simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ k + r + 1)
  calc
    (k + 1) * (r.factorial * k.factorial * (k + r + 1).choose (k + 1))
        = (k + r + 1).choose (k + 1) * (k + 1).factorial * r.factorial := by
          rw [Nat.factorial_succ]; ring
    _ = (k + r + 1).factorial := hkr

private lemma sum_fubini_rel {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] (w : α → β → ℝ) (f : β → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B with P a b, w a b * f b) =
      ∑ b ∈ B, (∑ a ∈ A with P a b, w a b) * f b := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

/-! ### 1. Unanimity games and Harsanyi dividends (Möbius transform) -/

section UnanimityAndDividends

variable {ι : Type*}

/-- The unanimity cooperative game `u_T` for coalition `T : Finset ι`, assigning worth `1` to
coalitions `S` containing `T` and `0` otherwise. -/
def unanimityGame [DecidableEq ι] (T S : Finset ι) : ℝ := if T ⊆ S then 1 else 0

theorem unanimityGame_def [DecidableEq ι] (T : Finset ι) :
    unanimityGame T = fun S ↦ if T ⊆ S then 1 else 0 := rfl

@[simp, grind =]
theorem unanimityGame_apply [DecidableEq ι] (T S : Finset ι) :
    unanimityGame T S = if T ⊆ S then 1 else 0 := rfl

/-- The Harsanyi dividend (subset-lattice Möbius transform) of a cooperative game
`v : Finset ι → ℝ` at coalition `S : Finset ι`. -/
def harsanyiDividend (v : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * v T

theorem harsanyiDividend_def (v : Finset ι → ℝ) (S : Finset ι) :
    harsanyiDividend v S = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * v T := rfl

@[simp, grind =]
theorem harsanyiDividend_zero (S : Finset ι) : harsanyiDividend (0 : Finset ι → ℝ) S = 0 := by
  simp [harsanyiDividend_def]

theorem harsanyiDividend_add (v w : Finset ι → ℝ) (S : Finset ι) :
    harsanyiDividend (v + w) S = harsanyiDividend v S + harsanyiDividend w S := by
  simp only [harsanyiDividend_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem harsanyiDividend_sub (v w : Finset ι → ℝ) (S : Finset ι) :
    harsanyiDividend (v - w) S = harsanyiDividend v S - harsanyiDividend w S := by
  simp only [harsanyiDividend_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem harsanyiDividend_smul (c : ℝ) (v : Finset ι → ℝ) (S : Finset ι) :
    harsanyiDividend (c • v) S = c * harsanyiDividend v S := by
  rw [harsanyiDividend_def, harsanyiDividend_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem harsanyiDividend_neg (v : Finset ι → ℝ) (S : Finset ι) :
    harsanyiDividend (-v) S = -harsanyiDividend v S := by
  simpa only [neg_one_smul, neg_one_mul] using harsanyiDividend_smul (-1) v S

/-- At the empty coalition `∅`, `harsanyiDividend v ∅ = v ∅`. -/
@[simp, grind =]
theorem harsanyiDividend_empty (v : Finset ι → ℝ) : harsanyiDividend v ∅ = v ∅ := by
  simp [harsanyiDividend_def]

/-- At a singleton coalition `{i}`, `harsanyiDividend v {i} = v {i} - v ∅`. -/
theorem harsanyiDividend_singleton (v : Finset ι → ℝ) (i : ι) :
    harsanyiDividend v {i} = v {i} - v ∅ := by
  classical
  have hp : ({i} : Finset ι).powerset = insert {i} {∅} := by
    ext T; simp [Finset.subset_singleton_iff, or_comm]
  rw [harsanyiDividend_def, hp,
    Finset.sum_insert (by simp : ({i} : Finset ι) ∉ ({∅} : Finset (Finset ι))),
    Finset.sum_singleton]
  simp only [Finset.card_singleton, Finset.card_empty, Nat.sub_self, Nat.sub_zero, pow_zero,
    pow_one]; ring

private lemma sum_powerset_swap {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (k : Finset ι → Finset ι → ℝ) (f : Finset ι → ℝ) :
    (∑ T ∈ S.powerset, ∑ U ∈ T.powerset, k T U * f U) =
      ∑ U ∈ S.powerset, (∑ T ∈ S.powerset with U ⊆ T, k T U) * f U := by
  have h1 : (∑ T ∈ S.powerset, ∑ U ∈ T.powerset, k T U * f U) =
      ∑ T ∈ S.powerset, ∑ U ∈ S.powerset with U ⊆ T, k T U * f U :=
    Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr (by
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
  rw [h1, sum_fubini_rel S.powerset S.powerset (fun T U ↦ U ⊆ T) k f]

/-- Subset-lattice Möbius inversion for Harsanyi dividends: summing `harsanyiDividend v T` over
all subsets `T ⊆ S` recovers `v S`. -/
theorem sum_harsanyiDividend_powerset (v : Finset ι → ℝ) (S : Finset ι) :
    ∑ T ∈ S.powerset, harsanyiDividend v T = v S := by
  classical
  simp only [harsanyiDividend_def]
  rw [sum_powerset_swap S (fun T U ↦ (-1 : ℝ) ^ (T.card - U.card)) v]
  have hd : ∑ U ∈ S.powerset, (∑ T ∈ S.powerset with U ⊆ T, (-1 : ℝ) ^ (T.card - U.card)) * v U =
      ∑ U ∈ S.powerset, if U = S then v U else 0 :=
    Finset.sum_congr rfl fun U hU ↦ by
      rw [sum_interval_neg_one_pow_sub_left (Finset.mem_powerset.mp hU)]; split_ifs <;> ring
  rw [hd, Finset.sum_ite_eq']; simp

/-- Uniqueness of Harsanyi dividends: if `∑ T ∈ S.powerset, c T = v S` for every coalition `S`,
then `c S = harsanyiDividend v S`. -/
theorem eq_harsanyiDividend_of_forall_sum_powerset {v c : Finset ι → ℝ}
    (h : ∀ S, ∑ T ∈ S.powerset, c T = v S) (S : Finset ι) :
    c S = harsanyiDividend v S := by
  classical
  symm; rw [harsanyiDividend_def]; simp_rw [← h, Finset.mul_sum]
  rw [sum_powerset_swap S (fun T U ↦ (-1 : ℝ) ^ (S.card - T.card)) c]
  have hd : ∑ U ∈ S.powerset, (∑ T ∈ S.powerset with U ⊆ T, (-1 : ℝ) ^ (S.card - T.card)) * c U =
      ∑ U ∈ S.powerset, if U = S then c U else 0 :=
    Finset.sum_congr rfl fun U hU ↦ by
      rw [sum_interval_neg_one_pow_sub_right (Finset.mem_powerset.mp hU)]; split_ifs <;> ring
  rw [hd, Finset.sum_ite_eq']; simp

/-- The Harsanyi dividend of a unanimity game `unanimityGame T` is the Kronecker delta at `T`. -/
theorem harsanyiDividend_unanimityGame [DecidableEq ι] (T S : Finset ι) :
    harsanyiDividend (unanimityGame T) S = if S = T then 1 else 0 := by
  symm
  refine eq_harsanyiDividend_of_forall_sum_powerset (c := fun U ↦ if U = T then (1 : ℝ) else 0)
    (fun R ↦ ?_) S
  rw [Finset.sum_ite_eq']; simp [Finset.mem_powerset]

/-- Equivariance of `harsanyiDividend` under an equivalence `σ : κ ≃ ι` of player types. -/
theorem harsanyiDividend_comp_equiv {κ : Type*} (σ : κ ≃ ι) (v : Finset ι → ℝ) (S : Finset κ) :
    harsanyiDividend (fun T ↦ v (T.map σ.toEmbedding)) S =
      harsanyiDividend v (S.map σ.toEmbedding) := by
  symm
  refine eq_harsanyiDividend_of_forall_sum_powerset
    (c := fun U ↦ harsanyiDividend v (U.map σ.toEmbedding)) (fun R ↦ ?_) S
  have hbij : ∑ T ∈ R.powerset, harsanyiDividend v (T.map σ.toEmbedding) =
      ∑ W ∈ (R.map σ.toEmbedding).powerset, harsanyiDividend v W := by
    refine Finset.sum_nbij (Equiv.finsetCongr σ) ?_ (Equiv.finsetCongr σ).injective.injOn ?_
      fun _ _ ↦ rfl
    · exact fun T hT ↦
        Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
    · intro W hW
      refine ⟨(Equiv.finsetCongr σ).symm W, ?_, (Equiv.finsetCongr σ).apply_symm_apply W⟩
      rw [Finset.mem_coe, Finset.mem_powerset, ← (Equiv.finsetCongr σ).left_inv R]
      exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hW)
  rw [hbij, sum_harsanyiDividend_powerset]

/-- Bundled `ℝ`-linear equivalence sending each cooperative game `v : Finset ι → ℝ` to its
Harsanyi dividend function `harsanyiDividend v`, with inverse given by subset summation. -/
def harsanyiLinearEquiv (ι : Type*) : (Finset ι → ℝ) ≃ₗ[ℝ] (Finset ι → ℝ) where
  toFun := harsanyiDividend
  map_add' v w := by ext S; exact harsanyiDividend_add v w S
  map_smul' c v := by ext S; exact harsanyiDividend_smul c v S
  invFun c S := ∑ T ∈ S.powerset, c T
  left_inv v := by ext S; exact sum_harsanyiDividend_powerset v S
  right_inv c := by ext S; exact (eq_harsanyiDividend_of_forall_sum_powerset (fun _ ↦ rfl) S).symm

@[simp, grind =]
theorem harsanyiLinearEquiv_apply (v : Finset ι → ℝ) (S : Finset ι) :
    harsanyiLinearEquiv ι v S = harsanyiDividend v S := rfl

@[simp, grind =]
theorem harsanyiLinearEquiv_symm_apply (c : Finset ι → ℝ) (S : Finset ι) :
    (harsanyiLinearEquiv ι).symm c S = ∑ T ∈ S.powerset, c T := rfl

/-- On a finite player type `ι`, the unanimity games form an `ℝ`-basis of `Finset ι → ℝ` whose
coordinate map is `harsanyiDividend`. -/
noncomputable def unanimityBasis (ι : Type*) [Fintype ι] :
    Module.Basis (Finset ι) ℝ (Finset ι → ℝ) :=
  Module.Basis.ofRepr
    ((harsanyiLinearEquiv ι).trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset ι)).symm)

/-- Coordinates in `unanimityBasis` equal Harsanyi dividends. -/
@[simp, grind =]
theorem unanimityBasis_repr_apply [Fintype ι] (v : Finset ι → ℝ) (T : Finset ι) :
    (unanimityBasis ι).repr v T = harsanyiDividend v T := by simp [unanimityBasis]

/-- The `T`-th basis vector of `unanimityBasis` is `unanimityGame T`. -/
@[simp, grind =]
theorem unanimityBasis_apply [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    unanimityBasis ι T = unanimityGame T := by
  apply (unanimityBasis ι).repr.injective; ext S
  rw [Module.Basis.repr_self, unanimityBasis_repr_apply, harsanyiDividend_unanimityGame,
    Finsupp.single_apply]

end UnanimityAndDividends

/-! ### 2. Higher-order coalition discrete derivatives -/

section CoalitionDeriv

variable {ι : Type*} [DecidableEq ι]

/-- Higher-order discrete derivative `Δ_S v (U)` of a cooperative game `v : Finset ι → ℝ` with
respect to coalition `S` at base coalition `U`. -/
def coalitionDeriv (v : Finset ι → ℝ) (S U : Finset ι) : ℝ :=
  ∑ W ∈ S.powerset, (-1 : ℝ) ^ (S.card - W.card) * v (U ∪ W)

theorem coalitionDeriv_def (v : Finset ι → ℝ) (S U : Finset ι) :
    coalitionDeriv v S U = ∑ W ∈ S.powerset, (-1 : ℝ) ^ (S.card - W.card) * v (U ∪ W) := rfl

@[simp, grind =]
theorem coalitionDeriv_zero (S U : Finset ι) : coalitionDeriv (0 : Finset ι → ℝ) S U = 0 := by
  simp [coalitionDeriv_def]

theorem coalitionDeriv_add (v w : Finset ι → ℝ) (S U : Finset ι) :
    coalitionDeriv (v + w) S U = coalitionDeriv v S U + coalitionDeriv w S U := by
  simp only [coalitionDeriv_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem coalitionDeriv_sub (v w : Finset ι → ℝ) (S U : Finset ι) :
    coalitionDeriv (v - w) S U = coalitionDeriv v S U - coalitionDeriv w S U := by
  simp only [coalitionDeriv_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem coalitionDeriv_smul (c : ℝ) (v : Finset ι → ℝ) (S U : Finset ι) :
    coalitionDeriv (c • v) S U = c * coalitionDeriv v S U := by
  rw [coalitionDeriv_def, coalitionDeriv_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun W _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem coalitionDeriv_neg (v : Finset ι → ℝ) (S U : Finset ι) :
    coalitionDeriv (-v) S U = -coalitionDeriv v S U := by
  simpa only [neg_one_smul, neg_one_mul] using coalitionDeriv_smul (-1) v S U

/-- At `S = ∅`, `coalitionDeriv v ∅ U = v U`. -/
@[simp, grind =]
theorem coalitionDeriv_empty (v : Finset ι → ℝ) (U : Finset ι) : coalitionDeriv v ∅ U = v U := by
  simp [coalitionDeriv_def]

/-- First-order marginal contribution identity: `coalitionDeriv v {i} U = v (insert i U) - v U`. -/
theorem coalitionDeriv_singleton (v : Finset ι → ℝ) (i : ι) (U : Finset ι) :
    coalitionDeriv v {i} U = v (insert i U) - v U := by
  have hp : ({i} : Finset ι).powerset = insert {i} {∅} := by
    ext W; simp [Finset.subset_singleton_iff, or_comm]
  rw [coalitionDeriv_def, hp,
    Finset.sum_insert (by simp : ({i} : Finset ι) ∉ ({∅} : Finset (Finset ι))),
    Finset.sum_singleton]
  simp only [Finset.card_singleton, Finset.card_empty, Nat.sub_self, Nat.sub_zero, pow_zero,
    pow_one, Finset.union_singleton, Finset.union_empty]; ring

/-- At base coalition `U = ∅`, `coalitionDeriv v S ∅ = harsanyiDividend v S`. -/
@[simp, grind =]
theorem coalitionDeriv_empty_right (v : Finset ι → ℝ) (S : Finset ι) :
    coalitionDeriv v S ∅ = harsanyiDividend v S := by
  simp [coalitionDeriv_def, harsanyiDividend_def]

/-- Harsanyi dividend expansion of the higher-order coalition derivative: when `Disjoint U S`,
`coalitionDeriv v S U` equals the sum of `harsanyiDividend v T` over all `T` with
`S ⊆ T ⊆ U ∪ S`. -/
theorem coalitionDeriv_eq_sum_harsanyiDividend (v : Finset ι → ℝ) {S U : Finset ι}
    (hUS : Disjoint U S) :
    coalitionDeriv v S U = ∑ T ∈ (U ∪ S).powerset with S ⊆ T, harsanyiDividend v T := by
  rw [coalitionDeriv_def]; simp_rw [← sum_harsanyiDividend_powerset v, Finset.mul_sum]
  have h1 : (∑ W ∈ S.powerset, ∑ T ∈ (U ∪ W).powerset,
      (-1 : ℝ) ^ (S.card - W.card) * harsanyiDividend v T) =
      ∑ W ∈ S.powerset, ∑ T ∈ (U ∪ S).powerset with T \ U ⊆ W,
        (-1 : ℝ) ^ (S.card - W.card) * harsanyiDividend v T :=
    Finset.sum_congr rfl fun W hW ↦ Finset.sum_congr (by
      ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTUW ↦ ⟨hTUW.trans (Finset.union_subset_union_right (Finset.mem_powerset.mp hW)),
        fun x hx ↦ (Finset.mem_union.mp (hTUW (Finset.mem_sdiff.mp hx).1)).resolve_left
          (Finset.mem_sdiff.mp hx).2⟩,
        fun ⟨_, hTd⟩ x hxT ↦ by
          by_cases hxU : x ∈ U
          · exact Finset.mem_union_left W hxU
          · exact Finset.mem_union_right U (hTd (Finset.mem_sdiff.mpr ⟨hxT, hxU⟩))⟩)
      fun _ _ ↦ rfl
  rw [h1, sum_fubini_rel S.powerset (U ∪ S).powerset (fun W T ↦ T \ U ⊆ W)
    (fun W _ ↦ (-1 : ℝ) ^ (S.card - W.card)) (harsanyiDividend v),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTU : T \ U ⊆ S := fun x hx ↦
    (Finset.mem_union.mp (Finset.mem_powerset.mp hT (Finset.mem_sdiff.mp hx).1)).resolve_left
      (Finset.mem_sdiff.mp hx).2
  rw [sum_interval_neg_one_pow_sub_right hTU]
  have hiff : T \ U = S ↔ S ⊆ T :=
    ⟨fun hEq ↦ hEq ▸ Finset.sdiff_subset, fun hST ↦ Finset.Subset.antisymm hTU fun x hxS ↦
      Finset.mem_sdiff.mpr ⟨hST hxS, Finset.disjoint_right.mp hUS hxS⟩⟩
  by_cases hST : S ⊆ T
  · simp [hiff.mpr hST, hST]
  · simp [mt hiff.mp hST, hST]

end CoalitionDeriv

private lemma sum_powerset_sdiff_coalitionDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (S : Finset ι) (g : Finset ι → ℝ) :
    ∑ U ∈ (Finset.univ \ S).powerset, g U * coalitionDeriv v S U =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·),
        (∑ U ∈ (Finset.univ \ S).powerset with T \ S ⊆ U, g U) * harsanyiDividend v T := by
  have h1 : ∑ U ∈ (Finset.univ \ S).powerset, g U * coalitionDeriv v S U =
      ∑ U ∈ (Finset.univ \ S).powerset,
        ∑ T ∈ Finset.univ.filter (S ⊆ ·) with T \ S ⊆ U, g U * harsanyiDividend v T :=
    Finset.sum_congr rfl fun U hU ↦ by
      have hUS : U ⊆ Finset.univ \ S := Finset.mem_powerset.mp hU
      have hdisj : Disjoint U S :=
        Finset.disjoint_left.mpr fun x hxU hxS ↦ (Finset.mem_sdiff.mp (hUS hxU)).2 hxS
      rw [coalitionDeriv_eq_sum_harsanyiDividend v hdisj, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hTUS, hST⟩ ↦ ⟨hST, fun x hx ↦
        (Finset.mem_union.mp (hTUS (Finset.mem_sdiff.mp hx).1)).resolve_right
          (Finset.mem_sdiff.mp hx).2⟩,
        fun ⟨hST, hTd⟩ ↦ ⟨fun x hxT ↦ by
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_right U hxS
          · exact Finset.mem_union_left S (hTd (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩)), hST⟩⟩
  rw [h1, sum_fubini_rel (Finset.univ \ S).powerset (Finset.univ.filter (S ⊆ ·))
    (fun U T ↦ T \ S ⊆ U) (fun U _ ↦ g U) (harsanyiDividend v)]

/-! ### 3. Banzhaf value and Banzhaf interaction index -/

section Banzhaf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Banzhaf interaction index `I_{\mathrm{B}}(v, S)` (Roubens 1996, Grabisch-Roubens 2000),
averaging `coalitionDeriv v S U` uniformly over all coalitions `U ⊆ Finset.univ \ S`. -/
noncomputable def banzhafInteraction (v : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ((2 : ℝ) ^ (Fintype.card ι - S.card))⁻¹ *
    ∑ U ∈ (Finset.univ \ S).powerset, coalitionDeriv v S U

theorem banzhafInteraction_def (v : Finset ι → ℝ) (S : Finset ι) :
    banzhafInteraction v S = ((2 : ℝ) ^ (Fintype.card ι - S.card))⁻¹ *
      ∑ U ∈ (Finset.univ \ S).powerset, coalitionDeriv v S U := rfl

@[simp, grind =]
theorem banzhafInteraction_zero (S : Finset ι) :
    banzhafInteraction (0 : Finset ι → ℝ) S = 0 := by simp [banzhafInteraction_def]

theorem banzhafInteraction_add (v w : Finset ι → ℝ) (S : Finset ι) :
    banzhafInteraction (v + w) S = banzhafInteraction v S + banzhafInteraction w S := by
  simp only [banzhafInteraction_def, coalitionDeriv_add, Finset.sum_add_distrib, mul_add]

theorem banzhafInteraction_sub (v w : Finset ι → ℝ) (S : Finset ι) :
    banzhafInteraction (v - w) S = banzhafInteraction v S - banzhafInteraction w S := by
  simp only [banzhafInteraction_def, coalitionDeriv_sub, Finset.sum_sub_distrib, mul_sub]

theorem banzhafInteraction_smul (c : ℝ) (v : Finset ι → ℝ) (S : Finset ι) :
    banzhafInteraction (c • v) S = c * banzhafInteraction v S := by
  simp only [banzhafInteraction_def, coalitionDeriv_smul, ← Finset.mul_sum]; ring

@[simp]
theorem banzhafInteraction_neg (v : Finset ι → ℝ) (S : Finset ι) :
    banzhafInteraction (-v) S = -banzhafInteraction v S := by
  simpa only [neg_one_smul, neg_one_mul] using banzhafInteraction_smul (-1) v S

/-- The Banzhaf value (Banzhaf 1965) of player `i` in a cooperative game `v : Finset ι → ℝ`,
averaging `v (insert i U) - v U` uniformly over all coalitions `U ⊆ Finset.univ.erase i`. -/
noncomputable def banzhafValue (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ((2 : ℝ) ^ (Fintype.card ι - 1))⁻¹ *
    ∑ U ∈ (Finset.univ.erase i).powerset, (v (insert i U) - v U)

theorem banzhafValue_def (v : Finset ι → ℝ) (i : ι) :
    banzhafValue v i = ((2 : ℝ) ^ (Fintype.card ι - 1))⁻¹ *
      ∑ U ∈ (Finset.univ.erase i).powerset, (v (insert i U) - v U) := rfl

@[simp, grind =]
theorem banzhafValue_zero (i : ι) : banzhafValue (0 : Finset ι → ℝ) i = 0 := by
  simp [banzhafValue_def]

/-- At a singleton `{i}`, `banzhafInteraction v {i}` coincides with `banzhafValue v i`. -/
theorem banzhafInteraction_singleton (v : Finset ι → ℝ) (i : ι) :
    banzhafInteraction v {i} = banzhafValue v i := by
  rw [banzhafInteraction_def, banzhafValue_def, Finset.card_singleton,
    Finset.sdiff_singleton_eq_erase]
  congr 1; exact Finset.sum_congr rfl fun U _ ↦ coalitionDeriv_singleton v i U

theorem banzhafValue_add (v w : Finset ι → ℝ) (i : ι) :
    banzhafValue (v + w) i = banzhafValue v i + banzhafValue w i := by
  simp only [← banzhafInteraction_singleton, banzhafInteraction_add]

theorem banzhafValue_sub (v w : Finset ι → ℝ) (i : ι) :
    banzhafValue (v - w) i = banzhafValue v i - banzhafValue w i := by
  simp only [← banzhafInteraction_singleton, banzhafInteraction_sub]

theorem banzhafValue_smul (c : ℝ) (v : Finset ι → ℝ) (i : ι) :
    banzhafValue (c • v) i = c * banzhafValue v i := by
  simp only [← banzhafInteraction_singleton, banzhafInteraction_smul]

@[simp]
theorem banzhafValue_neg (v : Finset ι → ℝ) (i : ι) :
    banzhafValue (-v) i = -banzhafValue v i := by
  simp only [← banzhafInteraction_singleton, banzhafInteraction_neg]

/-- Grabisch-Roubens Banzhaf-Möbius representation: `banzhafInteraction v S` equals
`∑ T ∈ Finset.univ.filter (S ⊆ ·), (2 ^ S.card / 2 ^ T.card) * harsanyiDividend v T`. -/
theorem banzhafInteraction_eq_sum_harsanyiDividend (v : Finset ι → ℝ) (S : Finset ι) :
    banzhafInteraction v S =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·),
        ((2 : ℝ) ^ S.card / (2 : ℝ) ^ T.card) * harsanyiDividend v T := by
  rw [banzhafInteraction_def]
  have h1 : ∑ U ∈ (Finset.univ \ S).powerset, coalitionDeriv v S U =
      ∑ U ∈ (Finset.univ \ S).powerset, (1 : ℝ) * coalitionDeriv v S U :=
    Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
  rw [h1, sum_powerset_sdiff_coalitionDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
  rw [sum_powerset_filter_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ T) le_rfl)]
  have hsdiff : (Finset.univ \ S) \ (T \ S) = Finset.univ \ T := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hxS, hxTS⟩ hxT ↦ hxTS ⟨hxT, hxS⟩,
      fun hxT ↦ ⟨fun hxS ↦ hxT (hST hxS), fun ⟨hxT', _⟩ ↦ hxT hxT'⟩⟩
  have hcompl : (Finset.univ \ T).card = Fintype.card ι - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hsdiff, Finset.sum_const, Finset.card_powerset, hcompl, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have hpowS : (2 : ℝ) ^ (Fintype.card ι - S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpowT : (2 : ℝ) ^ T.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfrac : ((2 : ℝ) ^ (Fintype.card ι - S.card))⁻¹ * (2 : ℝ) ^ (Fintype.card ι - T.card) =
      (2 : ℝ) ^ S.card / (2 : ℝ) ^ T.card := by
    rw [inv_mul_eq_div, div_eq_div_iff hpowS hpowT, ← pow_add, ← pow_add,
      Nat.sub_add_cancel (Finset.card_le_univ T), Nat.add_sub_of_le (Finset.card_le_univ S)]
  rw [← mul_assoc, hfrac]

/-- Harsanyi dividend expansion of the Banzhaf value: `banzhafValue v i` equals
`∑ T ∈ Finset.univ.filter (i ∈ ·), (2 ^ (T.card - 1))⁻¹ * harsanyiDividend v T`. -/
theorem banzhafValue_eq_sum_harsanyiDividend (v : Finset ι → ℝ) (i : ι) :
    banzhafValue v i =
      ∑ T ∈ Finset.univ.filter (i ∈ ·),
        ((2 : ℝ) ^ (T.card - 1))⁻¹ * harsanyiDividend v T := by
  rw [← banzhafInteraction_singleton, banzhafInteraction_eq_sum_harsanyiDividend]
  have hfilt : Finset.univ.filter (fun T : Finset ι ↦ ({i} : Finset ι) ⊆ T) =
      Finset.univ.filter (i ∈ ·) := by ext T; simp [Finset.singleton_subset_iff]
  rw [hfilt, Finset.card_singleton, pow_one]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hcard : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, (Finset.mem_filter.mp hT).2⟩
  have hsplit : (2 : ℝ) ^ T.card = (2 : ℝ) ^ (T.card - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ]
  have hpow : (2 : ℝ) ^ (T.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfrac : (2 : ℝ) / ((2 : ℝ) ^ (T.card - 1) * 2) = ((2 : ℝ) ^ (T.card - 1))⁻¹ := by
    rw [div_eq_iff (mul_ne_zero hpow (by norm_num)), ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  rw [hsplit, hfrac]

/-- Closed-form Banzhaf interaction index of a unanimity game `unanimityGame T`. -/
theorem banzhafInteraction_unanimityGame (T S : Finset ι) :
    banzhafInteraction (unanimityGame T) S =
      if S ⊆ T then (2 : ℝ) ^ S.card / (2 : ℝ) ^ T.card else 0 := by
  rw [banzhafInteraction_eq_sum_harsanyiDividend]; simp_rw [harsanyiDividend_unanimityGame]
  rw [Finset.sum_congr rfl (fun U _ ↦ by split_ifs <;> ring :
    ∀ U ∈ Finset.univ.filter (S ⊆ ·), ((2 : ℝ) ^ S.card / (2 : ℝ) ^ U.card) *
      (if U = T then 1 else 0) = if U = T then (2 : ℝ) ^ S.card / (2 : ℝ) ^ U.card else 0),
    Finset.sum_ite_eq']; simp

/-- Closed-form Banzhaf value of a unanimity game `unanimityGame T`. -/
theorem banzhafValue_unanimityGame (T : Finset ι) (i : ι) :
    banzhafValue (unanimityGame T) i =
      if i ∈ T then ((2 : ℝ) ^ (T.card - 1))⁻¹ else 0 := by
  rw [banzhafValue_eq_sum_harsanyiDividend]; simp_rw [harsanyiDividend_unanimityGame]
  rw [Finset.sum_congr rfl (fun U _ ↦ by split_ifs <;> ring :
    ∀ U ∈ Finset.univ.filter (i ∈ ·), ((2 : ℝ) ^ (U.card - 1))⁻¹ * (if U = T then 1 else 0) =
      if U = T then ((2 : ℝ) ^ (U.card - 1))⁻¹ else 0), Finset.sum_ite_eq']; simp

end Banzhaf

/-! ### 4. Shapley value and Shapley interaction index -/

section Shapley

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Combinatorial Shapley marginal weight `s! * (n - s - 1)! / n!` for a coalition of size `s`
among `n` players. -/
noncomputable def shapleyWeight (n s : ℕ) : ℝ :=
  ((Nat.factorial s * Nat.factorial (n - s - 1) : ℕ) : ℝ) / (Nat.factorial n : ℝ)

theorem shapleyWeight_def (n s : ℕ) : shapleyWeight n s =
    ((Nat.factorial s * Nat.factorial (n - s - 1) : ℕ) : ℝ) / (Nat.factorial n : ℝ) := rfl

theorem shapleyWeight_nonneg (n s : ℕ) : 0 ≤ shapleyWeight n s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The Shapley interaction index `I_{\mathrm{Sh}}(v, S)` (Grabisch 1997, Grabisch-Roubens 2000),
weighting `coalitionDeriv v S U` by `|U|! * (|ι| - |S| - |U|)! / (|ι| - |S| + 1)!` over all
coalitions `U ⊆ Finset.univ \ S`. -/
noncomputable def shapleyInteraction (v : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ U ∈ (Finset.univ \ S).powerset,
    (((Nat.factorial U.card * Nat.factorial (Fintype.card ι - S.card - U.card) : ℕ) : ℝ) /
      (Nat.factorial (Fintype.card ι - S.card + 1) : ℝ)) * coalitionDeriv v S U

theorem shapleyInteraction_def (v : Finset ι → ℝ) (S : Finset ι) :
    shapleyInteraction v S = ∑ U ∈ (Finset.univ \ S).powerset,
      (((Nat.factorial U.card * Nat.factorial (Fintype.card ι - S.card - U.card) : ℕ) : ℝ) /
        (Nat.factorial (Fintype.card ι - S.card + 1) : ℝ)) * coalitionDeriv v S U := rfl

@[simp, grind =]
theorem shapleyInteraction_zero (S : Finset ι) :
    shapleyInteraction (0 : Finset ι → ℝ) S = 0 := by simp [shapleyInteraction_def]

theorem shapleyInteraction_add (v w : Finset ι → ℝ) (S : Finset ι) :
    shapleyInteraction (v + w) S = shapleyInteraction v S + shapleyInteraction w S := by
  simp only [shapleyInteraction_def, coalitionDeriv_add, mul_add, Finset.sum_add_distrib]

theorem shapleyInteraction_sub (v w : Finset ι → ℝ) (S : Finset ι) :
    shapleyInteraction (v - w) S = shapleyInteraction v S - shapleyInteraction w S := by
  simp only [shapleyInteraction_def, coalitionDeriv_sub, mul_sub, Finset.sum_sub_distrib]

theorem shapleyInteraction_smul (c : ℝ) (v : Finset ι → ℝ) (S : Finset ι) :
    shapleyInteraction (c • v) S = c * shapleyInteraction v S := by
  rw [shapleyInteraction_def, shapleyInteraction_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ ↦ by rw [coalitionDeriv_smul]; ring

@[simp]
theorem shapleyInteraction_neg (v : Finset ι → ℝ) (S : Finset ι) :
    shapleyInteraction (-v) S = -shapleyInteraction v S := by
  simpa only [neg_one_smul, neg_one_mul] using shapleyInteraction_smul (-1) v S

/-- The Shapley value (Shapley 1953) of player `i` in a cooperative game `v : Finset ι → ℝ`,
weighting marginal contributions `v (insert i U) - v U` by `shapleyWeight (Fintype.card ι) U.card`
over all coalitions `U ⊆ Finset.univ.erase i`. -/
noncomputable def shapleyValue (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ U ∈ (Finset.univ.erase i).powerset,
    shapleyWeight (Fintype.card ι) U.card * (v (insert i U) - v U)

theorem shapleyValue_def (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i = ∑ U ∈ (Finset.univ.erase i).powerset,
      shapleyWeight (Fintype.card ι) U.card * (v (insert i U) - v U) := rfl

@[simp, grind =]
theorem shapleyValue_zero (i : ι) : shapleyValue (0 : Finset ι → ℝ) i = 0 := by
  simp [shapleyValue_def]

/-- At a singleton `{i}`, `shapleyInteraction v {i}` coincides with `shapleyValue v i`. -/
theorem shapleyInteraction_singleton (v : Finset ι → ℝ) (i : ι) :
    shapleyInteraction v {i} = shapleyValue v i := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [shapleyInteraction_def, shapleyValue_def, Finset.card_singleton,
    Finset.sdiff_singleton_eq_erase]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [coalitionDeriv_singleton, shapleyWeight_def, Nat.sub_add_cancel hpos,
    Nat.sub_right_comm (Fintype.card ι) 1 U.card]

theorem shapleyValue_add (v w : Finset ι → ℝ) (i : ι) :
    shapleyValue (v + w) i = shapleyValue v i + shapleyValue w i := by
  simp only [← shapleyInteraction_singleton, shapleyInteraction_add]

theorem shapleyValue_sub (v w : Finset ι → ℝ) (i : ι) :
    shapleyValue (v - w) i = shapleyValue v i - shapleyValue w i := by
  simp only [← shapleyInteraction_singleton, shapleyInteraction_sub]

theorem shapleyValue_smul (c : ℝ) (v : Finset ι → ℝ) (i : ι) :
    shapleyValue (c • v) i = c * shapleyValue v i := by
  simp only [← shapleyInteraction_singleton, shapleyInteraction_smul]

@[simp]
theorem shapleyValue_neg (v : Finset ι → ℝ) (i : ι) :
    shapleyValue (-v) i = -shapleyValue v i := by
  simp only [← shapleyInteraction_singleton, shapleyInteraction_neg]

/-- Grabisch-Roubens Shapley-Möbius representation: `shapleyInteraction v S` equals
`∑ T ∈ Finset.univ.filter (S ⊆ ·), harsanyiDividend v T / (T.card - S.card + 1)`. -/
theorem shapleyInteraction_eq_sum_harsanyiDividend (v : Finset ι → ℝ) (S : Finset ι) :
    shapleyInteraction v S =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·),
        harsanyiDividend v T / ((T.card - S.card + 1 : ℕ) : ℝ) := by
  rw [shapleyInteraction_def]
  set m : ℕ := Fintype.card ι - S.card
  let w : ℕ → ℝ := fun u ↦
    ((Nat.factorial u * Nat.factorial (m - u) : ℕ) : ℝ) / (Nat.factorial (m + 1) : ℝ)
  change ∑ U ∈ (Finset.univ \ S).powerset, w U.card * coalitionDeriv v S U = _
  rw [sum_powerset_sdiff_coalitionDeriv v S (fun U ↦ w U.card)]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
  have hTS_sub : T \ S ⊆ Finset.univ \ S := Finset.sdiff_subset_sdiff (Finset.subset_univ T) le_rfl
  rw [sum_powerset_filter_subset hTS_sub]
  set A : Finset ι := T \ S; set D : Finset ι := (Finset.univ \ S) \ A
  set k : ℕ := A.card; set r : ℕ := D.card
  have hk_eq : k = T.card - S.card := by
    dsimp only [k, A]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST]
  have hm_card : (Finset.univ \ S).card = m := by
    dsimp only [m]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hkm : k ≤ m := hm_card ▸ Finset.card_le_card hTS_sub
  have hr_eq : r = m - k := by
    dsimp only [r, D, k]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS_sub, hm_card]
  have hWcard : ∑ W ∈ D.powerset, w (A ∪ W).card = ∑ W ∈ D.powerset, w (k + W.card) :=
    Finset.sum_congr rfl fun W hW ↦ by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW))]
  rw [hWcard, sum_powerset_card_weight D (fun j ↦ w (k + j))]
  have hw_eval : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * w (k + j) =
      ((∑ j ∈ Finset.range (r + 1),
          r.choose j * (k + j).factorial * (r - j).factorial : ℕ) : ℝ) /
        ((k + r + 1).factorial : ℝ) := by
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : m - (k + j) = r - j := by omega
    have hm1 : m + 1 = k + r + 1 := by omega
    dsimp only [w]; rw [hsub, hm1, div_eq_mul_inv]; push_cast; ring
  have hnat := congrArg (fun x : ℕ ↦ (x : ℝ)) (factorial_beta_sum k r)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac_ne : ((k + r + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfrac : ((∑ j ∈ Finset.range (r + 1),
        r.choose j * (k + j).factorial * (r - j).factorial : ℕ) : ℝ) /
      ((k + r + 1).factorial : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [div_eq_div_iff hfac_ne hk1_ne]; push_cast at hnat ⊢; linarith
  rw [hw_eval, hfrac, ← hk_eq]; ring

/-- Harsanyi dividend expansion of the Shapley value (Harsanyi 1959):
`shapleyValue v i = ∑ T ∈ Finset.univ.filter (i ∈ ·), harsanyiDividend v T / T.card`. -/
theorem shapleyValue_eq_sum_harsanyiDividend (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      ∑ T ∈ Finset.univ.filter (i ∈ ·), harsanyiDividend v T / (T.card : ℝ) := by
  rw [← shapleyInteraction_singleton, shapleyInteraction_eq_sum_harsanyiDividend]
  have hfilt : Finset.univ.filter (fun T : Finset ι ↦ ({i} : Finset ι) ⊆ T) =
      Finset.univ.filter (i ∈ ·) := by ext T; simp [Finset.singleton_subset_iff]
  rw [hfilt, Finset.card_singleton]
  exact Finset.sum_congr rfl fun T hT ↦ by
    rw [Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨i, (Finset.mem_filter.mp hT).2⟩)]

/-- Closed-form Shapley interaction index of a unanimity game `unanimityGame T`. -/
theorem shapleyInteraction_unanimityGame (T S : Finset ι) :
    shapleyInteraction (unanimityGame T) S =
      if S ⊆ T then 1 / ((T.card - S.card + 1 : ℕ) : ℝ) else 0 := by
  rw [shapleyInteraction_eq_sum_harsanyiDividend]; simp_rw [harsanyiDividend_unanimityGame]
  rw [Finset.sum_congr rfl (fun U _ ↦ by split_ifs <;> ring :
    ∀ U ∈ Finset.univ.filter (S ⊆ ·), (if U = T then (1 : ℝ) else 0) /
      ((U.card - S.card + 1 : ℕ) : ℝ) =
      if U = T then 1 / ((U.card - S.card + 1 : ℕ) : ℝ) else 0), Finset.sum_ite_eq']; simp

/-- Closed-form Shapley value of a unanimity game `unanimityGame T`. -/
theorem shapleyValue_unanimityGame (T : Finset ι) (i : ι) :
    shapleyValue (unanimityGame T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  rw [shapleyValue_eq_sum_harsanyiDividend]; simp_rw [harsanyiDividend_unanimityGame]
  rw [Finset.sum_congr rfl (fun U _ ↦ by split_ifs <;> ring :
    ∀ U ∈ Finset.univ.filter (i ∈ ·), (if U = T then (1 : ℝ) else 0) / (U.card : ℝ) =
      if U = T then 1 / (U.card : ℝ) else 0), Finset.sum_ite_eq']; simp

/-- Efficiency of the Shapley value: `∑ i : ι, shapleyValue v i = v Finset.univ - v ∅`. -/
theorem sum_shapleyValue (v : Finset ι → ℝ) :
    ∑ i : ι, shapleyValue v i = v Finset.univ - v ∅ := by
  simp_rw [shapleyValue_eq_sum_harsanyiDividend, Finset.sum_filter]; rw [Finset.sum_comm]
  have hinner :
      ∑ T : Finset ι, ∑ i : ι, (if i ∈ T then harsanyiDividend v T / (T.card : ℝ) else 0) =
        ∑ T : Finset ι, if T = ∅ then 0 else harsanyiDividend v T :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
      by_cases hT : T = ∅
      · subst hT; simp
      · have hne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Finset.card_eq_zero.mp hT)
        rw [ite_eq_right_iff.mpr fun h ↦ (hT h).elim, mul_div_cancel₀ _ hne]
  have huniv : v Finset.univ = ∑ T : Finset ι, harsanyiDividend v T := by
    rw [← sum_harsanyiDividend_powerset v Finset.univ]
    exact Finset.sum_congr (by ext T; simp) fun _ _ ↦ rfl
  have hsplit : (∑ T : Finset ι, harsanyiDividend v T) =
      harsanyiDividend v ∅ + ∑ T : Finset ι, if T = ∅ then 0 else harsanyiDividend v T := by
    have hm : (∅ : Finset ι) ∈ (Finset.univ : Finset (Finset ι)) := Finset.mem_univ ∅
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase (Finset.univ : Finset (Finset ι))
      (fun x ↦ if x = ∅ then (0 : ℝ) else harsanyiDividend v x) hm]
    simp only [↓reduceIte, zero_add]; congr 1
    exact Finset.sum_congr rfl fun x hx ↦
      (ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hx).1 h).elim).symm
  rw [hinner, huniv, hsplit, harsanyiDividend_empty]; ring

/-- Null-player property of the Shapley value: if `v (insert i U) = v U` for every coalition
`U` not containing `i`, then `shapleyValue v i = 0`. -/
theorem shapleyValue_eq_zero_of_forall_insert_eq {v : Finset ι → ℝ} {i : ι}
    (h : ∀ U : Finset ι, i ∉ U → v (insert i U) = v U) :
    shapleyValue v i = 0 := by
  rw [shapleyValue_def]
  exact Finset.sum_eq_zero fun U hU ↦ by
    rw [h U (fun hi ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hU hi)).1 rfl),
      sub_self, mul_zero]

end Shapley

section Equivariance

/-- Equivariance of `shapleyInteraction` under an equivalence `σ : κ ≃ ι` of player types. -/
theorem shapleyInteraction_comp_equiv {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (σ : κ ≃ ι) (v : Finset ι → ℝ) (S : Finset κ) :
    shapleyInteraction (fun T ↦ v (T.map σ.toEmbedding)) S =
      shapleyInteraction v (S.map σ.toEmbedding) := by
  rw [shapleyInteraction_eq_sum_harsanyiDividend, shapleyInteraction_eq_sum_harsanyiDividend,
    Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (Equiv.finsetCongr σ)]
  exact Finset.sum_congr rfl fun T _ ↦ by
    simp only [Equiv.finsetCongr_apply, Finset.map_subset_map, harsanyiDividend_comp_equiv,
      Finset.card_map]

/-- Equivariance (anonymity) of `shapleyValue` under an equivalence `σ : κ ≃ ι` of player types. -/
theorem shapleyValue_comp_equiv {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (σ : κ ≃ ι) (v : Finset ι → ℝ) (i : κ) :
    shapleyValue (fun S ↦ v (S.map σ.toEmbedding)) i = shapleyValue v (σ i) := by
  rw [← shapleyInteraction_singleton, ← shapleyInteraction_singleton,
    shapleyInteraction_comp_equiv]; simp

/-- Symmetry of `shapleyValue`: if swapping players `i` and `j` leaves `v` invariant on all
coalitions, then `shapleyValue v i = shapleyValue v j`. -/
theorem shapleyValue_eq_of_swap_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i j : ι}
    (hswap : ∀ S : Finset ι, v (S.map (Equiv.swap i j).toEmbedding) = v S) :
    shapleyValue v i = shapleyValue v j := by
  have heq : (fun S : Finset ι ↦ v (S.map (Equiv.swap i j).toEmbedding)) = v := funext hswap
  calc
    shapleyValue v i = shapleyValue (fun S ↦ v (S.map (Equiv.swap i j).toEmbedding)) i := by
      rw [heq]
    _ = shapleyValue v (Equiv.swap i j i) := shapleyValue_comp_equiv (Equiv.swap i j) v i
    _ = shapleyValue v j := by rw [Equiv.swap_apply_left]

end Equivariance

/-! ### 5. Concrete `Fin 3` benchmark separating Shapley and Banzhaf values -/

section FinThreeBenchmark

/-- On the 3-player grand-coalition unanimity game, every player receives Shapley value `1 / 3`. -/
theorem shapleyValue_unanimityGame_univ_fin_three (i : Fin 3) :
    shapleyValue (unanimityGame (Finset.univ : Finset (Fin 3))) i = 1 / 3 := by
  rw [shapleyValue_unanimityGame]; norm_num

/-- On the 3-player grand-coalition unanimity game, every player receives Banzhaf value `1 / 4`. -/
theorem banzhafValue_unanimityGame_univ_fin_three (i : Fin 3) :
    banzhafValue (unanimityGame (Finset.univ : Finset (Fin 3))) i = 1 / 4 := by
  rw [banzhafValue_unanimityGame]; norm_num

/-- On `Fin 3`, `shapleyValue` and `banzhafValue` differ on `unanimityGame Finset.univ`. -/
theorem shapleyValue_ne_banzhafValue_fin_three :
    shapleyValue (unanimityGame (Finset.univ : Finset (Fin 3))) ≠
      banzhafValue (unanimityGame (Finset.univ : Finset (Fin 3))) := by
  intro hEq; have h0 := congrFun hEq 0
  rw [shapleyValue_unanimityGame_univ_fin_three, banzhafValue_unanimityGame_univ_fin_three] at h0
  norm_num at h0

end FinThreeBenchmark

end GameTheory.Coalition
