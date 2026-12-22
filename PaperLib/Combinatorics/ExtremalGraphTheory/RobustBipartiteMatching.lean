module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RobustBipartiteTemplate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Existence of Robustly Matchable Bipartite Graph Templates

This module proves the existence of bounded-degree robustly matchable bipartite graph templates
(`SimpleGraph.IsRobustlyMatchableBipartite`, introduced by Montgomery, *Adv. Math.* **356**, 2019,
106793, and Nenadov and Pehova, *SIAM J. Discrete Math.* **34**(2), 2020, 1001–1010) across the
full reservoir regime `0 ≤ r ≤ m` (and, in fractional parameter form, `0 < β ≤ 1`):

1. **Retained-reservoir matching corollary**:
   `SimpleGraph.exists_robustlyMatchableBipartite_keep_subset` shows that in any `(m, r)`-robustly
   matchable bipartite template on `(X, Y, Z)`, every retained subset `Z_keep ⊆ Z` of cardinality
   `m` yields a perfect matching between `X` and `Y ∪ Z_keep`.
2. **Probabilistic permutation-model construction & Hall verification**: finite counting over
   `9` permutations into `Y₁` and `6` permutations into a `2m`-vertex reservoir `Z₁`, combined with
   binomial-exponential union bounds, Hall's marriage theorem
   (`Fintype.all_card_le_filter_rel_iff_exists_injective`), and induced reservoir restriction,
   establishes `SimpleGraph.exists_robustlyMatchableBipartite_of_ten_le` (for all `10 ≤ m` and
   `r ≤ m`), `SimpleGraph.exists_robustlyMatchableBipartite_of_le`, and
   `SimpleGraph.exists_robustlyMatchableBipartite` (for `0 < β ≤ 1`).

## Main declarations

- `SimpleGraph.exists_robustlyMatchableBipartite_keep_subset`
- `SimpleGraph.exists_robustlyMatchableBipartite_of_ten_le`,
  `SimpleGraph.exists_robustlyMatchableBipartite_of_le`,
  `SimpleGraph.exists_robustlyMatchableBipartite`

## References

* Candida Bowtell, Patrick Morris, Yanitsa Pehova, Katherine Staden, *Universality for
  transversal Hamilton cycles*, arXiv:2310.04138 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Retained-Reservoir Matching Corollary -/

section KeepSubset

/-- **Retained-reservoir matching corollary:** If `B` is robustly matchable on `(X, Y, Z)` with
parameters `(m, r)`, then for every retained subset `Z_keep ⊆ Z` of cardinality `m`, there exists
a perfect matching in `B` between `X` and `Y ∪ Z_keep`. -/
theorem exists_robustlyMatchableBipartite_keep_subset {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {X Y Z Z_keep : Finset V} {m r : ℕ}
    (h : IsRobustlyMatchableBipartite B X Y Z m r) (hsub : Z_keep ⊆ Z)
    (hcard : Z_keep.card = m) :
    ∃ mat : ↥X ≃ ↥(Y ∪ Z_keep), ∀ x : ↥X, B.Adj x.val (mat x).val := by
  have hcard_sdiff : (Z \ Z_keep).card = r := by
    rw [Finset.card_sdiff_of_subset hsub, h.card_z, hcard]
    omega
  rw [← Finset.sdiff_sdiff_eq_self hsub]
  exact h.exists_matching Finset.sdiff_subset hcard_sdiff

end KeepSubset

/-! ### 2. Permutation Counting, Binomial Bounds, and Existence for `r ≤ m` -/

section ProbabilisticCounting

private lemma card_filter_image_perm_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A C : Finset α) (hcard : C.card = A.card) :
    (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π = C)).card =
      (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π = A)).card := by
  classical
  have hAc : (Finset.univ.filter (fun x : α ↦ x ∉ A)).card =
      (Finset.univ.filter (fun x : α ↦ x ∉ C)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (· ∈ A)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (· ∈ C)
    have hA' : Finset.univ.filter (· ∈ A) = A := by ext x; simp
    have hC' : Finset.univ.filter (· ∈ C) = C := by ext x; simp
    rw [hA', Finset.card_univ] at h1; rw [hC', Finset.card_univ] at h2; omega
  let e₁ : {x : α // x ∈ A} ≃ {x : α // x ∈ C} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard.symm)
  let e₂ : {x : α // ¬ x ∈ A} ≃ {x : α // ¬ x ∈ C} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hAc)
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ C)))
  have hσ_img : A.image σ = C := by
    ext y; simp only [Finset.mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hxy]; simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]; exact (e₁ ⟨x, hx⟩).property
    · let x' := e₁.symm ⟨y, hy⟩
      refine ⟨x'.val, x'.property, ?_⟩
      simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos x'.property,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
  symm
  refine Finset.card_bij (fun π _ ↦ σ * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro π hπ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show A.image (σ * π) = (A.image π).image σ by ext z; simp, (Finset.mem_filter.mp hπ).2,
      hσ_img]
  · intro π' hπ'; refine ⟨σ⁻¹ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have himg : (A.image (σ⁻¹ * π')).image σ = A.image π' := by ext z; simp
    rw [(Finset.mem_filter.mp hπ').2, ← hσ_img] at himg
    exact Finset.image_injective σ.injective himg

private lemma card_filter_image_perm_subset_mul_choose {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card *
        (Fintype.card α).choose A.card =
      B.card.choose A.card * Nat.factorial (Fintype.card α) := by
  classical
  let k : ℕ := (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π = A)).card
  let P : Finset (Finset α) := (Finset.univ : Finset α).powersetCard A.card
  let Q : Finset (Finset α) := B.powersetCard A.card
  have hP : Nat.factorial (Fintype.card α) = (Fintype.card α).choose A.card * k := by
    calc Nat.factorial (Fintype.card α)
        = (Finset.univ : Finset (Equiv.Perm α)).card := by rw [Finset.card_univ, Fintype.card_perm]
      _ = ∑ C ∈ P, (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π = C)).card :=
          Finset.card_eq_sum_card_fiberwise (fun π _ ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_image_of_injective A π.injective⟩)
      _ = ∑ _ ∈ P, k := Finset.sum_congr rfl fun C hC ↦
          card_filter_image_perm_eq A C (Finset.mem_powersetCard.mp hC).2
      _ = (Fintype.card α).choose A.card * k := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  have hQ : (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card =
      B.card.choose A.card * k := by
    calc (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card
        = ∑ C ∈ Q, ((Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).filter
            (fun π : Equiv.Perm α ↦ A.image π = C)).card :=
          Finset.card_eq_sum_card_fiberwise (fun π hπ ↦ Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_filter.mp hπ).2, Finset.card_image_of_injective A π.injective⟩)
      _ = ∑ C ∈ Q, (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π = C)).card := by
          refine Finset.sum_congr rfl fun C hC ↦ congrArg Finset.card (Finset.ext fun π ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_powersetCard.mp hC).1, h⟩⟩
      _ = ∑ _ ∈ Q, k := Finset.sum_congr rfl fun C hC ↦
          card_filter_image_perm_eq A C (Finset.mem_powersetCard.mp hC).2
      _ = B.card.choose A.card * k := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  rw [hQ, hP]; ring

private lemma choose_div_choose_le_pow {a b N : ℕ} (hb : b ≤ N) (ha : a ≤ N) :
    (b.choose a : ℝ) / (N.choose a : ℝ) ≤ ((b : ℝ) / (N : ℝ)) ^ a := by
  by_cases hba : b < a
  · rw [Nat.choose_eq_zero_of_lt hba, Nat.cast_zero, zero_div]; positivity
  · have hab : a ≤ b := le_of_not_gt hba
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp
    · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le ha_pos ha)
      have hfac_ne : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
      have hrewrite : (b.choose a : ℝ) / (N.choose a : ℝ) =
          ((b.descFactorial a : ℕ) : ℝ) / ((N.descFactorial a : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; field_simp
      rw [hrewrite, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      push_cast; rw [← Finset.prod_div_distrib, div_pow]
      have hterm : ∀ i ∈ Finset.range a,
          ((b - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ) ≤ (b : ℝ) / (N : ℝ) := fun i hi ↦ by
        have hi_lt : i < a := Finset.mem_range.mp hi
        have hiN : i < N := lt_of_lt_of_le hi_lt ha
        have hib : i ≤ b := le_of_lt (lt_of_lt_of_le hi_lt hab)
        have hNi_pos : (0 : ℝ) < ((N - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hiN)
        rw [div_le_div_iff₀ hNi_pos hN_real, Nat.cast_sub hib, Nat.cast_sub hiN.le]
        nlinarith [(Nat.cast_le (α := ℝ)).mpr hb, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      simpa [Finset.prod_const, Finset.card_range] using Finset.prod_le_prod₀ (s := Finset.range a)
        (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hterm

private lemma card_filter_image_perm_subset_le_real {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    ((Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card : ℝ) ≤
      (Nat.factorial (Fintype.card α) : ℝ) *
        ((B.card : ℝ) / (Fintype.card α : ℝ)) ^ A.card := by
  have hA : A.card ≤ Fintype.card α := Finset.card_le_univ A
  have hchoose_pos : (0 : ℝ) < ((Fintype.card α).choose A.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hA)
  have hEq : ((Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card : ℝ) *
      ((Fintype.card α).choose A.card : ℝ) =
      (B.card.choose A.card : ℝ) * (Nat.factorial (Fintype.card α) : ℝ) := by
    exact_mod_cast card_filter_image_perm_subset_mul_choose A B
  have hdiv : ((Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card : ℝ) =
      (Nat.factorial (Fintype.card α) : ℝ) *
        ((B.card.choose A.card : ℝ) / ((Fintype.card α).choose A.card : ℝ)) := by
    field_simp [hchoose_pos.ne']; linarith
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (choose_div_choose_le_pow (Finset.card_le_univ B) hA)
    (Nat.cast_nonneg _)

private lemma card_filter_image_perm_symm_subset_le_real {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    ((Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π.symm ⊆ B)).card : ℝ) ≤
      (Nat.factorial (Fintype.card α) : ℝ) *
        ((B.card : ℝ) / (Fintype.card α : ℝ)) ^ A.card := by
  have hcard : (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π.symm ⊆ B)).card =
      (Finset.univ.filter (fun π : Equiv.Perm α ↦ A.image π ⊆ B)).card :=
    Finset.card_bij (fun π _ ↦ π.symm)
      (fun _ hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩)
      (fun _ _ _ _ heq ↦ Equiv.symm_bijective.injective heq)
      (fun π hπ ↦ ⟨π.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hπ).2⟩, Equiv.symm_symm π⟩)
  rw [hcard]; exact card_filter_image_perm_subset_le_real A B

private lemma choose_mul_choose_pred_pow_le {m k a b c : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ha : a + 1 ≤ b) (hc : 1 ≤ c) {num p : ℝ} (hnum : (k : ℝ) / m ≤ num)
    (hp : (9 * (b : ℝ) ^ 2 / (c : ℝ) ^ 18) * num ^ 16 ≤ p) :
    (((b * m).choose k * (a * m).choose (k - 1) : ℕ) : ℝ) *
        ((k : ℝ) / ((c : ℝ) * (m : ℝ))) ^ (18 * k) ≤ p ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hchoose_le : (a * m).choose (k - 1) ≤ (b * m).choose k := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, add_comm 1 t]
    exact (Nat.choose_succ_succ (a * m) t ▸ Nat.le_add_right _ _).trans
      (Nat.choose_le_choose _ (by nlinarith))
  have hexp : ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) ≤ (3 : ℝ) ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
    rw [← Real.exp_one_pow] at h1
    exact h1.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k)
  have hfac : (1 : ℝ) / (Nat.factorial k : ℝ) ≤ (3 / (k : ℝ)) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos hk_pos k)]
    simpa [one_div, mul_comm, div_eq_mul_inv] using hexp
  have hsingle : ((b * m).choose k : ℝ) ≤ (3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ k := by
    have h1 : ((b * m).choose k : ℝ) ≤ ((b * m : ℕ) : ℝ) ^ k * (1 / (Nat.factorial k : ℝ)) := by
      simpa [div_eq_mul_inv] using (Nat.choose_le_pow_div k (b * m) :
        ((b * m).choose k : ℝ) ≤ ((b * m : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ))
    calc ((b * m).choose k : ℝ)
        ≤ ((b * m : ℕ) : ℝ) ^ k * (3 / (k : ℝ)) ^ k :=
          h1.trans (mul_le_mul_of_nonneg_left hfac (pow_nonneg (Nat.cast_nonneg _) k))
      _ = (3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; push_cast; ring_nf
  have hcomb : (((b * m).choose k * (a * m).choose (k - 1) : ℕ) : ℝ) ≤
      (3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ (2 * k) := by
    have hsq : (((b * m).choose k * (a * m).choose (k - 1) : ℕ) : ℝ) ≤
        ((b * m).choose k : ℝ) ^ 2 := by
      rw [sq]; push_cast
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hchoose_le) (Nat.cast_nonneg _)
    calc (((b * m).choose k * (a * m).choose (k - 1) : ℕ) : ℝ)
        ≤ ((3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ k) ^ 2 :=
          hsq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hsingle 2)
      _ = (3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hbase : (9 * (b : ℝ) ^ 2 / (c : ℝ) ^ 18) * ((k : ℝ) / m) ^ 16 ≤ p :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnum 16) (by positivity)).trans hp
  have heq : (3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ (2 * k) *
      ((k : ℝ) / ((c : ℝ) * (m : ℝ))) ^ (18 * k) =
      ((9 * (b : ℝ) ^ 2 / (c : ℝ) ^ 18) * ((k : ℝ) / m) ^ 16) ^ k := by
    rw [pow_mul, pow_mul, ← mul_pow]; congr 1
    field_simp [hm_pos.ne', hk_pos.ne', hc_pos.ne']; ring
  calc (((b * m).choose k * (a * m).choose (k - 1) : ℕ) : ℝ) *
        ((k : ℝ) / ((c : ℝ) * (m : ℝ))) ^ (18 * k)
      ≤ (3 * (b : ℝ) * (m : ℝ) / (k : ℝ)) ^ (2 * k) *
          ((k : ℝ) / ((c : ℝ) * (m : ℝ))) ^ (18 * k) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = ((9 * (b : ℝ) ^ 2 / (c : ℝ) ^ 18) * ((k : ℝ) / m) ^ 16) ^ k := heq
    _ ≤ p ^ k := pow_le_pow_left₀ (by positivity) hbase k

private abbrev Omega (m : ℕ) :=
  (Fin 9 → Equiv.Perm (Fin (6 * m))) × (Fin 6 → Equiv.Perm (Fin (6 * m)))

private lemma card_omega (m : ℕ) :
    Fintype.card (Omega m) = (Nat.factorial (6 * m)) ^ 9 * (Nat.factorial (6 * m)) ^ 6 := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_perm,
    Fintype.card_fin]

private lemma card_filter_omega_pi_le {m : ℕ}
    (pY : Fin 9 → Equiv.Perm (Fin (6 * m)) → Prop)
    (pZ : Fin 6 → Equiv.Perm (Fin (6 * m)) → Prop)
    [∀ i, DecidablePred (pY i)] [∀ j, DecidablePred (pZ j)]
    (qY qZ : ℝ) (hqY : 0 ≤ qY)
    (hpY : ∀ i, ((Finset.univ.filter (pY i)).card : ℝ) ≤ (Nat.factorial (6 * m) : ℝ) * qY)
    (hpZ : ∀ j, ((Finset.univ.filter (pZ j)).card : ℝ) ≤ (Nat.factorial (6 * m) : ℝ) * qZ) :
    ((Finset.univ.filter (fun ω : Omega m ↦
        (∀ i, pY i (ω.1 i)) ∧ (∀ j, pZ j (ω.2 j)))).card : ℝ) ≤
      (Fintype.card (Omega m) : ℝ) * (qY ^ 9 * qZ ^ 6) := by
  classical
  let e : {ω : Omega m // (∀ i, pY i (ω.1 i)) ∧ (∀ j, pZ j (ω.2 j))} ≃
      ((i : Fin 9) → {π : Equiv.Perm (Fin (6 * m)) // pY i π}) ×
        ((j : Fin 6) → {π : Equiv.Perm (Fin (6 * m)) // pZ j π}) :=
    { toFun := fun ω ↦ (fun i ↦ ⟨ω.val.1 i, ω.property.1 i⟩, fun j ↦ ⟨ω.val.2 j, ω.property.2 j⟩)
      invFun := fun p ↦ ⟨(fun i ↦ (p.1 i).val, fun j ↦ (p.2 j).val),
        ⟨fun i ↦ (p.1 i).property, fun j ↦ (p.2 j).property⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter (fun ω : Omega m ↦
      (∀ i, pY i (ω.1 i)) ∧ (∀ j, pZ j (ω.2 j)))).card =
      (∏ i : Fin 9, (Finset.univ.filter (pY i)).card) *
        (∏ j : Fin 6, (Finset.univ.filter (pZ j)).card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_pi]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_ <;> rw [Fintype.card_subtype]
  rw [hcard]; push_cast
  have hY : (∏ i : Fin 9, ((Finset.univ.filter (pY i)).card : ℝ)) ≤
      (Nat.factorial (6 * m) : ℝ) ^ 9 * qY ^ 9 :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hpY i).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring)
  have hZ : (∏ j : Fin 6, ((Finset.univ.filter (pZ j)).card : ℝ)) ≤
      (Nat.factorial (6 * m) : ℝ) ^ 6 * qZ ^ 6 :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ hpZ j).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring)
  have hmul := mul_le_mul hY hZ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 9) (pow_nonneg hqY 9))
  rw [card_omega m]; push_cast; linarith [hmul]

private lemma card_filter_true_perm (m : ℕ) :
    ((Finset.univ.filter (fun _π : Equiv.Perm (Fin (6 * m)) ↦ True)).card : ℝ) ≤
      (Nat.factorial (6 * m) : ℝ) * 1 := by
  rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, mul_one]

private def eX (m : ℕ) : Fin (3 * m) × Fin 2 ≃ Fin (6 * m) :=
  finProdFinEquiv.trans (finCongr (by ring))

private def eY (m : ℕ) : Fin (6 * m) ≃ Fin (2 * m) × Fin 3 :=
  (finCongr (by ring)).trans finProdFinEquiv.symm

private lemma card_image_eX {m : ℕ} (S : Finset (Fin (3 * m))) :
    ((S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m)).card = 2 * S.card := by
  rw [Finset.card_image_of_injective _ (eX m).injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]; ring

private lemma card_image_eY_symm {m : ℕ} (U : Finset (Fin (2 * m))) :
    ((U ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm).card = 3 * U.card := by
  rw [Finset.card_image_of_injective _ (eY m).symm.injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]; ring

private def adjXY {m : ℕ} (π : Fin 9 → Equiv.Perm (Fin (6 * m)))
    (x : Fin (3 * m)) (y : Fin (2 * m)) : Prop :=
  ∃ i : Fin 9, ∃ j : Fin 2, (eY m (π i (eX m (x, j)))).1 = y

private def adjXZ {m : ℕ} (π : Fin 6 → Equiv.Perm (Fin (6 * m)))
    (x : Fin (3 * m)) (z : Fin (2 * m)) : Prop :=
  ∃ i : Fin 6, ∃ j : Fin 2, (eY m (π i (eX m (x, j)))).1 = z

private abbrev V1 (m : ℕ) := Fin (3 * m) ⊕ Fin (2 * m) ⊕ Fin (2 * m)

private abbrev X1 (m : ℕ) : Finset (V1 m) := Finset.univ.image Sum.inl

private abbrev Y1 (m : ℕ) : Finset (V1 m) := Finset.univ.image (fun y ↦ Sum.inr (Sum.inl y))

private abbrev Z1 (m : ℕ) : Finset (V1 m) := Finset.univ.image (fun z ↦ Sum.inr (Sum.inr z))

private def adjOfOmega (m : ℕ) (ω : Omega m) : V1 m → V1 m → Prop
  | Sum.inl x, Sum.inr (Sum.inl y) => adjXY ω.1 x y
  | Sum.inr (Sum.inl y), Sum.inl x => adjXY ω.1 x y
  | Sum.inl x, Sum.inr (Sum.inr z) => adjXZ ω.2 x z
  | Sum.inr (Sum.inr z), Sum.inl x => adjXZ ω.2 x z
  | _, _ => False

private def graphOfOmega (m : ℕ) (ω : Omega m) : SimpleGraph (V1 m) where
  Adj := adjOfOmega m ω
  symm := ⟨by rintro (x | y | z) (x' | y' | z') h <;> exact h⟩
  loopless := ⟨by rintro (x | y | z) h <;> exact h⟩

private noncomputable def crossY (m : ℕ) (ω : Omega m) (x : Fin (3 * m)) : Finset (Fin (2 * m)) :=
  by classical exact Finset.univ.filter (adjXY ω.1 x)

private noncomputable def crossXYInv (m : ℕ) (ω : Omega m) (y : Fin (2 * m)) :
    Finset (Fin (3 * m)) := by classical exact Finset.univ.filter (fun x ↦ adjXY ω.1 x y)

private noncomputable def crossXZInv (m : ℕ) (ω : Omega m) (z : Fin (2 * m)) :
    Finset (Fin (3 * m)) := by classical exact Finset.univ.filter (fun x ↦ adjXZ ω.2 x z)

private lemma crossY_nonempty (m : ℕ) (ω : Omega m) (x : Fin (3 * m)) :
    (crossY m ω x).Nonempty :=
  ⟨(eY m (ω.1 0 (eX m (x, 0)))).1,
    by classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (0 : Fin 9), (0 : Fin 2), rfl⟩⟩

private lemma two_le_card_filter_perm_preimage {m : ℕ} (π : Equiv.Perm (Fin (6 * m)))
    (y : Fin (2 * m)) :
    2 ≤ (Finset.univ.filter (fun x : Fin (3 * m) ↦
      ∃ j : Fin 2, (eY m (π (eX m (x, j)))).1 = y)).card := by
  let S := Finset.univ.filter (fun x : Fin (3 * m) ↦ ∃ j : Fin 2, (eY m (π (eX m (x, j)))).1 = y)
  by_contra hlt
  have hle1 : S.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  let p : Fin 3 → Fin (3 * m) × Fin 2 := fun k ↦ (eX m).symm (π.symm ((eY m).symm (y, k)))
  have hp_mem : ∀ k : Fin 3, (p k).1 ∈ S := fun k ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (p k).2, by
      rw [show eX m (p k) = π.symm ((eY m).symm (y, k)) from (eX m).apply_symm_apply _,
        π.apply_symm_apply, (eY m).apply_symm_apply]⟩
  have hinj : Function.Injective (fun k : Fin 3 ↦ (p k).2) := fun k₁ k₂ hk ↦ by
    have hp_pair := Prod.ext (Finset.card_le_one.mp hle1 _ (hp_mem k₁) _ (hp_mem k₂)) hk
    simpa [p] using congrArg (fun q ↦ (eY m (π (eX m q))).2) hp_pair
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

private lemma two_le_card_crossXYInv (m : ℕ) (ω : Omega m) (y : Fin (2 * m)) :
    2 ≤ (crossXYInv m ω y).card := by
  classical
  refine (two_le_card_filter_perm_preimage (ω.1 0) y).trans (Finset.card_le_card fun x hx ↦ ?_)
  rcases (Finset.mem_filter.mp hx).2 with ⟨j, hj⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(0 : Fin 9), j, hj⟩⟩

private lemma two_le_card_crossXZInv (m : ℕ) (ω : Omega m) (z : Fin (2 * m)) :
    2 ≤ (crossXZInv m ω z).card := by
  classical
  refine (two_le_card_filter_perm_preimage (ω.2 0) z).trans (Finset.card_le_card fun x hx ↦ ?_)
  rcases (Finset.mem_filter.mp hx).2 with ⟨j, hj⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(0 : Fin 6), j, hj⟩⟩

private lemma graphOfOmega_degree_le (m : ℕ) (ω : Omega m)
    [DecidableRel (graphOfOmega m ω).Adj] (v : V1 m) :
    (graphOfOmega m ω).degree v ≤ 30 := by
  rw [← card_neighborFinset_eq_degree]
  rcases v with x | y | z
  · have hsub : (graphOfOmega m ω).neighborFinset (Sum.inl x) ⊆
        (Finset.univ : Finset (Fin 9 × Fin 2)).image
          (fun p ↦ Sum.inr (Sum.inl (eY m (ω.1 p.1 (eX m (x, p.2)))).1)) ∪
        (Finset.univ : Finset (Fin 6 × Fin 2)).image
          (fun p ↦ Sum.inr (Sum.inr (eY m (ω.2 p.1 (eX m (x, p.2)))).1)) := by
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      rcases w with _ | y | z
      · exact False.elim hw
      · rcases hw with ⟨i, j, hij⟩; exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by simp [hij]⟩)
      · rcases hw with ⟨i, j, hij⟩; exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by simp [hij]⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp)))
  · have hsub : (graphOfOmega m ω).neighborFinset (Sum.inr (Sum.inl y)) ⊆
        (Finset.univ : Finset (Fin 9 × Fin 3)).image
          (fun p ↦ Sum.inl ((eX m).symm ((ω.1 p.1).symm ((eY m).symm (y, p.2)))).1) := by
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      rcases w with x | _ | _
      · rcases hw with ⟨i, j, hij⟩
        refine Finset.mem_image.mpr ⟨(i, (eY m (ω.1 i (eX m (x, j)))).2), Finset.mem_univ _, ?_⟩
        rw [show (y, (eY m (ω.1 i (eX m (x, j)))).2) = eY m (ω.1 i (eX m (x, j))) from
          Prod.ext hij.symm rfl, (eY m).symm_apply_apply, (ω.1 i).symm_apply_apply,
          (eX m).symm_apply_apply]
      · exact False.elim hw
      · exact False.elim hw
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)
  · have hsub : (graphOfOmega m ω).neighborFinset (Sum.inr (Sum.inr z)) ⊆
        (Finset.univ : Finset (Fin 6 × Fin 3)).image
          (fun p ↦ Sum.inl ((eX m).symm ((ω.2 p.1).symm ((eY m).symm (z, p.2)))).1) := by
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      rcases w with x | _ | _
      · rcases hw with ⟨i, j, hij⟩
        refine Finset.mem_image.mpr ⟨(i, (eY m (ω.2 i (eX m (x, j)))).2), Finset.mem_univ _, ?_⟩
        rw [show (z, (eY m (ω.2 i (eX m (x, j)))).2) = eY m (ω.2 i (eX m (x, j))) from
          Prod.ext hij.symm rfl, (eY m).symm_apply_apply, (ω.2 i).symm_apply_apply,
          (eX m).symm_apply_apply]
      · exact False.elim hw
      · exact False.elim hw
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)

private noncomputable def badA (m : ℕ) : Finset (Omega m) :=
  by classical exact Finset.univ.filter (fun ω ↦ ∃ x : Fin (3 * m), (crossY m ω x).card < 2)

private noncomputable def badB (m : ℕ) : Finset (Omega m) := by
  classical exact Finset.univ.filter (fun ω ↦ ∃ S : Finset (Fin (3 * m)),
    1 ≤ S.card ∧ S.card ≤ (3 * m + 1) / 2 ∧ (S.biUnion (crossY m ω)).card < S.card)

private noncomputable def badC (m : ℕ) : Finset (Omega m) := by
  classical exact Finset.univ.filter (fun ω ↦ ∃ (TY TZ : Finset (Fin (2 * m))),
    1 ≤ TY.card + TZ.card ∧ TY.card + TZ.card ≤ 3 * m / 2 ∧
      (TY.biUnion (crossXYInv m ω) ∪ TZ.biUnion (crossXZInv m ω)).card < TY.card + TZ.card)

private lemma sum_Icc_two_half_pow_le (K : ℕ) :
    ∑ s ∈ Finset.Icc 2 K, (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
  have hrange : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := fun n ↦ by
    have h : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 2)) + (1 / 2 : ℝ) ^ (m + 1) = 1 / 2 := by
      intro m; induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [show (1 / 2 : ℝ) ^ (m + 1 + 1) + (1 / 2 : ℝ) ^ (m + 1 + 1) =
          (1 / 2 : ℝ) ^ (m + 1) by ring]
    linarith [h n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
  have hsub : Finset.Icc 2 K ⊆ (Finset.range K).image (· + 2) := fun s hs ↦
    Finset.mem_image.mpr ⟨s - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
      by have := Finset.mem_Icc.mp hs; omega⟩
  calc ∑ s ∈ Finset.Icc 2 K, (1 / 2 : ℝ) ^ s
      ≤ ∑ s ∈ (Finset.range K).image (· + 2), (1 / 2 : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 2) :=
        Finset.sum_image (fun _ _ _ _ hab ↦ by omega)
    _ ≤ 1 / 2 := hrange K

private lemma badA_card_le {m : ℕ} (hm : 1 ≤ m) :
    ((badA m).card : ℝ) ≤ (Fintype.card (Omega m) : ℝ) * (1 / 8 : ℝ) := by
  classical
  let AX (x : Fin (3 * m)) := (Finset.univ : Finset (Fin 2)).image (fun j ↦ eX m (x, j))
  let BY (y : Fin (2 * m)) := (Finset.univ : Finset (Fin 3)).image (fun k ↦ (eY m).symm (y, k))
  let E (x : Fin (3 * m)) (y : Fin (2 * m)) : Finset (Omega m) :=
    Finset.univ.filter (fun ω ↦ (∀ i : Fin 9, (AX x).image (ω.1 i) ⊆ BY y) ∧ (∀ _j : Fin 6, True))
  have hsub : badA m ⊆ (Finset.univ : Finset (Fin (3 * m) × Fin (2 * m))).biUnion
      (fun p ↦ E p.1 p.2) := by
    intro ω hω; simp only [badA, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨x, hx⟩; obtain ⟨y₀, hy₀⟩ := crossY_nonempty m ω x
    have huniq : ∀ y ∈ crossY m ω x, y = y₀ :=
      fun y hy ↦ Finset.card_le_one.mp (by omega) y hy y₀ hy₀
    refine Finset.mem_biUnion.mpr ⟨(x, y₀), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i u hu ↦ ?_, fun _ ↦ trivial⟩⟩
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    have hy_eq := huniq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, rfl⟩⟩)
    refine Finset.mem_image.mpr ⟨(eY m (ω.1 i (eX m (x, j)))).2, Finset.mem_univ _, ?_⟩
    rw [show (y₀, (eY m (ω.1 i (eX m (x, j)))).2) = eY m (ω.1 i (eX m (x, j))) from
      Prod.ext hy_eq.symm rfl, (eY m).symm_apply_apply]
  have hterm : ∀ x y, ((E x y).card : ℝ) ≤
      (Fintype.card (Omega m) : ℝ) * ((3 : ℝ) / (6 * (m : ℝ))) ^ 18 := fun x y ↦ by
    have hAX : (AX x).card = 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp ((eX m).injective h)).2),
        Finset.card_univ, Fintype.card_fin]
    have hBY : (BY y).card = 3 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        (Prod.ext_iff.mp ((eY m).symm.injective h)).2), Finset.card_univ, Fintype.card_fin]
    exact (card_filter_omega_pi_le (fun _i π ↦ (AX x).image π ⊆ BY y) (fun _j _π ↦ True)
      (((3 : ℝ) / (6 * (m : ℝ))) ^ 2) 1 (by positivity)
      (fun _ ↦ by simpa [Fintype.card_fin, hAX, hBY] using
        card_filter_image_perm_subset_le_real (AX x) (BY y))
      (fun _ ↦ card_filter_true_perm m)).trans_eq (by ring)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : (6 * (m : ℝ) ^ 2) * ((3 : ℝ) / (6 * (m : ℝ))) ^ 18 ≤ 1 / 8 := by
    rw [show (6 * (m : ℝ) ^ 2) * ((3 : ℝ) / (6 * (m : ℝ))) ^ 18 =
      (6 / (2 ^ 18 : ℝ)) / (m : ℝ) ^ 16 by field_simp [hm_pos.ne']; ring]
    exact (div_le_div_of_nonneg_left (by norm_num) zero_lt_one
      (one_le_pow₀ (Nat.one_le_cast.mpr hm))).trans (by norm_num)
  calc ((badA m).card : ℝ)
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (2 * m))), ((E p.1 p.2).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (2 * m))),
          ((Fintype.card (Omega m) : ℝ) * ((3 : ℝ) / (6 * (m : ℝ))) ^ 18) :=
        Finset.sum_le_sum fun p _ ↦ hterm p.1 p.2
    _ ≤ (Fintype.card (Omega m) : ℝ) * (1 / 8 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        have heq : (((3 * m) * (2 * m) : ℕ) : ℝ) *
            ((Fintype.card (Omega m) : ℝ) * ((3 : ℝ) / (6 * (m : ℝ))) ^ 18) =
            (Fintype.card (Omega m) : ℝ) *
              ((6 * (m : ℝ) ^ 2) * ((3 : ℝ) / (6 * (m : ℝ))) ^ 18) := by push_cast; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)

private lemma badB_card_le {m : ℕ} (hm : 10 ≤ m) :
    ((badB m).card : ℝ) ≤ (Fintype.card (Omega m) : ℝ) * (1 / 2 : ℝ) := by
  classical
  let K : ℕ := (3 * m + 1) / 2
  have hm1 : 1 ≤ m := by omega
  let E (S : Finset (Fin (3 * m))) (U : Finset (Fin (2 * m))) : Finset (Omega m) :=
    Finset.univ.filter (fun ω ↦
      (∀ i : Fin 9, ((S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m)).image (ω.1 i) ⊆
        (U ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm) ∧ (∀ _j : Fin 6, True))
  let badBs (s : ℕ) : Finset (Omega m) :=
    ((Finset.univ : Finset (Fin (3 * m))).powersetCard s).biUnion fun S ↦
      ((Finset.univ : Finset (Fin (2 * m))).powersetCard (s - 1)).biUnion fun U ↦ E S U
  have hsub : badB m ⊆ (Finset.Icc 2 K).biUnion badBs := by
    intro ω hω; simp only [badB, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨S, hS1, hSK, hNS⟩
    have hS2 : 2 ≤ S.card := by
      by_contra hlt
      rcases Finset.card_eq_one.mp (by omega : S.card = 1) with ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := crossY_nonempty m ω x
      have hpos : 1 ≤ (({x} : Finset (Fin (3 * m))).biUnion (crossY m ω)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self x, hy⟩⟩
      omega
    obtain ⟨U, hNU, hUcard⟩ := Finset.exists_superset_card_eq
      (show (S.biUnion (crossY m ω)).card ≤ S.card - 1 by omega)
      (show S.card - 1 ≤ Fintype.card (Fin (2 * m)) by rw [Fintype.card_fin]; omega)
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS2, hSK⟩,
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i u hu ↦ ?_, fun _ ↦ trivial⟩⟩⟩⟩
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨⟨x, j⟩, hxj, rfl⟩
    have hyU : (eY m (ω.1 i (eX m (x, j)))).1 ∈ U :=
      hNU (Finset.mem_biUnion.mpr ⟨x, (Finset.mem_product.mp hxj).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, rfl⟩⟩⟩)
    exact Finset.mem_image.mpr ⟨((eY m (ω.1 i (eX m (x, j)))).1,
      (eY m (ω.1 i (eX m (x, j)))).2), Finset.mem_product.mpr ⟨hyU, Finset.mem_univ _⟩,
      (eY m).symm_apply_apply _⟩
  have hterm_s : ∀ s ∈ Finset.Icc 2 K, ((badBs s).card : ℝ) ≤
      (Fintype.card (Omega m) : ℝ) * (1 / 2 : ℝ) ^ s := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsK : s ≤ K := (Finset.mem_Icc.mp hs).2
    have hE_bound : ∀ S ∈ (Finset.univ : Finset (Fin (3 * m))).powersetCard s,
        ∀ U ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (s - 1),
        ((E S U).card : ℝ) ≤
          (Fintype.card (Omega m) : ℝ) * ((s : ℝ) / ((2 : ℝ) * (m : ℝ))) ^ (18 * s) := by
      intro S hS U hU
      let A := (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m)
      let B := (U ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm
      have hAcard : A.card = 2 * s :=
        (card_image_eX S).trans (by rw [(Finset.mem_powersetCard.mp hS).2])
      have hBcard : B.card = 3 * (s - 1) :=
        (card_image_eY_symm U).trans (by rw [(Finset.mem_powersetCard.mp hU).2])
      have hpY : ∀ _i : Fin 9, ((Finset.univ.filter (fun π : Equiv.Perm (Fin (6 * m)) ↦
          A.image π ⊆ B)).card : ℝ) ≤
          (Nat.factorial (6 * m) : ℝ) * (((s : ℝ) / (2 * (m : ℝ))) ^ (2 * s)) := fun _ ↦ by
        have h := card_filter_image_perm_subset_le_real A B
        rw [Fintype.card_fin, hAcard, hBcard] at h
        refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
          (Nat.cast_nonneg _))
        have hle : (3 : ℝ) * ((s - 1 : ℕ) : ℝ) ≤ 3 * (s : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le s 1)) (by norm_num)
        calc ((3 * (s - 1) : ℕ) : ℝ) / ((6 * m : ℕ) : ℝ)
            = (3 : ℝ) * ((s - 1 : ℕ) : ℝ) / (6 * (m : ℝ)) := by push_cast; ring
          _ ≤ (3 * (s : ℝ)) / (6 * (m : ℝ)) := div_le_div_of_nonneg_right hle (by positivity)
          _ = (s : ℝ) / (2 * (m : ℝ)) := by ring
      exact (card_filter_omega_pi_le (fun _i π ↦ A.image π ⊆ B) (fun _j _π ↦ True)
        (((s : ℝ) / (2 * (m : ℝ))) ^ (2 * s)) 1 (by positivity) hpY
        (fun _ ↦ card_filter_true_perm m)).trans_eq (by ring)
    have hbadBs : ((badBs s).card : ℝ) ≤ (Fintype.card (Omega m) : ℝ) *
        ((((3 * m).choose s * (2 * m).choose (s - 1) : ℕ) : ℝ) *
          ((s : ℝ) / ((2 : ℝ) * (m : ℝ))) ^ (18 * s)) := by
      calc ((badBs s).card : ℝ)
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin (3 * m))).powersetCard s,
              ∑ U ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (s - 1),
                ((E S U).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
        _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin (3 * m))).powersetCard s,
              ∑ _U ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (s - 1),
                ((Fintype.card (Omega m) : ℝ) * ((s : ℝ) / ((2 : ℝ) * (m : ℝ))) ^ (18 * s)) :=
            Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun U hU ↦ hE_bound S hS U hU
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hsm : (s : ℝ) / m ≤ 31 / 20 := by
      have h20s : 20 * (s : ℝ) ≤ 31 * (m : ℝ) := by exact_mod_cast (by omega : 20 * s ≤ 31 * m)
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]; linarith
    have hpow := choose_mul_choose_pred_pow_le (p := 1 / 2) hm1 (by omega : 1 ≤ s)
      (a := 2) (b := 3) (c := 2) (by omega) (by omega) hsm (by norm_num)
    simpa only [Nat.cast_ofNat] using
      hbadBs.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  calc ((badB m).card : ℝ)
      ≤ ∑ s ∈ Finset.Icc 2 K, ((badBs s).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Icc 2 K, (Fintype.card (Omega m) : ℝ) * (1 / 2 : ℝ) ^ s :=
        Finset.sum_le_sum hterm_s
    _ ≤ (Fintype.card (Omega m) : ℝ) * (1 / 2 : ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_Icc_two_half_pow_le K) (Nat.cast_nonneg _)

private noncomputable def splitLeft {m : ℕ}
    (W : Finset (Fin (2 * m) ⊕ Fin (2 * m))) : Finset (Fin (2 * m)) :=
  by classical exact Finset.univ.filter (fun y ↦ Sum.inl y ∈ W)

private noncomputable def splitRight {m : ℕ}
    (W : Finset (Fin (2 * m) ⊕ Fin (2 * m))) : Finset (Fin (2 * m)) :=
  by classical exact Finset.univ.filter (fun z ↦ Sum.inr z ∈ W)

private lemma card_splitLeft_add_card_splitRight {m : ℕ}
    (W : Finset (Fin (2 * m) ⊕ Fin (2 * m))) :
    (splitLeft W).card + (splitRight W).card = W.card := by
  let inl : Fin (2 * m) → Fin (2 * m) ⊕ Fin (2 * m) := Sum.inl
  let inr : Fin (2 * m) → Fin (2 * m) ⊕ Fin (2 * m) := Sum.inr
  have hdisj : Disjoint ((splitLeft W).image inl) ((splitRight W).image inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hh⟩; cases hh
  have hunion : (splitLeft W).image inl ∪ (splitRight W).image inr = W := by
    ext u; rcases u with y | z <;> simp [splitLeft, splitRight, inl, inr]
  rw [← Finset.card_image_of_injective (f := inl) (splitLeft W) Sum.inl_injective,
    ← Finset.card_image_of_injective (f := inr) (splitRight W) Sum.inr_injective,
    ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_filter_eY_symm_subset_eX_le {m t : ℕ}
    (T : Finset (Fin (2 * m))) (S : Finset (Fin (3 * m))) (hScard : S.card = t - 1) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin (6 * m)) ↦
      ((T ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm).image π.symm ⊆
        (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m))).card : ℝ) ≤
      (Nat.factorial (6 * m) : ℝ) * (((t : ℝ) / (3 * (m : ℝ))) ^ (3 * T.card)) := by
  let A := (T ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm
  let B := (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m)
  have h := card_filter_image_perm_symm_subset_le_real A B
  rw [Fintype.card_fin, card_image_eY_symm T, card_image_eX S, hScard] at h
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
    (Nat.cast_nonneg _))
  have hle : (2 : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le t 1)) (by norm_num)
  calc ((2 * (t - 1) : ℕ) : ℝ) / ((6 * m : ℕ) : ℝ)
      = (2 : ℝ) * ((t - 1 : ℕ) : ℝ) / (6 * (m : ℝ)) := by push_cast; ring
    _ ≤ (2 * (t : ℝ)) / (6 * (m : ℝ)) := div_le_div_of_nonneg_right hle (by positivity)
    _ = (t : ℝ) / (3 * (m : ℝ)) := by ring

private lemma badC_card_le {m : ℕ} (hm : 1 ≤ m) :
    ((badC m).card : ℝ) ≤ (Fintype.card (Omega m) : ℝ) * (1 / 4 : ℝ) := by
  classical
  let L : ℕ := 3 * m / 2
  let E (TY TZ : Finset (Fin (2 * m))) (S : Finset (Fin (3 * m))) : Finset (Omega m) :=
    Finset.univ.filter (fun ω ↦
      (∀ i : Fin 9, ((TY ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm).image
        (ω.1 i).symm ⊆ (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m)) ∧
      (∀ j : Fin 6, ((TZ ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm).image
        (ω.2 j).symm ⊆ (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m)))
  let badCt (t : ℕ) : Finset (Omega m) :=
    ((Finset.univ : Finset (Fin (2 * m) ⊕ Fin (2 * m))).powersetCard t).biUnion fun W ↦
      ((Finset.univ : Finset (Fin (3 * m))).powersetCard (t - 1)).biUnion fun S ↦
        E (splitLeft W) (splitRight W) S
  have hsub : badC m ⊆ (Finset.Icc 2 L).biUnion badCt := by
    intro ω hω; simp only [badC, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨TY, TZ, hT1, hTL, hNT⟩
    have hT2 : 2 ≤ TY.card + TZ.card := by
      by_contra hlt
      by_cases hTY : TY.card = 1
      · rcases Finset.card_eq_one.mp hTY with ⟨y, rfl⟩
        have h1 := two_le_card_crossXYInv m ω y
        have h2 : (crossXYInv m ω y).card ≤ (({y} : Finset (Fin (2 * m))).biUnion
            (crossXYInv m ω) ∪ TZ.biUnion (crossXZInv m ω)).card :=
          Finset.card_le_card fun _ hx ↦ Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨y, Finset.mem_singleton_self y, hx⟩)
        omega
      · rcases Finset.card_eq_one.mp (by omega : TZ.card = 1) with ⟨z, rfl⟩
        have h1 := two_le_card_crossXZInv m ω z
        have h2 : (crossXZInv m ω z).card ≤ (TY.biUnion (crossXYInv m ω) ∪
            ({z} : Finset (Fin (2 * m))).biUnion (crossXZInv m ω)).card :=
          Finset.card_le_card fun _ hx ↦ Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z, Finset.mem_singleton_self z, hx⟩)
        omega
    let t := TY.card + TZ.card
    obtain ⟨S, hNS, hScard⟩ := Finset.exists_superset_card_eq
      (show (TY.biUnion (crossXYInv m ω) ∪ TZ.biUnion (crossXZInv m ω)).card ≤ t - 1 by omega)
      (show t - 1 ≤ Fintype.card (Fin (3 * m)) by rw [Fintype.card_fin]; omega)
    let W : Finset (Fin (2 * m) ⊕ Fin (2 * m)) :=
      TY.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ TZ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hWdisj : Disjoint (TY.map ⟨Sum.inl, Sum.inl_injective⟩)
        (TZ.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨hT2, hTL⟩,
      Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_union_of_disjoint hWdisj, Finset.card_map, Finset.card_map]⟩,
        Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
          ?_⟩⟩⟩
    rw [show splitLeft W = TY by ext y; simp [W, splitLeft],
      show splitRight W = TZ by ext z; simp [W, splitRight]]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i u hu ↦ ?_, fun j u hu ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨⟨y, k⟩, hyk, rfl⟩
      let p := (eX m).symm ((ω.1 i).symm ((eY m).symm (y, k)))
      have hxS : p.1 ∈ S := hNS (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨y, (Finset.mem_product.mp hyk).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, p.2, by
          rw [show eX m p = (ω.1 i).symm ((eY m).symm (y, k)) from (eX m).apply_symm_apply _,
            (ω.1 i).apply_symm_apply, (eY m).apply_symm_apply]⟩⟩))
      exact Finset.mem_image.mpr
        ⟨p, Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩, (eX m).apply_symm_apply _⟩
    · rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨⟨z, k⟩, hzk, rfl⟩
      let p := (eX m).symm ((ω.2 j).symm ((eY m).symm (z, k)))
      have hxS : p.1 ∈ S := hNS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨z, (Finset.mem_product.mp hzk).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, p.2, by
          rw [show eX m p = (ω.2 j).symm ((eY m).symm (z, k)) from (eX m).apply_symm_apply _,
            (ω.2 j).apply_symm_apply, (eY m).apply_symm_apply]⟩⟩))
      exact Finset.mem_image.mpr
        ⟨p, Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩, (eX m).apply_symm_apply _⟩
  have hterm_t : ∀ t ∈ Finset.Icc 2 L, ((badCt t).card : ℝ) ≤
      (Fintype.card (Omega m) : ℝ) * (1 / 4 : ℝ) ^ t := by
    intro t ht
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have htL : t ≤ L := (Finset.mem_Icc.mp ht).2
    have hE_bound : ∀ W ∈ (Finset.univ : Finset (Fin (2 * m) ⊕ Fin (2 * m))).powersetCard t,
        ∀ S ∈ (Finset.univ : Finset (Fin (3 * m))).powersetCard (t - 1),
        ((E (splitLeft W) (splitRight W) S).card : ℝ) ≤
          (Fintype.card (Omega m) : ℝ) * ((t : ℝ) / ((3 : ℝ) * (m : ℝ))) ^ (18 * t) := by
      intro W hW S hS
      have hTcard : (splitLeft W).card + (splitRight W).card = t :=
        (card_splitLeft_add_card_splitRight W).trans (Finset.mem_powersetCard.mp hW).2
      have hScard : S.card = t - 1 := (Finset.mem_powersetCard.mp hS).2
      have hpi := card_filter_omega_pi_le
        (fun _i π ↦ (((splitLeft W) ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm).image
          π.symm ⊆ (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m))
        (fun _j π ↦ (((splitRight W) ×ˢ (Finset.univ : Finset (Fin 3))).image (eY m).symm).image
          π.symm ⊆ (S ×ˢ (Finset.univ : Finset (Fin 2))).image (eX m))
        (((t : ℝ) / (3 * (m : ℝ))) ^ (3 * (splitLeft W).card))
        (((t : ℝ) / (3 * (m : ℝ))) ^ (3 * (splitRight W).card)) (by positivity)
        (fun _ ↦ card_filter_eY_symm_subset_eX_le (splitLeft W) S hScard)
        (fun _ ↦ card_filter_eY_symm_subset_eX_le (splitRight W) S hScard)
      refine hpi.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [← pow_mul, ← pow_mul, ← pow_add]
      have hle1 : (t : ℝ) / (3 * (m : ℝ)) ≤ 1 := by
        have h2t_r : 2 * (t : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ 3 * m)
        rw [div_le_one (by positivity)]; linarith
      simpa only [Nat.cast_ofNat] using pow_le_pow_of_le_one (by positivity) hle1 (by omega)
    have hcard_sum : Fintype.card (Fin (2 * m) ⊕ Fin (2 * m)) = 4 * m := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hbadCt : ((badCt t).card : ℝ) ≤ (Fintype.card (Omega m) : ℝ) *
        ((((4 * m).choose t * (3 * m).choose (t - 1) : ℕ) : ℝ) *
          ((t : ℝ) / ((3 : ℝ) * (m : ℝ))) ^ (18 * t)) := by
      calc ((badCt t).card : ℝ)
          ≤ ∑ W ∈ (Finset.univ : Finset (Fin (2 * m) ⊕ Fin (2 * m))).powersetCard t,
              ∑ S ∈ (Finset.univ : Finset (Fin (3 * m))).powersetCard (t - 1),
                ((E (splitLeft W) (splitRight W) S).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
        _ ≤ ∑ _W ∈ (Finset.univ : Finset (Fin (2 * m) ⊕ Fin (2 * m))).powersetCard t,
              ∑ _S ∈ (Finset.univ : Finset (Fin (3 * m))).powersetCard (t - 1),
                ((Fintype.card (Omega m) : ℝ) * ((t : ℝ) / ((3 : ℝ) * (m : ℝ))) ^ (18 * t)) :=
            Finset.sum_le_sum fun W hW ↦ Finset.sum_le_sum fun S hS ↦ hE_bound W hW S hS
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              hcard_sum, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have htm : (t : ℝ) / m ≤ 3 / 2 := by
      have h2t_r : 2 * (t : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ 3 * m)
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]; linarith
    have hpow := choose_mul_choose_pred_pow_le (p := 1 / 4) hm (by omega : 1 ≤ t)
      (a := 3) (b := 4) (c := 3) (by omega) (by omega) htm (by norm_num)
    simpa only [Nat.cast_ofNat] using
      hbadCt.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  have hgeom : ∑ t ∈ Finset.Icc 2 L, (1 / 4 : ℝ) ^ t ≤ 1 / 4 := by
    have hle : ∑ t ∈ Finset.Icc 2 L, (1 / 4 : ℝ) ^ t ≤
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 2 L, (1 / 2 : ℝ) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [show (1 / 4 : ℝ) ^ t = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ t)).trans_eq
          (pow_one _)) (by positivity)
    exact hle.trans ((mul_le_mul_of_nonneg_left (sum_Icc_two_half_pow_le L) (by norm_num)).trans
      (by norm_num))
  calc ((badC m).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 2 L, ((badCt t).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.Icc 2 L, (Fintype.card (Omega m) : ℝ) * (1 / 4 : ℝ) ^ t :=
        Finset.sum_le_sum hterm_t
    _ ≤ (Fintype.card (Omega m) : ℝ) * (1 / 4 : ℝ) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)

private lemma exists_good_omega {m : ℕ} (hm : 10 ≤ m) :
    ∃ ω : Omega m, ω ∉ badA m ∧ ω ∉ badB m ∧ ω ∉ badC m := by
  have hm1 : 1 ≤ m := by omega
  have hOmega_pos : (0 : ℝ) < (Fintype.card (Omega m) : ℝ) := by rw [card_omega m]; positivity
  have h1 := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_union_le _ (badC m)).trans
    (Nat.add_le_add_right (Finset.card_union_le (badA m) (badB m)) _))
  push_cast at h1
  have hbad_lt : ((badA m ∪ badB m ∪ badC m).card : ℝ) < (Fintype.card (Omega m) : ℝ) := by
    have h2 := add_le_add (add_le_add (badA_card_le hm1) (badB_card_le hm)) (badC_card_le hm1)
    linarith
  have hcard_lt : (badA m ∪ badB m ∪ badC m).card < (Finset.univ : Finset (Omega m)).card := by
    rw [Finset.card_univ]; exact Nat.cast_lt.mp hbad_lt
  obtain ⟨ω, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_union, not_or] at hnot
  exact ⟨ω, hnot.1.1, hnot.1.2, hnot.2⟩

private lemma matching_of_good_omega {m : ℕ} (ω : Omega m)
    (hB : ω ∉ badB m) (hC : ω ∉ badC m)
    (W : Finset (V1 m)) (hYW : Y1 m ⊆ W) (hWsub : W ⊆ Y1 m ∪ Z1 m) (hWcard : W.card = 3 * m) :
    ∃ mat : ↥(X1 m) ≃ ↥W, ∀ x : ↥(X1 m), (graphOfOmega m ω).Adj x.val (mat x).val := by
  classical
  let G := graphOfOmega m ω
  have hhall : ∀ A : Finset ↥(X1 m),
      A.card ≤ (Finset.univ.filter (fun w : ↥W ↦ ∃ a ∈ A, G.Adj a.val w.val)).card := by
    intro A
    let S : Finset (Fin (3 * m)) :=
      Finset.univ.filter (fun x ↦ ∃ h : Sum.inl x ∈ X1 m, ⟨_, h⟩ ∈ A)
    have hScard : S.card = A.card := Finset.card_bij
      (fun x _ ↦ ⟨Sum.inl x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2.choose_spec)
      (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h))
      (fun ⟨v, hv⟩ ha ↦ by rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
                           exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ha⟩, rfl⟩)
    let NW : Finset (V1 m) := W.filter (fun w ↦ ∃ x ∈ S, G.Adj (Sum.inl x) w)
    have hNWcard : NW.card =
        (Finset.univ.filter (fun w : ↥W ↦ ∃ a ∈ A, G.Adj a.val w.val)).card :=
      Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
        (fun _ hw ↦ by
          rcases (Finset.mem_filter.mp hw).2 with ⟨x, hxS, hadj⟩
          rcases (Finset.mem_filter.mp hxS).2 with ⟨hx1, ha⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inl x, hx1⟩, ha, hadj⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨w, hw⟩ hmem ↦ by
          rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨_, hv⟩, ha, hadj⟩
          rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
          exact ⟨w, Finset.mem_filter.mpr
            ⟨hw, x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ha⟩, hadj⟩, rfl⟩)
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [← hScard, h0]; exact Nat.zero_le _
    · by_cases hsmall : S.card ≤ (3 * m + 1) / 2
      · have hS_le_Y : S.card ≤ (S.biUnion (crossY m ω)).card := le_of_not_gt fun hlt ↦
          hB (by simpa only [badB, Finset.mem_filter, Finset.mem_univ, true_and] using
            ⟨S, hpos, hsmall, hlt⟩)
        rw [← hScard, ← hNWcard]
        refine hS_le_Y.trans (Finset.card_le_card_of_injOn (fun y ↦ Sum.inr (Sum.inl y)) ?_
          (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)))
        intro y hy; rcases Finset.mem_biUnion.mp hy with ⟨x, hxS, hy'⟩
        exact Finset.mem_filter.mpr ⟨hYW (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          x, hxS, (Finset.mem_filter.mp hy').2⟩
      · by_contra hlt
        have hNW_lt : NW.card < S.card := by rw [hScard, hNWcard]; exact Nat.lt_of_not_le hlt
        have hS_le_3m : S.card ≤ 3 * m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have hW_sdiff : 3 * m + 1 - S.card ≤ (W \ NW).card := by
          rw [Finset.card_sdiff_of_subset (show NW ⊆ W from Finset.filter_subset _ W), hWcard]
          omega
        obtain ⟨T, hTW, hTcard⟩ := Finset.exists_subset_card_eq hW_sdiff
        let TY : Finset (Fin (2 * m)) := Finset.univ.filter (fun y ↦ Sum.inr (Sum.inl y) ∈ T)
        let TZ : Finset (Fin (2 * m)) := Finset.univ.filter (fun z ↦ Sum.inr (Sum.inr z) ∈ T)
        have hT_split : TY.card + TZ.card = T.card := by
          have hTsub : T ⊆ Y1 m ∪ Z1 m := fun v hv ↦ hWsub (Finset.mem_sdiff.mp (hTW hv)).1
          let inlY : Fin (2 * m) → V1 m := fun y ↦ Sum.inr (Sum.inl y)
          let inrZ : Fin (2 * m) → V1 m := fun z ↦ Sum.inr (Sum.inr z)
          have hdisj : Disjoint (TY.image inlY) (TZ.image inrZ) :=
            Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, hh⟩; cases hh
          have hunion : TY.image inlY ∪ TZ.image inrZ = T := by
            ext v; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, TY, TZ, inlY, inrZ]
            refine ⟨by rintro (⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩) <;> assumption, fun hv ↦ ?_⟩
            rcases Finset.mem_union.mp (hTsub hv) with hy | hz
            · rcases Finset.mem_image.mp hy with ⟨y, _, rfl⟩; exact Or.inl ⟨y, hv, rfl⟩
            · rcases Finset.mem_image.mp hz with ⟨z, _, rfl⟩; exact Or.inr ⟨z, hv, rfl⟩
          rw [← Finset.card_image_of_injective (f := inlY) TY
              (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
            ← Finset.card_image_of_injective (f := inrZ) TZ
              (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
            ← Finset.card_union_of_disjoint hdisj, hunion]
        have hNT_sub : TY.biUnion (crossXYInv m ω) ∪ TZ.biUnion (crossXZInv m ω) ⊆
            Finset.univ \ S := by
          intro x hx; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS ↦ ?_⟩
          rcases Finset.mem_union.mp hx with hxY | hxZ
          · rcases Finset.mem_biUnion.mp hxY with ⟨y, hyTY, hxy⟩
            have hy := hTW (Finset.mem_filter.mp hyTY).2
            exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hy).1, x, hxS, (Finset.mem_filter.mp hxy).2⟩)
          · rcases Finset.mem_biUnion.mp hxZ with ⟨z, hzTZ, hxz⟩
            have hz := hTW (Finset.mem_filter.mp hzTZ).2
            exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hz).1, x, hxS, (Finset.mem_filter.mp hxz).2⟩)
        have hNT_lt : (TY.biUnion (crossXYInv m ω) ∪ TZ.biUnion (crossXZInv m ω)).card <
            TY.card + TZ.card := by
          have h1 : (Finset.univ \ S : Finset (Fin (3 * m))).card = 3 * m - S.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              Fintype.card_fin]
          have h2 := Finset.card_le_card hNT_sub; omega
        exact hC (by simpa only [badC, Finset.mem_filter, Finset.mem_univ, true_and] using
          ⟨TY, TZ, by omega, by omega, hNT_lt⟩)
  obtain ⟨f, hfinj, hfadj⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective
      (fun (a : ↥(X1 m)) (w : ↥W) ↦ G.Adj a.val w.val)).mp hhall
  have hX1card : (X1 m).card = 3 * m := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hX1card, hWcard]⟩), fun a ↦ hfadj a⟩

private lemma card_filter_mem_sub {α : Type*} [DecidableEq α] (A U : Finset α) (hAU : A ⊆ U) :
    (Finset.univ.filter (fun u : ↥U ↦ u.val ∈ A)).card = A.card :=
  Finset.card_bij (fun u _ ↦ u.val) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, hAU hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)

private lemma disjoint_filter_mem {α : Type*} [DecidableEq α] {A B U : Finset α}
    (h : Disjoint A B) :
    Disjoint (Finset.univ.filter (fun u : ↥U ↦ u.val ∈ A))
      (Finset.univ.filter (fun u : ↥U ↦ u.val ∈ B)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.disjoint_left.mp h (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma induced_of_good_omega {m r : ℕ} (hr : r ≤ m) (ω : Omega m)
    [DecidableRel (graphOfOmega m ω).Adj]
    (hA : ω ∉ badA m) (hB : ω ∉ badB m) (hC : ω ∉ badC m) (hm : 10 ≤ m) :
    ∃ (Zsub : Finset (V1 m)),
      let U : Finset (V1 m) := X1 m ∪ Y1 m ∪ Zsub
      ((graphOfOmega m ω).induce (U : Set (V1 m))).IsRobustlyMatchableBipartite
        (Finset.univ.filter (fun u : ↥U ↦ u.val ∈ X1 m))
        (Finset.univ.filter (fun u : ↥U ↦ u.val ∈ Y1 m))
        (Finset.univ.filter (fun u : ↥U ↦ u.val ∈ Zsub)) m r := by
  classical
  let G := graphOfOmega m ω
  have hZ1card : (Z1 m).card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨Zsub, hZsub, hZsub_card⟩ :=
    Finset.exists_subset_card_eq (show m + r ≤ (Z1 m).card by omega)
  refine ⟨Zsub, ?_⟩
  let U : Finset (V1 m) := X1 m ∪ Y1 m ∪ Zsub
  let B_ind : SimpleGraph ↥U := G.induce (U : Set (V1 m))
  let X' : Finset ↥U := Finset.univ.filter (fun u ↦ u.val ∈ X1 m)
  let Y' : Finset ↥U := Finset.univ.filter (fun u ↦ u.val ∈ Y1 m)
  let Z' : Finset ↥U := Finset.univ.filter (fun u ↦ u.val ∈ Zsub)
  have hdXY1 : Disjoint (X1 m) (Y1 m) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hdXZ1 : Disjoint (X1 m) (Z1 m) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hdYZ1 : Disjoint (Y1 m) (Z1 m) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hX'card : X'.card = 3 * m :=
    (card_filter_mem_sub (X1 m) U (Finset.subset_union_left.trans Finset.subset_union_left)).trans
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin])
  have hY'card : Y'.card = 2 * m :=
    (card_filter_mem_sub (Y1 m) U (Finset.subset_union_right.trans Finset.subset_union_left)).trans
      (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
        Finset.card_univ, Fintype.card_fin])
  have hZ'card : Z'.card = m + r :=
    (card_filter_mem_sub Zsub U Finset.subset_union_right).trans hZsub_card
  have hdXY' : Disjoint X' Y' := disjoint_filter_mem hdXY1
  have hdXZ' : Disjoint X' Z' := disjoint_filter_mem (hdXZ1.mono_right hZsub)
  have hdYZ' : Disjoint Y' Z' := disjoint_filter_mem (hdYZ1.mono_right hZsub)
  have huniv' : X' ∪ Y' ∪ Z' = Finset.univ := by
    ext ⟨v, hv⟩
    simp only [X', Y', Z', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    simpa [U, Finset.mem_union, or_assoc] using hv
  have hadj' : ∀ u v : ↥U, B_ind.Adj u v →
      (u ∈ X' ∧ v ∈ Y' ∪ Z') ∨ (u ∈ Y' ∪ Z' ∧ v ∈ X') := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have hnotX : ∀ {w : Fin (2 * m) ⊕ Fin (2 * m)}, Sum.inr w ∉ X1 m := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨_, _, hh⟩; cases hh
    have hYZ : ∀ {w : V1 m} (hwU : w ∈ U), w ∈ Y1 m ∪ Zsub → (⟨w, hwU⟩ : ↥U) ∈ Y' ∪ Z' :=
      fun _ h ↦ (Finset.mem_union.mp h).elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        (fun h1 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    have hu_in : u ∈ X1 m ∨ u ∈ Y1 m ∪ Zsub := by simpa [U, Finset.mem_union, or_assoc] using hu
    have hv_in : v ∈ X1 m ∨ v ∈ Y1 m ∪ Zsub := by simpa [U, Finset.mem_union, or_assoc] using hv
    have memX : ∀ x : Fin (3 * m), Sum.inl x ∈ X1 m :=
      fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have memY : ∀ y : Fin (2 * m), Sum.inr (Sum.inl y) ∈ Y1 m :=
      fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases u with x | y | z <;> rcases v with x' | y' | z'
    · exact False.elim huv
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, memX x⟩,
        hYZ hv (Finset.mem_union_left _ (memY y'))⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, memX x⟩,
        hYZ hv (hv_in.resolve_left hnotX)⟩
    · exact Or.inr ⟨hYZ hu (Finset.mem_union_left _ (memY y)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, memX x'⟩⟩
    · exact False.elim huv
    · exact False.elim huv
    · exact Or.inr ⟨hYZ hu (hu_in.resolve_left hnotX),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, memX x'⟩⟩
    · exact False.elim huv
    · exact False.elim huv
  have hdeg_low : ∀ u : ↥U, 2 ≤ B_ind.degree u := by
    intro ⟨u, hu⟩
    have hXmem : ∀ x : Fin (3 * m), Sum.inl x ∈ U := fun x ↦ Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have hYmem : ∀ y : Fin (2 * m), Sum.inr (Sum.inl y) ∈ U := fun y ↦ Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
    have hu_cases : u ∈ X1 m ∨ u ∈ Y1 m ∨ u ∈ Zsub := by
      simpa [U, Finset.mem_union, or_assoc] using hu
    rcases hu_cases with hx | hy | hz
    · rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
      have hnotA : 2 ≤ (crossY m ω x).card := by_contra fun hlt ↦
        hA (by simpa only [badA, Finset.mem_filter, Finset.mem_univ, true_and] using
          ⟨x, Nat.lt_of_not_le hlt⟩)
      rw [← card_neighborFinset_eq_degree]
      exact hnotA.trans (Finset.card_le_card_of_injOn (fun y ↦ ⟨Sum.inr (Sum.inl y), hYmem y⟩)
        (fun _ hy ↦ (B_ind.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))))
    · rcases Finset.mem_image.mp hy with ⟨y, _, rfl⟩; rw [← card_neighborFinset_eq_degree]
      exact (two_le_card_crossXYInv m ω y).trans (Finset.card_le_card_of_injOn
        (fun x ↦ ⟨Sum.inl x, hXmem x⟩)
        (fun _ hx ↦ (B_ind.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)))
    · rcases Finset.mem_image.mp (hZsub hz) with ⟨z, _, rfl⟩; rw [← card_neighborFinset_eq_degree]
      exact (two_le_card_crossXZInv m ω z).trans (Finset.card_le_card_of_injOn
        (fun x ↦ ⟨Sum.inl x, hXmem x⟩)
        (fun _ hx ↦ (B_ind.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)))
  have hne : Nonempty ↥U := by
    obtain ⟨u, _⟩ := Finset.card_pos.mp (by rw [hX'card]; omega : 0 < X'.card); exact ⟨u⟩
  have hmin : 2 ≤ B_ind.minDegree := B_ind.le_minDegree_of_forall_le_degree _ hdeg_low
  have hmax : B_ind.maxDegree ≤ 40 := B_ind.maxDegree_le_of_forall_degree_le _ fun u ↦ by
    have hdeg_le : B_ind.degree u ≤ G.degree u.val := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun v hv ↦ (G.mem_neighborFinset _ _).mpr
          ((B_ind.mem_neighborFinset _ _).mp (Finset.mem_coe.mp hv)))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    exact hdeg_le.trans ((graphOfOmega_degree_le m ω u.val).trans (by omega))
  have hmatch : ∀ Z'_sub ⊆ Z', Z'_sub.card = r →
      ∃ mat : ↥X' ≃ ↥(Y' ∪ (Z' \ Z'_sub)), ∀ x : ↥X', B_ind.Adj x.val (mat x).val := by
    intro Z'_sub hZ'sub hZ'sub_card
    let W : Finset (V1 m) := (Y' ∪ (Z' \ Z'_sub)).image Subtype.val
    have hYW : Y1 m ⊆ W := fun v hv ↦ Finset.mem_image.mpr
      ⟨⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ hv)⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), rfl⟩
    have hWsub : W ⊆ Y1 m ∪ Z1 m := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨⟨w, _⟩, hmem, rfl⟩
      rcases Finset.mem_union.mp hmem with hwY | hwZ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hwY).2
      · exact Finset.mem_union_right _ (hZsub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwZ).1).2)
    have hWcard : W.card = 3 * m := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_union_of_disjoint (hdYZ'.mono_right Finset.sdiff_subset), hY'card,
        Finset.card_sdiff_of_subset hZ'sub, hZ'card, hZ'sub_card]; omega
    obtain ⟨mat₁, hmat₁⟩ := matching_of_good_omega ω hB hC W hYW hWsub hWcard
    let eX' : ↥X' ≃ ↥(X1 m) :=
      { toFun := fun x ↦ ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩
        invFun := fun x ↦ ⟨⟨x.val, Finset.mem_union_left _ (Finset.mem_union_left _ x.property)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eW' : ↥W ≃ ↥(Y' ∪ (Z' \ Z'_sub)) :=
      { toFun := fun w ↦
          let hU : w.val ∈ U := by
            rcases Finset.mem_image.mp w.property with ⟨u, _, huw⟩; exact huw ▸ u.property
          ⟨⟨w.val, hU⟩, by
            rcases Finset.mem_image.mp w.property with ⟨u, hu, huw⟩
            have hueq : u = ⟨w.val, hU⟩ := Subtype.ext huw; rw [← hueq]; exact hu⟩
        invFun := fun u ↦ ⟨u.val.val, Finset.mem_image_of_mem _ u.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact ⟨(eX'.trans mat₁).trans eW', fun x ↦ hmat₁ (eX' x)⟩
  exact (isRobustlyMatchableBipartite_iff _ _ _ _ _ _).mpr
    ⟨hdXY', hdXZ', hdYZ', huniv', hadj', hX'card, hY'card, hZ'card, hmin, hmax, hmatch⟩

/-- **Quantitative discrete existence (`m ≥ 10`, `r ≤ m`):** For every `m ≥ 10` and every `r ≤ m`,
there exists a robustly matchable bipartite graph template on `Fin (6 * m + r)` with parameters
`(m, r)`. -/
theorem exists_robustlyMatchableBipartite_of_ten_le {m r : ℕ} (hm : 10 ≤ m) (hr : r ≤ m) :
    ∃ (B : SimpleGraph (Fin (6 * m + r))) (_ : DecidableRel B.Adj)
      (X Y Z : Finset (Fin (6 * m + r))),
      IsRobustlyMatchableBipartite B X Y Z m r := by
  classical
  obtain ⟨ω, hA, hB, hC⟩ := exists_good_omega hm
  obtain ⟨Zsub, hB_ind⟩ := induced_of_good_omega hr ω hA hB hC hm
  let B_ind := (graphOfOmega m ω).induce ((X1 m ∪ Y1 m ∪ Zsub : Finset (V1 m)) : Set (V1 m))
  let e := Fintype.equivFinOfCardEq hB_ind.card_univ
  let B : SimpleGraph (Fin (6 * m + r)) :=
    { Adj := fun a b ↦ B_ind.Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ B_ind.ne_of_adj h rfl⟩ }
  let φ : B_ind ≃g B :=
    { toEquiv := e, map_rel_iff' := fun {u v} ↦ by
        change B_ind.Adj (e.symm (e u)) (e.symm (e v)) ↔ B_ind.Adj u v; simp }
  exact ⟨B, inferInstance,
    (Finset.univ.filter (fun u : ↥(X1 m ∪ Y1 m ∪ Zsub) ↦ u.val ∈ X1 m)).map φ.toEquiv.toEmbedding,
    (Finset.univ.filter (fun u : ↥(X1 m ∪ Y1 m ∪ Zsub) ↦ u.val ∈ Y1 m)).map φ.toEquiv.toEmbedding,
    (Finset.univ.filter (fun u : ↥(X1 m ∪ Y1 m ∪ Zsub) ↦ u.val ∈ Zsub)).map φ.toEquiv.toEmbedding,
    (Iso.isRobustlyMatchableBipartite_map φ).mpr hB_ind⟩

/-- **Existence for `r ≤ m`:** For all sufficiently large `m` (`m ≥ 10`) and every `r ≤ m`, there
exists a robustly matchable bipartite graph template on `Fin (6 * m + r)` with parameters
`(m, r)`. -/
theorem exists_robustlyMatchableBipartite_of_le :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m r : ℕ}, m₀ ≤ m → r ≤ m →
      ∃ (B : SimpleGraph (Fin (6 * m + r))) (_ : DecidableRel B.Adj)
        (X Y Z : Finset (Fin (6 * m + r))),
        IsRobustlyMatchableBipartite B X Y Z m r := by
  exact ⟨10, by omega, fun hm hr ↦ exists_robustlyMatchableBipartite_of_ten_le hm hr⟩

/-- **Montgomery / Nenadov–Pehova robustly matchable bipartite graphs (`0 < β ≤ 1`):**
For every `0 < β ≤ 1` and all sufficiently large `m`, there exists a robustly matchable bipartite
graph template on `Fin (6 * m + ⌊β * m⌋₊)` with `r = ⌊β * m⌋₊`. -/
theorem exists_robustlyMatchableBipartite :
    ∀ {β : ℝ}, 0 < β → β ≤ 1 →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
        ∃ (B : SimpleGraph (Fin (6 * m + ⌊β * m⌋₊))) (_ : DecidableRel B.Adj)
          (X Y Z : Finset (Fin (6 * m + ⌊β * m⌋₊))),
          IsRobustlyMatchableBipartite B X Y Z m ⌊β * m⌋₊ := by
  intro β hβ0 hβ1
  obtain ⟨m₀, hm₀1, hm₀⟩ := exists_robustlyMatchableBipartite_of_le
  refine ⟨m₀, hm₀1, fun {m} hm ↦ ?_⟩
  have hfloor : ⌊β * (m : ℝ)⌋₊ ≤ m := Nat.cast_le.mp
    ((Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg m))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg m) hβ1))
  exact hm₀ hm hfloor

end ProbabilisticCounting

end SimpleGraph
