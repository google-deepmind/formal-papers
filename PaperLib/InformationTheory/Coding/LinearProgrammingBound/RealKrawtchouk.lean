module

public import PaperLib.InformationTheory.Coding.EntropyTail
public import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Real-Parameter Krawtchouk Polynomials, Krein Linearization, and First LP Bound

This module develops real-parameter Krawtchouk evaluations `Real.krawtchoukEval`, their Boolean
subset-sum representation, the three-term recurrence for arbitrary real parameters
$q \in \mathbb{R}$, explicit nonnegative Krein linearization coefficients
`Real.krawtchoukKreinCoeff` for $q \ge 2$, the real-base Hamming ball volume entropy bound
`Real.sum_choose_mul_rpow_le_qaryEntropyReal` for every real base $s > 1$, and the first
linear-programming bound function `Real.lp1Bound` with its involutive argument `Real.lp1Arg`.

## Main declarations

* `Real.krawtchoukEval`, `Real.krawtchoukEval_def`, `Real.krawtchoukEval_natCast`,
  `Real.krawtchoukEval_zero_deg`, `Real.krawtchoukEval_zero_wt`,
  `Real.krawtchoukEval_eq_zero_of_lt`, `Real.krawtchoukEval_eq_sum_powersetCard`,
  `Real.krawtchoukEval_three_term`.
* `Real.krawtchoukKreinCoeff`, `Real.krawtchoukKreinCoeff_def`,
  `Real.krawtchoukKreinCoeff_zero_left`, `Real.krawtchoukKreinCoeff_nonneg`,
  `Real.krawtchoukKreinCoeff_zero_right`, `Real.krawtchoukEval_mul_krawtchoukEval`.
* `Real.sum_choose_mul_rpow_le_qaryEntropyReal`.
* `Real.lp1Arg`, `Real.lp1Arg_def`, `Real.lp1Arg_zero`, `Real.lp1Arg_plotkinThreshold`,
  `Real.lp1Arg_mem_Icc`, `Real.lp1Arg_invol`, `Real.lp1Arg_strictAntiOn`,
  `Real.lp1Arg_continuous`, `Real.lp1Arg_continuousOn`, `Real.lp1Bound`, `Real.lp1Bound_def`,
  `Real.lp1Bound_zero`, `Real.lp1Bound_plotkinThreshold`, `Real.lp1Bound_nonneg`,
  `Real.lp1Bound_pos`, `Real.lp1Bound_le_one`, `Real.lp1Bound_strictAntiOn`,
  `Real.lp1Bound_continuous`, `Real.lp1Bound_continuousOn`.

## References

* Stefano Della Fiore, Marco Dalai, *Bounds on $k$-hash distances and rates of linear codes*,
  arXiv:2505.05239 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set

namespace Real

/-! ### 1. Real-Parameter Krawtchouk Evaluations and Three-Term Recurrence -/

section RealKrawtchouk

/-- Real-parameter Krawtchouk evaluation $K_j^{(q, n)}(w)$ of degree `j` and weight `w` at length
`n` and real alphabet parameter `q`. -/
@[pp_nodot]
noncomputable def krawtchoukEval (q : ℝ) (n j w : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ a * (q - 1) ^ (j - a) * (w.choose a : ℝ) * ((n - w).choose (j - a) : ℝ)

/-- Definitional expansion of `Real.krawtchoukEval`. -/
theorem krawtchoukEval_def (q : ℝ) (n j w : ℕ) :
    krawtchoukEval q n j w =
      ∑ a ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ a * (q - 1) ^ (j - a) * (w.choose a : ℝ) * ((n - w).choose (j - a) : ℝ) :=
  rfl

/-- At natural-number alphabet parameters `q`, `Real.krawtchoukEval` agrees with the integer
Krawtchouk evaluation `(TauCeti.krawtchouk q n j w : ℝ)`. -/
@[simp, grind =]
theorem krawtchoukEval_natCast (q n j w : ℕ) :
    krawtchoukEval (q : ℝ) n j w = (TauCeti.krawtchouk q n j w : ℝ) := by
  rw [krawtchoukEval_def, TauCeti.krawtchouk_def]
  push_cast
  rfl

/-- The degree-zero Krawtchouk evaluation equals `1`. -/
@[simp, grind =]
theorem krawtchoukEval_zero_deg (q : ℝ) (n w : ℕ) : krawtchoukEval q n 0 w = 1 := by
  simp [krawtchoukEval_def]

/-- At weight `w = 0`, `krawtchoukEval q n j 0 = (n.choose j : ℝ) * (q - 1) ^ j`. -/
@[simp, grind =]
theorem krawtchoukEval_zero_wt (q : ℝ) (n j : ℕ) :
    krawtchoukEval q n j 0 = (n.choose j : ℝ) * (q - 1) ^ j := by
  rw [krawtchoukEval_def, Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro a _ ha0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha0)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

/-- Krawtchouk evaluations vanish when `w ≤ n < j`. -/
@[simp]
theorem krawtchoukEval_eq_zero_of_lt (q : ℝ) {n j w : ℕ} (hw : w ≤ n) (hj : n < j) :
    krawtchoukEval q n j w = 0 := by
  rw [krawtchoukEval_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases hwa : w < a
  · simp [Nat.choose_eq_zero_of_lt hwa]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n - w < j - a)]

private lemma exists_bool_card_filter_eq {n w : ℕ} (hw : w ≤ n) :
    ∃ x : Fin n → Bool, (Finset.univ.filter fun a ↦ x a = true).card = w := by
  refine ⟨fun a ↦ decide (a.val < w), ?_⟩
  suffices (Finset.univ.filter fun a : Fin n ↦ decide (a.val < w) = true).card =
      (Finset.range w).card by simpa using this
  refine Finset.card_bij (fun a _ ↦ a.val) (fun a ha ↦ ?_)
    (fun a₁ _ a₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
    exact Finset.mem_range.mpr ha
  · have hkw : k < w := Finset.mem_range.mp hk
    exact ⟨⟨k, hkw.trans_le hw⟩, by simp [hkw], rfl⟩

/-- Boolean subset-sum representation of `Real.krawtchoukEval`: for any `x : Fin n → Bool` with
exactly `w` coordinates equal to `true`, `krawtchoukEval q n j w` equals the sum over all
`j`-element subsets `S ⊆ Fin n` of `∏ a ∈ S, (if x a then -1 else q - 1)`. -/
theorem krawtchoukEval_eq_sum_powersetCard (q : ℝ) {n : ℕ} (j w : ℕ) (x : Fin n → Bool)
    (hx : (Finset.univ.filter fun a ↦ x a = true).card = w) :
    krawtchoukEval q n j w =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∏ a ∈ S, (if x a then (-1 : ℝ) else q - 1) := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter fun a ↦ x a = true
  have hDc : Dᶜ.card = n - w := by rw [Finset.card_compl, Fintype.card_fin, hx]
  have hprod : ∀ S : Finset (Fin n),
      (∏ a ∈ S, if x a then (-1 : ℝ) else q - 1) =
        (-1 : ℝ) ^ (S ∩ D).card * (q - 1) ^ (S \ D).card := fun S ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun a ↦ x a = true),
      show S.filter (fun a ↦ x a = true) = S ∩ D by ext a; simp [D],
      show S.filter (fun a ↦ ¬ x a = true) = S \ D by ext a; simp [D]]
    have hp1 : (∏ a ∈ S ∩ D, if x a then (-1 : ℝ) else q - 1) = (-1 : ℝ) ^ (S ∩ D).card := by
      calc
        (∏ a ∈ S ∩ D, if x a then (-1 : ℝ) else q - 1) = ∏ _a ∈ S ∩ D, (-1 : ℝ) :=
          Finset.prod_congr rfl fun a ha ↦ by
            simp [(Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2]
        _ = (-1 : ℝ) ^ (S ∩ D).card := Finset.prod_const _
    have hp2 : (∏ a ∈ S \ D, if x a then (-1 : ℝ) else q - 1) = (q - 1) ^ (S \ D).card := by
      calc
        (∏ a ∈ S \ D, if x a then (-1 : ℝ) else q - 1) = ∏ _a ∈ S \ D, (q - 1) :=
          Finset.prod_congr rfl fun a ha ↦ by
            have hnot : x a = false := by simpa [D] using (Finset.mem_sdiff.mp ha).2
            simp [hnot]
        _ = (q - 1) ^ (S \ D).card := Finset.prod_const _
    rw [hp1, hp2]
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) ↦ (S ∩ D).card)
      (t := Finset.range (j + 1)) (fun S hS ↦ Finset.mem_range.mpr (by
        have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
        have hle : (S ∩ D).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        omega))]
  rw [krawtchoukEval_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hcongr :
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S ↦ (S ∩ D).card = a),
        (-1 : ℝ) ^ (S ∩ D).card * (q - 1) ^ (S \ D).card =
      ∑ _S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S ↦ (S ∩ D).card = a),
        (-1 : ℝ) ^ a * (q - 1) ^ (j - a) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSc : S.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hSa : (S ∩ D).card = a := (Finset.mem_filter.mp hS).2
    have hSd := Finset.card_sdiff_add_card_inter S D
    rw [hSa, show (S \ D).card = j - a by omega]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S ↦ (S ∩ D).card = a)).card =
        (D.powersetCard a ×ˢ Dᶜ.powersetCard (j - a)).card := by
    refine Finset.card_bij (fun S _ ↦ (S ∩ D, S \ D)) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_)
      (fun p hp ↦ ?_)
    · have hSc : S.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hSa : (S ∩ D).card = a := (Finset.mem_filter.mp hS).2
      have hSd := Finset.card_sdiff_add_card_inter S D
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSa⟩,
        Finset.mem_powersetCard.mpr ⟨fun i hi ↦
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, by dsimp; omega⟩⟩
    · have h1 : S₁ ∩ D = S₂ ∩ D := congrArg Prod.fst hEq
      have h2 : S₁ \ D = S₂ \ D := congrArg Prod.snd hEq
      rw [← Finset.sdiff_union_inter S₁ D, ← Finset.sdiff_union_inter S₂ D, h1, h2]
    · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
      have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        Finset.mem_compl.mp (hsub2 hi2) (hsub1 hi1)
      have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hinter : (p.1 ∪ p.2) ∩ D = p.1 := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨by rintro ⟨h1 | h2, hD⟩; exacts [h1, absurd hD (Finset.mem_compl.mp (hsub2 h2))],
          fun h1 ↦ ⟨Or.inl h1, hsub1 h1⟩⟩
      have hsdiff : (p.1 ∪ p.2) \ D = p.2 := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨by rintro ⟨h1 | h2, hD⟩; exacts [absurd (hsub1 h1) hD, h2],
          fun h2 ↦ ⟨Or.inr h2, Finset.mem_compl.mp (hsub2 h2)⟩⟩
      refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega⟩,
        by rw [hinter, hcard1]⟩, Prod.ext hinter hsdiff⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hx, hDc]
  push_cast; ring

private lemma kernel_sq (q : ℝ) (b : Bool) :
    (if b then (-1 : ℝ) else q - 1) * (if b then (-1 : ℝ) else q - 1) =
      (q - 1) + (q - 2) * (if b then (-1 : ℝ) else q - 1) := by
  cases b <;> simp <;> ring

private lemma sum_powersetCard_insert_prod {n : ℕ} (j : ℕ) (f : Fin n → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ a ∈ Sᶜ, ∏ b ∈ insert a S, f b =
      (j + 1 : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∏ b ∈ T, f b := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard
  rw [Finset.sum_sigma' (P j) (fun S ↦ Sᶜ) (fun S a ↦ ∏ b ∈ insert a S, f b)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Σ _ : Finset (Fin n), Fin n ↦ insert p.2 p.1) (t := P (j + 1))
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hp.2, hp.1.2]⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTcard : T.card = j + 1 := (Finset.mem_powersetCard.mp hT).2
  have hcongr :
      ∑ p ∈ ((P j).sigma fun S ↦ Sᶜ).filter (fun p ↦ insert p.2 p.1 = T),
        ∏ b ∈ insert p.2 p.1, f b =
      ∑ _p ∈ ((P j).sigma fun S ↦ Sᶜ).filter (fun p ↦ insert p.2 p.1 = T), ∏ b ∈ T, f b :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((P j).sigma fun S ↦ Sᶜ).filter (fun p ↦ insert p.2 p.1 = T)).card = T.card := by
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        rw [← (Finset.mem_filter.mp hp).2]
        exact Finset.mem_insert_self _ _)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_compl] at hp₁ hp₂
        have h1 : p₁.1 = T.erase p₁.2 := by rw [← hp₁.2, Finset.erase_insert hp₁.1.2]
        have h2 : p₂.1 = T.erase p₂.2 := by rw [← hp₂.2, Finset.erase_insert hp₂.1.2]
        cases p₁; cases p₂; dsimp only at hEq h1 h2 ⊢; subst hEq; rw [h1, h2])
      (fun a ha ↦ ⟨⟨T.erase a, a⟩, by
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_compl,
          P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨⟨by rw [Finset.card_erase_of_mem ha, hTcard]; omega, Finset.notMem_erase a T⟩,
          Finset.insert_erase ha⟩, rfl⟩)
  rw [hcard, hTcard, Nat.cast_add, Nat.cast_one]

private lemma sum_powersetCard_erase_prod {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (f : Fin n → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ a ∈ S, ∏ b ∈ S.erase a, f b =
      ((n - j + 1 : ℕ) : ℝ) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (j - 1), ∏ b ∈ U, f b := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard
  rw [Finset.sum_sigma' (P j) (fun S ↦ S) (fun S a ↦ ∏ b ∈ S.erase a, f b)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Σ _ : Finset (Fin n), Fin n ↦ p.1.erase p.2) (t := P (j - 1))
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hp.2, hp.1.2]⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUcard : U.card = j - 1 := (Finset.mem_powersetCard.mp hU).2
  have hcongr :
      ∑ p ∈ ((P j).sigma fun S ↦ S).filter (fun p ↦ p.1.erase p.2 = U),
        ∏ b ∈ p.1.erase p.2, f b =
      ∑ _p ∈ ((P j).sigma fun S ↦ S).filter (fun p ↦ p.1.erase p.2 = U), ∏ b ∈ U, f b :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((P j).sigma fun S ↦ S).filter (fun p ↦ p.1.erase p.2 = U)).card = Uᶜ.card := by
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        rw [Finset.mem_compl, ← (Finset.mem_filter.mp hp).2]
        exact Finset.notMem_erase _ _)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        rw [Finset.mem_filter, Finset.mem_sigma] at hp₁ hp₂
        have h1 : p₁.1 = insert p₁.2 U := by rw [← hp₁.2, Finset.insert_erase hp₁.1.2]
        have h2 : p₂.1 = insert p₂.2 U := by rw [← hp₂.2, Finset.insert_erase hp₂.1.2]
        cases p₁; cases p₂; dsimp only at hEq h1 h2 ⊢; subst hEq; rw [h1, h2])
      (fun a ha ↦ by
        rw [Finset.mem_compl] at ha
        exact ⟨⟨insert a U, a⟩, by
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_insert_self,
            P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨⟨by rw [Finset.card_insert_of_notMem ha, hUcard]; omega, trivial⟩,
            Finset.erase_insert ha⟩, rfl⟩)
  rw [hcard, show Uᶜ.card = n - j + 1 by rw [Finset.card_compl, Fintype.card_fin, hUcard]; omega]

/-- **Three-term recurrence** for real-parameter Krawtchouk evaluations `Real.krawtchoukEval`, valid
for every `q : ℝ`, `j ≤ n`, and `w ≤ n`. -/
theorem krawtchoukEval_three_term (q : ℝ) {n j w : ℕ} (hj : j ≤ n) (hw : w ≤ n) :
    ((n : ℝ) * (q - 1) - q * (w : ℝ)) * krawtchoukEval q n j w =
      (j + 1 : ℝ) * krawtchoukEval q n (j + 1) w +
        (j : ℝ) * (q - 2) * krawtchoukEval q n j w +
        if j = 0 then 0 else ((n - j + 1 : ℕ) : ℝ) * (q - 1) * krawtchoukEval q n (j - 1) w := by
  classical
  obtain ⟨x, hx⟩ := exists_bool_card_filter_eq hw
  let f : Fin n → ℝ := fun a ↦ if x a then (-1 : ℝ) else q - 1
  have hsum_f : ∑ a : Fin n, f a = (n : ℝ) * (q - 1) - q * (w : ℝ) := by
    let D : Finset (Fin n) := Finset.univ.filter fun a ↦ x a = true
    have hDc : (Dᶜ : Finset (Fin n)).card = n - w := by
      rw [Finset.card_compl, Fintype.card_fin, hx]
    rw [← Finset.sum_add_sum_compl D f]
    have h1 : ∑ a ∈ D, f a = -(w : ℝ) := by
      have hc : ∑ a ∈ D, f a = ∑ _a ∈ D, (-1 : ℝ) :=
        Finset.sum_congr rfl fun a ha ↦ by simp [f, (Finset.mem_filter.mp ha).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hx]; ring
    have h2 : ∑ a ∈ Dᶜ, f a = ((n : ℝ) - w) * (q - 1) := by
      have hc : ∑ a ∈ Dᶜ, f a = ∑ _a ∈ Dᶜ, (q - 1) := Finset.sum_congr rfl fun a ha ↦ by
        have hnot : x a = false := Bool.eq_false_iff.mpr (by simpa [D] using Finset.mem_compl.mp ha)
        dsimp only [f]; rw [hnot]; simp
      rw [hc, Finset.sum_const, nsmul_eq_mul, hDc, Nat.cast_sub hw]
    rw [h1, h2]; ring
  have hk_j := krawtchoukEval_eq_sum_powersetCard q j w x hx
  have hk_j1 := krawtchoukEval_eq_sum_powersetCard q (j + 1) w x hx
  nth_rw 1 [hk_j]
  rw [← hsum_f, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ a : Fin n, f a * ∏ b ∈ S, f b =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ a ∈ Sᶜ, ∏ b ∈ insert a S, f b) +
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ a ∈ S, ((q - 1) * (∏ b ∈ S.erase a, f b) + (q - 2) * (∏ b ∈ S, f b))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_add_sum_compl S (fun a ↦ f a * ∏ b ∈ S, f b), add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun a ha ↦ (Finset.prod_insert (Finset.mem_compl.mp ha)).symm
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hprod_eq := (Finset.mul_prod_erase S f ha).symm
      calc
        f a * ∏ b ∈ S, f b = (f a * f a) * ∏ b ∈ S.erase a, f b := by rw [hprod_eq]; ring
        _ = ((q - 1) + (q - 2) * f a) * ∏ b ∈ S.erase a, f b := by rw [kernel_sq q (x a)]
        _ = (q - 1) * (∏ b ∈ S.erase a, f b) + (q - 2) * (∏ b ∈ S, f b) := by
              rw [add_mul, mul_assoc, hprod_eq]
  rw [hsplit, sum_powersetCard_insert_prod j f, ← hk_j1]
  have hmid :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ a ∈ S, ((q - 1) * (∏ b ∈ S.erase a, f b) + (q - 2) * (∏ b ∈ S, f b))) =
      (q - 1) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ a ∈ S, ∏ b ∈ S.erase a, f b) + (j : ℝ) * (q - 2) * krawtchoukEval q n j w := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [hk_j, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]; ring
  rw [hmid]
  split_ifs with hj0
  · subst hj0
    have hzero :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 0,
          ∑ a ∈ S, ∏ b ∈ S.erase a, f b = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        rw [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2, Finset.sum_empty]
    rw [hzero, mul_zero, zero_add]; ring
  · rw [sum_powersetCard_erase_prod (Nat.pos_of_ne_zero hj0) hj f,
      ← krawtchoukEval_eq_sum_powersetCard q (j - 1) w x hx]
    ring

end RealKrawtchouk

/-! ### 2. Explicit Nonnegative Krein Linearization for $q \ge 2$ -/

section KreinLinearization

/-- Explicit Krein linearization coefficient $q_{i, j}^r(q, n)$ for expanding the product
$K_i^{(q, n)}(w) K_j^{(q, n)}(w) = \sum_{r=0}^n q_{i, j}^r(q, n) K_r^{(q, n)}(w)$. Every term is
nonnegative whenever `2 ≤ q`. -/
@[pp_nodot]
noncomputable def krawtchoukKreinCoeff (q : ℝ) (n i j r : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (min i j + 1), ∑ a ∈ Finset.range (c + 1),
    if r = i + j - 2 * c + a then
      (r.choose a * (r - a).choose (i - c) * (n - r).choose (c - a) : ℝ) *
        (q - 1) ^ (c - a) * (q - 2) ^ a
    else 0

/-- Definitional expansion of `Real.krawtchoukKreinCoeff`. -/
theorem krawtchoukKreinCoeff_def (q : ℝ) (n i j r : ℕ) :
    krawtchoukKreinCoeff q n i j r =
      ∑ c ∈ Finset.range (min i j + 1), ∑ a ∈ Finset.range (c + 1),
        if r = i + j - 2 * c + a then
          (r.choose a * (r - a).choose (i - c) * (n - r).choose (c - a) : ℝ) *
            (q - 1) ^ (c - a) * (q - 2) ^ a
        else 0 :=
  rfl

/-- At `i = 0`, `krawtchoukKreinCoeff q n 0 j r` reduces to `if r = j then 1 else 0`. -/
@[simp, grind =]
theorem krawtchoukKreinCoeff_zero_left (q : ℝ) (n j r : ℕ) :
    krawtchoukKreinCoeff q n 0 j r = if r = j then 1 else 0 := by
  simp [krawtchoukKreinCoeff_def]

/-- **Nonnegativity of Krein coefficients**: whenever `2 ≤ q`, `0 ≤ krawtchoukKreinCoeff q n i j r`
for all `n, i, j, r : ℕ`. -/
theorem krawtchoukKreinCoeff_nonneg {q : ℝ} (hq : 2 ≤ q) (n i j r : ℕ) :
    0 ≤ krawtchoukKreinCoeff q n i j r := by
  rw [krawtchoukKreinCoeff_def]
  refine Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
  split_ifs
  · have hq1 : 0 ≤ q - 1 := by linarith
    have hq2 : 0 ≤ q - 2 := by linarith
    positivity
  · exact le_rfl

/-- **Orthogonality coefficient at `r = 0`**:
`krawtchoukKreinCoeff q n i j 0 = if i = j then (n.choose i : ℝ) * (q - 1) ^ i else 0`. -/
theorem krawtchoukKreinCoeff_zero_right (q : ℝ) (n i j : ℕ) :
    krawtchoukKreinCoeff q n i j 0 =
      if i = j then (n.choose i : ℝ) * (q - 1) ^ i else 0 := by
  rw [krawtchoukKreinCoeff_def]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left (by omega)]; simp
      · intro a _ ha0; rw [ite_eq_right (by omega)]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
    · intro c hc hci
      rw [Finset.mem_range, min_self] at hc
      exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (by omega)
    · intro hi_mem; exact absurd (Finset.mem_range.mpr (by simp)) hi_mem
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.mem_range] at hc
    exact ite_eq_right (by omega)

private lemma prod_symmDiff_mul_prod_inter {n : ℕ} (A B : Finset (Fin n)) (f : Fin n → ℝ) :
    (∏ a ∈ A, f a) * (∏ b ∈ B, f b) =
      (∏ a ∈ A \ B, f a) * (∏ b ∈ B \ A, f b) * ∏ c ∈ A ∩ B, (f c * f c) := by
  have hA : (∏ a ∈ A, f a) = (∏ a ∈ A \ B, f a) * (∏ c ∈ A ∩ B, f c) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (∏ b ∈ B, f b) = (∏ b ∈ B \ A, f b) * (∏ c ∈ A ∩ B, f c) := by
    rw [Finset.inter_comm A B, ← Finset.prod_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hA, hB, Finset.prod_mul_distrib]; ring

private lemma krein_triple_card_bij {n i j r c a : ℕ} (hc_le : c ≤ min i j) (ha_le : a ≤ c)
    (hr : r = i + j - 2 * c + a) (R : Finset (Fin n)) (hR : R.card = r) :
    (((((Finset.univ : Finset (Fin n)).powersetCard i ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard j).sigma
          fun p ↦ (p.1 ∩ p.2).powerset).filter
            fun t ↦ (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2 = R ∧
              (t.1.1 ∩ t.1.2).card = c ∧ t.2.card = a).card) =
      r.choose a * (r - a).choose (i - c) * (n - r).choose (c - a) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard
  let T := (P i ×ˢ P j).sigma fun p ↦ (p.1 ∩ p.2).powerset
  let G := (R.powersetCard a).sigma (fun D ↦ (R \ D).powersetCard (i - c)) ×ˢ
    Rᶜ.powersetCard (c - a)
  have hGcard : G.card = r.choose a * (r - a).choose (i - c) * (n - r).choose (c - a) := by
    rw [Finset.card_product, Finset.card_sigma, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin, hR]
    have hsum : ∑ D ∈ R.powersetCard a, ((R \ D).powersetCard (i - c)).card =
        r.choose a * (r - a).choose (i - c) := by
      have hc : ∑ D ∈ R.powersetCard a, ((R \ D).powersetCard (i - c)).card =
          ∑ _D ∈ R.powersetCard a, (r - a).choose (i - c) :=
        Finset.sum_congr rfl fun D hD ↦ by
          obtain ⟨hDR, hDa⟩ := Finset.mem_powersetCard.mp hD
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hDR, hR, hDa]
      rw [hc, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hR]
    rw [hsum]
  rw [← hGcard]
  have hci : c ≤ i := hc_le.trans (min_le_left i j)
  have hcj : c ≤ j := hc_le.trans (min_le_right i j)
  refine Finset.card_bij (fun t _ ↦ (⟨t.2, t.1.1 \ t.1.2⟩, (t.1.1 ∩ t.1.2) \ t.2))
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_) (fun g hg ↦ ?_)
  · obtain ⟨htT, htR, htc, hta⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp, htD⟩ := Finset.mem_sigma.mp htT
    have hAcard : t.1.1.card = i := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hDsub : t.2 ⊆ t.1.1 ∩ t.1.2 := Finset.mem_powerset.mp htD
    have hsd := Finset.card_sdiff_add_card_inter t.1.1 t.1.2
    refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨by rw [← htR]; exact Finset.subset_union_right, hta⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr
          ⟨by rw [← htR]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx),
            fun hxD ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp (hDsub hxD)).2⟩,
          by dsimp; omega⟩⟩,
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        obtain ⟨hxAB, hxD⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
        rw [Finset.mem_compl, ← htR]
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not]
        exact ⟨⟨fun _ ↦ hxB, fun _ ↦ hxA⟩, hxD⟩,
        by dsimp; rw [Finset.card_sdiff_of_subset hDsub, htc, hta]⟩⟩
  · obtain ⟨htT₁, htR₁, _, _⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨htT₂, htR₂, _, _⟩ := Finset.mem_filter.mp ht₂
    have hD : t₁.2 = t₂.2 := congrArg (fun x ↦ x.1.1) hEq
    have hA1 : t₁.1.1 \ t₁.1.2 = t₂.1.1 \ t₂.1.2 := congrArg (fun x ↦ x.1.2) hEq
    have hE : (t₁.1.1 ∩ t₁.1.2) \ t₁.2 = (t₂.1.1 ∩ t₂.1.2) \ t₂.2 := congrArg Prod.snd hEq
    have hD₁ : t₁.2 ⊆ t₁.1.1 ∩ t₁.1.2 := Finset.mem_powerset.mp (Finset.mem_sigma.mp htT₁).2
    have hD₂ : t₂.2 ⊆ t₂.1.1 ∩ t₂.1.2 := Finset.mem_powerset.mp (Finset.mem_sigma.mp htT₂).2
    have hAB : t₁.1.1 ∩ t₁.1.2 = t₂.1.1 ∩ t₂.1.2 := by
      rw [← Finset.sdiff_union_of_subset hD₁, ← Finset.sdiff_union_of_subset hD₂, hE, hD]
    have hA : t₁.1.1 = t₂.1.1 := by
      rw [← Finset.sdiff_union_inter t₁.1.1 t₁.1.2, ← Finset.sdiff_union_inter t₂.1.1 t₂.1.2,
        hA1, hAB]
    have hB1 : t₁.1.2 \ t₁.1.1 = t₂.1.2 \ t₂.1.1 := by
      ext x
      have hx₁ := Finset.ext_iff.mp htR₁ x
      have hx₂ := Finset.ext_iff.mp htR₂ x
      have hA1x := Finset.ext_iff.mp hA1 x
      have hDx := Finset.ext_iff.mp hD x
      simp only [Finset.mem_union] at hx₁ hx₂
      constructor
      · intro hbx
        have hxR : x ∈ R := hx₁.mp (Or.inl (Or.inr hbx))
        have hxA1 : x ∉ t₂.1.1 \ t₂.1.2 := by
          rw [← hA1x]; exact fun ha1 ↦ (Finset.mem_sdiff.mp hbx).2 (Finset.mem_sdiff.mp ha1).1
        have hxD : x ∉ t₂.2 := by
          rw [← hDx]; exact fun hd1 ↦ (Finset.mem_sdiff.mp hbx).2 (Finset.mem_inter.mp (hD₁ hd1)).1
        rcases hx₂.mpr hxR with (h1 | h2) | h3
        · exact absurd h1 hxA1
        · exact h2
        · exact absurd h3 hxD
      · intro hbx
        have hxR : x ∈ R := hx₂.mp (Or.inl (Or.inr hbx))
        have hxA1 : x ∉ t₁.1.1 \ t₁.1.2 := by
          rw [hA1x]; exact fun ha2 ↦ (Finset.mem_sdiff.mp hbx).2 (Finset.mem_sdiff.mp ha2).1
        have hxD : x ∉ t₁.2 := by
          rw [hDx]; exact fun hd2 ↦ (Finset.mem_sdiff.mp hbx).2 (Finset.mem_inter.mp (hD₂ hd2)).1
        rcases hx₁.mpr hxR with (h1 | h2) | h3
        · exact absurd h1 hxA1
        · exact h2
        · exact absurd h3 hxD
    have hB : t₁.1.2 = t₂.1.2 := by
      rw [← Finset.sdiff_union_inter t₁.1.2 t₁.1.1, ← Finset.sdiff_union_inter t₂.1.2 t₂.1.1,
        hB1, Finset.inter_comm t₁.1.2, Finset.inter_comm t₂.1.2, hAB]
    rcases t₁ with ⟨⟨_, _⟩, _⟩; rcases t₂ with ⟨⟨_, _⟩, _⟩
    dsimp only at hA hB hD; subst hA hB hD; rfl
  · obtain ⟨hg1, hg2⟩ := Finset.mem_product.mp hg
    obtain ⟨hD, hA1⟩ := Finset.mem_sigma.mp hg1
    obtain ⟨hDR, hDcard⟩ := Finset.mem_powersetCard.mp hD
    obtain ⟨hA1sub, hA1card⟩ := Finset.mem_powersetCard.mp hA1
    obtain ⟨hEsub, hEcard⟩ := Finset.mem_powersetCard.mp hg2
    set D := g.1.1; set A₁ := g.1.2; set E := g.2
    set B₁ := (R \ D) \ A₁; set A := A₁ ∪ D ∪ E; set B := B₁ ∪ D ∪ E
    have hdisj_A1_D : Disjoint A₁ D :=
      Finset.disjoint_left.mpr fun x hx1 hxD ↦ (Finset.mem_sdiff.mp (hA1sub hx1)).2 hxD
    have hdisj_B1_D : Disjoint B₁ D := Finset.disjoint_left.mpr fun x hx1 hxD ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1).1).2 hxD
    have hdisj_R_E : Disjoint R E :=
      Finset.disjoint_left.mpr fun x hxR hxE ↦ Finset.mem_compl.mp (hEsub hxE) hxR
    have hdisj_A1D_E : Disjoint (A₁ ∪ D) E :=
      hdisj_R_E.mono_left (Finset.union_subset (hA1sub.trans Finset.sdiff_subset) hDR)
    have hdisj_B1D_E : Disjoint (B₁ ∪ D) E :=
      hdisj_R_E.mono_left (Finset.union_subset (Finset.sdiff_subset.trans Finset.sdiff_subset) hDR)
    have hdisj_D_E : Disjoint D E := hdisj_R_E.mono_left hDR
    have hdisj_A1_B1 : Disjoint A₁ B₁ :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 hx1
    have hAB : A ∩ B = D ∪ E := by
      ext x; simp only [A, B, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(h1 | hD') | hE', (h2 | hD'') | hE''⟩
        · exact absurd h2 (Finset.disjoint_left.mp hdisj_A1_B1 h1)
        · exact absurd hD'' (Finset.disjoint_left.mp hdisj_A1_D h1)
        · exact Or.inr hE''
        · exact Or.inl hD'
        · exact Or.inl hD'
        · exact Or.inr hE''
        · exact Or.inr hE'
        · exact Or.inr hE'
        · exact Or.inr hE'
      · rintro (hD' | hE')
        · exact ⟨Or.inl (Or.inr hD'), Or.inl (Or.inr hD')⟩
        · exact ⟨Or.inr hE', Or.inr hE'⟩
    have hAsdiffB : A \ B = A₁ := by
      ext x; simp only [A, B, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(h1 | hD') | hE', hnot⟩
        · exact h1
        · exact absurd (Or.inl (Or.inr hD')) hnot
        · exact absurd (Or.inr hE') hnot
      · intro h1; refine ⟨Or.inl (Or.inl h1), ?_⟩
        rintro ((h2 | hD') | hE')
        · exact Finset.disjoint_left.mp hdisj_A1_B1 h1 h2
        · exact Finset.disjoint_left.mp hdisj_A1_D h1 hD'
        · exact Finset.disjoint_left.mp hdisj_R_E (hA1sub.trans Finset.sdiff_subset h1) hE'
    have hBsdiffA : B \ A = B₁ := by
      ext x; simp only [A, B, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(h2 | hD') | hE', hnot⟩
        · exact h2
        · exact absurd (Or.inl (Or.inr hD')) hnot
        · exact absurd (Or.inr hE') hnot
      · intro h2; refine ⟨Or.inl (Or.inl h2), ?_⟩
        rintro ((h1 | hD') | hE')
        · exact Finset.disjoint_left.mp hdisj_A1_B1 h1 h2
        · exact Finset.disjoint_left.mp hdisj_B1_D h2 hD'
        · exact Finset.disjoint_left.mp hdisj_R_E
            (Finset.sdiff_subset (Finset.sdiff_subset h2)) hE'
    have hAcard' : A.card = i := by
      rw [Finset.card_union_of_disjoint hdisj_A1D_E, Finset.card_union_of_disjoint hdisj_A1_D,
        hA1card, hDcard, hEcard]; omega
    have hB1card : B₁.card = j - c := by
      rw [Finset.card_sdiff_of_subset hA1sub, Finset.card_sdiff_of_subset hDR, hR, hDcard, hA1card]
      omega
    have hBcard' : B.card = j := by
      rw [Finset.card_union_of_disjoint hdisj_B1D_E, Finset.card_union_of_disjoint hdisj_B1_D,
        hB1card, hDcard, hEcard]; omega
    have hR_eq : (A \ B) ∪ (B \ A) ∪ D = R := by
      rw [hAsdiffB, hBsdiffA]; ext x; simp only [B₁, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hx1 | ⟨⟨hxR, _⟩, _⟩) | hxD)
        · exact Finset.sdiff_subset (hA1sub hx1)
        · exact hxR
        · exact hDR hxD
      · intro hxR
        by_cases hxD : x ∈ D
        · exact Or.inr hxD
        · by_cases hx1 : x ∈ A₁
          · exact Or.inl (Or.inl hx1)
          · exact Or.inl (Or.inr ⟨⟨hxR, hxD⟩, hx1⟩)
    have hABcard : (A ∩ B).card = c := by
      rw [hAB, Finset.card_union_of_disjoint hdisj_D_E, hDcard, hEcard]; omega
    exact ⟨⟨(A, B), D⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard'⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard'⟩⟩,
      Finset.mem_powerset.mpr (by rw [hAB]; exact Finset.subset_union_left)⟩,
      hR_eq, hABcard, hDcard⟩,
      Prod.ext (Sigma.ext rfl (heq_of_eq hAsdiffB))
        (by rw [hAB, Finset.union_sdiff_cancel_left hdisj_D_E])⟩

private lemma krawtchouk_prod_expand {n : ℕ} (q : ℝ) (i j : ℕ) (f : Fin n → ℝ)
    (hsq : ∀ a : Fin n, f a * f a = (q - 1) + (q - 2) * f a) :
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i, ∏ a ∈ A, f a) *
        (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ b ∈ B, f b) =
      ∑ R : Finset (Fin n), ∑ c ∈ Finset.range (min i j + 1), ∑ a ∈ Finset.range (c + 1),
        if R.card = i + j - 2 * c + a then
          ((R.card.choose a * (R.card - a).choose (i - c) *
            (n - R.card).choose (c - a) : ℕ) : ℝ) *
            (q - 1) ^ (c - a) * (q - 2) ^ a * ∏ x ∈ R, f x
        else 0 := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard
  let T := (P i ×ˢ P j).sigma fun p ↦ (p.1 ∩ p.2).powerset
  have hterm : ∀ p : Finset (Fin n) × Finset (Fin n),
      (∏ a ∈ p.1, f a) * (∏ b ∈ p.2, f b) =
        ∑ D ∈ (p.1 ∩ p.2).powerset,
          (q - 1) ^ ((p.1 ∩ p.2).card - D.card) * (q - 2) ^ D.card *
            ∏ x ∈ (p.1 \ p.2) ∪ (p.2 \ p.1) ∪ D, f x := fun p ↦ by
    rw [prod_symmDiff_mul_prod_inter]
    have hpow : ∏ c ∈ p.1 ∩ p.2, f c * f c =
        ∑ D ∈ (p.1 ∩ p.2).powerset,
          (q - 1) ^ ((p.1 ∩ p.2).card - D.card) * ((q - 2) ^ D.card * ∏ d ∈ D, f d) := by
      have hc : ∏ c ∈ p.1 ∩ p.2, f c * f c = ∏ c ∈ p.1 ∩ p.2, ((q - 2) * f c + (q - 1)) :=
        Finset.prod_congr rfl fun c _ ↦ by rw [hsq c]; ring
      rw [hc, Finset.prod_add]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hD)]; ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDsub : D ⊆ p.1 ∩ p.2 := Finset.mem_powerset.mp hD
    have hd1 : Disjoint (p.1 \ p.2) (p.2 \ p.1) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hd2 : Disjoint ((p.1 \ p.2) ∪ (p.2 \ p.1)) D := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hDsub h2)).2,
        Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hDsub h2)).1⟩
    rw [Finset.prod_union hd2, Finset.prod_union hd1]; ring
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl (fun p _ ↦ hterm p)]
  rw [Finset.sum_sigma' (P i ×ˢ P j) (fun p ↦ (p.1 ∩ p.2).powerset)
    (fun p D ↦ (q - 1) ^ ((p.1 ∩ p.2).card - D.card) * (q - 2) ^ D.card *
      ∏ x ∈ (p.1 \ p.2) ∪ (p.2 \ p.1) ∪ D, f x)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun t : Σ _ : Finset (Fin n) × Finset (Fin n), Finset (Fin n) ↦
      (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2)
    (t := (Finset.univ : Finset (Finset (Fin n)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun t : Σ _ : Finset (Fin n) × Finset (Fin n), Finset (Fin n) ↦ (t.1.1 ∩ t.1.2).card)
    (t := Finset.range (min i j + 1)) (fun t ht ↦ by
      have hp := (Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1).1
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
      have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := t.1.1) (s₂ := t.1.2))
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := t.1.1) (s₂ := t.1.2))
      have hAc := (Finset.mem_powersetCard.mp hA).2
      have hBc := (Finset.mem_powersetCard.mp hB).2
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcle : c ≤ min i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun t : Σ _ : Finset (Fin n) × Finset (Fin n), Finset (Fin n) ↦ t.2.card)
    (t := Finset.range (c + 1)) (fun t ht ↦ by
      have h1 := Finset.mem_filter.mp ht
      have h2 := Finset.mem_filter.mp h1.1
      have hDsub := Finset.mem_powerset.mp (Finset.mem_sigma.mp h2.1).2
      have := Finset.card_le_card hDsub
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hale : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hfilt_eq :
      ((T.filter fun t ↦ (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2 = R).filter
        fun t ↦ (t.1.1 ∩ t.1.2).card = c).filter (fun t ↦ t.2.card = a) =
      T.filter fun t ↦ (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2 = R ∧
        (t.1.1 ∩ t.1.2).card = c ∧ t.2.card = a := by
    ext t; simp only [Finset.mem_filter]; tauto
  rw [hfilt_eq]
  split_ifs with hRcard
  · have hcongr :
        ∑ t ∈ T.filter (fun t ↦ (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2 = R ∧
            (t.1.1 ∩ t.1.2).card = c ∧ t.2.card = a),
          (q - 1) ^ ((t.1.1 ∩ t.1.2).card - t.2.card) * (q - 2) ^ t.2.card *
            ∏ x ∈ (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2, f x =
        ∑ _t ∈ T.filter (fun t ↦ (t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1) ∪ t.2 = R ∧
            (t.1.1 ∩ t.1.2).card = c ∧ t.2.card = a),
          (q - 1) ^ (c - a) * (q - 2) ^ a * ∏ x ∈ R, f x :=
      Finset.sum_congr rfl fun t ht ↦ by
        obtain ⟨_, hR', hc', ha'⟩ := Finset.mem_filter.mp ht
        rw [hR', hc', ha']
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, krein_triple_card_bij hcle hale hRcard R rfl]
    ring
  · refine Finset.sum_eq_zero fun t ht ↦ ?_; exfalso
    obtain ⟨htT, hR', hc', ha'⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp, htD⟩ := Finset.mem_sigma.mp htT
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hAc : t.1.1.card = i := (Finset.mem_powersetCard.mp hA).2
    have hBc : t.1.2.card = j := (Finset.mem_powersetCard.mp hB).2
    have hDsub : t.2 ⊆ t.1.1 ∩ t.1.2 := Finset.mem_powerset.mp htD
    have hd1 : Disjoint (t.1.1 \ t.1.2) (t.1.2 \ t.1.1) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hd2 : Disjoint ((t.1.1 \ t.1.2) ∪ (t.1.2 \ t.1.1)) t.2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hDsub h2)).2,
        Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hDsub h2)).1⟩
    have h1 := Finset.card_sdiff_add_card_inter t.1.1 t.1.2
    have h2 := Finset.card_sdiff_add_card_inter t.1.2 t.1.1
    rw [Finset.inter_comm] at h2
    have hRc : R.card = (t.1.1 \ t.1.2).card + (t.1.2 \ t.1.1).card + t.2.card := by
      rw [← hR', Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    apply hRcard; omega

/-- **Krein product linearization identity**: for all `q : ℝ`, `n, i, j : ℕ`, and `w ≤ n`,
`krawtchoukEval q n i w * krawtchoukEval q n j w =
  ∑ r ∈ Finset.range (n + 1), krawtchoukKreinCoeff q n i j r * krawtchoukEval q n r w`. -/
theorem krawtchoukEval_mul_krawtchoukEval (q : ℝ) {n : ℕ} (i j : ℕ) {w : ℕ} (hw : w ≤ n) :
    krawtchoukEval q n i w * krawtchoukEval q n j w =
      ∑ r ∈ Finset.range (n + 1),
        krawtchoukKreinCoeff q n i j r * krawtchoukEval q n r w := by
  classical
  obtain ⟨x, hx⟩ := exists_bool_card_filter_eq hw
  let f : Fin n → ℝ := fun a ↦ if x a then (-1 : ℝ) else q - 1
  rw [krawtchoukEval_eq_sum_powersetCard q i w x hx, krawtchoukEval_eq_sum_powersetCard q j w x hx,
    krawtchouk_prod_expand q i j f (fun a ↦ kernel_sq q (x a))]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun R : Finset (Fin n) ↦ R.card)
    (t := Finset.range (n + 1)) (fun R _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ R)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hPeq : (Finset.univ : Finset (Finset (Fin n))).filter (fun R ↦ R.card = r) =
      (Finset.univ : Finset (Fin n)).powersetCard r := by ext R; simp
  rw [hPeq, krawtchoukEval_eq_sum_powersetCard q r w x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  rw [(Finset.mem_powersetCard.mp hR).2, krawtchoukKreinCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp [f, mul_assoc]

end KreinLinearization

/-! ### 3. Real-Base Hamming Ball Volume Entropy Bound -/

section RealBallVolume

private lemma rpow_qaryEntropyReal_mul_binom_weight {s : ℝ} {n m : ℕ} (hs : 1 < s)
    (hm0 : 0 < m) (hmn : m < n) :
    s ^ ((n : ℝ) * qaryEntropyReal s ((m : ℝ) / n)) *
      (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m)) = (s - 1) ^ m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm0.trans hmn)
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hp0 : 0 < (m : ℝ) / n := div_pos (by exact_mod_cast hm0) hn0
  have hp1 : 0 < 1 - (m : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact_mod_cast hmn
  have hlogs : log s ≠ 0 := (log_pos hs).ne'
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hs0, log_pow, log_pow, log_pow, Nat.cast_sub hmn.le, qaryEntropyReal_eq_logb]
  simp only [logb]; field_simp [hlogs, hn0.ne']; ring

/-- **Real-base Hamming ball volume entropy bound**: for every real base `s > 1`, `n ≥ 1`, and
`r ≤ n` satisfying `(r : ℝ) / n ≤ 1 - 1 / s`,
`∑ k ∈ Finset.range (r + 1), (n.choose k : ℝ) * (s - 1) ^ k ≤ s ^ (n * H_s(r / n))`. -/
theorem sum_choose_mul_rpow_le_qaryEntropyReal {s : ℝ} {n r : ℕ} (hs : 1 < s) (hn : 1 ≤ n)
    (hr : r ≤ n) (hr_le : (r : ℝ) / n ≤ 1 - 1 / s) :
    ∑ k ∈ Finset.range (r + 1), (n.choose k : ℝ) * (s - 1) ^ k ≤
      s ^ ((n : ℝ) * qaryEntropyReal s ((r : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  have hn0 : (0 : ℝ) < n := by positivity
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  set p : ℝ := (r : ℝ) / n
  have hp0 : 0 < p := div_pos (by exact_mod_cast hr0) hn0
  have hp_lt_one : p < 1 := by linarith [show 0 < 1 / s by positivity]
  have hp1 : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hrn : r < n := by exact_mod_cast (div_lt_one hn0).mp hp_lt_one
  set lam : ℝ := p / ((s - 1) * (1 - p))
  have hlam0 : 0 < lam := div_pos hp0 (mul_pos hs1 hp1)
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (mul_pos hs1 hp1)]
    have hsp := mul_le_mul_of_nonneg_left hr_le hs0.le
    rw [show s * (1 - 1 / s) = s - 1 by field_simp [hs0.ne']] at hsp
    linarith
  have hsum_le :
      lam ^ r * (∑ k ∈ Finset.range (r + 1), (n.choose k : ℝ) * (s - 1) ^ k) ≤ (1 - p)⁻¹ ^ n := by
    rw [Finset.mul_sum]
    refine ((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hlam0.le hlam1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (by positivity)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hr)) fun _ _ _ ↦ by positivity)).trans_eq ?_
    rw [show (1 - p)⁻¹ = (s - 1) * lam + 1 by dsimp [lam]; field_simp [hs1.ne', hp1.ne']; ring,
      add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  have hprod : lam ^ r * (1 - p) ^ n * s ^ ((n : ℝ) * qaryEntropyReal s p) = 1 := by
    rw [show lam ^ r = p ^ r / ((s - 1) ^ r * (1 - p) ^ r) by dsimp [lam]; rw [div_pow, mul_pow],
      show (1 - p) ^ n = (1 - p) ^ r * (1 - p) ^ (n - r) by
        rw [← pow_add, Nat.add_sub_of_le hrn.le],
      show p ^ r / ((s - 1) ^ r * (1 - p) ^ r) * ((1 - p) ^ r * (1 - p) ^ (n - r)) *
          s ^ ((n : ℝ) * qaryEntropyReal s p) =
        s ^ ((n : ℝ) * qaryEntropyReal s p) * (p ^ r * (1 - p) ^ (n - r)) / (s - 1) ^ r by
          field_simp [hs1.ne', hp1.ne'],
      rpow_qaryEntropyReal_mul_binom_weight hs hr0 hrn, div_self (by positivity)]
  have h := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 - p) ^ n)
  have hinv : (1 - p) ^ n * (1 - p)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp1.ne', one_pow]
  have hpos : 0 < lam ^ r * (1 - p) ^ n := by positivity
  nlinarith

end RealBallVolume

/-! ### 4. First Linear-Programming Bound Function (`Real.lp1Arg` and `Real.lp1Bound`) -/

section FirstLPBound

/-- Argument $\rho_{\mathrm{LP1}}(q, \delta) = \frac{(q - 1) - (q - 2)\delta -
2\sqrt{(q - 1)\delta(1 - \delta)}}{q}$ of the first linear-programming bound. -/
@[pp_nodot]
noncomputable def lp1Arg (q δ : ℝ) : ℝ :=
  ((q - 1) - (q - 2) * δ - 2 * sqrt ((q - 1) * δ * (1 - δ))) / q

/-- Definitional expansion of `Real.lp1Arg`. -/
theorem lp1Arg_def (q δ : ℝ) :
    lp1Arg q δ = ((q - 1) - (q - 2) * δ - 2 * sqrt ((q - 1) * δ * (1 - δ))) / q :=
  rfl

private lemma lp1Arg_eq_sq_div {q δ : ℝ} (hq : 1 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    lp1Arg q δ = (sqrt ((q - 1) * (1 - δ)) - sqrt δ) ^ 2 / q := by
  have hq1 : 0 ≤ q - 1 := by linarith
  have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hmul : sqrt ((q - 1) * (1 - δ)) * sqrt δ = sqrt ((q - 1) * δ * (1 - δ)) := by
    rw [← sqrt_mul (mul_nonneg hq1 h1m)]; ring_nf
  rw [lp1Arg_def, sub_sq, sq_sqrt (mul_nonneg hq1 h1m), sq_sqrt hδ0, mul_assoc 2, hmul]
  ring_nf

private lemma one_sub_lp1Arg_eq_sq_div {q δ : ℝ} (hq : 1 < q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 - lp1Arg q δ = (sqrt (1 - δ) + sqrt ((q - 1) * δ)) ^ 2 / q := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hmul : sqrt (1 - δ) * sqrt ((q - 1) * δ) = sqrt ((q - 1) * δ * (1 - δ)) := by
    rw [← sqrt_mul h1m]; ring_nf
  rw [lp1Arg_def, one_sub_div hq0, add_sq, sq_sqrt h1m, sq_sqrt (mul_nonneg hq1 hδ0),
    mul_assoc 2, hmul]
  ring_nf

private lemma sqrt_sub_sqrt_nonneg {q δ : ℝ} (hq : 0 < q) (hδ : δ ≤ (q - 1) / q) :
    0 ≤ sqrt ((q - 1) * (1 - δ)) - sqrt δ := by
  rw [sub_nonneg]
  refine sqrt_le_sqrt ?_
  have hmul : δ * q ≤ q - 1 := (le_div_iff₀ hq).mp hδ
  linarith

/-- At `δ = 0`, `lp1Arg q 0 = (q - 1) / q`. -/
@[simp, grind =]
theorem lp1Arg_zero (q : ℝ) : lp1Arg q 0 = (q - 1) / q := by
  simp [lp1Arg_def]

/-- At the Plotkin threshold `δ = (q - 1) / q`, `lp1Arg q ((q - 1) / q) = 0` for `1 ≤ q`. -/
theorem lp1Arg_plotkinThreshold {q : ℝ} (hq : 1 ≤ q) : lp1Arg q ((q - 1) / q) = 0 := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp [lp1Arg_def]
  have hq0 : 0 < q := by linarith
  rw [lp1Arg_eq_sq_div hq (div_nonneg (by linarith) hq0.le)
    ((div_le_one hq0).mpr (by linarith))]
  rw [show (q - 1) * (1 - (q - 1) / q) = (q - 1) / q by field_simp [hq0.ne']; ring,
    sub_self, zero_pow (by decide), zero_div]

/-- For `1 < q`, `lp1Arg q` is strictly decreasing on `[0, (q - 1) / q]`. -/
theorem lp1Arg_strictAntiOn {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (lp1Arg q) (Icc 0 ((q - 1) / q)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hthresh_lt1 : (q - 1) / q < 1 := (div_lt_one hq0).mpr (by linarith)
  have h1 : δ₁ ≤ 1 := hδ₁.2.trans hthresh_lt1.le
  have h2 : δ₂ ≤ 1 := hδ₂.2.trans hthresh_lt1.le
  rw [lp1Arg_eq_sq_div hq.le hδ₁.1 h1, lp1Arg_eq_sq_div hq.le hδ₂.1 h2]
  refine div_lt_div_of_pos_right ?_ hq0
  have hnn : 0 ≤ sqrt ((q - 1) * (1 - δ₂)) - sqrt δ₂ := sqrt_sub_sqrt_nonneg hq0 hδ₂.2
  have hs1 : sqrt ((q - 1) * (1 - δ₂)) < sqrt ((q - 1) * (1 - δ₁)) :=
    sqrt_lt_sqrt (mul_nonneg hq1.le (sub_nonneg.mpr h2)) (by nlinarith)
  have hs2 : sqrt δ₁ < sqrt δ₂ := sqrt_lt_sqrt hδ₁.1 hlt
  nlinarith

/-- For `1 < q`, `lp1Arg q` maps `[0, (q - 1) / q]` into `[0, (q - 1) / q]`. -/
theorem lp1Arg_mem_Icc {q δ : ℝ} (hq : 1 < q) (hδ : δ ∈ Icc 0 ((q - 1) / q)) :
    lp1Arg q δ ∈ Icc 0 ((q - 1) / q) := by
  have hanti := (lp1Arg_strictAntiOn hq).antitoneOn
  have hthresh_nn : 0 ≤ (q - 1) / q := div_nonneg (by linarith) (by linarith)
  have hlo : lp1Arg q ((q - 1) / q) ≤ lp1Arg q δ := hanti hδ ⟨hthresh_nn, le_rfl⟩ hδ.2
  have hhi : lp1Arg q δ ≤ lp1Arg q 0 := hanti ⟨le_rfl, hthresh_nn⟩ hδ hδ.1
  rw [lp1Arg_plotkinThreshold hq.le] at hlo
  rw [lp1Arg_zero q] at hhi
  exact ⟨hlo, hhi⟩

/-- **Involution identity**: for `1 < q` and `δ ∈ [0, (q - 1) / q]`,
`lp1Arg q (lp1Arg q δ) = δ`. -/
theorem lp1Arg_invol {q δ : ℝ} (hq : 1 < q) (hδ : δ ∈ Icc 0 ((q - 1) / q)) :
    lp1Arg q (lp1Arg q δ) = δ := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hthresh_lt1 : (q - 1) / q < 1 := (div_lt_one hq0).mpr (by linarith)
  have hδ1 : δ ≤ 1 := hδ.2.trans hthresh_lt1.le
  set y : ℝ := lp1Arg q δ
  have hy : y ∈ Icc 0 ((q - 1) / q) := lp1Arg_mem_Icc hq hδ
  have hy1 : y ≤ 1 := hy.2.trans hthresh_lt1.le
  have hsqrt_y : sqrt y = (sqrt (q - 1) * sqrt (1 - δ) - sqrt δ) / sqrt q := by
    rw [show y = (sqrt ((q - 1) * (1 - δ)) - sqrt δ) ^ 2 / q from lp1Arg_eq_sq_div hq.le hδ.1 hδ1,
      sqrt_div (sq_nonneg _), sqrt_sq (sqrt_sub_sqrt_nonneg hq0 hδ.2), sqrt_mul hq1.le]
  have hsqrt_1my : sqrt (1 - y) = (sqrt (1 - δ) + sqrt ((q - 1) * δ)) / sqrt q := by
    rw [show 1 - y = (sqrt (1 - δ) + sqrt ((q - 1) * δ)) ^ 2 / q from
      one_sub_lp1Arg_eq_sq_div hq hδ.1 hδ1, sqrt_div (sq_nonneg _), sqrt_sq (by positivity)]
  rw [lp1Arg_eq_sq_div hq.le hy.1 hy1, sqrt_mul hq1.le, hsqrt_y, hsqrt_1my, sqrt_mul hq1.le]
  have hcancel :
      sqrt (q - 1) * ((sqrt (1 - δ) + sqrt (q - 1) * sqrt δ) / sqrt q) -
        (sqrt (q - 1) * sqrt (1 - δ) - sqrt δ) / sqrt q =
      (q * sqrt δ) / sqrt q := by
    have hsq : sqrt (q - 1) * sqrt (q - 1) = q - 1 := mul_self_sqrt hq1.le
    calc
      sqrt (q - 1) * ((sqrt (1 - δ) + sqrt (q - 1) * sqrt δ) / sqrt q) -
          (sqrt (q - 1) * sqrt (1 - δ) - sqrt δ) / sqrt q
          = (sqrt (q - 1) * sqrt (1 - δ) + (sqrt (q - 1) * sqrt (q - 1)) * sqrt δ -
              (sqrt (q - 1) * sqrt (1 - δ) - sqrt δ)) / sqrt q := by ring
      _ = (q * sqrt δ) / sqrt q := by rw [hsq]; ring
  rw [hcancel, div_pow, mul_pow, sq_sqrt hq0.le, sq_sqrt hδ.1]
  field_simp [hq0.ne']

/-- `lp1Arg q` is continuous everywhere. -/
@[fun_prop]
theorem lp1Arg_continuous (q : ℝ) : Continuous (lp1Arg q) := by
  rw [funext (lp1Arg_def q)]; fun_prop

/-- `lp1Arg q` is continuous on every subset `s ⊆ ℝ`. -/
theorem lp1Arg_continuousOn (q : ℝ) (s : Set ℝ) : ContinuousOn (lp1Arg q) s :=
  (lp1Arg_continuous q).continuousOn

/-- First linear-programming bound rate function $R_{\mathrm{LP1}}(q, \delta) =
H_q(\rho_{\mathrm{LP1}}(q, \delta))$. -/
@[pp_nodot]
noncomputable def lp1Bound (q δ : ℝ) : ℝ :=
  qaryEntropyReal q (lp1Arg q δ)

/-- Definitional expansion of `Real.lp1Bound`. -/
theorem lp1Bound_def (q δ : ℝ) : lp1Bound q δ = qaryEntropyReal q (lp1Arg q δ) :=
  rfl

/-- At `δ = 0`, `lp1Bound q 0 = 1` for every `1 < q`. -/
theorem lp1Bound_zero {q : ℝ} (hq : 1 < q) : lp1Bound q 0 = 1 := by
  have hq0 : q ≠ 0 := by linarith
  rw [lp1Bound_def, lp1Arg_zero q, show (q - 1) / q = 1 - 1 / q by field_simp [hq0],
    qaryEntropyReal_one_sub_inv hq]

/-- At the Plotkin threshold `δ = (q - 1) / q`, `lp1Bound q ((q - 1) / q) = 0` for `1 ≤ q`. -/
theorem lp1Bound_plotkinThreshold {q : ℝ} (hq : 1 ≤ q) : lp1Bound q ((q - 1) / q) = 0 := by
  rw [lp1Bound_def, lp1Arg_plotkinThreshold hq, qaryEntropyReal_zero]

/-- For `1 < q` and `δ ∈ [0, (q - 1) / q]`, `0 ≤ lp1Bound q δ`. -/
theorem lp1Bound_nonneg {q δ : ℝ} (hq : 1 < q) (hδ : δ ∈ Icc 0 ((q - 1) / q)) :
    0 ≤ lp1Bound q δ := by
  have hq0 : q ≠ 0 := by linarith
  have hy := lp1Arg_mem_Icc hq hδ
  have hthresh : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
  have hy' : lp1Arg q δ ∈ Icc 0 (1 - 1 / q) := by
    rwa [show 1 - 1 / q = (q - 1) / q by field_simp [hq0]]
  rw [lp1Bound_def, ← qaryEntropyReal_zero q]
  exact (qaryEntropyReal_strictMonoOn hq).monotoneOn ⟨le_rfl, hthresh⟩ hy' hy.1

/-- For `1 < q` and `δ ∈ [0, (q - 1) / q)`, `0 < lp1Bound q δ`. -/
theorem lp1Bound_pos {q δ : ℝ} (hq : 1 < q) (hδ : δ ∈ Ico 0 ((q - 1) / q)) :
    0 < lp1Bound q δ := by
  have hq0 : q ≠ 0 := by linarith
  have hδ_icc : δ ∈ Icc 0 ((q - 1) / q) := ⟨hδ.1, hδ.2.le⟩
  have hy := lp1Arg_mem_Icc hq hδ_icc
  have hy_pos : 0 < lp1Arg q δ := by
    rw [← lp1Arg_plotkinThreshold hq.le]
    exact lp1Arg_strictAntiOn hq hδ_icc ⟨div_nonneg (by linarith) (by linarith), le_rfl⟩ hδ.2
  have hthresh : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
  have hy' : lp1Arg q δ ∈ Icc 0 (1 - 1 / q) := by
    rwa [show 1 - 1 / q = (q - 1) / q by field_simp [hq0]]
  rw [lp1Bound_def, ← qaryEntropyReal_zero q]
  exact qaryEntropyReal_strictMonoOn hq ⟨le_rfl, hthresh⟩ hy' hy_pos

/-- For `1 < q` and `δ ∈ [0, (q - 1) / q]`, `lp1Bound q δ ≤ 1`. -/
theorem lp1Bound_le_one {q δ : ℝ} (hq : 1 < q) (hδ : δ ∈ Icc 0 ((q - 1) / q)) :
    lp1Bound q δ ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have hy := lp1Arg_mem_Icc hq hδ
  rw [lp1Bound_def]
  exact qaryEntropyReal_le_one hq hy.1 (hy.2.trans ((div_le_one hq0).mpr (by linarith)))

/-- For `1 < q`, `lp1Bound q` is strictly decreasing on `[0, (q - 1) / q]`. -/
theorem lp1Bound_strictAntiOn {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (lp1Bound q) (Icc 0 ((q - 1) / q)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hq0 : q ≠ 0 := by linarith
  have h1 := lp1Arg_mem_Icc hq hδ₁
  have h2 := lp1Arg_mem_Icc hq hδ₂
  have heq : 1 - 1 / q = (q - 1) / q := by field_simp [hq0]
  rw [lp1Bound_def, lp1Bound_def]
  exact qaryEntropyReal_strictMonoOn hq (heq ▸ h2) (heq ▸ h1)
    (lp1Arg_strictAntiOn hq hδ₁ hδ₂ hlt)

/-- `lp1Bound q` is continuous everywhere. -/
@[fun_prop]
theorem lp1Bound_continuous (q : ℝ) : Continuous (lp1Bound q) := by
  rw [funext (lp1Bound_def q)]
  exact (qaryEntropyReal_continuous q).comp (lp1Arg_continuous q)

/-- `lp1Bound q` is continuous on every subset `s ⊆ ℝ`. -/
theorem lp1Bound_continuousOn (q : ℝ) (s : Set ℝ) : ContinuousOn (lp1Bound q) s :=
  (lp1Bound_continuous q).continuousOn

end FirstLPBound

end Real
