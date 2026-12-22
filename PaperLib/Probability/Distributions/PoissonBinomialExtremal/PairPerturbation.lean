module

public import TauCeti.Probability.Distributions.PoissonBinomial.Cdf

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Two-Coordinate Perturbations and Interior-Constant Minimizers for Poisson–Binomial Laws

For a finite family of independent Bernoulli trials with success probabilities
`p : ι → unitInterval` and fixed total mean `S = ∑ i, (p i : ℝ)`, Hoeffding (1956) established
the structure of minimizers of the lower-tail probability
`(poissonBinomialMeasure p).real (Set.Iic k)` via two steps:

1. **Bilinear two-coordinate variation
   (`ProbabilityTheory.poissonBinomial_real_Iic_two_coord_diff`)**: varying two trial probabilities
   `p i, p j` while holding their sum `p i + p j` and all remaining probabilities fixed changes
   `(poissonBinomialMeasure p).real (Set.Iic k)` linearly in the product `(p i : ℝ) * (p j : ℝ)`,
   mass difference `P(S_{-ij} = k) - P(S_{-ij} = k - 1)`.
2. **Interior constancy of minimizers
   (`ProbabilityTheory.exists_poissonBinomial_minimizer_interior_const`)**: by compactness and
   strict quadratic perturbation `q ↦ P(S ≤ k) - ε ∑ (q_i - 1/2)^2`, there exists a mean-`S`
   minimizer `p` whose non-degenerate probabilities `(p i : ℝ) ∈ (0, 1)` are all equal.

## Main declarations

- `ProbabilityTheory.poissonBinomial_real_Iic_two_coord_diff`: exact two-coordinate difference
  formula for `(poissonBinomialMeasure p).real (Set.Iic k)` when `p i + p j` is preserved.
- `ProbabilityTheory.exists_poissonBinomial_minimizer_interior_const`: existence of a mean-`S`
  minimizer of `(poissonBinomialMeasure p).real (Set.Iic k)` with all interior coordinates in
  `(0, 1)` equal.

## References

* W. Hoeffding, "On the Distribution of the Number of Successes in Independent Trials",
  *The Annals of Mathematical Statistics* 27 (1956), 713–721, Theorem 1 and Theorem 2.
* Jean-Daniel Bancal, Pavel Sekatski, *Simple Buehler-optimal confidence intervals on the
  average success probability of independent Bernoulli trials*, arXiv:2212.12558v1 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Private polynomial-extension and compactness-perturbation helpers -/

section Helpers

private def pbCdfPoly (n k : ℕ) (q : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset (Fin n) ↦ s.card ≤ k),
    (∏ i ∈ s, q i) * (∏ i ∈ sᶜ, (1 - q i))

private lemma continuous_pbCdfPoly (n k : ℕ) : Continuous (pbCdfPoly n k) := by
  unfold pbCdfPoly
  fun_prop

private lemma pbCdfPoly_eq_poissonBinomialMeasure_real_Iic {n : ℕ} (k : ℕ)
    (p : Fin n → unitInterval) :
    pbCdfPoly n k (fun i ↦ (p i : ℝ)) =
      (poissonBinomialMeasure p).real (Iic k) := by
  classical
  rw [poissonBinomialMeasure_real_Iic, pbCdfPoly, Finset.sum_filter]
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs
  · rw [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_prod]
    simp
  · rfl

private lemma poissonBinomialMeasure_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (p : κ → unitInterval) :
    poissonBinomialMeasure (p ∘ e) = poissonBinomialMeasure p := by
  apply measure_eq_of_pgf_eqOn
  intro z _
  rw [pgf_poissonBinomialMeasure, pgf_poissonBinomialMeasure]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private noncomputable def remWeight {n : ℕ} (rem : Finset (Fin n)) (q : Fin n → ℝ) (m : ℤ) :
    ℝ :=
  if 0 ≤ m then
    ∑ s ∈ rem.powerset.filter (fun s ↦ s.card = m.toNat),
      (∏ l ∈ s, q l) * (∏ l ∈ rem \ s, (1 - q l))
  else 0

private lemma remWeight_eq_poissonBinomialMeasure_real_singleton {n : ℕ}
    {i j : Fin n} (p : Fin n → unitInterval) (m : ℕ) :
    remWeight ((Finset.univ.erase i).erase j) (fun l ↦ (p l : ℝ)) m =
      (poissonBinomialMeasure (fun x : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ p x.val)).real {m} := by
  classical
  let rem := (Finset.univ.erase i).erase j
  let q : Fin n → ℝ := fun l ↦ (p l : ℝ)
  let pRem : {l : Fin n // l ≠ i ∧ l ≠ j} → unitInterval := fun x ↦ p x.val
  change remWeight rem q (m : ℤ) = (poissonBinomialMeasure pRem).real {m}
  rw [remWeight, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg m) h),
    Int.toNat_natCast, poissonBinomialMeasure_real_singleton]
  symm
  refine Finset.sum_bij (fun s _ ↦ s.image Subtype.val) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨l.property.2, l.property.1⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]
  · intro s₁ _ s₂ _ heq
    exact Finset.image_injective Subtype.val_injective heq
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    let s : Finset {l : Fin n // l ≠ i ∧ l ≠ j} := Finset.univ.filter (fun l ↦ l.val ∈ t)
    have himg : s.image Subtype.val = t := by
      ext x
      simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨_, hx⟩; exact hx
      · intro hx
        have hrem := ht.1 hx
        simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hrem
        exact ⟨⟨hrem.2, hrem.1⟩, hx⟩
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, himg⟩
    rw [← ht.2, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  · intro s _
    rw [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_prod]
    have h1 : (∏ l ∈ s, (unitInterval.toNNReal (pRem l) : ℝ)) =
        ∏ x ∈ s.image Subtype.val, q x := by
      rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.val_injective h)]
      apply Finset.prod_congr rfl
      intro l _
      simp [pRem, q]
    have hsdiff : rem \ s.image Subtype.val = sᶜ.image Subtype.val := by
      ext x
      simp only [rem, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image, Finset.mem_compl, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨⟨hxj, hxi⟩, hxnot⟩
        exact ⟨⟨hxi, hxj⟩, fun hmem ↦ hxnot ⟨⟨hxi, hxj⟩, hmem⟩⟩
      · rintro ⟨⟨hxi, hxj⟩, hxnot⟩
        exact ⟨⟨hxj, hxi⟩, fun ⟨_, hmem⟩ ↦ hxnot hmem⟩
    have h2 : (∏ l ∈ sᶜ, (unitInterval.toNNReal (σ (pRem l)) : ℝ)) =
        ∏ x ∈ rem \ s.image Subtype.val, (1 - q x) := by
      rw [hsdiff, Finset.prod_image (fun x _ y _ h ↦ Subtype.val_injective h)]
      apply Finset.prod_congr rfl
      intro l _
      simp [pRem, q]
    rw [h1, h2]

private lemma pbCdfPoly_two_coord_decomp {n : ℕ} (k : ℕ) {i j : Fin n} (hij : i ≠ j)
    (q : Fin n → ℝ) :
    let rem := (Finset.univ.erase i).erase j
    pbCdfPoly n k q =
      (∑ m ∈ Finset.Iic k, remWeight rem q m) -
      (q i + q j) * remWeight rem q k +
      (q i * q j) * (remWeight rem q k - remWeight rem q ((k : ℤ) - 1)) := by
  classical
  intro rem
  have hi_not_rem : i ∉ rem := by simp [rem]
  have hj_not_rem : j ∉ rem := by simp [rem]
  let term : Finset (Fin n) → ℝ := fun s ↦ (∏ l ∈ s, q l) * (∏ l ∈ sᶜ, (1 - q l))
  let w : Finset (Fin n) → ℝ := fun a ↦ (∏ l ∈ a, q l) * (∏ l ∈ rem \ a, (1 - q l))
  have hmem_rem : ∀ {x : Fin n}, x ≠ i → x ≠ j → x ∈ rem := by
    intro x hxi hxj; simp [rem, hxi, hxj]
  have hcompl_eq : ∀ {a : Finset (Fin n)}, a ⊆ rem →
      aᶜ = insert i (insert j (rem \ a)) ∧
      (insert i a)ᶜ = insert j (rem \ a) ∧
      (insert j a)ᶜ = insert i (rem \ a) ∧
      (insert i (insert j a))ᶜ = rem \ a := by
    intro a ha
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff]
    · constructor
      · intro hxa
        by_cases hxi : x = i
        · exact Or.inl hxi
        · by_cases hxj : x = j
          · exact Or.inr (Or.inl hxj)
          · exact Or.inr (Or.inr ⟨hmem_rem hxi hxj, hxa⟩)
      · rintro (rfl | rfl | ⟨_, hxa⟩)
        · exact fun h ↦ hi_not_rem (ha h)
        · exact fun h ↦ hj_not_rem (ha h)
        · exact hxa
    · constructor
      · intro hxa
        push Not at hxa
        by_cases hxj : x = j
        · exact Or.inl hxj
        · exact Or.inr ⟨hmem_rem hxa.1 hxj, hxa.2⟩
      · rintro (rfl | ⟨hxrem, hxa⟩)
        · rintro (h | h)
          · exact hij h.symm
          · exact hj_not_rem (ha h)
        · rintro (rfl | h)
          · exact hi_not_rem hxrem
          · exact hxa h
    · constructor
      · intro hxa
        push Not at hxa
        by_cases hxi : x = i
        · exact Or.inl hxi
        · exact Or.inr ⟨hmem_rem hxi hxa.1, hxa.2⟩
      · rintro (rfl | ⟨hxrem, hxa⟩)
        · rintro (h | h)
          · exact hij h
          · exact hi_not_rem (ha h)
        · rintro (rfl | h)
          · exact hj_not_rem hxrem
          · exact hxa h
    · constructor
      · intro hxa
        push Not at hxa
        exact ⟨hmem_rem hxa.1 hxa.2.1, hxa.2.2⟩
      · rintro ⟨hxrem, hxa⟩ (rfl | rfl | h)
        · exact hi_not_rem hxrem
        · exact hj_not_rem hxrem
        · exact hxa h
  have hterm_00 : ∀ {a : Finset (Fin n)}, a ⊆ rem →
      term a = (1 - q i) * (1 - q j) * w a := by
    intro a ha
    have hca := (hcompl_eq ha).1
    dsimp [term, w]
    rw [hca, Finset.prod_insert (by simp [hij, hi_not_rem]),
      Finset.prod_insert (by simp [hj_not_rem])]
    ring
  have hterm_10 : ∀ {a : Finset (Fin n)}, a ⊆ rem →
      term (insert i a) = q i * (1 - q j) * w a := by
    intro a ha
    have hca := (hcompl_eq ha).2.1
    have hia : i ∉ a := fun h ↦ hi_not_rem (ha h)
    dsimp [term, w]
    rw [Finset.prod_insert hia, hca, Finset.prod_insert (by simp [hj_not_rem])]
    ring
  have hterm_01 : ∀ {a : Finset (Fin n)}, a ⊆ rem →
      term (insert j a) = (1 - q i) * q j * w a := by
    intro a ha
    have hca := (hcompl_eq ha).2.2.1
    have hja : j ∉ a := fun h ↦ hj_not_rem (ha h)
    dsimp [term, w]
    rw [Finset.prod_insert hja, hca, Finset.prod_insert (by simp [hi_not_rem])]
    ring
  have hterm_11 : ∀ {a : Finset (Fin n)}, a ⊆ rem →
      term (insert i (insert j a)) = q i * q j * w a := by
    intro a ha
    have hca := (hcompl_eq ha).2.2.2
    have hia : i ∉ a := fun h ↦ hi_not_rem (ha h)
    have hja : j ∉ a := fun h ↦ hj_not_rem (ha h)
    dsimp [term, w]
    rw [Finset.prod_insert (by simp [hij, hia]), Finset.prod_insert hja, hca]
    ring
  let phi : Bool → Bool → Finset (Fin n) → Finset (Fin n) := fun b₁ b₂ a ↦
    match b₁, b₂ with
    | false, false => a
    | true, false => insert i a
    | false, true => insert j a
    | true, true => insert i (insert j a)
  have hbij : pbCdfPoly n k q =
      ∑ p ∈ (Finset.univ (α := Bool) ×ˢ Finset.univ (α := Bool)) ×ˢ rem.powerset,
        let s := phi p.1.1 p.1.2 p.2
        if s.card ≤ k then term s else 0 := by
    rw [pbCdfPoly, Finset.sum_filter]
    refine Finset.sum_bij (fun s _ ↦ ((decide (i ∈ s), decide (j ∈ s)), s ∩ rem)) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro s₁ _ s₂ _ h
      simp only [Prod.mk.injEq, decide_eq_decide] at h
      ext x
      by_cases hxi : x = i
      · subst hxi; exact h.1.1
      · by_cases hxj : x = j
        · subst hxj; exact h.1.2
        · have hxrem := hmem_rem hxi hxj
          simpa [hxrem] using Finset.ext_iff.mp h.2 x
    · intro ⟨⟨bi, bj⟩, a⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset] at hp
      have hia : i ∉ a := fun h ↦ hi_not_rem (hp h)
      have hja : j ∉ a := fun h ↦ hj_not_rem (hp h)
      let s := phi bi bj a
      refine ⟨s, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have his : i ∈ s ↔ bi = true := by cases bi <;> cases bj <;> simp [s, phi, hij, hia]
      have hjs : j ∈ s ↔ bj = true := by cases bi <;> cases bj <;> simp [s, phi, hij.symm, hja]
      have hsr : s ∩ rem = a := by
        ext x
        by_cases hxi : x = i
        · subst hxi; cases bi <;> cases bj <;> simp [s, phi, hi_not_rem, hia]
        · by_cases hxj : x = j
          · subst hxj; cases bi <;> cases bj <;> simp [s, phi, hj_not_rem, hja]
          · have hxs : x ∈ s ↔ x ∈ a := by
              cases bi <;> cases bj <;> simp [s, phi, hxi, hxj]
            exact ⟨fun hx ↦ hxs.mp (Finset.mem_inter.mp hx).1,
              fun hx ↦ Finset.mem_inter.mpr ⟨hxs.mpr hx, hp hx⟩⟩
      simp [his, hjs, hsr]
    · intro s _
      have hs_eq : s = phi (decide (i ∈ s)) (decide (j ∈ s)) (s ∩ rem) := by
        ext x
        by_cases hxi : x = i
        · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
            simp [phi, hxi, hi, hj, hij, hi_not_rem]
        · by_cases hxj : x = j
          · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
              simp [phi, hxj, hi, hj, hij.symm, hj_not_rem]
          · have hxrem := hmem_rem hxi hxj
            by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
              simp [phi, hi, hj, hxi, hxj, hxrem]
      dsimp only
      conv_rhs => rw [← hs_eq]
  have hsum_all : pbCdfPoly n k q =
      ∑ a ∈ rem.powerset,
        ((if a.card ≤ k then 1 else 0) * (1 - q i) * (1 - q j) +
         (if a.card + 1 ≤ k then 1 else 0) * (q i * (1 - q j) + (1 - q i) * q j) +
         (if a.card + 2 ≤ k then 1 else 0) * (q i * q j)) * w a := by
    rw [hbij, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    have harem := Finset.mem_powerset.mp ha
    have hia : i ∉ a := fun h ↦ hi_not_rem (harem h)
    have hja : j ∉ a := fun h ↦ hj_not_rem (harem h)
    have hc10 : (insert i a).card = a.card + 1 := Finset.card_insert_of_notMem hia
    have hc01 : (insert j a).card = a.card + 1 := Finset.card_insert_of_notMem hja
    have hc11 : (insert i (insert j a)).card = a.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hia]), hc01]
    rw [Finset.sum_product]
    simp only [Fintype.sum_bool, phi]
    rw [hc10, hc01, hc11, hterm_00 harem, hterm_10 harem, hterm_01 harem, hterm_11 harem]
    split_ifs <;> ring
  have hsum_by_card : ∀ M : ℕ,
      ∑ a ∈ rem.powerset, (if a.card ≤ M then (1 : ℝ) else 0) * w a =
        ∑ m ∈ Finset.Iic M, remWeight rem q m := by
    intro M
    have h1 : ∑ a ∈ rem.powerset, (if a.card ≤ M then (1 : ℝ) else 0) * w a =
        ∑ m ∈ Finset.Iic M, ∑ a ∈ rem.powerset.filter (fun a ↦ a.card = m), w a := by
      rw [← Finset.sum_biUnion]
      · simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr
          (by ext a; simp [Finset.mem_biUnion, Finset.mem_filter, and_comm])
          (fun _ _ ↦ rfl)
      · intro m₁ _ m₂ _ hne
        simp only [Finset.disjoint_left, Finset.mem_filter]
        rintro a ⟨_, rfl⟩ ⟨_, h2⟩
        exact hne h2
    rw [h1]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [remWeight, w]
  have hcoeff : ∀ a : Finset (Fin n),
      ((if a.card ≤ k then (1 : ℝ) else 0) * (1 - q i) * (1 - q j) +
       (if a.card + 1 ≤ k then (1 : ℝ) else 0) * (q i * (1 - q j) + (1 - q i) * q j) +
       (if a.card + 2 ≤ k then (1 : ℝ) else 0) * (q i * q j)) =
      (if a.card ≤ k then (1 : ℝ) else 0) -
      (q i + q j) * ((if a.card ≤ k then (1 : ℝ) else 0) - (if a.card + 1 ≤ k then 1 else 0)) +
      (q i * q j) * ((if a.card ≤ k then (1 : ℝ) else 0) -
        2 * (if a.card + 1 ≤ k then 1 else 0) + (if a.card + 2 ≤ k then 1 else 0)) := by
    intro a; split_ifs <;> ring
  rw [hsum_all]
  simp_rw [hcoeff]
  simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hsum_by_card k]
  have hsum_succ : ∀ m : ℕ, ∑ x ∈ Finset.Iic (m + 1), remWeight rem q (x : ℤ) =
      (∑ x ∈ Finset.Iic m, remWeight rem q (x : ℤ)) + remWeight rem q ((m + 1 : ℕ) : ℤ) := by
    intro m; simp_rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
  rcases k with _ | k'
  · have h1 : ∀ a : Finset (Fin n), ¬ (a.card + 1 ≤ 0) := fun a ↦ by omega
    have h2 : ∀ a : Finset (Fin n), ¬ (a.card + 2 ≤ 0) := fun a ↦ by omega
    have hneg : remWeight rem q (-1) = 0 := by simp [remWeight]
    have hIic0 : ∑ m ∈ Finset.Iic (0 : ℕ), remWeight rem q (m : ℤ) = remWeight rem q 0 := by
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_one, Nat.cast_zero]
    simp only [h1, h2, ↓reduceIte, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, hIic0,
      Nat.cast_zero, zero_sub, hneg]
    ring
  · have hshift1 : ∀ a : Finset (Fin n), (a.card + 1 ≤ k' + 1) ↔ (a.card ≤ k') :=
      fun a ↦ by omega
    simp_rw [hshift1, hsum_by_card k']
    have hk_sub : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by push_cast; ring
    rcases k' with _ | k''
    · have h2 : ∀ a : Finset (Fin n), ¬ (a.card + 2 ≤ 0 + 1) := fun a ↦ by omega
      have hIic0 : ∑ m ∈ Finset.Iic (0 : ℕ), remWeight rem q (m : ℤ) = remWeight rem q 0 := by
        rw [← Nat.range_succ_eq_Iic, Finset.sum_range_one, Nat.cast_zero]
      simp only [h2, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hk_sub, hsum_succ 0, hIic0]
      simp only [Nat.cast_zero, zero_add, Nat.cast_one]
      ring
    · have hshift2 : ∀ a : Finset (Fin n), (a.card + 2 ≤ k'' + 1 + 1) ↔ (a.card ≤ k'') :=
        fun a ↦ by omega
      simp_rw [hshift2, hsum_by_card k'']
      rw [hk_sub, hsum_succ (k'' + 1), hsum_succ k'']
      ring

private lemma pbCdfPoly_pair_sub_eq {n : ℕ} (k : ℕ) {i j : Fin n} (hij : i ≠ j)
    {q q' : Fin n → ℝ} (hsum' : q' i + q' j = q i + q j)
    (hrem' : ∀ l, l ≠ i → l ≠ j → q' l = q l) :
    let rem := (Finset.univ.erase i).erase j
    pbCdfPoly n k q' - pbCdfPoly n k q =
      (q' i * q' j - q i * q j) * (remWeight rem q k - remWeight rem q ((k : ℤ) - 1)) ∧
    ∑ l, q' l = ∑ l, q l := by
  classical
  let rem := (Finset.univ.erase i).erase j
  have hrem_eq : ∀ m : ℤ, remWeight rem q' m = remWeight rem q m := by
    intro m
    unfold remWeight
    split_ifs with hm
    · apply Finset.sum_congr rfl
      intro s hs
      have hsrem : s ⊆ rem := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      congr 1
      · apply Finset.prod_congr rfl
        intro l hl
        have hlrem : l ∈ rem := hsrem hl
        simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hlrem
        exact hrem' l hlrem.2 hlrem.1
      · apply Finset.prod_congr rfl
        intro l hl
        have hlrem : l ∈ rem := (Finset.mem_sdiff.mp hl).1
        simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hlrem
        rw [hrem' l hlrem.2 hlrem.1]
    · rfl
  have hp1 := pbCdfPoly_two_coord_decomp k hij q
  have hp2 := pbCdfPoly_two_coord_decomp k hij q'
  change pbCdfPoly n k q = (∑ m ∈ Finset.Iic k, remWeight rem q m) -
    (q i + q j) * remWeight rem q k +
    (q i * q j) * (remWeight rem q k - remWeight rem q ((k : ℤ) - 1)) at hp1
  change pbCdfPoly n k q' = (∑ m ∈ Finset.Iic k, remWeight rem q' m) -
    (q' i + q' j) * remWeight rem q' k +
    (q' i * q' j) * (remWeight rem q' k - remWeight rem q' ((k : ℤ) - 1)) at hp2
  have hsum_rem : (∑ m ∈ Finset.Iic k, remWeight rem q' m) =
      ∑ m ∈ Finset.Iic k, remWeight rem q m :=
    Finset.sum_congr rfl fun m _ ↦ hrem_eq m
  rw [hrem_eq, hrem_eq ((k : ℤ) - 1), hsum_rem, hsum'] at hp2
  refine ⟨?_, ?_⟩
  · rw [hp2, hp1]; ring
  · have hdiff_sum : (∑ l, q' l) - (∑ l, q l) = 0 := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
          (fun l _ hl ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            rw [hrem' l hl.1 hl.2, sub_self]),
        Finset.sum_pair hij]
      linarith
    linarith

private lemma pbCdfPoly_perturbed_step {n : ℕ} (k : ℕ) (ε : ℝ)
    {q : Fin n → ℝ} (hq01 : ∀ l, q l ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ q' : Fin n → ℝ, (∀ l, q' l ∈ Icc (0 : ℝ) 1) → ∑ l, q' l = ∑ l, q l →
      pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2 ≤
        pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2)
    {i j : Fin n} (hij : i ≠ j)
    (hi : q i ∈ Ioo (0 : ℝ) 1) (hj : q j ∈ Ioo (0 : ℝ) 1) (hne : q i ≠ q j) :
    ∃ q' : Fin n → ℝ, (∀ l, q' l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q' l = ∑ l, q l ∧
      pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2 ≤
        pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2 ∧
      (Finset.univ.filter (fun l ↦ q l = 0 ∨ q l = 1)).card <
        (Finset.univ.filter (fun l ↦ q' l = 0 ∨ q' l = 1)).card := by
  classical
  let rem := (Finset.univ.erase i).erase j
  let c := remWeight rem q k - remWeight rem q ((k : ℤ) - 1) + 2 * ε
  have hobj_eq : ∀ q' : Fin n → ℝ, q' i + q' j = q i + q j →
      (∀ l, l ≠ i → l ≠ j → q' l = q l) →
      (pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2) -
      (pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2) =
      c * (q' i * q' j - q i * q j) := by
    intro q' hsum' hrem'
    have hpoly := (pbCdfPoly_pair_sub_eq k hij hsum' hrem').1
    have hsq_sum : (∑ l, (q' l - 1 / 2) ^ 2) - (∑ l, (q l - 1 / 2) ^ 2) =
        -2 * (q' i * q' j - q i * q j) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_zero : ∀ l ∈ Finset.univ, l ∉ ({i, j} : Finset (Fin n)) →
          (q' l - 1 / 2) ^ 2 - (q l - 1 / 2) ^ 2 = 0 := by
        intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        rw [hrem' l hl.1 hl.2, sub_self]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hsub_zero,
        Finset.sum_pair hij]
      have hsq : (q' i + q' j) ^ 2 = (q i + q j) ^ 2 := by rw [hsum']
      linarith
    dsimp [c]
    linear_combination hpoly - ε * hsq_sum
  by_cases hc : c < 0
  · exfalso
    let mid := (q i + q j) / 2
    let q' : Fin n → ℝ := fun l ↦ if l = i ∨ l = j then mid else q l
    have hmid01 : mid ∈ Icc (0 : ℝ) 1 := by
      dsimp [mid]; exact ⟨by linarith [hi.1, hj.1], by linarith [hi.2, hj.2]⟩
    have hq'01 : ∀ l, q' l ∈ Icc (0 : ℝ) 1 := by
      intro l; dsimp [q']; split_ifs
      · exact hmid01
      · exact hq01 l
    have hsum_q' : ∑ l, q' l = ∑ l, q l := by
      have hdiff_sum : (∑ l, q' l) - (∑ l, q l) = 0 := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
            (fun l _ hl ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              simp [q', hl.1, hl.2]),
          Finset.sum_pair hij]
        simp only [q', true_or, or_true, ↓reduceIte, mid]
        ring
      linarith
    have hdiff := hobj_eq q'
      (by simp only [q', true_or, or_true, ↓reduceIte, mid]; ring)
      (fun l hli hlj ↦ by simp [q', hli, hlj])
    have hprod_gt : 0 < q' i * q' j - q i * q j := by
      simp only [q', true_or, or_true, ↓reduceIte, mid]
      have : 0 < (q i - q j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
    have hstrict : pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2 <
        pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2 := by
      nlinarith
    exact not_lt_of_ge (hmin q' hq'01 hsum_q') hstrict
  · push Not at hc
    let s := q i + q j
    let a := max (0 : ℝ) (s - 1)
    let b := min (1 : ℝ) s
    let q' : Fin n → ℝ := fun l ↦ if l = i then a else if l = j then b else q l
    have hab : a + b = s := by
      dsimp [a, b, s]
      rcases le_or_gt (q i + q j) 1 with hs1 | hs1
      · rw [max_eq_left (by linarith), min_eq_right hs1]; ring
      · rw [max_eq_right (by linarith), min_eq_left hs1.le]; ring
    have ha01 : a ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hi.2, hj.2])⟩
    have hb01 : b ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith [hi.1, hj.1]), min_le_left _ _⟩
    have hq'01 : ∀ l, q' l ∈ Icc (0 : ℝ) 1 := by
      intro l; dsimp [q']; split_ifs
      · exact ha01
      · exact hb01
      · exact hq01 l
    have hsum_q' : ∑ l, q' l = ∑ l, q l := by
      have hdiff_sum : (∑ l, q' l) - (∑ l, q l) = 0 := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
            (fun l _ hl ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              simp [q', hl.1, hl.2]),
          Finset.sum_pair hij]
        simp only [q', ↓reduceIte, hij.symm]
        linarith
      linarith
    have hdiff := hobj_eq q'
      (by simp only [q', ↓reduceIte, hij.symm]; exact hab)
      (fun l hli hlj ↦ by simp [q', hli, hlj])
    have hprod_le : q' i * q' j ≤ q i * q j := by
      simp only [q', ↓reduceIte, hij.symm, a, b, s]
      rcases le_or_gt (q i + q j) 1 with hs1 | hs1
      · rw [max_eq_left (by linarith), min_eq_right hs1, zero_mul]
        exact mul_nonneg hi.1.le hj.1.le
      · rw [max_eq_right (by linarith), min_eq_left hs1.le, mul_one]
        nlinarith [hi.2, hj.2]
    have hbdry : a = 0 ∨ b = 1 := by
      dsimp [a, b, s]
      rcases le_or_gt (q i + q j) 1 with hs1 | hs1
      · exact Or.inl (max_eq_left (by linarith))
      · exact Or.inr (min_eq_left hs1.le)
    refine ⟨q', hq'01, hsum_q', by nlinarith, ?_⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun l hl ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have hli : l ≠ i := by rintro rfl; rcases hl with h | h <;> linarith [hi.1, hi.2]
      have hlj : l ≠ j := by rintro rfl; rcases hl with h | h <;> linarith [hj.1, hj.2]
      simpa [q', hli, hlj] using hl
    · rcases hbdry with ha0 | hb1
      · have hmem : i ∈ Finset.univ.filter (fun l ↦ q' l = 0 ∨ q' l = 1) := by
          simp [q', ha0]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with h | h <;> linarith [hi.1, hi.2]
      · have hmem : j ∈ Finset.univ.filter (fun l ↦ q' l = 0 ∨ q' l = 1) := by
          simp [q', hij.symm, hb1]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with h | h <;> linarith [hj.1, hj.2]

private lemma isCompact_box_sum (n : ℕ) (S : ℝ) :
    IsCompact {q : Fin n → ℝ | (∀ l, q l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q l = S} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {q : Fin n → ℝ | ∑ l, q l = S} :=
    isClosed_eq (by fun_prop) continuous_const
  have heq : (Set.pi Set.univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) ∩ {q : Fin n → ℝ | ∑ l, q l = S} =
      {q : Fin n → ℝ | (∀ l, q l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q l = S} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  rw [← heq]
  exact hbox.inter_right hclosed

private lemma exists_perturbed_minimizer_interior_const {n : ℕ} (hn : 0 < n) (k : ℕ)
    {S : ℝ} (hS0 : 0 ≤ S) (hSn : S ≤ n) (ε : ℝ) :
    ∃ q : Fin n → ℝ, (∀ l, q l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q l = S ∧
      (∀ q' : Fin n → ℝ, (∀ l, q' l ∈ Icc (0 : ℝ) 1) → ∑ l, q' l = S →
        pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2 ≤
          pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2) ∧
      (∀ i j : Fin n, q i ∈ Ioo (0 : ℝ) 1 → q j ∈ Ioo (0 : ℝ) 1 → q i = q j) := by
  let K : Set (Fin n → ℝ) := {q | (∀ l, q l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q l = S}
  have hK_compact : IsCompact K := isCompact_box_sum n S
  have hK_ne : K.Nonempty := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨fun _ ↦ S / n, fun _ ↦ ⟨div_nonneg hS0 hn_pos.le,
      (div_le_one hn_pos).mpr hSn⟩, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'
  have hcont : Continuous (fun q : Fin n → ℝ ↦ pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2) := by
    have h1 := continuous_pbCdfPoly n k
    fun_prop
  obtain ⟨q₀, hq₀K, hq₀min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  have hstep_ind : ∀ m : ℕ, ∀ q : Fin n → ℝ, q ∈ K →
      (∀ q' ∈ K, pbCdfPoly n k q - ε * ∑ l, (q l - 1 / 2) ^ 2 ≤
        pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2) →
      n - (Finset.univ.filter (fun l ↦ q l = 0 ∨ q l = 1)).card ≤ m →
      ∃ q' ∈ K,
        (∀ q'' ∈ K, pbCdfPoly n k q' - ε * ∑ l, (q' l - 1 / 2) ^ 2 ≤
          pbCdfPoly n k q'' - ε * ∑ l, (q'' l - 1 / 2) ^ 2) ∧
        (∀ i j : Fin n, q' i ∈ Ioo (0 : ℝ) 1 → q' j ∈ Ioo (0 : ℝ) 1 → q' i = q' j) := by
    intro m
    induction m with
    | zero =>
      intro q hqK hqmin hm
      refine ⟨q, hqK, hqmin, fun i j hi hj ↦ ?_⟩
      exfalso
      have hcard_lt : (Finset.univ.filter (fun l ↦ q l = 0 ∨ q l = 1)).card <
          (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
        have hmem : i ∈ Finset.univ.filter (fun l ↦ q l = 0 ∨ q l = 1) := by
          rw [heq]; exact Finset.mem_univ i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with h | h <;> linarith [hi.1, hi.2]
      rw [Finset.card_univ, Fintype.card_fin] at hcard_lt
      omega
    | succ m ih =>
      intro q hqK hqmin hm
      by_cases hall : ∀ i j : Fin n, q i ∈ Ioo (0 : ℝ) 1 → q j ∈ Ioo (0 : ℝ) 1 → q i = q j
      · exact ⟨q, hqK, hqmin, hall⟩
      · push Not at hall
        rcases hall with ⟨i, j, hi, hj, hne⟩
        have hij : i ≠ j := fun h ↦ hne (congrArg q h)
        obtain ⟨q', hq'01, hsum', hle', hlt_card⟩ :=
          pbCdfPoly_perturbed_step k ε hqK.1
            (fun q'' h01 hsum'' ↦ hqmin q'' ⟨h01, hsum''.trans hqK.2⟩) hij hi hj hne
        have hq'K : q' ∈ K := ⟨hq'01, hsum'.trans hqK.2⟩
        refine ih q' hq'K (fun q'' hq''K ↦ hle'.trans (hqmin q'' hq''K)) ?_
        have hcard_univ : (Finset.univ.filter (fun l ↦ q' l = 0 ∨ q' l = 1)).card ≤ n := by
          simpa using Finset.card_filter_le Finset.univ (fun l ↦ q' l = 0 ∨ q' l = 1)
        omega
  obtain ⟨q, hqK, hqmin, hall⟩ := hstep_ind n q₀ hq₀K (fun q' hq'K ↦ hq₀min hq'K) (Nat.sub_le _ _)
  exact ⟨q, hqK.1, hqK.2, fun q' h01 hsum' ↦ hqmin q' ⟨h01, hsum'⟩, hall⟩

private lemma exists_minimizer_interior_const {n : ℕ} (hn : 0 < n) (k : ℕ)
    {S : ℝ} (hS0 : 0 ≤ S) (hSn : S ≤ n) :
    ∃ q : Fin n → ℝ, (∀ l, q l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q l = S ∧
      (∀ q' : Fin n → ℝ, (∀ l, q' l ∈ Icc (0 : ℝ) 1) → ∑ l, q' l = S →
        pbCdfPoly n k q ≤ pbCdfPoly n k q') ∧
      (∀ i j : Fin n, q i ∈ Ioo (0 : ℝ) 1 → q j ∈ Ioo (0 : ℝ) 1 → q i = q j) := by
  let K : Set (Fin n → ℝ) := {q | (∀ l, q l ∈ Icc (0 : ℝ) 1) ∧ ∑ l, q l = S}
  have hK_compact : IsCompact K := isCompact_box_sum n S
  have hseq : ∀ m : ℕ, ∃ q : Fin n → ℝ, q ∈ K ∧
      (∀ q' : Fin n → ℝ, (∀ l, q' l ∈ Icc (0 : ℝ) 1) → ∑ l, q' l = S →
        pbCdfPoly n k q - (1 / ((m : ℝ) + 1)) * ∑ l, (q l - 1 / 2) ^ 2 ≤
          pbCdfPoly n k q' - (1 / ((m : ℝ) + 1)) * ∑ l, (q' l - 1 / 2) ^ 2) ∧
      (∀ i j : Fin n, q i ∈ Ioo (0 : ℝ) 1 → q j ∈ Ioo (0 : ℝ) 1 → q i = q j) := by
    intro m
    obtain ⟨q, h01, hsum, hmin, hall⟩ :=
      exists_perturbed_minimizer_interior_const hn k hS0 hSn (1 / ((m : ℝ) + 1))
    exact ⟨q, ⟨h01, hsum⟩, hmin, hall⟩
  choose qm hqmK hqm_min hqm_const using hseq
  obtain ⟨q, hqK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hqmK
  refine ⟨q, hqK.1, hqK.2, fun q' h01' hsum' ↦ ?_, fun i j hi hj ↦ ?_⟩
  · have hlim_lhs : Tendsto (fun m ↦
        pbCdfPoly n k (qm (φ m)) - (1 / ((φ m : ℝ) + 1)) * ∑ l, (qm (φ m) l - 1 / 2) ^ 2)
        atTop (𝓝 (pbCdfPoly n k q - 0 * ∑ l, (q l - 1 / 2) ^ 2)) := by
      have h1 : Tendsto (fun m ↦ pbCdfPoly n k (qm (φ m))) atTop (𝓝 (pbCdfPoly n k q)) :=
        (continuous_pbCdfPoly n k).continuousAt.tendsto.comp hφ_lim
      have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have hcont_sq : Continuous fun x : Fin n → ℝ ↦ ∑ l, (x l - 1 / 2) ^ 2 := by fun_prop
      have h3 : Tendsto (fun m ↦ ∑ l, (qm (φ m) l - 1 / 2) ^ 2) atTop
          (𝓝 (∑ l, (q l - 1 / 2) ^ 2)) :=
        hcont_sq.continuousAt.tendsto.comp hφ_lim
      exact h1.sub (h2.mul h3)
    have hlim_rhs : Tendsto (fun m ↦
        pbCdfPoly n k q' - (1 / ((φ m : ℝ) + 1)) * ∑ l, (q' l - 1 / 2) ^ 2)
        atTop (𝓝 (pbCdfPoly n k q' - 0 * ∑ l, (q' l - 1 / 2) ^ 2)) := by
      have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      exact tendsto_const_nhds.sub (h2.mul tendsto_const_nhds)
    have hle_seq : ∀ m,
        pbCdfPoly n k (qm (φ m)) - (1 / ((φ m : ℝ) + 1)) * ∑ l, (qm (φ m) l - 1 / 2) ^ 2 ≤
        pbCdfPoly n k q' - (1 / ((φ m : ℝ) + 1)) * ∑ l, (q' l - 1 / 2) ^ 2 :=
      fun m ↦ hqm_min (φ m) q' h01' hsum'
    have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_seq)
    linarith
  · have hlim_i : Tendsto (fun m ↦ qm (φ m) i) atTop (𝓝 (q i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hφ_lim
    have hlim_j : Tendsto (fun m ↦ qm (φ m) j) atTop (𝓝 (q j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hφ_lim
    have hev : ∀ᶠ m in atTop, qm (φ m) i = qm (φ m) j := by
      filter_upwards [hlim_i.eventually (Ioo_mem_nhds hi.1 hi.2),
        hlim_j.eventually (Ioo_mem_nhds hj.1 hj.2)] with m hmi hmj
      exact hqm_const (φ m) i j hmi hmj
    exact tendsto_nhds_unique_of_eventuallyEq hlim_i hlim_j hev

end Helpers

/-! ### Public two-coordinate variation and interior-constant minimizer theorems -/

/-- **Two-coordinate variation formula for Poisson–binomial lower tails**: replacing two distinct
trial probabilities `p i, p j` by `p' i, p' j` with
`(p' i : ℝ) + (p' j : ℝ) = (p i : ℝ) + (p j : ℝ)` and all other trials unchanged shifts
`(poissonBinomialMeasure p).real (Set.Iic k)` by the product difference times the mass gap
`P(S_{-ij} = k) - P(S_{-ij} = k - 1)` of the remaining trials. -/
theorem poissonBinomial_real_Iic_two_coord_diff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    {i j : ι} (hij : i ≠ j) {p p' : ι → unitInterval}
    (hsum : (p' i : ℝ) + (p' j : ℝ) = (p i : ℝ) + (p j : ℝ))
    (hrem : ∀ l, l ≠ i → l ≠ j → p' l = p l) :
    let pRem : {l : ι // l ≠ i ∧ l ≠ j} → unitInterval := fun l ↦ p l.val
    (poissonBinomialMeasure p').real (Iic k) - (poissonBinomialMeasure p).real (Iic k) =
      ((p' i : ℝ) * (p' j : ℝ) - (p i : ℝ) * (p j : ℝ)) *
        ((poissonBinomialMeasure pRem).real {k} -
          if 0 < k then (poissonBinomialMeasure pRem).real {k - 1} else 0) ∧
    ∑ l, (p' l : ℝ) = ∑ l, (p l : ℝ) := by
  classical
  intro pRem
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let i' := e.symm i
  let j' := e.symm j
  have hij' : i' ≠ j' := fun h ↦ hij (e.symm.injective h)
  let p₀ : Fin n → unitInterval := p ∘ e
  let p₀' : Fin n → unitInterval := p' ∘ e
  have hsum₀ : (p₀' i' : ℝ) + (p₀' j' : ℝ) = (p₀ i' : ℝ) + (p₀ j' : ℝ) := by
    simpa [p₀, p₀', i', j'] using hsum
  have hrem₀ : ∀ l, l ≠ i' → l ≠ j' → (p₀' l : ℝ) = (p₀ l : ℝ) := by
    intro l hli hlj
    have h1 : e l ≠ i := fun h ↦ hli (by simp [i', ← h])
    have h2 : e l ≠ j := fun h ↦ hlj (by simp [j', ← h])
    exact congrArg Subtype.val (hrem (e l) h1 h2)
  have hpair := pbCdfPoly_pair_sub_eq k hij' (q := fun l ↦ (p₀ l : ℝ))
    (q' := fun l ↦ (p₀' l : ℝ)) (by simpa using hsum₀) hrem₀
  have hp_eq : poissonBinomialMeasure p₀ = poissonBinomialMeasure p :=
    poissonBinomialMeasure_comp_equiv e p
  have hp'_eq : poissonBinomialMeasure p₀' = poissonBinomialMeasure p' :=
    poissonBinomialMeasure_comp_equiv e p'
  let eRem : {x : Fin n // x ≠ i' ∧ x ≠ j'} ≃ {l : ι // l ≠ i ∧ l ≠ j} :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property.1 (by simp [i', ← h]),
      fun h ↦ x.property.2 (by simp [j', ← h])⟩
      invFun := fun l ↦ ⟨e.symm l.val, fun h ↦ l.property.1 (e.symm.injective h),
        fun h ↦ l.property.2 (e.symm.injective h)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨l, _⟩ ↦ Subtype.ext (e.apply_symm_apply l) }
  have hpRem_eq : poissonBinomialMeasure (fun x : {x : Fin n // x ≠ i' ∧ x ≠ j'} ↦ p₀ x.val) =
      poissonBinomialMeasure pRem :=
    poissonBinomialMeasure_comp_equiv eRem pRem
  have hrem_k : remWeight ((Finset.univ.erase i').erase j') (fun l ↦ (p₀ l : ℝ)) k =
      (poissonBinomialMeasure pRem).real {k} := by
    rw [remWeight_eq_poissonBinomialMeasure_real_singleton p₀ k, hpRem_eq]
  have hrem_km1 :
      remWeight ((Finset.univ.erase i').erase j') (fun l ↦ (p₀ l : ℝ)) ((k : ℤ) - 1) =
        if 0 < k then (poissonBinomialMeasure pRem).real {k - 1} else 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [remWeight]
    · have hcast : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hcast,
        remWeight_eq_poissonBinomialMeasure_real_singleton p₀ (k - 1), hpRem_eq]
  refine ⟨?_, ?_⟩
  · rw [← hp_eq, ← hp'_eq, ← pbCdfPoly_eq_poissonBinomialMeasure_real_Iic k p₀,
      ← pbCdfPoly_eq_poissonBinomialMeasure_real_Iic k p₀', hpair.1, hrem_k, hrem_km1]
    simp [p₀, p₀', i', j']
  · rw [← Fintype.sum_equiv e (fun l ↦ (p₀' l : ℝ)) (fun l ↦ (p' l : ℝ)) (fun _ ↦ rfl),
      ← Fintype.sum_equiv e (fun l ↦ (p₀ l : ℝ)) (fun l ↦ (p l : ℝ)) (fun _ ↦ rfl)]
    exact hpair.2

/-- **Hoeffding's interior-constancy theorem for Poisson–binomial minimizers**: for every nonempty
finite index type `ι`, threshold `k : ℕ`, and target sum `0 ≤ S ≤ Fintype.card ι`, there exists
`p : ι → unitInterval` with `∑ i, (p i : ℝ) = S` minimizing
`(poissonBinomialMeasure p).real (Iic k)` such that all coordinates `(p i : ℝ) ∈ (0, 1)` coincide.
-/
theorem exists_poissonBinomial_minimizer_interior_const {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (k : ℕ) {S : ℝ} (hS0 : 0 ≤ S) (hSn : S ≤ Fintype.card ι) :
    ∃ p : ι → unitInterval, ∑ i, (p i : ℝ) = S ∧
      (∀ p' : ι → unitInterval, ∑ i, (p' i : ℝ) = S →
        (poissonBinomialMeasure p).real (Iic k) ≤ (poissonBinomialMeasure p').real (Iic k)) ∧
      (∀ i j : ι, (p i : ℝ) ∈ Ioo (0 : ℝ) 1 → (p j : ℝ) ∈ Ioo (0 : ℝ) 1 → p i = p j) := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  obtain ⟨q, hq01, hq_sum, hq_min, hq_const⟩ :=
    exists_minimizer_interior_const (n := n) hι k hS0 hSn
  let p : ι → unitInterval := fun i ↦ ⟨q (e i), hq01 (e i)⟩
  let p₀ : Fin n → unitInterval := fun l ↦ ⟨q l, hq01 l⟩
  have hp_eq : poissonBinomialMeasure p = poissonBinomialMeasure p₀ :=
    poissonBinomialMeasure_comp_equiv e p₀
  refine ⟨p, ?_, ?_, ?_⟩
  · change ∑ i, q (e i) = S
    rw [Fintype.sum_equiv e _ q fun _ ↦ rfl]
    exact hq_sum
  · intro p' hp'_sum
    let p₀' : Fin n → unitInterval := p' ∘ e.symm
    have hp'_eq : poissonBinomialMeasure p₀' = poissonBinomialMeasure p' :=
      poissonBinomialMeasure_comp_equiv e.symm p'
    have hp₀'_sum : ∑ l, (p₀' l : ℝ) = S := by
      rw [Fintype.sum_equiv e.symm (fun l ↦ (p₀' l : ℝ)) (fun i ↦ (p' i : ℝ)) fun _ ↦ rfl]
      exact hp'_sum
    rw [hp_eq, ← hp'_eq, ← pbCdfPoly_eq_poissonBinomialMeasure_real_Iic k p₀,
      ← pbCdfPoly_eq_poissonBinomialMeasure_real_Iic k p₀']
    exact hq_min (fun l ↦ (p₀' l : ℝ)) (fun l ↦ (p₀' l).property) hp₀'_sum
  · intro i j hi hj
    exact Subtype.ext (hq_const (e i) (e j) hi hj)

end ProbabilityTheory
