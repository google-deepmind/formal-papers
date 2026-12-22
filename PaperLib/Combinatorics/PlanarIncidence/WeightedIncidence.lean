module

public import PaperLib.Combinatorics.PlanarIncidence.MobiusIncidence

/-!
# Abstract Dyadic Weight-Lifting for Finite Incidences

This module establishes abstract single-exponent and bi-exponent dyadic weight-lifting theorems
for general finite incidence relations, lifting unweighted subset bounds on all nonempty
subfamilies $H' \subseteq H$ to weighted incidence bounds without logarithmic loss on the
point-only term. It builds directly on `Finset.sum_dyadicShell_rpow_le` and the Möbius
incidence interface in `PaperLib.Combinatorics.PlanarIncidence.MobiusIncidence`, and records
non-vacuity, exponent-sharpness, and totalized-division pole-guard witnesses.

## Main declarations

- **Dyadic weight-lifting constant**:
  `Finset.dyadicWeightConst`, `Finset.dyadicWeightConst_def`,
  `Finset.dyadicWeightConst_pos`, `Finset.dyadicWeightConst_nonneg`.
- **Abstract dyadic weight-lifting theorems**:
  `Finset.sum_mul_le_of_biexponent_sum_subset_le`,
  `Finset.sum_mul_le_of_biexponentDyadicBound`,
  `Finset.sum_mul_le_of_dyadicWeightBound`.
- **Non-vacuity and sharpness witnesses**:
  `Finset.exists_dyadicWeightBound_witness`,
  `Finset.not_forall_dyadicWeightBound_at_half`.
- **Totalized-division pole guards for Möbius incidences**:
  `Real.not_isMobiusIncident_pole`,
  `Real.exists_pole_div_eq_not_isMobiusIncident`.

## References

* Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, Audie Warren, *An Energy Bound in the
  Affine Group*, arXiv:1911.03401 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Dyadic Weight-Lifting Constant -/

section DyadicConst

/-- Explicit dyadic weight-lifting constant
$C(\beta) = \frac{2}{1 - 2^{-(1-\beta)}} + \frac{2}{1 - 2^{-(2\beta - 1)}}$
arising from Mudgal's dyadic shell decomposition for exponents $\beta \in (1/2, 1)$. -/
noncomputable def dyadicWeightConst (β : ℝ) : ℝ :=
  2 / (1 - (2 : ℝ) ^ (-(1 - β))) + 2 / (1 - (2 : ℝ) ^ (-(2 * β - 1)))

/-- Definitional expansion of `Finset.dyadicWeightConst`. -/
theorem dyadicWeightConst_def (β : ℝ) :
    dyadicWeightConst β =
      2 / (1 - (2 : ℝ) ^ (-(1 - β))) + 2 / (1 - (2 : ℝ) ^ (-(2 * β - 1))) := rfl

/-- Positivity of `Finset.dyadicWeightConst β` for every exponent $\beta \in (1/2, 1)$. -/
theorem dyadicWeightConst_pos {β : ℝ} (hβ : β ∈ Set.Ioo ((1 : ℝ) / 2) 1) :
    0 < dyadicWeightConst β := by
  rw [dyadicWeightConst_def]
  have h1 : (2 : ℝ) ^ (-(1 - β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hβ.2])
  have h2 : (2 : ℝ) ^ (-(2 * β - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hβ.1])
  have hd1 : 0 < 1 - (2 : ℝ) ^ (-(1 - β)) := sub_pos.mpr h1
  have hd2 : 0 < 1 - (2 : ℝ) ^ (-(2 * β - 1)) := sub_pos.mpr h2
  positivity

/-- Nonnegativity of `Finset.dyadicWeightConst β` for every exponent $\beta \in (1/2, 1)$. -/
theorem dyadicWeightConst_nonneg {β : ℝ} (hβ : β ∈ Set.Ioo ((1 : ℝ) / 2) 1) :
    0 ≤ dyadicWeightConst β := (dyadicWeightConst_pos hβ).le

end DyadicConst

/-! ### 2. Abstract Dyadic Weight-Lifting Theorems -/

section AbstractDyadic

private lemma sum_two_pow_succ_le_four_mul {M : ℕ} (hM : 0 < M) :
    ∑ j ∈ range (Nat.log 2 M + 1), (2 : ℝ) ^ (j + 1) ≤ 4 * (M : ℝ) := by
  set J : ℕ := Nat.log 2 M
  have hgeom : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ (J + 1) - 1) := by
    have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (J + 1)
    have h2p : ∑ i ∈ range (J + 1), (2 : ℝ) ^ (i + 1) =
        (∑ i ∈ range (J + 1), (2 : ℝ) ^ i) * 2 := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ ↦ pow_succ 2 i
    rw [h2p, hg]
    ring
  have hJ_le : (2 : ℝ) ^ J ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
  rw [hgeom, pow_succ]
  linarith

private lemma pairwiseDisjoint_dyadicShell {ι : Type*} (H : Finset ι) (w : ι → ℕ) (J : ℕ) :
    (range (J + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ H.filter fun u ↦ 2 ^ j ≤ w u ∧ w u < 2 ^ (j + 1)) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro u hui huj
  have hi := (mem_filter.mp hui).2
  have hj := (mem_filter.mp huj).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hlt
    omega

private lemma biUnion_dyadicShell_eq_filter_pos {ι : Type*} [DecidableEq ι]
    (H : Finset ι) (w : ι → ℕ) :
    (range (Nat.log 2 (H.sup w) + 1)).biUnion
      (fun j ↦ H.filter fun u ↦ 2 ^ j ≤ w u ∧ w u < 2 ^ (j + 1)) =
      H.filter fun u ↦ 0 < w u := by
  ext u
  simp only [mem_biUnion, mem_range, mem_filter]
  constructor
  · rintro ⟨j, _, huH, hlo, _⟩
    exact ⟨huH, lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hlo⟩
  · rintro ⟨huH, hwu⟩
    refine ⟨Nat.log 2 (w u), Nat.lt_succ_of_le ?_, huH,
      Nat.pow_log_le_self 2 hwu.ne', Nat.lt_pow_succ_log_self one_lt_two (w u)⟩
    exact Nat.log_mono_right (le_sup huH)

private lemma card_product_filter_eq_sum {α β : Type*} (P : Finset α) (H : Finset β)
    (I : α → β → Prop) [DecidableRel I] :
    ((P ×ˢ H).filter fun pu ↦ I pu.1 pu.2).card =
      ∑ u ∈ H, (P.filter fun p ↦ I p u).card := by
  rw [card_filter, sum_product_right]
  exact sum_congr rfl fun u _ ↦ (card_filter _ _).symm

/-- **Abstract bi-exponent dyadic weight-lifting theorem** for any nonnegative function `f : ι → ℝ`
and natural-number weights `w : ι → ℕ`. If every nonempty subset `H' ⊆ H` satisfies
$$\sum_{u \in H'} f(u) \le \Phi_1 |H'|^{\beta_1} + \Phi_2 |H'|^{\beta_2} + B + A |H'|$$
with exponents $\beta_1, \beta_2 \in (1/2, 1)$ and nonnegative coefficients
$\Phi_1, \Phi_2, B, A \ge 0$, then a single dyadic partition yields
$$\sum_{u \in H} f(u)\, w(u) \le
  C(\beta_1) \Phi_1 W_2^{1-\beta_1} W_1^{2\beta_1 - 1}
  + C(\beta_2) \Phi_2 W_2^{1-\beta_2} W_1^{2\beta_2 - 1}
  + 4 \Bigl(\sup_{u \in H} w(u)\Bigr) B + 2 A W_1,$$
where $W_1 = \sum_{u \in H} w(u)$, $W_2 = \sum_{u \in H} w(u)^2$, and $C(\beta)$ is
`Finset.dyadicWeightConst β`. -/
theorem sum_mul_le_of_biexponent_sum_subset_le {ι : Type*} (H : Finset ι)
    (f : ι → ℝ) (w : ι → ℕ) {β₁ β₂ Φ₁ Φ₂ B A : ℝ}
    (hf : ∀ u ∈ H, 0 ≤ f u)
    (hβ₁ : β₁ ∈ Set.Ioo ((1 : ℝ) / 2) 1) (hβ₂ : β₂ ∈ Set.Ioo ((1 : ℝ) / 2) 1)
    (hΦ₁ : 0 ≤ Φ₁) (hΦ₂ : 0 ≤ Φ₂) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hbound : ∀ H' ⊆ H, H'.Nonempty →
      ∑ u ∈ H', f u ≤ Φ₁ * (#H' : ℝ) ^ β₁ + Φ₂ * (#H' : ℝ) ^ β₂ + B + A * (#H' : ℝ)) :
    ∑ u ∈ H, f u * (w u : ℝ) ≤
      dyadicWeightConst β₁ * Φ₁ *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - β₁) * (∑ u ∈ H, (w u : ℝ)) ^ (2 * β₁ - 1) +
        dyadicWeightConst β₂ * Φ₂ *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - β₂) * (∑ u ∈ H, (w u : ℝ)) ^ (2 * β₂ - 1) +
        4 * ((H.sup w : ℕ) : ℝ) * B +
        2 * A * (∑ u ∈ H, (w u : ℝ)) := by
  classical
  set W₁ : ℝ := ∑ u ∈ H, (w u : ℝ)
  set W₂ : ℝ := ∑ u ∈ H, (w u : ℝ) ^ 2
  set Hpos : Finset ι := H.filter fun u ↦ 0 < w u
  have hC₁ : 0 ≤ dyadicWeightConst β₁ := dyadicWeightConst_nonneg hβ₁
  have hC₂ : 0 ≤ dyadicWeightConst β₂ := dyadicWeightConst_nonneg hβ₂
  have hW₁_nn : 0 ≤ W₁ := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hW₂_nn : 0 ≤ W₂ := sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hHpos : Hpos = ∅
  · have hw0 : ∀ u ∈ H, w u = 0 := fun u hu ↦ by
      by_contra hne
      have hmem : u ∈ Hpos := mem_filter.mpr ⟨hu, Nat.pos_of_ne_zero hne⟩
      rw [hHpos] at hmem
      exact notMem_empty u hmem
    have hLHS : ∑ u ∈ H, f u * (w u : ℝ) = 0 :=
      sum_eq_zero fun u hu ↦ by rw [hw0 u hu, Nat.cast_zero, mul_zero]
    rw [hLHS]
    have hsup_nn : (0 : ℝ) ≤ ((H.sup w : ℕ) : ℝ) := Nat.cast_nonneg _
    positivity
  · obtain ⟨u₀, hu₀⟩ := ne_empty_iff_nonempty.mp hHpos
    have hsup_pos : 0 < H.sup w :=
      lt_of_lt_of_le (mem_filter.mp hu₀).2 (le_sup (mem_filter.mp hu₀).1)
    set J : ℕ := Nat.log 2 (H.sup w)
    let shell : ℕ → Finset ι := fun j ↦ H.filter fun u ↦ 2 ^ j ≤ w u ∧ w u < 2 ^ (j + 1)
    have hdisj := pairwiseDisjoint_dyadicShell H w J
    have hpart : (range (J + 1)).biUnion shell = Hpos :=
      biUnion_dyadicShell_eq_filter_pos H w
    have hsplit : ∑ u ∈ H, f u * (w u : ℝ) = ∑ u ∈ Hpos, f u * (w u : ℝ) := by
      rw [← sum_filter_add_sum_filter_not H (fun u ↦ 0 < w u)]
      have hzero : ∑ u ∈ H.filter (fun u ↦ ¬ 0 < w u), f u * (w u : ℝ) = 0 :=
        sum_eq_zero fun u hu ↦ by
          rw [Nat.eq_zero_of_not_pos (mem_filter.mp hu).2, Nat.cast_zero, mul_zero]
      rw [hzero, add_zero]
    have hshell_le : ∑ u ∈ H, f u * (w u : ℝ) ≤
        ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * ∑ u ∈ shell j, f u := by
      rw [hsplit, ← hpart, sum_biUnion hdisj]
      refine sum_le_sum fun j _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun u hu ↦ ?_
      have hlt : (w u : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        have hnat : w u ≤ 2 ^ (j + 1) := (mem_filter.mp hu).2.2.le
        exact_mod_cast hnat
      rw [mul_comm ((2 : ℝ) ^ (j + 1))]
      exact mul_le_mul_of_nonneg_left hlt (hf u (mem_filter.mp hu).1)
    have hstep : ∀ j ∈ range (J + 1),
        (2 : ℝ) ^ (j + 1) * ∑ u ∈ shell j, f u ≤
          Φ₁ * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₁) +
          Φ₂ * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₂) +
          B * (2 : ℝ) ^ (j + 1) +
          A * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) := fun j _ ↦ by
      have hsub : ∑ u ∈ shell j, f u ≤
          Φ₁ * (#(shell j) : ℝ) ^ β₁ + Φ₂ * (#(shell j) : ℝ) ^ β₂ + B +
          A * (#(shell j) : ℝ) := by
        rcases (shell j).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, sum_empty, card_empty, Nat.cast_zero,
            Real.zero_rpow (by linarith [hβ₁.1]), Real.zero_rpow (by linarith [hβ₂.1])]
          linarith
        · exact hbound (shell j) (filter_subset _ _) hne
      have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
      linarith
    have hdecomp : ∑ u ∈ H, f u * (w u : ℝ) ≤
        Φ₁ * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₁) +
        Φ₂ * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₂) +
        B * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1)) +
        A * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) := by
      calc ∑ u ∈ H, f u * (w u : ℝ)
          ≤ ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * ∑ u ∈ shell j, f u := hshell_le
        _ ≤ ∑ j ∈ range (J + 1), (
              Φ₁ * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₁) +
              Φ₂ * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₂) +
              B * (2 : ℝ) ^ (j + 1) +
              A * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ))) := sum_le_sum hstep
        _ = _ := by simp only [sum_add_distrib, ← mul_sum]
    have hsum1 : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₁ ≤
        dyadicWeightConst β₁ * W₂ ^ (1 - β₁) * W₁ ^ (2 * β₁ - 1) :=
      sum_dyadicShell_rpow_le H w hβ₁.1 hβ₁.2 J
    have hsum2 : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₂ ≤
        dyadicWeightConst β₂ * W₂ ^ (1 - β₂) * W₁ ^ (2 * β₂ - 1) :=
      sum_dyadicShell_rpow_le H w hβ₂.1 hβ₂.2 J
    have hsumB : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) ≤ 4 * ((H.sup w : ℕ) : ℝ) :=
      sum_two_pow_succ_le_four_mul hsup_pos
    have hsumA : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ≤ 2 * W₁ := by
      calc ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)
          = ∑ j ∈ range (J + 1), ∑ _u ∈ shell j, 2 * (2 : ℝ) ^ j := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_const, nsmul_eq_mul, pow_succ']; ring
        _ ≤ ∑ j ∈ range (J + 1), ∑ u ∈ shell j, 2 * (w u : ℝ) := by
            refine sum_le_sum fun j _ ↦ sum_le_sum fun u hu ↦ ?_
            have hlo : ((2 ^ j : ℕ) : ℝ) ≤ (w u : ℝ) := by
              exact_mod_cast (mem_filter.mp hu).2.1
            push_cast at hlo
            linarith
        _ = 2 * ∑ j ∈ range (J + 1), ∑ u ∈ shell j, (w u : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by rw [← mul_sum]
        _ = 2 * ∑ u ∈ Hpos, (w u : ℝ) := by rw [← sum_biUnion hdisj, hpart]
        _ ≤ 2 * W₁ := mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
            zero_le_two
    have ht1 : Φ₁ * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₁) ≤
        dyadicWeightConst β₁ * Φ₁ * W₂ ^ (1 - β₁) * W₁ ^ (2 * β₁ - 1) := by
      calc Φ₁ * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₁)
          ≤ Φ₁ * (dyadicWeightConst β₁ * W₂ ^ (1 - β₁) * W₁ ^ (2 * β₁ - 1)) :=
            mul_le_mul_of_nonneg_left hsum1 hΦ₁
        _ = dyadicWeightConst β₁ * Φ₁ * W₂ ^ (1 - β₁) * W₁ ^ (2 * β₁ - 1) := by ring
    have ht2 : Φ₂ * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₂) ≤
        dyadicWeightConst β₂ * Φ₂ * W₂ ^ (1 - β₂) * W₁ ^ (2 * β₂ - 1) := by
      calc Φ₂ * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ β₂)
          ≤ Φ₂ * (dyadicWeightConst β₂ * W₂ ^ (1 - β₂) * W₁ ^ (2 * β₂ - 1)) :=
            mul_le_mul_of_nonneg_left hsum2 hΦ₂
        _ = dyadicWeightConst β₂ * Φ₂ * W₂ ^ (1 - β₂) * W₁ ^ (2 * β₂ - 1) := by ring
    have htB : B * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1)) ≤ 4 * ((H.sup w : ℕ) : ℝ) * B := by
      calc B * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1))
          ≤ B * (4 * ((H.sup w : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsumB hB
        _ = 4 * ((H.sup w : ℕ) : ℝ) * B := by ring
    have htA : A * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) ≤ 2 * A * W₁ := by
      calc A * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ))
          ≤ A * (2 * W₁) := mul_le_mul_of_nonneg_left hsumA hA
        _ = 2 * A * W₁ := by ring
    linarith

/-- **Bi-exponent dyadic weight-lifting theorem for finite incidence relations**:
given finite sets `P : Finset α`, `H : Finset β`, a decidable incidence relation `I : α → β → Prop`,
natural-number weights `w : β → ℕ`, exponents $\beta_1, \beta_2 \in (1/2, 1)$, and nonnegative
parameters $\Phi_1, \Phi_2, B, A \ge 0$, if every nonempty subfamily `H' ⊆ H` satisfies
$$I(P, H') \le \Phi_1 |H'|^{\beta_1} + \Phi_2 |H'|^{\beta_2} + B + A |H'|,$$
then the weighted incidence count satisfies
$$\sum_{u \in H} |\{p \in P : I(p, u)\}|\, w(u) \le
  C(\beta_1) \Phi_1 W_2^{1-\beta_1} W_1^{2\beta_1 - 1}
  + C(\beta_2) \Phi_2 W_2^{1-\beta_2} W_1^{2\beta_2 - 1}
  + 4 \Bigl(\sup_{u \in H} w(u)\Bigr) B + 2 A W_1,$$
with no logarithmic loss on the $B$ term. -/
theorem sum_mul_le_of_biexponentDyadicBound {α β : Type*} (P : Finset α) (H : Finset β)
    (I : α → β → Prop) [DecidableRel I] (w : β → ℕ) {β₁ β₂ Φ₁ Φ₂ B A : ℝ}
    (hβ₁ : β₁ ∈ Set.Ioo ((1 : ℝ) / 2) 1) (hβ₂ : β₂ ∈ Set.Ioo ((1 : ℝ) / 2) 1)
    (hΦ₁ : 0 ≤ Φ₁) (hΦ₂ : 0 ≤ Φ₂) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hbound : ∀ H' ⊆ H, H'.Nonempty →
      (((P ×ˢ H').filter fun pu ↦ I pu.1 pu.2).card : ℝ) ≤
        Φ₁ * (#H' : ℝ) ^ β₁ + Φ₂ * (#H' : ℝ) ^ β₂ + B + A * (#H' : ℝ)) :
    ∑ u ∈ H, ((P.filter fun p ↦ I p u).card : ℝ) * (w u : ℝ) ≤
      dyadicWeightConst β₁ * Φ₁ *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - β₁) * (∑ u ∈ H, (w u : ℝ)) ^ (2 * β₁ - 1) +
        dyadicWeightConst β₂ * Φ₂ *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - β₂) * (∑ u ∈ H, (w u : ℝ)) ^ (2 * β₂ - 1) +
        4 * ((H.sup w : ℕ) : ℝ) * B +
        2 * A * (∑ u ∈ H, (w u : ℝ)) := by
  refine sum_mul_le_of_biexponent_sum_subset_le H
    (fun u ↦ ((P.filter fun p ↦ I p u).card : ℝ)) w
    (fun _ _ ↦ Nat.cast_nonneg _) hβ₁ hβ₂ hΦ₁ hΦ₂ hB hA fun H' hH' hne ↦ ?_
  have hcard : (∑ u ∈ H', ((P.filter fun p ↦ I p u).card : ℝ)) =
      (((P ×ˢ H').filter fun pu ↦ I pu.1 pu.2).card : ℝ) := by
    rw [card_product_filter_eq_sum, Nat.cast_sum]
  rw [hcard]
  exact hbound H' hH' hne

/-- **Single-term dyadic weight-lifting theorem for finite incidence relations**:
given finite sets `P : Finset α`, `H : Finset β`, a decidable incidence relation `I : α → β → Prop`,
natural-number weights `w : β → ℕ`, an exponent $\beta \in (1/2, 1)$, and $\Phi \ge 0$, if every
nonempty subfamily `H' ⊆ H` satisfies $I(P, H') \le \Phi |H'|^\beta$, then
$$\sum_{u \in H} |\{p \in P : I(p, u)\}|\, w(u) \le
  C(\beta) \Phi \Bigl(\sum_{u \in H} w(u)^2\Bigr)^{1-\beta}
    \Bigl(\sum_{u \in H} w(u)\Bigr)^{2\beta - 1}.$$ -/
theorem sum_mul_le_of_dyadicWeightBound {α β : Type*} (P : Finset α) (H : Finset β)
    (I : α → β → Prop) [DecidableRel I] (w : β → ℕ) {βexp Φ : ℝ}
    (hβ : βexp ∈ Set.Ioo ((1 : ℝ) / 2) 1) (hΦ : 0 ≤ Φ)
    (hbound : ∀ H' ⊆ H, H'.Nonempty →
      (((P ×ˢ H').filter fun pu ↦ I pu.1 pu.2).card : ℝ) ≤ Φ * (#H' : ℝ) ^ βexp) :
    ∑ u ∈ H, ((P.filter fun p ↦ I p u).card : ℝ) * (w u : ℝ) ≤
      dyadicWeightConst βexp * Φ *
        (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - βexp) * (∑ u ∈ H, (w u : ℝ)) ^ (2 * βexp - 1) := by
  have h := sum_mul_le_of_biexponentDyadicBound P H I w hβ hβ hΦ le_rfl le_rfl le_rfl
    fun H' hH' hne ↦ by
      have hb := hbound H' hH' hne
      linarith
  simpa only [mul_zero, zero_mul, add_zero] using h

end AbstractDyadic

/-! ### 3. Non-Vacuity and Exponent-Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `Finset.sum_mul_le_of_dyadicWeightBound`: on `Fin 3` with
diagonal incidence and non-constant weights $w(i) = i + 1$, every nonempty subfamily satisfies
$I(P, H') \le 3 |H'|^{2/3}$, realizing the weighted incidence sum $6$ under the lifted bound. -/
theorem exists_dyadicWeightBound_witness :
    ∃ (P H : Finset (Fin 3)) (w : Fin 3 → ℕ) (Φ : ℝ),
      P.card = 3 ∧ H.card = 3 ∧ 0 ≤ Φ ∧
      (∀ H' ⊆ H, H'.Nonempty →
        (((P ×ˢ H').filter fun pu ↦ pu.1 = pu.2).card : ℝ) ≤
          Φ * (#H' : ℝ) ^ ((2 : ℝ) / 3)) ∧
      ∑ u ∈ H, ((P.filter fun p ↦ p = u).card : ℝ) * (w u : ℝ) = 6 ∧
      ∑ u ∈ H, ((P.filter fun p ↦ p = u).card : ℝ) * (w u : ℝ) ≤
        dyadicWeightConst ((2 : ℝ) / 3) * Φ *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - (2 : ℝ) / 3) *
          (∑ u ∈ H, (w u : ℝ)) ^ (2 * ((2 : ℝ) / 3) - 1) := by
  let P : Finset (Fin 3) := univ
  let w : Fin 3 → ℕ := fun u ↦ u.val + 1
  have hsub : ∀ H' ⊆ P, H'.Nonempty →
      (((P ×ˢ H').filter fun pu ↦ pu.1 = pu.2).card : ℝ) ≤
        (3 : ℝ) * (#H' : ℝ) ^ ((2 : ℝ) / 3) := fun H' _ hne ↦ by
    rw [card_product_filter_eq_sum]
    have hcard : ∑ u ∈ H', (P.filter fun p ↦ p = u).card = H'.card := by
      have h1 : ∀ u ∈ H', (P.filter fun p ↦ p = u).card = 1 := fun u _ ↦ by
        have hfilt : P.filter (fun p ↦ p = u) = {u} := by ext p; simp [P]
        rw [hfilt, card_singleton]
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
    rw [hcard]
    have hpos : (0 : ℝ) < (#H' : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hle3 : (#H' : ℝ) ≤ 3 := by
      have : H'.card ≤ 3 := by simpa using card_le_univ H'
      exact_mod_cast this
    have hpow : (#H' : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 := by
      calc (#H' : ℝ) ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hpos.le hle3 (by norm_num)
        _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    calc (#H' : ℝ) = (#H' : ℝ) ^ ((1 : ℝ) / 3 + (2 : ℝ) / 3) := by
          norm_num
      _ = (#H' : ℝ) ^ ((1 : ℝ) / 3) * (#H' : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_add hpos _ _
      _ ≤ 3 * (#H' : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum6 : ∑ u ∈ P, ((P.filter fun p ↦ p = u).card : ℝ) * (w u : ℝ) = 6 := by
    have h1 : ∀ u ∈ P, ((P.filter fun p ↦ p = u).card : ℝ) * (w u : ℝ) = (u.val + 1 : ℝ) := by
      intro u _
      have hfilt : P.filter (fun p ↦ p = u) = {u} := by ext p; simp [P]
      rw [hfilt, card_singleton, Nat.cast_one, one_mul]
      simp [w]
    rw [sum_congr rfl h1, Fin.sum_univ_three]
    norm_num
  refine ⟨P, P, w, 3, by simp [P], by simp [P], by norm_num, hsub, hsum6, ?_⟩
  exact sum_mul_le_of_dyadicWeightBound P P (fun p u ↦ p = u) w
    ⟨by norm_num, by norm_num⟩ (by norm_num) hsub

private lemma half_counterexample_subset_bound {K : ℕ} (hK : 1 ≤ K)
    (H' : Finset (ℕ × ℕ))
    (hH' : H' ⊆ (range K).biUnion fun j ↦ (range (4 ^ (K - 1 - j))).image (j, ·))
    (hne : H'.Nonempty) :
    (∑ u ∈ H', ((2 : ℝ) ^ u.1)) ≤ 3 * (2 : ℝ) ^ (K - 1) * (#H' : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  set M : ℕ := H'.card
  have hM_pos : 0 < M := hne.card_pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  set r : ℕ := Nat.log 4 M
  have hr_lo : (4 : ℝ) ^ r ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 4 hM_pos.ne'
  have hr_hi : (M : ℝ) < (4 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) M
  have h2r_le : (2 : ℝ) ^ r ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : ((2 : ℝ) ^ r) ^ 2 ≤ ((M : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [← pow_mul, mul_comm r 2, pow_mul, ← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hM_real_pos.le]
      norm_num
      exact hr_lo
    exact le_of_sq_le_sq hsq (by positivity)
  have hM_lt_2r : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (r + 1) := by
    have hsq : ((M : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ ((2 : ℝ) ^ (r + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (r + 1) 2, pow_mul, ← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hM_real_pos.le]
      norm_num
      exact hr_hi.le
    exact le_of_sq_le_sq hsq (by positivity)
  have hH'_mem : ∀ u ∈ H', u.1 < K ∧ u.2 < 4 ^ (K - 1 - u.1) := fun u hu ↦ by
    obtain ⟨j, hj, huimg⟩ := mem_biUnion.mp (hH' hu)
    obtain ⟨i, hi, heq⟩ := mem_image.mp huimg
    subst heq
    exact ⟨mem_range.mp hj, mem_range.mp hi⟩
  set Hhi := H'.filter fun u ↦ K - 1 - r ≤ u.1
  set Hlo := H'.filter fun u ↦ ¬ (K - 1 - r ≤ u.1)
  have hsplit : ∑ u ∈ H', (2 : ℝ) ^ u.1 =
      (∑ u ∈ Hhi, (2 : ℝ) ^ u.1) + (∑ u ∈ Hlo, (2 : ℝ) ^ u.1) :=
    (sum_filter_add_sum_filter_not H' (fun u ↦ K - 1 - r ≤ u.1) (fun u ↦ (2 : ℝ) ^ u.1)).symm
  have hhi_le : ∑ u ∈ Hhi, (2 : ℝ) ^ u.1 ≤ 2 * (2 : ℝ) ^ (K - 1) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    set Jhi := (range K).filter fun j ↦ K - 1 - r ≤ j
    have hsub_hi : Hhi ⊆ Jhi.biUnion fun j ↦ (range (4 ^ (K - 1 - j))).image (j, ·) := by
      intro u hu
      have hu' := mem_filter.mp hu
      have hspec := hH'_mem u hu'.1
      exact mem_biUnion.mpr ⟨u.1, mem_filter.mpr ⟨mem_range.mpr hspec.1, hu'.2⟩,
        mem_image.mpr ⟨u.2, mem_range.mpr hspec.2, Prod.mk.eta⟩⟩
    have hdisj_hi : (Jhi : Set ℕ).PairwiseDisjoint
        (fun j ↦ (range (4 ^ (K - 1 - j))).image (j, ·)) := by
      intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      intro u hua hub
      obtain ⟨_, _, rfl⟩ := mem_image.mp hua
      obtain ⟨_, _, heq⟩ := mem_image.mp hub
      exact hab (congrArg Prod.fst heq).symm
    have hlevel : ∀ j ∈ Jhi,
        ∑ u ∈ (range (4 ^ (K - 1 - j))).image (j, ·), (2 : ℝ) ^ u.1 =
          (2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 1 - j) := fun j hj ↦ by
      have hjK : j ≤ K - 1 := by
        have := mem_range.mp (mem_filter.mp hj).1
        omega
      rw [sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h4 : (4 : ℝ) ^ (K - 1 - j) = (2 : ℝ) ^ (2 * (K - 1 - j)) := by
        rw [pow_mul]; norm_num
      rw [h4, ← pow_add, ← pow_add]
      congr 1
      omega
    have hJhi_img : Jhi.image (fun j ↦ K - 1 - j) ⊆ range (r + 1) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      have hj1 := mem_range.mp (mem_filter.mp hj).1
      have hj2 := (mem_filter.mp hj).2
      exact mem_range.mpr (by omega)
    have hgeom : ∑ t ∈ range (r + 1), (2 : ℝ) ^ t ≤ 2 * (2 : ℝ) ^ r := by
      have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (r + 1)
      rw [hg, pow_succ]
      linarith
    calc ∑ u ∈ Hhi, (2 : ℝ) ^ u.1
        ≤ ∑ u ∈ Jhi.biUnion (fun j ↦ (range (4 ^ (K - 1 - j))).image (j, ·)), (2 : ℝ) ^ u.1 :=
          sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ ↦ by positivity
      _ = ∑ j ∈ Jhi, ∑ u ∈ (range (4 ^ (K - 1 - j))).image (j, ·), (2 : ℝ) ^ u.1 :=
          sum_biUnion hdisj_hi
      _ = ∑ j ∈ Jhi, (2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 1 - j) := sum_congr rfl hlevel
      _ = (2 : ℝ) ^ (K - 1) * ∑ j ∈ Jhi, (2 : ℝ) ^ (K - 1 - j) := (mul_sum ..).symm
      _ = (2 : ℝ) ^ (K - 1) * ∑ t ∈ Jhi.image (fun j ↦ K - 1 - j), (2 : ℝ) ^ t := by
          congr 1
          rw [sum_image]
          intro a ha b hb hab
          dsimp only at hab
          have haK := mem_range.mp (mem_filter.mp ha).1
          have hbK := mem_range.mp (mem_filter.mp hb).1
          omega
      _ ≤ (2 : ℝ) ^ (K - 1) * ∑ t ∈ range (r + 1), (2 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hJhi_img fun _ _ _ ↦ by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (K - 1) * (2 * (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (2 : ℝ) ^ (K - 1) * (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2r_le zero_le_two) (by positivity)
      _ = 2 * (2 : ℝ) ^ (K - 1) * (M : ℝ) ^ ((1 : ℝ) / 2) := by ring
  have hlo_le : ∑ u ∈ Hlo, (2 : ℝ) ^ u.1 ≤ (2 : ℝ) ^ (K - 1) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    by_cases hKr : r < K - 1
    · have hpt : ∀ u ∈ Hlo, (2 : ℝ) ^ u.1 ≤ (2 : ℝ) ^ (K - 2 - r) := fun u hu ↦ by
        have hlt : u.1 < K - 1 - r := not_le.mp (mem_filter.mp hu).2
        exact pow_le_pow_right₀ one_le_two (by omega)
      have hcard_le : (#Hlo : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast card_le_card (filter_subset _ _)
      have hM_eq : (M : ℝ) = (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hM_real_pos]; norm_num
      have h2pow : (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (K - 2 - r) = (2 : ℝ) ^ (K - 1) := by
        rw [← pow_add]; congr 1; omega
      calc ∑ u ∈ Hlo, (2 : ℝ) ^ u.1
          ≤ ∑ _u ∈ Hlo, (2 : ℝ) ^ (K - 2 - r) := sum_le_sum hpt
        _ = (#Hlo : ℝ) * (2 : ℝ) ^ (K - 2 - r) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (2 : ℝ) ^ (K - 2 - r) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (M : ℝ) ^ ((1 : ℝ) / 2) * ((M : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (K - 2 - r)) := by
            rw [← mul_assoc, ← hM_eq]
        _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (K - 2 - r)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_lt_2r (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (K - 1) * (M : ℝ) ^ ((1 : ℝ) / 2) := by rw [h2pow, mul_comm]
    · have hemp : Hlo = ∅ := by
        ext u
        simp only [Hlo, mem_filter, notMem_empty, iff_false, not_and, not_not]
        intro _; omega
      rw [hemp, sum_empty]
      positivity
  linarith

/-- **Sharpness of the exponent lower bound $1/2 < \beta$**: at the boundary exponent
$\beta = 1/2$, no uniform constant $C \in \mathbb{R}$ can satisfy
`Finset.sum_mul_le_of_dyadicWeightBound`. For any $C \in \mathbb{R}$, choosing $K > 9 C^2$
dyadic levels with $4^{K-1-j}$ curves of degree and weight $2^j$ gives
$I(P, H') \le 3 \cdot 2^{K-1} |H'|^{1/2}$ for all nonempty $H' \subseteq H$, while the weighted
incidence sum $K \cdot 4^{K-1}$ strictly exceeds
$C \Phi W_2^{1/2} = 3 C \sqrt{K} \cdot 4^{K-1}$. -/
theorem not_forall_dyadicWeightBound_at_half (C : ℝ) :
    ∃ (P : Finset ℕ) (H : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ) (Φ : ℝ),
      0 ≤ Φ ∧
      (∀ H' ⊆ H, H'.Nonempty →
        (((P ×ˢ H').filter fun pu ↦ pu.1 < 2 ^ pu.2.1).card : ℝ) ≤
          Φ * (#H' : ℝ) ^ ((1 : ℝ) / 2)) ∧
      C * Φ * (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - (1 : ℝ) / 2) *
        (∑ u ∈ H, (w u : ℝ)) ^ (2 * ((1 : ℝ) / 2) - 1) <
        ∑ u ∈ H, ((P.filter fun p ↦ p < 2 ^ u.1).card : ℝ) * (w u : ℝ) := by
  classical
  obtain ⟨K, hKgt⟩ := exists_nat_gt (max 1 ((3 * C) ^ 2))
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hKgt
    exact_mod_cast this.le
  have hKC : (3 * C) ^ 2 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hKgt
  let P : Finset ℕ := range (2 ^ K)
  let H : Finset (ℕ × ℕ) := (range K).biUnion fun j ↦ (range (4 ^ (K - 1 - j))).image (j, ·)
  let w : ℕ × ℕ → ℕ := fun u ↦ 2 ^ u.1
  let Φ : ℝ := 3 * (2 : ℝ) ^ (K - 1)
  have hdisj : (range K : Set ℕ).PairwiseDisjoint
      (fun j ↦ (range (4 ^ (K - 1 - j))).image (j, ·)) := by
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro u hua hub
    obtain ⟨_, _, rfl⟩ := mem_image.mp hua
    obtain ⟨_, _, heq⟩ := mem_image.mp hub
    exact hab (congrArg Prod.fst heq).symm
  have hdeg : ∀ u ∈ H, (P.filter fun p ↦ p < 2 ^ u.1).card = 2 ^ u.1 := fun u hu ↦ by
    obtain ⟨j, hj, huimg⟩ := mem_biUnion.mp hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp huimg
    have hjK : j < K := mem_range.mp hj
    have hpow : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hjK.le
    have hfilt : P.filter (fun p ↦ p < 2 ^ j) = range (2 ^ j) := by
      ext p
      simp only [P, mem_filter, mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hpow, h⟩⟩
    rw [hfilt, card_range]
  have hW2 : ∑ u ∈ H, (w u : ℝ) ^ 2 = (K : ℝ) * (4 : ℝ) ^ (K - 1) := by
    rw [sum_biUnion hdisj]
    have hterm : ∀ j ∈ range K,
        ∑ u ∈ (range (4 ^ (K - 1 - j))).image (j, ·), (w u : ℝ) ^ 2 = (4 : ℝ) ^ (K - 1) := by
      intro j hj
      have hjK : j < K := mem_range.mp hj
      rw [sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
      simp only [w, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hsq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      rw [hsq, ← pow_add]
      congr 1
      omega
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  have hLHS : ∑ u ∈ H, ((P.filter fun p ↦ p < 2 ^ u.1).card : ℝ) * (w u : ℝ) =
      (K : ℝ) * (4 : ℝ) ^ (K - 1) := by
    calc ∑ u ∈ H, ((P.filter fun p ↦ p < 2 ^ u.1).card : ℝ) * (w u : ℝ)
        = ∑ u ∈ H, (w u : ℝ) ^ 2 := sum_congr rfl fun u hu ↦ by
            rw [hdeg u hu, sq]
      _ = (K : ℝ) * (4 : ℝ) ^ (K - 1) := hW2
  refine ⟨P, H, w, Φ, by positivity, fun H' hH' hne ↦ ?_, ?_⟩
  · rw [card_product_filter_eq_sum P H' (fun p u ↦ p < 2 ^ u.1), Nat.cast_sum]
    have hsum_eq : ∑ u ∈ H', ((P.filter fun p ↦ p < 2 ^ u.1).card : ℝ) =
        ∑ u ∈ H', (2 : ℝ) ^ u.1 :=
      sum_congr rfl fun u hu ↦ by rw [hdeg u (hH' hu)]; push_cast; rfl
    rw [hsum_eq]
    exact half_counterexample_subset_bound hK1 H' hH' hne
  · rw [hW2, hLHS]
    have hexp0 : 2 * ((1 : ℝ) / 2) - 1 = 0 := by norm_num
    have hexp1 : 1 - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
    rw [hexp0, hexp1, Real.rpow_zero, mul_one]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
    have h4pow : ((4 : ℝ) ^ (K - 1)) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (K - 1) := by
      have h42 : (4 : ℝ) ^ (K - 1) = ((2 : ℝ) ^ (K - 1)) ^ 2 := by
        rw [← pow_mul, mul_comm (K - 1) 2, pow_mul]; norm_num
      rw [h42, ← Real.rpow_natCast ((2 : ℝ) ^ (K - 1)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [Real.mul_rpow hK_pos.le (by positivity), h4pow]
    have h3C_lt : 3 * C < (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (3 * C) ^ 2 < ((K : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((K : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hK_pos.le]
        norm_num
        exact hKC
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hK_eq : (K : ℝ) = (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hK_pos]; norm_num
    have h2sq : (2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 1) = (4 : ℝ) ^ (K - 1) := by
      rw [← sq, ← pow_mul, mul_comm (K - 1) 2, pow_mul]; norm_num
    have hpos_fac : 0 < (K : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ (K - 1) := by positivity
    calc C * Φ * ((K : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (K - 1))
        = (3 * C) * ((K : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 1))) := by
          dsimp only [Φ]; ring
      _ = (3 * C) * ((K : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ (K - 1)) := by rw [h2sq]
      _ < (K : ℝ) ^ ((1 : ℝ) / 2) * ((K : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ (K - 1)) :=
          mul_lt_mul_of_pos_right h3C_lt hpos_fac
      _ = (K : ℝ) * (4 : ℝ) ^ (K - 1) := by rw [← mul_assoc, ← hK_eq]

end Witnesses

end Finset

/-! ### 4. Totalized-Division Pole Guards for Möbius Incidences -/

namespace Real

/-- Totalized-division guard at a vertical asymptote: for any nondegenerate Möbius parameter `u`
and any point `p = (x, y)` on the pole line `x + u.2.2 = 0`, `Real.IsMobiusIncident u p` fails
— even when `y = 0 = (u.1 * x + u.2.1) / 0` in Mathlib's totalized real division. -/
theorem not_isMobiusIncident_pole {u : ℝ × ℝ × ℝ} (hu : IsNondegenMobius u)
    {p : ℝ × ℝ} (hpole : p.1 + u.2.2 = 0) : ¬ IsMobiusIncident u p := fun hinc ↦
  ((isMobiusIncident_iff_div hu p).mp hinc).1 hpole

/-- Concrete pole-guard witness on the hyperbola $y = 1 / x$ (`u = (0, 1, 0)`): at `p = (0, 0)`,
Mathlib's totalized division satisfies `p.2 = (u.1 * p.1 + u.2.1) / (p.1 + u.2.2)` (since
`1 / 0 = 0`), yet `Real.IsMobiusIncident u p` is false. -/
theorem exists_pole_div_eq_not_isMobiusIncident :
    ∃ (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ),
      IsNondegenMobius u ∧ p.1 + u.2.2 = 0 ∧
        p.2 = (u.1 * p.1 + u.2.1) / (p.1 + u.2.2) ∧ ¬ IsMobiusIncident u p := by
  have hnd : IsNondegenMobius (0, 1, 0) := by rw [isNondegenMobius_iff]; norm_num
  exact ⟨(0, 1, 0), (0, 0), hnd, by norm_num, by norm_num,
    not_isMobiusIncident_pole hnd (by norm_num)⟩

end Real
