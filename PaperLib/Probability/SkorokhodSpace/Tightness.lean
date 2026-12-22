module

public import PaperLib.Probability.SkorokhodSpace.Compactness
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.FunctionalLimit.MaximalInequality
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Billingsley Three-Point Tightness and Prokhorov Convergence in $\mathcal{D}[0, 1]$

This module establishes Billingsley's three-point maximal inequality for independent-increment
arrays, the resulting three-point modulus tail bound and tightness criterion for càdlàg
partial-sum step processes `flatRightInterpD01`, countability of fixed discontinuity times, dense
finite-dimensional uniqueness of laws, the Prokhorov convergence theorem on
`ProbabilityTheory.SkorokhodD01` ($\mathcal{D}[0, 1]$), and nontrivial compactness and tightness
witnesses.

## Main declarations

- Billingsley 3-point tightness: `ProbabilityTheory.measureReal_threePointMax_le_of_indep`,
  `ProbabilityTheory.measureReal_skorokhodModulus3_flatRightInterpD01_le`,
  `ProbabilityTheory.isTightMeasureSet_flatRightInterpD01_of_tail_bound`.
- Prokhorov convergence: `ProbabilityTheory.countable_not_ae_continuousAt_eval`,
  `ProbabilityTheory.measure_eq_of_map_eval_dense`,
  `ProbabilityTheory.tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi_cocountable`,
  `ProbabilityTheory.tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi`.
- Non-vacuity witnesses: `ProbabilityTheory.exists_isTightMeasureSet_flatRightInterpD01_gaussian`,
  `ProbabilityTheory.exists_isCompact_skorokhodD01_nontrivial`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

/-! ### Section 1: Billingsley 3-Point Maximal Inequality and Tightness -/

section BillingsleyThreePoint

private lemma threePointConst_pos {α : ℝ} (hα : 0 < α) :
    0 < 4 * ((1 - (5 / 6 : ℝ) ^ (1 / (2 * α))) / 2) ^ (-2 * α) := by
  have h1 : (5 / 6 : ℝ) ^ (1 / (2 * α)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have h2 : 0 < (1 - (5 / 6 : ℝ) ^ (1 / (2 * α))) / 2 := by linarith
  positivity

private lemma measureReal_max_Ico_left_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {m : ℕ}
    (hX : ∀ j < m, AEMeasurable (X j) P) {A α : ℝ} (hA : 0 ≤ A)
    (htail : ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X j ω|} ≤ A * ((b - a : ℕ) : ℝ) * ε ^ (-α))
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {β : ℝ} (hβ : 0 < β)
    (hsmall : A * ((b - a : ℕ) : ℝ) * β ^ (-α) ≤ 1 / 2) :
    P.real {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ 2 * β ≤ |∑ j ∈ Finset.Ico a k, X j ω|} ≤
      2 * (A * ((b - a : ℕ) : ℝ) * β ^ (-α)) := by
  let L : ℕ := b - a
  have hshift : ∀ ω k, ∑ r ∈ Finset.range k, X (a + r) ω = ∑ j ∈ Finset.Ico a (a + k), X j ω :=
    fun ω k ↦ by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add (fun j ↦ X j ω) 0 k a, zero_add, add_comm k a]
  rw [show {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ 2 * β ≤ |∑ j ∈ Finset.Ico a k, X j ω|} =
      {ω | ∃ k ≤ L, 2 * β ≤ ‖∑ r ∈ Finset.range k, X (a + r) ω‖} by
    ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs]
    exact ⟨fun ⟨k, hak, hkb, hge⟩ ↦
        ⟨k - a, by omega, by rw [hshift, show a + (k - a) = k by omega]; exact hge⟩,
      fun ⟨k, hk, hge⟩ ↦ ⟨a + k, by omega, by omega, by rw [← hshift]; exact hge⟩⟩]
  refine (measureReal_exists_le_norm_sum_ge_two_mul_le (X := fun r ↦ X (a + r)) (m := L)
    (hindep.precomp (add_right_injective a))
    (fun r hr ↦ hX (a + r) (by omega)) fun k hk ↦ ?_).trans ?_
  · calc P.real {ω | β < ‖∑ r ∈ Finset.Ico k L, X (a + r) ω‖}
        ≤ P.real {ω | β ≤ |∑ j ∈ Finset.Ico (a + k) b, X j ω|} := measureReal_mono fun ω hω ↦ by
          simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
          rw [Finset.sum_Ico_add (fun j ↦ X j ω) k L a, add_comm k a, show L + a = b by omega]
            at hω
          exact hω.le
      _ ≤ A * ((b - (a + k) : ℕ) : ℝ) * β ^ (-α) := htail (a + k) b (by omega) hbm β hβ
      _ ≤ A * (L : ℝ) * β ^ (-α) := by gcongr; exact_mod_cast (by omega : b - (a + k) ≤ L)
      _ ≤ 1 / 2 := hsmall
  · rw [show P.real {ω | β ≤ ‖∑ r ∈ Finset.range L, X (a + r) ω‖} =
        P.real {ω | β ≤ |∑ j ∈ Finset.Ico a b, X j ω|} by
      congr 1; ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs, hshift, show a + L = b by omega]]
    exact mul_le_mul_of_nonneg_left (htail a b hab hbm β hβ) (by norm_num)

private lemma measureReal_max_Ico_right_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {m : ℕ}
    (hX : ∀ j < m, AEMeasurable (X j) P) {A α : ℝ} (hA : 0 ≤ A)
    (htail : ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X j ω|} ≤ A * ((b - a : ℕ) : ℝ) * ε ^ (-α))
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {β : ℝ} (hβ : 0 < β)
    (hsmall : A * ((b - a : ℕ) : ℝ) * β ^ (-α) ≤ 1 / 2) :
    P.real {ω | ∃ i, a ≤ i ∧ i ≤ b ∧ 2 * β ≤ |∑ j ∈ Finset.Ico i b, X j ω|} ≤
      2 * (A * ((b - a : ℕ) : ℝ) * β ^ (-α)) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · have ha0 : a = 0 := by omega
    subst ha0
    rw [show {ω | ∃ i, 0 ≤ i ∧ i ≤ 0 ∧ 2 * β ≤ |∑ j ∈ Finset.Ico i 0, X j ω|} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i _ hi0 hge; simp [show i = 0 by omega] at hge; linarith, measureReal_empty]
    simp
  let L : ℕ := b - a; let rev : ℕ → ℕ := fun r ↦ if r < b then b - 1 - r else r
  have hrev : Function.Involutive rev := fun r ↦ by dsimp only [rev]; split_ifs <;> omega
  have hsum_rev : ∀ (ω : Ω) {u v : ℕ}, v ≤ b →
      ∑ r ∈ Finset.Ico u v, X (rev r) ω = ∑ j ∈ Finset.Ico (b - v) (b - u), X j ω := by
    intro ω u v hv
    have hcongr : ∑ r ∈ Finset.Ico u v, X (rev r) ω = ∑ r ∈ Finset.Ico u v, X (b - 1 - r) ω :=
      Finset.sum_congr rfl fun r hr ↦ by
        simp only [rev, show r < b by have := (Finset.mem_Ico.mp hr).2; omega, ↓reduceIte]
    rw [hcongr, Finset.sum_Ico_reflect (fun j ↦ X j ω) u (n := b - 1) (by omega),
      show b - 1 + 1 = b by omega]
  rw [show {ω | ∃ i, a ≤ i ∧ i ≤ b ∧ 2 * β ≤ |∑ j ∈ Finset.Ico i b, X j ω|} =
      {ω | ∃ k ≤ L, 2 * β ≤ ‖∑ r ∈ Finset.range k, X (rev r) ω‖} by
    ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs]
    exact ⟨fun ⟨i, hai, hib, hge⟩ ↦ ⟨b - i, by omega, by
        rw [← Nat.Ico_zero_eq_range, hsum_rev ω (by omega), Nat.sub_zero,
          show b - (b - i) = i by omega]; exact hge⟩,
      fun ⟨k, hk, hge⟩ ↦ ⟨b - k, by omega, by omega, by
        rw [← Nat.Ico_zero_eq_range, hsum_rev ω (by omega), Nat.sub_zero] at hge; exact hge⟩⟩]
  refine (measureReal_exists_le_norm_sum_ge_two_mul_le (X := fun r ↦ X (rev r)) (m := L)
    (hindep.precomp hrev.injective)
    (fun r hr ↦ hX (rev r) (by dsimp only [rev]; split_ifs <;> omega)) fun k hk ↦ ?_).trans ?_
  · calc P.real {ω | β < ‖∑ r ∈ Finset.Ico k L, X (rev r) ω‖}
        ≤ P.real {ω | β ≤ |∑ j ∈ Finset.Ico a (b - k), X j ω|} := measureReal_mono fun ω hω ↦ by
          simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
          rw [hsum_rev ω (by omega), show b - L = a by omega] at hω; exact hω.le
      _ ≤ A * ((b - k - a : ℕ) : ℝ) * β ^ (-α) := htail a (b - k) (by omega) (by omega) β hβ
      _ ≤ A * (L : ℝ) * β ^ (-α) := by gcongr; exact_mod_cast (by omega : b - k - a ≤ L)
      _ ≤ 1 / 2 := hsmall
  · rw [show P.real {ω | β ≤ ‖∑ r ∈ Finset.range L, X (rev r) ω‖} =
        P.real {ω | β ≤ |∑ j ∈ Finset.Ico a b, X j ω|} by
      congr 1; ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs]
      rw [← Nat.Ico_zero_eq_range, hsum_rev ω (by omega), Nat.sub_zero, show b - L = a by omega]]
    exact mul_le_mul_of_nonneg_left (htail a b hab hbm β hβ) (by norm_num)

/-- **Billingsley's 3-point maximal inequality**: for mutually independent real random variables
`X : ℕ → Ω → ℝ` satisfying a uniform increment tail bound
`P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X j ω|} ≤ A * (b - a : ℝ) * ε ^ (-α)` (`A ≥ 0`, `α > 0`),
the probability that some triple `a ≤ i ≤ j ≤ k ≤ b` has both increments at least `lam > 0` is
bounded by `K(α) * A ^ 2 * (b - a : ℝ) ^ 2 * lam ^ (-2 * α)`. -/
theorem measureReal_threePointMax_le_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {m : ℕ} (hX : ∀ j < m, AEMeasurable (X j) P)
    {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (htail : ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X j ω|} ≤ A * ((b - a : ℕ) : ℝ) * ε ^ (-α))
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
        lam ≤ min |∑ r ∈ Finset.Ico i j, X r ω| |∑ r ∈ Finset.Ico j k, X r ω|} ≤
      (4 * ((1 - (5 / 6 : ℝ) ^ (1 / (2 * α))) / 2) ^ (-2 * α)) *
        A ^ 2 * ((b - a : ℕ) : ℝ) ^ 2 * lam ^ (-2 * α) := by
  let Y (k : ℕ) : Ω → ℝ := (if k < m then id else (0 : ℝ → ℝ)) ∘
    (if hk : k < m then (hX k hk).mk (X k) else X k)
  have hindY : iIndepFun Y P :=
    (hindep.congr fun k ↦ by
      split_ifs with hk; exacts [(hX k hk).ae_eq_mk, EventuallyEq.rfl]).comp
      (fun k ↦ if k < m then id else 0) (fun k ↦ by split_ifs <;> fun_prop)
  have hYm (k : ℕ) : Measurable (Y k) := by
    dsimp only [Y]; split_ifs with hk
    · simpa only [Function.id_comp] using (hX k hk).measurable_mk
    · exact measurable_const
  have hae : ∀ᵐ ω ∂P, ∀ j < m, X j ω = Y j ω := ae_all_iff.mpr fun j ↦
    if hj : j < m then (hX j hj).ae_eq_mk.mono fun ω hω _ ↦ by
      simpa only [Y, hj, ↓reduceDIte, ↓reduceIte, Function.comp_apply, id_eq] using hω
    else Eventually.of_forall fun _ hlt ↦ (hj hlt).elim
  have htailY : ∀ a₁ b₁ : ℕ, a₁ ≤ b₁ → b₁ ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a₁ b₁, Y j ω|} ≤ A * ((b₁ - a₁ : ℕ) : ℝ) * ε ^ (-α) :=
    fun a₁ b₁ ha₁ hb₁ ε hε ↦ (measureReal_congr (hae.mono fun ω hω ↦ by
      change (ε ≤ |∑ j ∈ Finset.Ico a₁ b₁, Y j ω|) ↔ ε ≤ |∑ j ∈ Finset.Ico a₁ b₁, X j ω|
      rw [Finset.sum_congr rfl fun j hj ↦
        (hω j ((Finset.mem_Ico.mp hj).2.trans_le hb₁)).symm])).trans_le
      (htail a₁ b₁ ha₁ hb₁ ε hε)
  have hgoal_eq : P.real {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
        lam ≤ min |∑ r ∈ Finset.Ico i j, X r ω| |∑ r ∈ Finset.Ico j k, X r ω|} =
      P.real {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
        lam ≤ min |∑ r ∈ Finset.Ico i j, Y r ω| |∑ r ∈ Finset.Ico j k, Y r ω|} :=
    measureReal_congr (hae.mono fun ω hω ↦
      exists_congr fun i ↦ exists_congr fun j ↦ exists_congr fun k ↦
        and_congr_right fun _ ↦ and_congr_right fun hij ↦ and_congr_right fun hjk ↦
          and_congr_right fun hkb ↦ by
            rw [Finset.sum_congr rfl fun r hr ↦
                hω r ((Finset.mem_Ico.mp hr).2.trans_le (hjk.trans (hkb.trans hbm))),
              Finset.sum_congr rfl fun r hr ↦
                hω r ((Finset.mem_Ico.mp hr).2.trans_le (hkb.trans hbm))])
  rw [hgoal_eq]
  let θ : ℝ := (5 / 6 : ℝ) ^ (1 / (2 * α)); let K : ℝ := 4 * ((1 - θ) / 2) ^ (-2 * α)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hK0 : 0 < K := threePointConst_pos hα
  have hθ_pow : θ ^ (-2 * α) = 6 / 5 := by
    dsimp only [θ]; rw [← Real.rpow_mul (by norm_num),
      show 1 / (2 * α) * (-2 * α) = -1 by field_simp, Real.rpow_neg_one]; norm_num
  suffices hmain : ∀ (L a b : ℕ), b - a = L → a ≤ b → b ≤ m → ∀ lam > 0,
      P.real {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
        lam ≤ min |∑ r ∈ Finset.Ico i j, Y r ω| |∑ r ∈ Finset.Ico j k, Y r ω|} ≤
        K * A ^ 2 * (L : ℝ) ^ 2 * lam ^ (-2 * α) from hmain (b - a) a b rfl hab hbm lam hlam
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro a b hL hab hbm lam hlam
    by_cases hL1 : L ≤ 1
    · rw [show {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
          lam ≤ min |∑ r ∈ Finset.Ico i j, Y r ω| |∑ r ∈ Finset.Ico j k, Y r ω|} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro i j k _ _ _ _ hmin
        rcases (by omega : i = j ∨ j = k) with rfl | rfl <;> simp at hmin <;> linarith,
        measureReal_empty]; positivity
    · let q : ℕ := a + L / 2; let L₁ : ℕ := q - a; let L₂ : ℕ := b - q
      let β : ℝ := (1 - θ) * lam / 2
      have hβ0 : 0 < β := div_pos (mul_pos (sub_pos.mpr hθ1) hlam) two_pos
      have hβ_pow : β ^ (-α) * β ^ (-α) = (K / 4) * lam ^ (-2 * α) := by
        rw [← Real.rpow_add hβ0, show -α + -α = -2 * α by ring,
          show β = ((1 - θ) / 2) * lam by dsimp only [β]; ring,
          Real.mul_rpow (by linarith) hlam.le]; dsimp only [K]; ring
      by_cases hbig : 1 / 2 < A * (L : ℝ) * β ^ (-α)
      · have hsq : (1 / 4 : ℝ) < (A * (L : ℝ) * β ^ (-α)) ^ 2 := by nlinarith
        rw [show (A * (L : ℝ) * β ^ (-α)) ^ 2 = A ^ 2 * (L : ℝ) ^ 2 * (β ^ (-α) * β ^ (-α))
          by ring, hβ_pow] at hsq
        exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans (by linarith)
      · push Not at hbig
        have hsq_le : (L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2 ≤ (5 / 9 : ℝ) * (L : ℝ) ^ 2 := by
          have hnat : 9 * (L₁ ^ 2 + L₂ ^ 2) ≤ 5 * L ^ 2 := by
            have := Nat.div_add_mod L 2; have hdiv1 : 1 ≤ L / 2 := by omega
            rw [show L₁ = L / 2 by omega, show L₂ = L / 2 + L % 2 by omega]
            rcases Nat.mod_two_eq_zero_or_one L with hm0 | hm1 <;> nlinarith
          have : (9 : ℝ) * ((L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2) ≤ 5 * (L : ℝ) ^ 2 := by exact_mod_cast hnat
          linarith
        have hprod_le : 4 * (L₁ : ℝ) * (L₂ : ℝ) ≤ (L : ℝ) ^ 2 := by
          have : (L₁ : ℝ) + (L₂ : ℝ) = (L : ℝ) := by exact_mod_cast (by omega : L₁ + L₂ = L)
          nlinarith [sq_nonneg ((L₁ : ℝ) - (L₂ : ℝ))]
        let E : Set Ω := {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
          lam ≤ min |∑ r ∈ Finset.Ico i j, Y r ω| |∑ r ∈ Finset.Ico j k, Y r ω|}
        let E₁ : Set Ω := {ω | ∃ i j k, a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ q ∧
          θ * lam ≤ min |∑ r ∈ Finset.Ico i j, Y r ω| |∑ r ∈ Finset.Ico j k, Y r ω|}
        let E₂ : Set Ω := {ω | ∃ i j k, q ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ b ∧
          θ * lam ≤ min |∑ r ∈ Finset.Ico i j, Y r ω| |∑ r ∈ Finset.Ico j k, Y r ω|}
        let ML : Set Ω := {ω | ∃ i, a ≤ i ∧ i ≤ q ∧ 2 * β ≤ |∑ r ∈ Finset.Ico i q, Y r ω|}
        let MR : Set Ω := {ω | ∃ k, q ≤ k ∧ k ≤ b ∧ 2 * β ≤ |∑ r ∈ Finset.Ico q k, Y r ω|}
        have hsub : E ⊆ E₁ ∪ E₂ ∪ (ML ∩ MR) := by
          rintro ω ⟨i, j, k, hai, hij, hjk, hkb, hmin⟩
          have h1 := hmin.trans (min_le_left _ _); have h2 := hmin.trans (min_le_right _ _)
          have hθlam : θ * lam ≤ lam := by nlinarith
          by_cases hkq : k ≤ q
          · exact Or.inl (Or.inl ⟨i, j, k, hai, hij, hjk, hkq, hθlam.trans hmin⟩)
          · by_cases hqi : q ≤ i
            · exact Or.inl (Or.inr ⟨i, j, k, hqi, hij, hjk, hkb, hθlam.trans hmin⟩)
            · by_cases hjq : j ≤ q
              · by_cases hmid : θ * lam ≤ |∑ r ∈ Finset.Ico j q, Y r ω|
                · exact Or.inl (Or.inl ⟨i, j, q, hai, hij, hjq, le_rfl,
                    le_min (hθlam.trans h1) hmid⟩)
                · refine Or.inr ⟨⟨i, hai, hij.trans hjq, ?_⟩, ⟨k, le_of_not_ge hkq, hkb, ?_⟩⟩
                  · have htri := abs_sub_abs_le_abs_sub (∑ r ∈ Finset.Ico i j, Y r ω)
                      (-(∑ r ∈ Finset.Ico j q, Y r ω))
                    rw [sub_neg_eq_add, Finset.sum_Ico_consecutive _ hij hjq, abs_neg] at htri
                    dsimp only [β]; linarith
                  · have htri := abs_add_le (∑ r ∈ Finset.Ico j q, Y r ω)
                      (∑ r ∈ Finset.Ico q k, Y r ω)
                    rw [Finset.sum_Ico_consecutive _ hjq (le_of_not_ge hkq)] at htri
                    dsimp only [β]; linarith
              · have hqj : q ≤ j := le_of_not_ge hjq
                by_cases hmid : θ * lam ≤ |∑ r ∈ Finset.Ico q j, Y r ω|
                · exact Or.inl (Or.inr ⟨q, j, k, le_rfl, hqj, hjk, hkb,
                    le_min hmid (hθlam.trans h2)⟩)
                · refine Or.inr ⟨⟨i, hai, le_of_not_ge hqi, ?_⟩, ⟨k, hqj.trans hjk, hkb, ?_⟩⟩
                  · have htri := abs_add_le (∑ r ∈ Finset.Ico i q, Y r ω)
                      (∑ r ∈ Finset.Ico q j, Y r ω)
                    rw [Finset.sum_Ico_consecutive _ (le_of_not_ge hqi) hqj] at htri
                    dsimp only [β]; linarith
                  · have htri := abs_sub_abs_le_abs_sub (∑ r ∈ Finset.Ico j k, Y r ω)
                      (-(∑ r ∈ Finset.Ico q j, Y r ω))
                    rw [sub_neg_eq_add, add_comm, Finset.sum_Ico_consecutive _ hqj hjk,
                      abs_neg] at htri
                    dsimp only [β]; linarith
        have hind_LR : P.real (ML ∩ MR) = P.real ML * P.real MR := by
          let I₁ : Set ℕ := {r | a ≤ r ∧ r < q}; let I₂ : Set ℕ := {r | q ≤ r ∧ r < b}
          have hdisj : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.not_ge h₂.1
          have hmeas_sum : ∀ {S : Set ℕ} (s : Finset ℕ), (∀ r ∈ s, r ∈ S) →
              MeasurableSet[TauCeti.Probability.blockSigma Y S]
                {ω | 2 * β ≤ |∑ r ∈ s, Y r ω|} := fun {S} s hs ↦
            measurableSet_le (mδ := TauCeti.Probability.blockSigma Y S) measurable_const
              (continuous_abs.measurable.comp (Finset.measurable_sum
                (m := TauCeti.Probability.blockSigma Y S) s fun r hr ↦
                TauCeti.Probability.measurable_blockSigma_of_mem (hs r hr)))
          have hML_m : MeasurableSet[TauCeti.Probability.blockSigma Y I₁] ML := by
            rw [show ML = ⋃ i ∈ Finset.Icc a q, {ω | 2 * β ≤ |∑ r ∈ Finset.Ico i q, Y r ω|}
              by ext ω; simp [ML, and_assoc]]
            exact Finset.measurableSet_biUnion (m := TauCeti.Probability.blockSigma Y I₁) _
              fun i hi ↦ hmeas_sum _ fun r hr ↦
                ⟨(Finset.mem_Icc.mp hi).1.trans (Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2⟩
          have hMR_m : MeasurableSet[TauCeti.Probability.blockSigma Y I₂] MR := by
            rw [show MR = ⋃ k ∈ Finset.Icc q b, {ω | 2 * β ≤ |∑ r ∈ Finset.Ico q k, Y r ω|}
              by ext ω; simp [MR, and_assoc]]
            exact Finset.measurableSet_biUnion (m := TauCeti.Probability.blockSigma Y I₂) _
              fun k hk ↦ hmeas_sum _ fun r hr ↦
                ⟨(Finset.mem_Ico.mp hr).1,
                  (Finset.mem_Ico.mp hr).2.trans_le (Finset.mem_Icc.mp hk).2⟩
          rw [measureReal_def, (Indep_iff _ _ _).mp
            (TauCeti.Probability.indep_blockSigma_of_disjoint hindY hYm hdisj) ML MR hML_m hMR_m,
            ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        have hML_le : P.real ML ≤ 2 * (A * (L₁ : ℝ) * β ^ (-α)) :=
          measureReal_max_Ico_right_le hindY (fun j _ ↦ (hYm j).aemeasurable) hA htailY
            (by omega) (by omega) hβ0 ((by gcongr; exact_mod_cast (by omega : L₁ ≤ L) :
              A * (L₁ : ℝ) * β ^ (-α) ≤ A * (L : ℝ) * β ^ (-α)).trans hbig)
        have hMR_le : P.real MR ≤ 2 * (A * (L₂ : ℝ) * β ^ (-α)) :=
          measureReal_max_Ico_left_le hindY (fun j _ ↦ (hYm j).aemeasurable) hA htailY
            (by omega) hbm hβ0 ((by gcongr; exact_mod_cast (by omega : L₂ ≤ L) :
              A * (L₂ : ℝ) * β ^ (-α) ≤ A * (L : ℝ) * β ^ (-α)).trans hbig)
        have hE12_le : P.real E₁ + P.real E₂ ≤
            (2 / 3 : ℝ) * (K * A ^ 2 * (L : ℝ) ^ 2 * lam ^ (-2 * α)) := by
          have hadd := add_le_add
            (ih L₁ (by omega) a q rfl (by omega) (by omega) (θ * lam) (mul_pos hθ0 hlam))
            (ih L₂ (by omega) q b rfl (by omega) hbm (θ * lam) (mul_pos hθ0 hlam))
          rw [Real.mul_rpow hθ0.le hlam.le, hθ_pow,
            show K * A ^ 2 * (L₁ : ℝ) ^ 2 * (6 / 5 * lam ^ (-2 * α)) +
              K * A ^ 2 * (L₂ : ℝ) ^ 2 * (6 / 5 * lam ^ (-2 * α)) =
              ((6 / 5 : ℝ) * K * A ^ 2 * lam ^ (-2 * α)) * ((L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2)
              by ring] at hadd
          have := mul_le_mul_of_nonneg_left hsq_le
            (show 0 ≤ (6 / 5 : ℝ) * K * A ^ 2 * lam ^ (-2 * α) by positivity)
          linarith
        have hMLR_le : P.real (ML ∩ MR) ≤
            (1 / 4 : ℝ) * (K * A ^ 2 * (L : ℝ) ^ 2 * lam ^ (-2 * α)) := by
          rw [hind_LR]
          have hmul := mul_le_mul hML_le hMR_le measureReal_nonneg (by positivity)
          rw [show 2 * (A * (L₁ : ℝ) * β ^ (-α)) * (2 * (A * (L₂ : ℝ) * β ^ (-α))) =
            (4 * (L₁ : ℝ) * (L₂ : ℝ)) * (A ^ 2 * (β ^ (-α) * β ^ (-α))) by ring, hβ_pow] at hmul
          have := mul_le_mul_of_nonneg_right hprod_le
            (show 0 ≤ A ^ 2 * ((K / 4) * lam ^ (-2 * α)) by positivity)
          linarith
        have htot : P.real E ≤ (P.real E₁ + P.real E₂) + P.real (ML ∩ MR) :=
          ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
            (add_le_add (measureReal_union_le _ _) le_rfl)
        have : 0 ≤ K * A ^ 2 * (L : ℝ) ^ 2 * lam ^ (-2 * α) := by positivity
        linarith

/-- **3-point modulus tail bound for independent-increment step processes**: under a uniform
increment tail bound with scale `1 / m`, `skorokhodModulus3` of the càdlàg partial-sum process
`flatRightInterpD01` satisfies `P.real {ω | lam ≤ w''(W ω, η)} ≤ 12 * K(α) * C^2 * η * lam^(-2α)`.
-/
theorem measureReal_skorokhodModulus3_flatRightInterpD01_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {m : ℕ} (hm : 0 < m)
    (hX : ∀ j < m, AEMeasurable (X j) P)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (htail : ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X j ω|} ≤
        C * ((b - a : ℕ) : ℝ) / (m : ℝ) * ε ^ (-α))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    P.real {ω | lam ≤ skorokhodModulus3
        (flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X j ω) m) η} ≤
      12 * (4 * ((1 - (5 / 6 : ℝ) ^ (1 / (2 * α))) / 2) ^ (-2 * α)) *
        C ^ 2 * η * lam ^ (-2 * α) := by
  let K : ℝ := 4 * ((1 - (5 / 6 : ℝ) ^ (1 / (2 * α))) / 2) ^ (-2 * α)
  have hK0 : 0 < K := threePointConst_pos hα
  let S (ω : Ω) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, X j ω
  let W (ω : Ω) : SkorokhodD01 := flatRightInterpD01 (S ω) m
  have hdiff : ∀ (ω : Ω) {i j : ℕ}, i ≤ j → S ω j - S ω i = ∑ r ∈ Finset.Ico i j, X r ω :=
    fun ω {i j} hij ↦ by
      dsimp only [S]; linarith [Finset.sum_range_add_sum_Ico (fun r ↦ X r ω) hij]
  have hA_tail : ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X j ω|} ≤
        (C / (m : ℝ)) * ((b - a : ℕ) : ℝ) * ε ^ (-α) := fun a b hab hbm ε hε ↦ by
    simpa [div_mul_eq_mul_div] using htail a b hab hbm ε hε
  by_cases hsmall : (m : ℝ) * η < 1
  · rw [show {ω | lam ≤ skorokhodModulus3 (W ω) η} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      refine (skorokhodModulus3_le le_rfl fun t₁ t t₂ h1 h2 h12 ↦ ?_).trans_lt hlam
      let i := ⌊(m : ℝ) * (t₁ : ℝ)⌋₊; let j := ⌊(m : ℝ) * (t : ℝ)⌋₊
      let k := ⌊(m : ℝ) * (t₂ : ℝ)⌋₊
      have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m))
      have hjk : j ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))
      have hki : k ≤ i + 1 := Nat.lt_succ_iff.mp
        ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg m) t₂.property.1)).mpr (by
          have hi := Nat.lt_floor_add_one ((m : ℝ) * (t₁ : ℝ))
          have := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg m); push_cast; nlinarith))
      change min |S ω j - S ω i| |S ω k - S ω j| ≤ 0
      rcases (by omega : i = j ∨ j = k) with heq | heq <;> simp [heq], measureReal_empty]
    positivity
  · push Not at hsmall
    let h : ℕ := ⌊(m : ℝ) * η⌋₊; have hh_pos : 0 < h := Nat.floor_pos.mpr hsmall
    have hh_le : (h : ℝ) ≤ (m : ℝ) * η := Nat.floor_le (by positivity)
    have htri_ex : ∀ ω, lam ≤ skorokhodModulus3 (W ω) η →
        ∃ i j k, i ≤ j ∧ j ≤ k ∧ k ≤ m ∧ k - i ≤ 2 * h ∧
          lam ≤ min |∑ r ∈ Finset.Ico i j, X r ω| |∑ r ∈ Finset.Ico j k, X r ω| := by
      intro ω hω; by_contra! hnone
      let F : Finset (ℕ × ℕ × ℕ) :=
        (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          fun p ↦ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 - p.1 ≤ 2 * h
      have h0F : (0, 0, 0) ∈ F := by simp [F]
      let gF (p : ℕ × ℕ × ℕ) : ℝ := min |S ω p.2.1 - S ω p.1| |S ω p.2.2 - S ω p.2.1|
      let c : ℝ := F.sup' ⟨(0, 0, 0), h0F⟩ gF
      have hc0 : 0 ≤ c := le_trans (by simp [gF]) (Finset.le_sup' gF h0F)
      have hc_lt : c < lam := (Finset.sup'_lt_iff _).mpr fun ⟨i, j, k⟩ hp ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Nat.lt_succ_iff] at hp
        dsimp only [gF]; rw [hdiff ω hp.2.1, hdiff ω hp.2.2.1]
        exact hnone i j k hp.2.1 hp.2.2.1 hp.1.2.2 hp.2.2.2
      have hw_le : skorokhodModulus3 (W ω) η ≤ c :=
        skorokhodModulus3_le hc0 fun t₁ t t₂ h1 h2 h12 ↦ by
          let i := ⌊(m : ℝ) * (t₁ : ℝ)⌋₊; let j := ⌊(m : ℝ) * (t : ℝ)⌋₊
          let k := ⌊(m : ℝ) * (t₂ : ℝ)⌋₊
          have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m))
          have hjk : j ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))
          have hkm : k ≤ m := Nat.floor_le_of_le
            (by simpa using mul_le_mul_of_nonneg_left t₂.property.2 (Nat.cast_nonneg m))
          have hki : k - i ≤ 2 * h := by
            have hk_lt_nat : k < i + (h + 2) := by
              have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) t₂.property.1)
              have := Nat.lt_floor_add_one ((m : ℝ) * (t₁ : ℝ))
              have := Nat.lt_floor_add_one ((m : ℝ) * η)
              have := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg m)
              exact_mod_cast (by push_cast; nlinarith : (k : ℝ) < ((i + (h + 2) : ℕ) : ℝ))
            omega
          have hmemF : (i, j, k) ∈ F := by
            simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
            exact ⟨⟨hij.trans (hjk.trans hkm), hjk.trans hkm, hkm⟩, hij, hjk, hki⟩
          exact Finset.le_sup' gF hmemF
      exact not_lt_of_ge (hω.trans hw_le) hc_lt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hm4 : m ≤ 4 * h
    · have h1_le : 1 ≤ 4 * η := by
        have hm4' : (m : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast hm4
        nlinarith
      calc P.real {ω | lam ≤ skorokhodModulus3 (W ω) η}
          ≤ K * (C / (m : ℝ)) ^ 2 * ((m - 0 : ℕ) : ℝ) ^ 2 * lam ^ (-2 * α) :=
            (measureReal_mono fun ω hω ↦ by
              rcases htri_ex ω hω with ⟨i, j, k, hij, hjk, hkm, _, hmin⟩
              exact ⟨i, j, k, Nat.zero_le i, hij, hjk, hkm, hmin⟩).trans
            (measureReal_threePointMax_le_of_indep hindep hX (div_nonneg hC hm_pos.le) hα hA_tail
              (Nat.zero_le m) le_rfl hlam)
        _ = K * C ^ 2 * lam ^ (-2 * α) := by simp only [Nat.sub_zero]; field_simp [hm_pos.ne']
        _ ≤ 12 * K * C ^ 2 * η * lam ^ (-2 * α) := by
            have hnn : 0 ≤ K * C ^ 2 * lam ^ (-2 * α) := by positivity
            nlinarith
    · let R : ℕ := m / (2 * h) + 1
      let B (r : ℕ) : Set Ω := {ω | ∃ i j k, 2 * h * r ≤ i ∧ i ≤ j ∧ j ≤ k ∧
        k ≤ min m (2 * h * r + 4 * h) ∧
        lam ≤ min |∑ u ∈ Finset.Ico i j, X u ω| |∑ u ∈ Finset.Ico j k, X u ω|}
      have hsub : {ω | lam ≤ skorokhodModulus3 (W ω) η} ⊆ ⋃ r ∈ Finset.range R, B r :=
        fun ω hω ↦ by
          rcases htri_ex ω hω with ⟨i, j, k, hij, hjk, hkm, hki, hmin⟩
          refine mem_iUnion₂.mpr ⟨i / (2 * h), Finset.mem_range.mpr ?_, i, j, k,
            Nat.mul_div_le i (2 * h), hij, hjk, ?_, hmin⟩
          · have := Nat.div_le_div_right (c := 2 * h) (hij.trans (hjk.trans hkm)); omega
          · have := Nat.div_add_mod i (2 * h); have := Nat.mod_lt i (by omega : 0 < 2 * h)
            exact le_min hkm (by omega)
      have hB_le : ∀ r ∈ Finset.range R,
          P.real (B r) ≤ K * (C / (m : ℝ)) ^ 2 * (4 * (h : ℝ)) ^ 2 * lam ^ (-2 * α) := fun r _ ↦ by
        by_cases hstart : 2 * h * r ≤ min m (2 * h * r + 4 * h)
        · refine (measureReal_threePointMax_le_of_indep hindep hX (div_nonneg hC hm_pos.le) hα
            hA_tail hstart (min_le_left _ _) hlam).trans ?_
          have hlen : ((min m (2 * h * r + 4 * h) - 2 * h * r : ℕ) : ℝ) ≤ 4 * (h : ℝ) := by
            exact_mod_cast (by omega : min m (2 * h * r + 4 * h) - 2 * h * r ≤ 4 * h)
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2; gcongr
        · have hB0 : B r = ∅ := by
            ext ω
            simp only [B, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
            intro i j k h1 h2 h3 h4 _
            exact hstart (h1.trans (h2.trans (h3.trans h4)))
          rw [hB0, measureReal_empty]
          positivity
      have hR_le : (R : ℝ) ≤ (3 / 4 : ℝ) * ((m : ℝ) / (h : ℝ)) := by
        have hdiv : ((m / (2 * h) : ℕ) : ℝ) ≤ (m : ℝ) / (2 * (h : ℝ)) :=
          (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self m (2 * h))
        have h1lt : (1 : ℝ) ≤ (m : ℝ) / (4 * (h : ℝ)) :=
          (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : 4 * h ≤ m))
        dsimp only [R]; push_cast
        linarith [show (m : ℝ) / (2 * (h : ℝ)) + (m : ℝ) / (4 * (h : ℝ)) =
          (3 / 4 : ℝ) * ((m : ℝ) / (h : ℝ)) by ring]
      calc P.real {ω | lam ≤ skorokhodModulus3 (W ω) η}
          ≤ ∑ r ∈ Finset.range R, P.real (B r) :=
            (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
        _ ≤ (R : ℝ) * (K * (C / (m : ℝ)) ^ 2 * (4 * (h : ℝ)) ^ 2 * lam ^ (-2 * α)) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hB_le
        _ ≤ ((3 / 4 : ℝ) * ((m : ℝ) / (h : ℝ))) *
              (K * (C / (m : ℝ)) ^ 2 * (4 * (h : ℝ)) ^ 2 * lam ^ (-2 * α)) :=
            mul_le_mul_of_nonneg_right hR_le (by positivity)
        _ = 12 * K * C ^ 2 * ((h : ℝ) / (m : ℝ)) * lam ^ (-2 * α) := by
            have hh_ne : (h : ℝ) ≠ 0 := (Nat.cast_pos.mpr hh_pos).ne'
            field_simp [hm_pos.ne', hh_ne]; ring
        _ ≤ 12 * K * C ^ 2 * η * lam ^ (-2 * α) := by
            have : (h : ℝ) / (m : ℝ) ≤ η := (div_le_iff₀ hm_pos).mpr (by linarith); gcongr

/-- **Billingsley's 3-point tightness criterion for independent-increment step processes**: if a
triangular array of mutually independent increments `X n 0, ..., X n (m n - 1)` satisfies
`P n .real {ω | ε ≤ |∑_{a ≤ j < b} X n j ω|} ≤ C * ((b - a) / m n) * ε ^ (-α)` uniformly for
`n ≥ N₀`, then the laws of the càdlàg partial-sum processes `flatRightInterpD01` form a tight
family in `SkorokhodD01`. -/
theorem isTightMeasureSet_flatRightInterpD01_of_tail_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    (hX : ∀ n j, j < m n → AEMeasurable (X n j) (P n))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    {N₀ : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hm_pos : ∀ n ≥ N₀, 0 < m n)
    (htail : ∀ n ≥ N₀, ∀ a b : ℕ, a ≤ b → b ≤ m n → ∀ ε > 0,
      (P n).real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X n j ω|} ≤
        C * ((b - a : ℕ) : ℝ) / (m n : ℝ) * ε ^ (-α)) :
    IsTightMeasureSet (Set.range fun n ↦
      (P n).map (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (m n))) := by
  let W (n : ℕ) (ω : Ω n) : SkorokhodD01 :=
    flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (m n)
  let μ (n : ℕ) : Measure SkorokhodD01 := (P n).map (W n)
  have hW_m : ∀ n, AEMeasurable (W n) (P n) := fun n ↦
    aemeasurable_flatRightInterpD01 fun k hk ↦
      Finset.aemeasurable_fun_sum _ fun j hj ↦ hX n j ((Finset.mem_range.mp hj).trans_le hk)
  have hhead : ∀ N : ℕ, IsTightMeasureSet (μ '' {n | n < N}) := fun N ↦ by
    induction N with
    | zero =>
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      exact fun _ _ ↦ ⟨∅, isCompact_empty, by simp⟩
    | succ N ih =>
      have hsing : IsTightMeasureSet {μ N} := by
        let V : Ω N → Fin (m N + 1) → ℝ := fun ω i ↦ ∑ j ∈ Finset.range i.val, X N j ω
        have hV : AEMeasurable V (P N) := AEMeasurable.of_eval fun i ↦
          Finset.aemeasurable_fun_sum _ fun j hj ↦
            hX N j ((Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt))
        have hcomp : W N = (fun v : Fin (m N + 1) → ℝ ↦
            flatRightInterpD01 (fun k ↦ if hk : k < m N + 1 then v ⟨k, hk⟩ else 0) (m N)) ∘ V := by
          ext ω t
          have hlt : ⌊(m N : ℝ) * (t : ℝ)⌋₊ < m N + 1 := Nat.lt_succ_of_le (Nat.floor_le_of_le
            (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg (m N))))
          simp only [Function.comp_apply, W, V, flatRightInterpD01_apply, hlt, ↓reduceDIte]
        dsimp only [μ]
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
          (continuous_flatRightInterpD01_fin (m N)).aemeasurable hV]
        simpa only [Set.image_singleton] using (isTightMeasureSet_singleton (μ := (P N).map V)).map
          (continuous_flatRightInterpD01_fin (m N))
      refine (ih.union hsing).subset ?_; rintro _ ⟨n, hn, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact Or.inl ⟨n, hlt, rfl⟩
      · exact Or.inr rfl
  have hA_tail : ∀ n ≥ N₀, ∀ a b : ℕ, a ≤ b → b ≤ m n → ∀ ε > 0,
      (P n).real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X n j ω|} ≤
        (C / (m n : ℝ)) * ((b - a : ℕ) : ℝ) * ε ^ (-α) := fun n hn a b hab hbm ε hε ↦ by
    simpa [div_mul_eq_mul_div] using htail n hn a b hab hbm ε hε
  have htail_tight : IsTightMeasureSet (μ '' Set.Ici N₀) := by
    refine isTightMeasureSet_skorokhodD01_of_modulus (fun η hη ↦ ?_) (fun ε hε η hη ↦ ?_)
    · by_cases hη_top : η = ⊤
      · subst hη_top; exact ⟨0, le_rfl, fun _ _ ↦ le_top⟩
      have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
      have htend : Tendsto (fun M : ℝ ↦ C * (M / 2) ^ (-α)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, id_eq] using tendsto_const_nhds.mul
          ((tendsto_rpow_neg_atTop hα).comp (tendsto_id.atTop_div_const two_pos))
      obtain ⟨M, hM_pos, hM_le⟩ := ((eventually_gt_atTop (0 : ℝ)).and (htend.eventually
        (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hηr))))).exists
      refine ⟨M, hM_pos.le, ?_⟩; rintro _ ⟨n, hn, rfl⟩
      have hm_n : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm_pos n hn)
      have hopen : MeasurableSet {f : SkorokhodD01 | M < supAbsFunctional f} :=
        (isOpen_Ioi.preimage continuous_supAbsFunctional).measurableSet
      dsimp only [μ]; rw [Measure.map_apply_of_aemeasurable (hW_m n) hopen,
        ← MeasureTheory.ofReal_measureReal, ← ENNReal.ofReal_toReal hη_top]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : W n ⁻¹' {f | M < supAbsFunctional f} ⊆
          {ω | ∃ k, 0 ≤ k ∧ k ≤ m n ∧ 2 * (M / 2) ≤ |∑ j ∈ Finset.Ico 0 k, X n j ω|} :=
        fun ω hω ↦ by
          simp only [mem_preimage, mem_ofPred_eq, W, supAbsFunctional_flatRightInterpD01] at hω
          rcases (Finset.lt_sup'_iff _).mp hω with ⟨k, hk, hgt⟩
          exact ⟨k, Nat.zero_le k, Nat.le_of_lt_succ (Finset.mem_range.mp hk),
            by rw [Nat.Ico_zero_eq_range]; linarith⟩
      have hsm : C / (m n : ℝ) * ((m n - 0 : ℕ) : ℝ) * (M / 2) ^ (-α) = C * (M / 2) ^ (-α) := by
        simp only [Nat.sub_zero]; field_simp [hm_n.ne']
      exact ((measureReal_mono hsub).trans (measureReal_max_Ico_left_le (hindep n) (hX n)
        (div_nonneg hC hm_n.le) (hA_tail n hn) (Nat.zero_le _) le_rfl (half_pos hM_pos)
        (by rw [hsm]; exact (hM_le.trans_le (min_le_left _ _)).le))).trans
        (by rw [hsm]; linarith [hM_le.trans_le (min_le_right _ _)])
    · by_cases hη_top : η = ⊤
      · subst hη_top; exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ ↦ le_top⟩
      have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
      let M : ℝ := ε / 5; have hM : 0 < M := by dsimp only [M]; linarith
      let K : ℝ := 4 * ((1 - (5 / 6 : ℝ) ^ (1 / (2 * α))) / 2) ^ (-2 * α)
      have hK0 : 0 < K := threePointConst_pos hα
      let Bconst : ℝ := 36 * K * C ^ 2 * M ^ (-2 * α) + 12 * C * (M / 2) ^ (-α) + 1
      have hBc : 0 < Bconst := by dsimp only [Bconst]; positivity
      let δ : ℝ := min (1 / 8) (min (1 / (8 * C * (M / 2) ^ (-α) + 1)) (η.toReal / Bconst))
      have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (div_pos hηr hBc))
      have hδ4 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
      have hδ_half : 4 * C * (M / 2) ^ (-α) * δ ≤ 1 / 2 := by
        have hpos : 0 < 8 * C * (M / 2) ^ (-α) + 1 := by positivity
        have := (le_div_iff₀ hpos).mp ((min_le_right _ _).trans (min_le_left _ _) :
          δ ≤ 1 / (8 * C * (M / 2) ^ (-α) + 1)); nlinarith
      refine ⟨δ, hδ0, hδ4.trans (by norm_num), ?_⟩; rintro _ ⟨n, hn, rfl⟩
      have hm_n : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm_pos n hn)
      dsimp only [μ]; rw [Measure.map_apply_of_aemeasurable (hW_m n)
        (isClosed_skorokhodStepModulus_ge (hδ4.trans (by norm_num)) ε).measurableSet,
        ← MeasureTheory.ofReal_measureReal, ← ENNReal.ofReal_toReal hη_top]
      refine ENNReal.ofReal_le_ofReal ?_
      let k₀ : ℕ := min (m n) ⌊(m n : ℝ) * (2 * δ)⌋₊; let a₀ : ℕ := ⌊(m n : ℝ) * (1 - 4 * δ)⌋₊
      have ha₀_lt : a₀ < m n :=
        (Nat.floor_lt (mul_nonneg hm_n.le (by linarith))).mpr (by nlinarith)
      let E₁ : Set (Ω n) := {ω | M ≤ skorokhodModulus3 (W n ω) (3 * δ)}
      let E₂ : Set (Ω n) :=
        {ω | ∃ k, 0 ≤ k ∧ k ≤ k₀ ∧ 2 * (M / 2) ≤ |∑ j ∈ Finset.Ico 0 k, X n j ω|}
      let E₃ : Set (Ω n) :=
        {ω | ∃ k, a₀ ≤ k ∧ k ≤ m n - 1 ∧ 2 * (M / 2) ≤ |∑ j ∈ Finset.Ico a₀ k, X n j ω|}
      have hsub : W n ⁻¹' {f | ε ≤ skorokhodStepModulus f δ} ⊆ E₁ ∪ E₂ ∪ E₃ := fun ω hω ↦ by
        by_contra hnot; simp only [mem_union, not_or] at hnot; rcases hnot with ⟨⟨h1, h2⟩, h3⟩
        have hstep := skorokhodStepModulus_le_of_skorokhodModulus3 (W n ω) hδ0 hδ4 hM.le
          (le_of_not_ge h1)
          (fun s hs ↦ by
            by_contra! hgt; apply h2
            refine ⟨⌊(m n : ℝ) * (s : ℝ)⌋₊, Nat.zero_le _, le_min (Nat.floor_le_of_le
              (by simpa using mul_le_mul_of_nonneg_left s.property.2 hm_n.le))
              (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.le hm_n.le)), ?_⟩
            have h0 : W n ω 0 = 0 := by simp [W, flatRightInterpD01_apply]
            rw [h0, sub_zero] at hgt
            simpa only [W, flatRightInterpD01_apply, Nat.Ico_zero_eq_range] using
              (by linarith : 2 * (M / 2) ≤ |W n ω s|))
          (fun s hs1 hs2 ↦ by
            by_contra! hgt; apply h3; let k := ⌊(m n : ℝ) * (s : ℝ)⌋₊
            have ha₀_le_k : a₀ ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left hs1 hm_n.le)
            have hk_lt : k < m n := (Nat.floor_lt (mul_nonneg hm_n.le s.property.1)).mpr
              (by simpa using mul_lt_mul_of_pos_left (show (s : ℝ) < 1 from hs2) hm_n)
            refine ⟨k, ha₀_le_k, Nat.le_sub_one_of_lt hk_lt, ?_⟩
            simp only [W, flatRightInterpD01_apply] at hgt
            have hdiff_s : ∑ j ∈ Finset.range k, X n j ω - ∑ j ∈ Finset.range a₀, X n j ω =
                ∑ j ∈ Finset.Ico a₀ k, X n j ω := by
              linarith [Finset.sum_range_add_sum_Ico (fun j ↦ X n j ω) ha₀_le_k]
            rw [hdiff_s] at hgt; linarith)
        have hω' : ε ≤ skorokhodStepModulus (W n ω) δ := hω; dsimp only [M] at hstep; linarith
      have hE₁ : (P n).real E₁ ≤ 36 * K * C ^ 2 * M ^ (-2 * α) * δ := by
        convert measureReal_skorokhodModulus3_flatRightInterpD01_le (hindep n) (hm_pos n hn)
          (hX n) hC hα (htail n hn) (by linarith : 0 < 3 * δ) hM using 1; ring
      have hfrac : ∀ {r : ℕ} {c : ℝ}, (r : ℝ) / (m n : ℝ) ≤ c * δ →
          C / (m n : ℝ) * (r : ℝ) * (M / 2) ^ (-α) ≤ c * C * (M / 2) ^ (-α) * δ := by
        intro r c hdiv
        have hnn : 0 ≤ C * (M / 2) ^ (-α) := by positivity
        nlinarith [show C / (m n : ℝ) * (r : ℝ) * (M / 2) ^ (-α) =
          ((r : ℝ) / (m n : ℝ)) * (C * (M / 2) ^ (-α)) by ring]
      have hk₀_frac : C / (m n : ℝ) * ((k₀ - 0 : ℕ) : ℝ) * (M / 2) ^ (-α) ≤
          2 * C * (M / 2) ^ (-α) * δ := by
        simp only [Nat.sub_zero]
        have hk₀_le : (k₀ : ℝ) ≤ (m n : ℝ) * (2 * δ) :=
          (Nat.cast_le (α := ℝ).mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
        exact hfrac ((div_le_iff₀ hm_n).mpr (by linarith))
      have hE₂ : (P n).real E₂ ≤ 4 * C * (M / 2) ^ (-α) * δ :=
        (measureReal_max_Ico_left_le (hindep n) (hX n) (div_nonneg hC hm_n.le) (hA_tail n hn)
          (Nat.zero_le k₀) (min_le_left _ _) (half_pos hM)
          (hk₀_frac.trans (by linarith [show 0 ≤ C * (M / 2) ^ (-α) * δ by positivity]))).trans
          (by linarith)
      have hLR_frac : C / (m n : ℝ) * ((m n - 1 - a₀ : ℕ) : ℝ) * (M / 2) ^ (-α) ≤
          4 * C * (M / 2) ^ (-α) * δ := hfrac ((div_le_iff₀ hm_n).mpr (by
        have ha₀_gt := Nat.lt_floor_add_one ((m n : ℝ) * (1 - 4 * δ))
        rw [Nat.cast_sub (Nat.le_sub_one_of_lt ha₀_lt), Nat.cast_sub (hm_pos n hn), Nat.cast_one]
        linarith))
      have hE₃ : (P n).real E₃ ≤ 8 * C * (M / 2) ^ (-α) * δ :=
        (measureReal_max_Ico_left_le (hindep n) (hX n) (div_nonneg hC hm_n.le) (hA_tail n hn)
          (Nat.le_sub_one_of_lt ha₀_lt) (Nat.sub_le _ _) (half_pos hM)
          (hLR_frac.trans hδ_half)).trans (by linarith)
      calc (P n).real (W n ⁻¹' {f | ε ≤ skorokhodStepModulus f δ})
          ≤ (P n).real E₁ + (P n).real E₂ + (P n).real E₃ :=
            ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
              (add_le_add (measureReal_union_le _ _) le_rfl)
        _ ≤ Bconst * δ := by dsimp only [Bconst]; linarith
        _ ≤ η.toReal := by
            have := (le_div_iff₀ hBc).mp
              ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ η.toReal / Bconst)
            linarith
  exact ((hhead N₀).union htail_tight).subset fun _ ⟨n, hn⟩ ↦ hn ▸
    if hlt : n < N₀ then Or.inl ⟨n, hlt, rfl⟩ else Or.inr ⟨n, not_lt.mp hlt, rfl⟩

end BillingsleyThreePoint

/-! ### Section 2: Prokhorov Convergence in $\mathcal{D}[0, 1]$ -/

section ProkhorovConvergence

private lemma exists_mem_Ico_of_partition {k : ℕ} {s : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ j : Fin (k + 1), s j.castSucc ≤ x ∧ x < s j.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i ≤ x
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  let m := S.max' hne
  have hm_le : s m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge, hs1] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.val, hm_lt⟩; have hcs : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hcs.symm ▸ hm_le, ?_⟩; by_contra! hle
  exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (show m < j.succ from hcs ▸ j.castSucc_lt_succ)

private noncomputable def leftApprox (t : I) (k : ℕ) : I :=
  ⟨max 0 ((t : ℝ) - 1 / ((k : ℝ) + 1)), le_max_left _ _,
    max_le zero_le_one (by linarith [t.property.2, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩

private noncomputable def jumpSize (f : SkorokhodD01) (t : I) : ℝ :=
  limUnder atTop fun k : ℕ ↦ |f t - f (leftApprox t k)|

private lemma tendsto_leftApprox {t : I} (ht : 0 < t) : Tendsto (leftApprox t) atTop (𝓝[<] t) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_subtype_rng.mpr ?_) ?_
  · have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := (t : ℝ))).sub hinv)
    simpa [leftApprox, max_eq_right t.property.1] using hmax
  · filter_upwards [hinv.eventually (Iio_mem_nhds (show (0 : ℝ) < (t : ℝ) from ht))] with k _
    change max 0 ((t : ℝ) - 1 / ((k : ℝ) + 1)) < (t : ℝ)
    exact max_lt ht (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])

private lemma tendsto_jumpSize (f : SkorokhodD01) {t : I} (ht : 0 < t) :
    ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L) ∧
      Tendsto (fun k : ℕ ↦ |f t - f (leftApprox t k)|) atTop (𝓝 |f t - L|) ∧
      jumpSize f t = |f t - L| := by
  rcases f.isCadlag.exists_tendsto_nhdsLT ht with ⟨L, hL⟩
  have habs : Tendsto (fun k : ℕ ↦ |f t - f (leftApprox t k)|) atTop (𝓝 |f t - L|) :=
    (tendsto_const_nhds.sub (hL.comp (tendsto_leftApprox ht))).abs
  exact ⟨L, hL, habs, habs.limUnder_eq⟩

private lemma measurable_jumpSize (t : I) : Measurable (fun f : SkorokhodD01 ↦ jumpSize f t) := by
  rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.property.1) with rfl | ht
  · rw [show (fun f : SkorokhodD01 ↦ jumpSize f 0) = fun _ ↦ 0 by
      ext f; rw [jumpSize, show (fun k : ℕ ↦ |f 0 - f (leftApprox 0 k)|) = fun _ ↦ 0 by
        ext k; have hlk : leftApprox 0 k = 0 := Subtype.ext (max_eq_left (by
          change (0 : ℝ) - 1 / ((k : ℝ) + 1) ≤ 0
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
        simp [hlk]]; exact tendsto_const_nhds.limUnder_eq]
    exact measurable_const
  · refine measurable_of_tendsto_metrizable
      (f := fun k (f : SkorokhodD01) ↦ |f t - f (leftApprox t k)|)
      (fun k ↦ continuous_abs.measurable.comp
        ((SkorokhodD01.measurable_eval t).sub (SkorokhodD01.measurable_eval (leftApprox t k))))
      (tendsto_pi_nhds.mpr fun f ↦ by
        rcases tendsto_jumpSize f ht with ⟨L, _, habs, heq⟩; rwa [heq])

private lemma continuousAt_iff_jumpSize_eq_zero (f : SkorokhodD01) {t : I} (ht : 0 < t) :
    ContinuousAt f t ↔ jumpSize f t = 0 := by
  rcases tendsto_jumpSize f ht with ⟨L, hL, _, heq⟩
  rw [heq, abs_eq_zero, sub_eq_zero]
  refine ⟨fun hc ↦ by
      have := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hL,
    fun hEq ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_⟩
  rw [← hEq] at hL; rcases Metric.tendsto_nhdsWithin_nhds.mp hL ε hε with ⟨δ₁, hδ₁, h1⟩
  rcases eq_or_lt_of_le (show t ≤ 1 from t.property.2) with rfl | ht1
  · exact ⟨δ₁, hδ₁, fun s hs ↦ (eq_or_lt_of_le (show s ≤ 1 from s.property.2)).elim
      (fun h ↦ by subst h; simpa using hε) (fun hlt ↦ h1 hlt hs)⟩
  · rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT ht1) ε hε with
      ⟨δ₂, hδ₂, h2⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact h1 hlt (hs.trans_le (min_le_left _ _))
    · simpa using hε
    · exact h2 hgt (hs.trans_le (min_le_right _ _))

private lemma finite_jumpSize_ge (f : SkorokhodD01) {ε : ℝ} (hε : 0 < ε) :
    {t : I | 0 < t ∧ ε ≤ jumpSize f t}.Finite := by
  rcases SkorokhodD01.exists_osc_partition f (half_pos hε) with ⟨k, s, hs0, hs1, _, hosc⟩
  refine (Set.finite_range s).subset fun t ⟨ht0, htε⟩ ↦ ?_; by_contra hnot
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h ↦
    hnot ⟨Fin.last (k + 1), Subtype.ext (by simp [hs1, h])⟩
  rcases exists_mem_Ico_of_partition (s := fun i ↦ (s i : ℝ)) (congrArg Subtype.val hs0)
    (congrArg Subtype.val hs1) t.property.1 ht1 with ⟨j, hj1, hj2⟩
  have hj1_lt : s j.castSucc < t := lt_of_le_of_ne hj1 fun h ↦ hnot ⟨j.castSucc, h⟩
  rcases tendsto_jumpSize f ht0 with ⟨L, _, habs, heq⟩
  have hle : |f t - L| ≤ ε / 2 := le_of_tendsto habs <| by
    filter_upwards [(tendsto_leftApprox ht0).eventually (Ioo_mem_nhdsLT hj1_lt)] with k hk
    exact (hosc j t (leftApprox t k) hj1 hj2 hk.1.le (hk.2.trans hj2)).le
  linarith [heq ▸ htε]

/-- Every finite Borel measure on `SkorokhodD01` has at most countably many fixed discontinuity
times $t \in [0, 1]$. -/
theorem countable_not_ae_continuousAt_eval (ν : Measure SkorokhodD01) [IsFiniteMeasure ν] :
    {t : I | ¬ ∀ᵐ (f : SkorokhodD01) ∂ν, ContinuousAt (f : I → ℝ) t}.Countable := by
  let T (m r : ℕ) : Set I :=
    {t : I | 0 < t ∧
      1 / ((r : ℝ) + 1) ≤ ν.real {f : SkorokhodD01 | 1 / ((m : ℝ) + 1) ≤ jumpSize f t}}
  have hsub : {t : I | ¬ ∀ᵐ (f : SkorokhodD01) ∂ν, ContinuousAt (f : I → ℝ) t} ⊆
      ⋃ m : ℕ, ⋃ r : ℕ, T m r := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne t.property.1 fun h0 ↦ by
      have ht_eq : t = 0 := h0.symm; subst ht_eq
      refine ht (Eventually.of_forall fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
      rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT
          (by norm_num : (0 : I) < 1)) ε hε with ⟨δ, hδ, hδ_lt⟩
      exact ⟨δ, hδ, fun s hs ↦ (eq_or_lt_of_le (show (0 : I) ≤ s from s.property.1)).elim
        (fun h ↦ by subst h; simpa using hε) (fun hpos ↦ hδ_lt hpos hs)⟩
    have hneq : ν (⋃ m : ℕ, {f : SkorokhodD01 | 1 / ((m : ℝ) + 1) ≤ jumpSize f t}) ≠ 0 := by
      have hunion : (⋃ m : ℕ, {f : SkorokhodD01 | 1 / ((m : ℝ) + 1) ≤ jumpSize f t}) =
          {f : SkorokhodD01 | ¬ ContinuousAt (f : I → ℝ) t} := by
        ext f; simp only [mem_iUnion, mem_ofPred_eq, continuousAt_iff_jumpSize_eq_zero f ht0]
        rcases tendsto_jumpSize f ht0 with ⟨L, _, _, heq⟩; rw [heq]
        refine ⟨fun ⟨m, hm⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
        · rw [h0] at hm; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr (by simpa [abs_eq_zero] using hne))
          exact ⟨m, hm.le⟩
      rw [hunion]
      simpa [ae_iff] using ht
    obtain ⟨m, hm_ne⟩ : ∃ m : ℕ, ν {f : SkorokhodD01 | 1 / ((m : ℝ) + 1) ≤ jumpSize f t} ≠ 0 := by
      by_contra! hall; exact hneq (measure_iUnion_null hall)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hm_ne (measure_ne_top ν _))
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨r, ht0, hr.le⟩⟩
  refine (Set.countable_iUnion fun m ↦ Set.countable_iUnion fun r ↦
    Set.Finite.countable ?_).mono hsub
  by_contra hinf
  have : Infinite (T m r) := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ T m r := Infinite.natEmbedding (T m r); let seq (k : ℕ) : I := (emb k).val
  let A (k : ℕ) : Set SkorokhodD01 := {f | 1 / ((m : ℝ) + 1) ≤ jumpSize f (seq k)}
  let B (N : ℕ) : Set SkorokhodD01 := ⋃ k : ℕ, ⋃ (_ : N ≤ k), A k
  have hB_meas : ∀ N, NullMeasurableSet (B N) ν := fun N ↦
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (measurable_jumpSize (seq k))).nullMeasurableSet
  have hB_anti : Antitone B := fun _ _ hNM _ hf ↦ by
    rcases mem_iUnion.mp hf with ⟨k, hk⟩; rcases mem_iUnion.mp hk with ⟨hkM, hfk⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hNM.trans hkM, hfk⟩⟩
  have hlb : ∀ N, ENNReal.ofReal (1 / ((r : ℝ) + 1)) ≤ ν (B N) := fun N ↦ by
    have hsubN : A N ⊆ B N := fun f hf ↦ mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨le_rfl, hf⟩⟩
    exact (ENNReal.ofReal_le_ofReal (emb N).property.2).trans
      (by rw [MeasureTheory.ofReal_measureReal]; exact measure_mono hsubN)
  have hinter_pos : 0 < ν (⋂ N, B N) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
    (ge_of_tendsto (tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top ν _⟩)
      (Eventually.of_forall hlb))
  obtain ⟨f, hf⟩ : (⋂ N, B N).Nonempty := nonempty_of_measure_ne_zero hinter_pos.ne'
  have hinf_k : {k : ℕ | f ∈ A k}.Infinite := Set.infinite_of_forall_exists_gt fun N ↦ by
    rcases mem_iUnion.mp (mem_iInter.mp hf (N + 1)) with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨hkN, hfk⟩; exact ⟨k, hfk, by omega⟩
  have hseq_inj : Function.Injective seq := fun _ _ h ↦ emb.injective (Subtype.ext h)
  exact (hinf_k.image hseq_inj.injOn)
    ((finite_jumpSize_ge f (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).subset
      (by rintro _ ⟨k, hfk, rfl⟩; exact ⟨(emb k).property.1, hfk⟩))

private lemma dense_of_countable_compl_I {S : Set I} (hS : Sᶜ.Countable) : Dense S := by
  rw [show S = ⋂ x ∈ Sᶜ, ({x} : Set I)ᶜ by
    ext y; simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun hy x hx hxy ↦ hx (hxy ▸ hy), fun h ↦ by_contra fun hy ↦ h y hy rfl⟩]
  exact dense_biInter_of_isOpen (fun _ _ ↦ isClosed_singleton.isOpen_compl) hS fun x _ ↦
    dense_compl_singleton x

/-- **Dense finite-dimensional law uniqueness on $\mathcal{D}[0, 1]$**: two Borel probability
measures on `SkorokhodD01` whose finite-dimensional distributions agree on a dense subset
$T \subseteq [0, 1]$ containing $1$ are equal. -/
theorem measure_eq_of_map_eval_dense {μ ν : Measure SkorokhodD01}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : Set I}
    (hT_dense : Dense T) (hT_one : (1 : I) ∈ T)
    (h : ∀ (k : ℕ) (t : Fin k → I), (∀ i, t i ∈ T) →
      μ.map (fun f : SkorokhodD01 ↦ fun i ↦ f (t i)) =
        ν.map (fun f : SkorokhodD01 ↦ fun i ↦ f (t i))) :
    μ = ν := by
  refine SkorokhodD01.measure_eq_of_map_eval fun k t ↦ ?_
  have hex : ∀ (n : ℕ) (i : Fin k), ∃ s : I, s ∈ T ∧ t i ≤ s ∧ (t i = 1 → s = 1) ∧
      (t i < 1 → t i < s ∧ (s : ℝ) < (t i : ℝ) + 1 / ((n : ℝ) + 1)) := fun n i ↦ by
    rcases eq_or_lt_of_le (show t i ≤ 1 from (t i).property.2) with h1 | hlt
    · exact ⟨1, hT_one, h1.le, fun _ ↦ rfl, fun h ↦ absurd h1 h.ne⟩
    · let b : I := ⟨min 1 ((t i : ℝ) + 1 / ((n : ℝ) + 1)),
        le_min zero_le_one
          (by linarith [(t i).property.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]),
        min_le_left _ _⟩
      have htb : (t i : ℝ) < (b : ℝ) := lt_min (show (t i : ℝ) < 1 from hlt)
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have hne : (Set.Ioo (t i) b).Nonempty := ⟨⟨((t i : ℝ) + (b : ℝ)) / 2,
        by linarith [(t i).property.1, b.property.1], by linarith [(t i).property.2, b.property.2]⟩,
        by change (t i : ℝ) < ((t i : ℝ) + (b : ℝ)) / 2; linarith,
        by change ((t i : ℝ) + (b : ℝ)) / 2 < (b : ℝ); linarith⟩
      rcases hT_dense.inter_open_nonempty (Set.Ioo (t i) b) isOpen_Ioo hne with ⟨s, hsIoo, hsT⟩
      exact ⟨s, hsT, hsIoo.1.le, fun h1 ↦ absurd h1 hlt.ne, fun _ ↦
        ⟨hsIoo.1, lt_of_lt_of_le hsIoo.2 (min_le_right _ _)⟩⟩
  choose s hsT _ hs1 hs_lt using hex
  have hpoint : ∀ (f : SkorokhodD01), Tendsto (fun n i ↦ f (s n i)) atTop (𝓝 (fun i ↦ f (t i))) :=
    fun f ↦ tendsto_pi_nhds.mpr fun i ↦ by
      rcases eq_or_lt_of_le (show t i ≤ 1 from (t i).property.2) with h1 | hlt
      · simp only [hs1 _ i h1, h1]; exact tendsto_const_nhds
      · refine (f.isCadlag.tendsto_nhdsGT hlt).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_subtype_rng.mpr ?_)
            (Eventually.of_forall fun n ↦ (hs_lt n i hlt).1))
        refine tendsto_sub_nhds_zero_iff.mp
          (squeeze_zero_norm' (a := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ?_
            tendsto_one_div_add_atTop_nhds_zero_nat)
        filter_upwards with n
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr
          (show (t i : ℝ) < (s n i : ℝ) from (hs_lt n i hlt).1))]
        linarith [(hs_lt n i hlt).2]
  have hms : ∀ n, Measurable (fun f : SkorokhodD01 ↦ fun i ↦ f (s n i)) := fun n ↦
    Measurable.of_eval fun i ↦ SkorokhodD01.measurable_eval (s n i)
  have hmt : Measurable (fun f : SkorokhodD01 ↦ fun i ↦ f (t i)) :=
    Measurable.of_eval fun i ↦ SkorokhodD01.measurable_eval (t i)
  have hμ := (tendstoInDistribution_of_ae_tendsto (μ' := μ) (fun n ↦ (hms n).aemeasurable)
    hmt.aemeasurable (Eventually.of_forall hpoint)).tendsto
  have hν := (tendstoInDistribution_of_ae_tendsto (μ' := ν) (fun n ↦ (hms n).aemeasurable)
    hmt.aemeasurable (Eventually.of_forall hpoint)).tendsto
  rw [show (fun n ↦ (μ.map (fun f i ↦ f (s n i))).toProbabilityMeasure) =
      fun n ↦ (ν.map (fun f i ↦ f (s n i))).toProbabilityMeasure by
    ext n : 1; exact ProbabilityMeasure.toMeasure_injective (h k (s n) (hsT n))] at hμ
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hμ hν)

/-- **Prokhorov convergence theorem on `SkorokhodD01` (co-countable fidi version)**: if the laws
`(P n).map (W n)` form a tight family in `SkorokhodD01` and their finite-dimensional distributions
converge to those of `Y` on a co-countable set `T ⊆ [0, 1]` containing `1`, then `W n` converges
in distribution to `Y` in `SkorokhodD01`. -/
theorem tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi_cocountable
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : (n : ℕ) → Ω n → SkorokhodD01} {Y : Ω' → SkorokhodD01}
    (hW : ∀ n, AEMeasurable (W n) (P n)) (hY : AEMeasurable Y P')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (W n)))
    {T : Set I} (hT_count : Tᶜ.Countable) (hT_one : (1 : I) ∈ T)
    (hfidi : ∀ (k : ℕ) (t : Fin k → I), (∀ i, t i ∈ T) →
      TendstoInDistribution (fun n ω i ↦ W n ω (t i)) atTop (fun ω' i ↦ Y ω' (t i)) P P') :
    TendstoInDistribution W atTop Y P P' where
  forall_aemeasurable := hW
  aemeasurable_limit := hY
  tendsto := ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight
    fun φ ν hφ hν ↦ by
      refine ProbabilityMeasure.toMeasure_injective ?_
      change (ν : Measure SkorokhodD01) = P'.map Y
      let D : Set I :=
        {t : I | ¬ ∀ᵐ (f : SkorokhodD01) ∂(ν : Measure SkorokhodD01), ContinuousAt (f : I → ℝ) t}
      let S : Set I := (T \ D) ∪ {1}
      have hS_dense : Dense S := dense_of_countable_compl_I <|
        (hT_count.union (countable_not_ae_continuousAt_eval (ν : Measure SkorokhodD01))).mono
          fun x hx ↦ by
            simp only [S, mem_compl_iff, mem_union, Set.mem_sdiff, mem_singleton_iff,
              not_or] at hx ⊢
            by_cases hxT : x ∈ T
            · exact Or.inr (by tauto)
            · exact Or.inl hxT
      refine measure_eq_of_map_eval_dense (μ := (ν : Measure SkorokhodD01)) (ν := P'.map Y)
        hS_dense (Or.inr rfl) fun k t htS ↦ ?_
      let π : SkorokhodD01 → (Fin k → ℝ) := fun f i ↦ f (t i)
      have hπ_m : Measurable π := Measurable.of_eval fun i ↦ SkorokhodD01.measurable_eval (t i)
      have hπ_cont : ∀ᵐ f ∂(ν : Measure SkorokhodD01), ContinuousAt π f :=
        (ae_all_iff.mpr fun i ↦ (htS i).elim
          (fun h ↦ (show ∀ᵐ (f : SkorokhodD01) ∂(ν : Measure SkorokhodD01),
            ContinuousAt (f : I → ℝ) (t i) by simpa [D] using h.2).mono fun f hf ↦
            continuousAt_eval_of_continuousAt hf)
          (fun h1 ↦ by
            rw [mem_singleton_iff.mp h1]
            exact Eventually.of_forall fun _ ↦ continuous_eval_one.continuousAt)).mono
          fun _ hf ↦ continuousAt_pi.mpr hf
      have hlim1 :=
        ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hν hπ_m hπ_cont
      have hlim2 :=
        (hfidi k t fun i ↦ (htS i).elim (fun h ↦ h.1) (fun h ↦ h ▸ hT_one)).tendsto.comp
          hφ.tendsto_atTop
      have heq_lim := tendsto_nhds_unique
        (hlim1.congr fun n ↦ ProbabilityMeasure.toMeasure_injective <| by
          change ((P (φ n)).map (W (φ n))).map π = (P (φ n)).map (π ∘ W (φ n))
          exact AEMeasurable.map_map_of_aemeasurable hπ_m.aemeasurable (hW (φ n)))
        hlim2
      simpa [ProbabilityMeasure.map, Function.comp_def, π,
        AEMeasurable.map_map_of_aemeasurable hπ_m.aemeasurable hY] using
        congrArg ProbabilityMeasure.toMeasure heq_lim

/-- **Prokhorov convergence theorem on `SkorokhodD01`**: if `(P n).map (W n)` is tight in
`SkorokhodD01` and all finite-dimensional distributions of `W n` converge in distribution to those
of `Y`, then `W n` converges in distribution to `Y` in `SkorokhodD01`. -/
theorem tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : (n : ℕ) → Ω n → SkorokhodD01} {Y : Ω' → SkorokhodD01}
    (hW : ∀ n, AEMeasurable (W n) (P n)) (hY : AEMeasurable Y P')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (W n)))
    (hfidi : ∀ (k : ℕ) (t : Fin k → I),
      TendstoInDistribution (fun n ω i ↦ W n ω (t i)) atTop (fun ω' i ↦ Y ω' (t i)) P P') :
    TendstoInDistribution W atTop Y P P' :=
  tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi_cocountable hW hY hTight
    (by simp) (mem_univ 1) fun k t _ ↦ hfidi k t

end ProkhorovConvergence

/-! ### Section 3: Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `isTightMeasureSet_flatRightInterpD01_of_tail_bound`: the rescaled
standard Gaussian random walks $n^{-1/2} \sum_{j < \lfloor n t \rfloor} Z_j$ on $\mathbb{N} \to
\mathbb{R}$ have tight laws in `SkorokhodD01`. -/
theorem exists_isTightMeasureSet_flatRightInterpD01_gaussian :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → ℕ → (ℕ → ℝ) → ℝ),
      (∀ n, iIndepFun (X n) P) ∧
      IsTightMeasureSet (Set.range fun n ↦
        P.map (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (n + 1))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X (n j : ℕ) (ω : ℕ → ℝ) : ℝ := ω j / Real.sqrt ((n : ℝ) + 1)
  have hind : ∀ n, iIndepFun (X n) P := fun n ↦
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).comp
      (fun _ x ↦ x / Real.sqrt ((n : ℝ) + 1)) (fun _ ↦ by fun_prop)
  have hident (j : ℕ) : IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) id P (gaussianReal 0 1) :=
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, by
      simpa [P] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) j⟩
  have hX_L2 (n j : ℕ) : MemLp (X n j) 2 P := by
    have hω : MemLp (fun ω : ℕ → ℝ ↦ ω j) 2 P :=
      (hident j).memLp_iff.mpr (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
    simpa [X, div_eq_inv_mul] using hω.const_mul (Real.sqrt ((n : ℝ) + 1))⁻¹
  have hX_var (n j : ℕ) : Var[X n j; P] = 1 / ((n : ℝ) + 1) := by
    rw [show X n j = fun ω ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ * ω j by
      ext ω; simp [X, div_eq_inv_mul],
      variance_const_mul, (hident j).variance_eq, variance_id_gaussianReal]
    simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  refine ⟨P, inferInstance, X, hind, isTightMeasureSet_flatRightInterpD01_of_tail_bound
    (Ω := fun _ ↦ ℕ → ℝ) (P := fun _ ↦ P) (m := fun n ↦ n + 1) (X := X)
    (fun n j _ ↦ (hX_L2 n j).aemeasurable) hind (N₀ := 0) (C := 1) (α := 2)
    zero_le_one two_pos (fun n _ ↦ Nat.succ_pos n) fun n _ a b _ _ ε hε ↦ ?_⟩
  let Z : (ℕ → ℝ) → ℝ := ∑ j ∈ Finset.Ico a b, X n j
  have hZ_L2 : MemLp Z 2 P := memLp_finsetSum' _ fun j _ ↦ hX_L2 n j
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    simp only [Z, Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ ↦ (hX_L2 n j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [X, integral_div, (hident j).integral_eq, id_eq, integral_id_gaussianReal, zero_div]
  have hZ_var : Var[Z; P] = ((b - a : ℕ) : ℝ) / ((n : ℝ) + 1) := by
    rw [IndepFun.variance_sum (fun j _ ↦ hX_L2 n j) fun i _ j _ hij ↦ (hind n).indepFun hij]
    simp [hX_var, div_eq_mul_inv]
  calc P.real {ω | ε ≤ |∑ j ∈ Finset.Ico a b, X n j ω|}
      ≤ P.real {ω | ε ≤ |Z ω - ∫ x, Z x ∂P|} := measureReal_mono fun ω hω ↦ by
        rw [mem_ofPred_eq, hZ_mean, sub_zero]; simpa [Z] using hω
    _ ≤ Var[Z; P] / ε ^ 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (meas_ge_le_variance_div_sq hZ_L2 hε)).trans
          (by rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))])
    _ = 1 * ((b - a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ε ^ (-(2 : ℝ)) := by
        rw [hZ_var, Real.rpow_neg hε.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        push_cast; ring

/-- Non-vacuity witness for `isCompact_of_supAbs_le_and_stepModulus`: there exists a compact
subset `K ⊆ SkorokhodD01` containing both `0` and a discontinuous jump path. -/
theorem exists_isCompact_skorokhodD01_nontrivial :
    ∃ K : Set SkorokhodD01, IsCompact K ∧ (0 : SkorokhodD01) ∈ K ∧
      ∃ f ∈ K, f ≠ 0 ∧ ∃ t : I, ¬ ContinuousAt f t := by
  let f₁ : SkorokhodD01 := flatRightInterpD01 (fun k ↦ if k = 0 then 0 else 1) 2
  let K : Set SkorokhodD01 := (fun c : ℝ ↦ c • f₁) '' Set.Icc 0 1
  have hf1_le : ∀ t : I, |f₁ t| ≤ 1 := fun t ↦ by
    simp only [f₁, flatRightInterpD01_apply]; split_ifs <;> norm_num
  have hcont : Continuous (fun c : ℝ ↦ c • f₁) := Metric.continuous_iff.mpr fun c ε hε ↦
    ⟨ε, hε, fun d hd ↦ (dist_le_sup_abs (d • f₁) (c • f₁) (abs_nonneg (d - c)) fun t ↦ by
      simp only [SkorokhodD01.smul_apply, smul_eq_mul, ← sub_mul, abs_mul]
      nlinarith [hf1_le t, abs_nonneg (d - c)]).trans_lt (by simpa [Real.dist_eq] using hd)⟩
  have hK_mod : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ K, skorokhodStepModulus f δ < ε := fun ε hε ↦
    ⟨1 / 4, by norm_num, by
      rintro _ ⟨c, _, rfl⟩
      let p : Fin 3 → I := ![0, ⟨1 / 2, by norm_num, by norm_num⟩, 1]
      have hle : skorokhodStepModulus (c • f₁) (1 / 4) ≤ 0 :=
        skorokhodStepModulus_le_of_partition (k := 1) (t := p) le_rfl rfl rfl
          (fun j ↦ by fin_cases j <;> norm_num [p])
          (fun j u v hu1 hu2 hv1 hv2 ↦ by
            fin_cases j
            · have hu : ⌊(2 : ℝ) * (u : ℝ)⌋₊ = 0 :=
                Nat.floor_eq_zero.mpr (by have : (u : ℝ) < 1 / 2 := hu2; linarith)
              have hv : ⌊(2 : ℝ) * (v : ℝ)⌋₊ = 0 :=
                Nat.floor_eq_zero.mpr (by have : (v : ℝ) < 1 / 2 := hv2; linarith)
              simp [f₁, flatRightInterpD01_apply, hu, hv]
            · have hu : ⌊(2 : ℝ) * (u : ℝ)⌋₊ ≠ 0 :=
                (Nat.floor_pos.mpr (by have : 1 / 2 ≤ (u : ℝ) := hu1; linarith)).ne'
              have hv : ⌊(2 : ℝ) * (v : ℝ)⌋₊ ≠ 0 :=
                (Nat.floor_pos.mpr (by have : 1 / 2 ≤ (v : ℝ) := hv1; linarith)).ne'
              simp [f₁, flatRightInterpD01_apply, hu, hv])
      linarith⟩
  have hK_bdd : ∀ f ∈ K, supAbsFunctional f ≤ 1 := by
    rintro _ ⟨c, ⟨hc0, hc1⟩, rfl⟩
    rw [supAbsFunctional_smul, abs_of_nonneg hc0]
    nlinarith [supAbsFunctional_le hf1_le, supAbsFunctional_nonneg f₁]
  refine ⟨K, isCompact_of_supAbs_le_and_stepModulus (isCompact_Icc.image hcont).isClosed
    hK_bdd hK_mod, ⟨0, ⟨le_rfl, zero_le_one⟩, by ext t; simp⟩,
    f₁, ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩,
    fun h ↦ by
      have h1 := congrArg (fun g : SkorokhodD01 ↦ g 1) h
      simp [f₁, flatRightInterpD01_apply] at h1,
    ⟨1 / 2, by norm_num, by norm_num⟩, fun hc ↦ ?_⟩
  rcases Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num) with ⟨δ, hδ, hδ_lt⟩
  let d : ℝ := min (δ / 2) (1 / 4); have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  let s : I := ⟨1 / 2 - d, by linarith [min_le_right (δ / 2) (1 / 4 : ℝ)], by linarith⟩
  have hval := hδ_lt (show dist s ⟨1 / 2, by norm_num, by norm_num⟩ < δ by
    change |(1 / 2 - d) - 1 / 2| < δ
    rw [show 1 / 2 - d - 1 / 2 = -d by ring, abs_neg, abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have hs0 : f₁ s = 0 := by
    have hf0 : ⌊(2 : ℝ) * (s : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by change 2 * (1 / 2 - d) < 1; linarith)
    simp [f₁, flatRightInterpD01_apply, hf0]
  have ht1 : f₁ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by simp [f₁, flatRightInterpD01_apply]
  rw [hs0, ht1, Real.dist_eq] at hval; norm_num at hval

end NonVacuityWitnesses

end ProbabilityTheory
