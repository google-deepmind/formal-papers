module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousAperiodic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.MeasurableSpace.Graph

/-!
# Cross-Section Disintegration and Lind's Continuous Rokhlin Tower Theorem

This module develops cross-section tube disintegration for measure-preserving `ℝ`-flows and
proves Lind's 1975 continuous one-dimensional Rokhlin tower theorem
(`MeasureTheory.exists_continuous_rokhlin_tower`) on countably separated probability spaces under
standard Lean axioms
 without Lusin–Suslin hypotheses.

## Main declarations

- `MeasureTheory.exists_continuous_rokhlin_tower`.

## References

* Sovanlal Mondal, *Grid method for divergence of averages*, arXiv:2207.09032 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function Topology
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Cross-Section Disintegration and Product-Measure Bridge -/

section CrossSectionDisintegration

private lemma vadd_image_eq_preimage {X : Type*} [AddAction ℝ X] (t : ℝ) (S : Set X) :
    (t +ᵥ · : X → X) '' S = ((-t) +ᵥ · : X → X) ⁻¹' S := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(-t) +ᵥ y, hy, by simp⟩⟩
  subst hxy; simpa using hx

private lemma measure_vadd_image {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    (t : ℝ) {S : Set X} (hS : MeasurableSet S) :
    μ ((t +ᵥ · : X → X) '' S) = μ S := by
  rw [vadd_image_eq_preimage]
  exact (measurePreserving_vadd (-t) μ).measure_preimage hS.nullMeasurableSet

private lemma crossSection_iUnion_eq {X : Type*} [AddAction ℝ X]
    {F T_set : Set X} {τ : X → ℝ} {L : ℝ}
    (hin : ∀ x ∈ F, ∀ t ∈ Ico 0 L, t +ᵥ x ∈ T_set ∧ τ (t +ᵥ x) = t)
    {E : Set X} (hEF : E ⊆ F) {A : Set ℝ} (hAL : A ⊆ Ico 0 L) :
    (⋃ t ∈ A, (t +ᵥ · : X → X) '' E) =
      T_set ∩ ((fun y ↦ (-τ y) +ᵥ y) ⁻¹' E) ∩ (τ ⁻¹' A) := by
  ext y; simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨t, htA, x, hxE, hxy⟩ ↦ ?_,
    fun ⟨⟨_, hyE⟩, hyA⟩ ↦ ⟨τ y, hyA, (-τ y) +ᵥ y, hyE, by simp⟩⟩
  subst hxy; obtain ⟨hT, hτ⟩ := hin x (hEF hxE) t (hAL htA)
  exact ⟨⟨hT, by simpa [hτ] using hxE⟩, by rwa [hτ]⟩

private lemma crossSection_disjoint {X : Type*} [AddAction ℝ X]
    {F T_set : Set X} {τ : X → ℝ} {L : ℝ}
    (hin : ∀ x ∈ F, ∀ t ∈ Ico 0 L, t +ᵥ x ∈ T_set ∧ τ (t +ᵥ x) = t) :
    ∀ t₁ ∈ Ico 0 L, ∀ t₂ ∈ Ico 0 L, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ ·) '' F) := by
  intro t₁ ht₁ t₂ ht₂ hne; refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  exact hne (((hin x₁ hx₁ t₁ ht₁).2.symm.trans (congrArg τ heq.symm)).trans (hin x₂ hx₂ t₂ ht₂).2)

private lemma crossSection_slice_Ico_dyadic {ρ : Measure ℝ} {L : ℝ} (hL : 0 < L)
    (htrans : ∀ a b h : ℝ, 0 ≤ a → a ≤ b → 0 ≤ h → b + h ≤ L →
      ρ (Ico (a + h) (b + h)) = ρ (Ico a b))
    {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ρ (Ico ((i : ℝ) * (L / n)) ((j : ℝ) * (L / n))) =
      ((ENNReal.ofReal L)⁻¹ * ρ (Ico 0 L)) * ENNReal.ofReal (((j - i : ℕ) : ℝ) * (L / n)) := by
  let c : ℝ≥0∞ := (ENNReal.ofReal L)⁻¹ * ρ (Ico 0 L)
  have hc_mul_L : c * ENNReal.ofReal L = ρ (Ico 0 L) := by
    dsimp [c]; rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL).ne'
      ENNReal.ofReal_ne_top, one_mul]
  let d : ℝ := L / n
  have hd_pos : 0 < d := div_pos hL (Nat.cast_pos.mpr hn)
  have hsplit : ∀ k ≤ n, (Ico 0 ((k : ℝ) * d)) =
      ⋃ m : Fin k, Ico ((m : ℝ) * d) (((m : ℕ) + 1 : ℝ) * d) := fun k _ ↦ by
    ext x; simp only [mem_Ico, mem_iUnion]
    refine ⟨fun ⟨hx0, hxk⟩ ↦ ?_,
      fun ⟨m, hm0, hm1⟩ ↦ ⟨(mul_nonneg (Nat.cast_nonneg _) hd_pos.le).trans hm0,
        hm1.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast m.isLt) hd_pos.le)⟩⟩
    have hflt : ⌊x / d⌋₊ < k :=
      (Nat.floor_lt (div_nonneg hx0 hd_pos.le)).mpr ((div_lt_iff₀ hd_pos).mpr hxk)
    exact ⟨⟨⌊x / d⌋₊, hflt⟩, (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg hx0 hd_pos.le)),
      by simpa [add_mul, one_mul] using (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one (x / d))⟩
  have hpair : ∀ k,
      Pairwise (Disjoint on fun m : Fin k ↦ Ico ((m : ℝ) * d) (((m : ℕ) + 1 : ℝ) * d)) :=
    fun _ m₁ m₂ hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun hlt ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        have hm : ((m₁ : ℕ) + 1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        linarith [hx₁.2, hx₂.1, mul_le_mul_of_nonneg_right hm hd_pos.le])
      (fun hlt ↦ Set.disjoint_right.mpr fun _ hx₂ hx₁ ↦ by
        have hm : ((m₂ : ℕ) + 1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hlt
        linarith [hx₂.2, hx₁.1, mul_le_mul_of_nonneg_right hm hd_pos.le])
  have h0L : (n : ℝ) * d = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hn.ne')
  have hstep : ∀ m : Fin n,
      ρ (Ico ((m : ℝ) * d) (((m : ℕ) + 1 : ℝ) * d)) = ρ (Ico 0 d) := fun m ↦ by
    have hm : ((m : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast m.isLt
    simpa [zero_add, add_mul, one_mul, add_comm] using htrans 0 d ((m : ℝ) * d) le_rfl hd_pos.le
      (mul_nonneg (Nat.cast_nonneg _) hd_pos.le)
      (by linarith [mul_le_mul_of_nonneg_right hm hd_pos.le])
  have hn_step : (n : ℝ≥0∞) * ρ (Ico 0 d) = ρ (Ico 0 L) := by
    conv_rhs => rw [← h0L, hsplit n le_rfl]
    rw [measure_iUnion (hpair n) (fun _ ↦ measurableSet_Ico)]; simp [hstep, nsmul_eq_mul]
  have h0d : ρ (Ico 0 d) = c * ENNReal.ofReal d := by
    apply (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)).mp
    rw [hn_step, ← hc_mul_L, ← h0L, ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, mul_comm c, mul_assoc, mul_comm (ENNReal.ofReal d) c]
  have hji : (j : ℝ) * d = ((j - i : ℕ) : ℝ) * d + (i : ℝ) * d := by rw [Nat.cast_sub hij]; ring
  have hsub : ρ (Ico ((i : ℝ) * d) ((j : ℝ) * d)) = ρ (Ico 0 (((j - i : ℕ) : ℝ) * d)) := by
    have hle : ((j - i : ℕ) : ℝ) * d + (i : ℝ) * d ≤ L := by
      rw [← hji, ← h0L]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd_pos.le
    simpa [zero_add, ← hji] using htrans 0 (((j - i : ℕ) : ℝ) * d) ((i : ℝ) * d) le_rfl
      (mul_nonneg (Nat.cast_nonneg _) hd_pos.le) (mul_nonneg (Nat.cast_nonneg _) hd_pos.le) hle
  rw [hsub, hsplit (j - i) (Nat.sub_le j i |>.trans hj),
    measure_iUnion (hpair (j - i)) (fun _ ↦ measurableSet_Ico)]
  have hstep' : ∀ m : Fin (j - i), ρ (Ico ((m : ℝ) * d) (((m : ℕ) + 1 : ℝ) * d)) = ρ (Ico 0 d) :=
    fun m ↦ hstep ⟨m.val, lt_of_lt_of_le m.isLt (Nat.sub_le j i |>.trans hj)⟩
  simp only [hstep', tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, h0d]
  rw [← mul_assoc, mul_comm ((j - i : ℕ) : ℝ≥0∞) c, mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private lemma crossSection_slice_Ico_grid {ρ : Measure ℝ} [IsFiniteMeasure ρ] {L : ℝ} (hL : 0 < L)
    (htrans : ∀ a b h : ℝ, 0 ≤ a → a ≤ b → 0 ≤ h → b + h ≤ L →
      ρ (Ico (a + h) (b + h)) = ρ (Ico a b)) :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ L →
      ρ (Ico a b) = ((ENNReal.ofReal L)⁻¹ * ρ (Ico 0 L)) * ENNReal.ofReal (b - a) := by
  let c : ℝ≥0∞ := (ENNReal.ofReal L)⁻¹ * ρ (Ico 0 L)
  have hc_ne_top : c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hL).ne') (measure_ne_top _ _)
  have hc_mul_L : c * ENNReal.ofReal L = ρ (Ico 0 L) := by
    dsimp [c]; rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hle : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ L → ρ (Ico a b) ≤ c * ENNReal.ofReal (b - a) := by
    intro a b ha0 hab hbL
    have htend : Tendsto (fun n : ℕ ↦ c * ENNReal.ofReal (b - a + 2 * (L / (n + 1 : ℕ))))
        atTop (𝓝 (c * ENNReal.ofReal (b - a))) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_)
        (Or.inr hc_ne_top)
      have hdiv : Tendsto (fun n : ℕ ↦ L / (n + 1 : ℕ)) atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hdiv)
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    let m := n + 1; let d : ℝ := L / m
    have hd_pos : 0 < d := div_pos hL (Nat.cast_pos.mpr (Nat.succ_pos n))
    let i := Nat.floor (a / d); let j := min m (Nat.ceil (b / d))
    have hi_le : (i : ℝ) * d ≤ a :=
      (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg ha0 hd_pos.le))
    have ha_lt : a < ((i : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one (a / d))
    have hb_div : b / d ≤ m := (div_le_iff₀ hd_pos).mpr <|
      hbL.trans_eq (mul_div_cancel₀ L (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).symm
    have hj_eq : j = Nat.ceil (b / d) := min_eq_right (Nat.ceil_le.mpr hb_div)
    have hb_le_j : b ≤ (j : ℝ) * d := hj_eq ▸ (div_le_iff₀ hd_pos).mp (Nat.le_ceil (b / d))
    have hj_lt : (j : ℝ) * d ≤ b + d := by
      rw [hj_eq]
      calc (Nat.ceil (b / d) : ℝ) * d ≤ (b / d + 1) * d :=
            mul_le_mul_of_nonneg_right
              (Nat.ceil_lt_add_one (div_nonneg (ha0.trans hab) hd_pos.le)).le hd_pos.le
      _ = b + d := by rw [add_mul, div_mul_cancel₀ b hd_pos.ne', one_mul]
    have hij : i ≤ j := by
      by_contra hlt
      have hj_lt_i : (j : ℝ) < (i : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hlt
      linarith [mul_lt_mul_of_pos_right hj_lt_i hd_pos, hi_le, hb_le_j, hab]
    have hsub_diff : ((j - i : ℕ) : ℝ) * d ≤ b - a + 2 * d := by
      rw [Nat.cast_sub hij, sub_mul]; linarith [hj_lt, ha_lt]
    calc
      ρ (Ico a b) ≤ ρ (Ico ((i : ℝ) * d) ((j : ℝ) * d)) :=
        measure_mono (Ico_subset_Ico hi_le hb_le_j)
      _ = c * ENNReal.ofReal (((j - i : ℕ) : ℝ) * d) :=
        crossSection_slice_Ico_dyadic hL htrans (Nat.succ_pos n) hij (min_le_left _ _)
      _ ≤ c * ENNReal.ofReal (b - a + 2 * d) := by gcongr
  intro a b ha0 hab hbL
  have hdisj1 : Disjoint (Ico 0 a) (Ico a b) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.not_ge h₂.1
  have hdisj2 : Disjoint (Ico 0 a ∪ Ico a b) (Ico b L) := by
    rw [Ico_union_Ico_eq_Ico ha0 hab]; exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.not_ge h₂.1
  have hunion : Ico 0 a ∪ Ico a b ∪ Ico b L = Ico 0 L := by
    rw [Ico_union_Ico_eq_Ico ha0 hab, Ico_union_Ico_eq_Ico (ha0.trans hab) hbL]
  have hsum_ρ : ρ (Ico 0 a) + ρ (Ico a b) + ρ (Ico b L) = ρ (Ico 0 L) := by
    rw [← hunion, measure_union hdisj2 measurableSet_Ico, measure_union hdisj1 measurableSet_Ico]
  have hsum_c : c * ENNReal.ofReal a + c * ENNReal.ofReal (b - a) + c * ENNReal.ofReal (L - b) =
      ρ (Ico 0 L) := by
    rw [← hc_mul_L, ← mul_add, ← mul_add, ← ENNReal.ofReal_add ha0 (sub_nonneg.mpr hab),
      ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr hbL)]; congr 2; ring
  have h1 := hle le_rfl ha0 (hab.trans hbL); simp only [sub_zero] at h1
  refine le_antisymm (hle ha0 hab hbL) ?_
  by_contra hlt
  have hsum_lt : ρ (Ico 0 a) + ρ (Ico a b) + ρ (Ico b L) <
      c * ENNReal.ofReal a + c * ENNReal.ofReal (b - a) + c * ENNReal.ofReal (L - b) :=
    ENNReal.add_lt_add_of_lt_of_le (by finiteness)
      (ENNReal.add_lt_add_of_le_of_lt (by finiteness) h1 (lt_of_not_ge hlt))
      (hle (ha0.trans hab) hbL le_rfl)
  rw [hsum_ρ, hsum_c] at hsum_lt; exact lt_irrefl _ hsum_lt

private lemma crossSection_slice_measure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {F T_set : Set X} (hT : MeasurableSet T_set) {τ : X → ℝ} (hτ : Measurable τ)
    {L : ℝ} (hL : 0 < L)
    (hin : ∀ x ∈ F, ∀ t ∈ Ico 0 L, t +ᵥ x ∈ T_set ∧ τ (t +ᵥ x) = t)
    (hout : ∀ y ∈ T_set, τ y ∈ Ico 0 L ∧ (-τ y) +ᵥ y ∈ F)
    {E : Set X} (hE : MeasurableSet E) (hEF : E ⊆ F) {A : Set ℝ} (hA : MeasurableSet A) :
    μ (T_set ∩ ((fun y ↦ (-τ y) +ᵥ y) ⁻¹' E) ∩ (τ ⁻¹' A)) =
      ((ENNReal.ofReal L)⁻¹ • (μ.restrict T_set).map (fun y ↦ (-τ y) +ᵥ y)) E *
        volume (A ∩ Ico 0 L) := by
  let π : X → X := fun y ↦ (-τ y) +ᵥ y
  have hπ : Measurable π := hτ.neg.vadd measurable_id
  let base : Set X := T_set ∩ π ⁻¹' E
  have hbase : MeasurableSet base := hT.inter (hπ hE)
  let ρ : Measure ℝ := (μ.restrict base).map τ
  have hρ_fin : IsFiniteMeasure ρ := ⟨by
    rw [Measure.map_apply hτ MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  have hρ_apply : ∀ B : Set ℝ, MeasurableSet B → ρ B = μ (base ∩ τ ⁻¹' B) := fun B hB ↦ by
    rw [Measure.map_apply hτ hB, Measure.restrict_apply (hτ hB), inter_comm]
  have hρ_compl : ρ (Ico 0 L)ᶜ = 0 := by
    have hemp : base ∩ τ ⁻¹' (Ico 0 L)ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y ⟨⟨hyT, _⟩, hyI⟩ ↦ hyI (hout y hyT).1
    rw [hρ_apply _ measurableSet_Ico.compl, hemp, measure_empty]
  have htrans : ∀ a b h : ℝ, 0 ≤ a → a ≤ b → 0 ≤ h → b + h ≤ L →
      ρ (Ico (a + h) (b + h)) = ρ (Ico a b) := fun a b h ha0 _ _ hbL ↦ by
    have hsub1 : Ico a b ⊆ Ico 0 L := Ico_subset_Ico ha0 (by linarith)
    have hsub2 : Ico (a + h) (b + h) ⊆ Ico 0 L := Ico_subset_Ico (by linarith) hbL
    rw [hρ_apply _ measurableSet_Ico, hρ_apply _ measurableSet_Ico,
      ← crossSection_iUnion_eq hin hEF hsub1, ← crossSection_iUnion_eq hin hEF hsub2]
    have himg : (h +ᵥ · : X → X) '' (⋃ t ∈ Ico a b, (t +ᵥ · : X → X) '' E) =
        ⋃ t ∈ Ico (a + h) (b + h), (t +ᵥ · : X → X) '' E := by
      ext y; simp only [mem_image, mem_iUnion]
      refine ⟨?_, fun ⟨t, ⟨hta, htb⟩, x, hxE, hxy⟩ ↦ ?_⟩
      · rintro ⟨_, ⟨t, ⟨hta, htb⟩, x, hxE, rfl⟩, rfl⟩
        exact ⟨t + h, ⟨by linarith, by linarith⟩, x, hxE, by rw [← add_vadd, add_comm t h]⟩
      · subst hxy; refine ⟨(t - h) +ᵥ x, ⟨t - h, ⟨by linarith, by linarith⟩, x, hxE, rfl⟩, ?_⟩
        rw [← add_vadd]; congr 1; ring
    rw [← himg]; exact measure_vadd_image h <| by
      rw [crossSection_iUnion_eq hin hEF hsub1]; exact hbase.inter (hτ measurableSet_Ico)
  let c : ℝ≥0∞ := (ENNReal.ofReal L)⁻¹ * ρ (Ico 0 L)
  have hc_eq : c = ((ENNReal.ofReal L)⁻¹ • (μ.restrict T_set).map π) E := by
    dsimp [c]; rw [smul_apply, smul_eq_mul, Measure.map_apply hπ hE, Measure.restrict_apply (hπ hE),
      inter_comm (π ⁻¹' E) T_set, hρ_apply _ measurableSet_Ico]
    congr 2; ext y; exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, (hout y hy.1).1⟩⟩
  have htarget : ρ = c • volume.restrict (Ico 0 L) := by
    refine Measure.ext_of_Ico_finite ρ (c • volume.restrict (Ico 0 L)) ?_ fun a b _ ↦ ?_
    · rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Ico, sub_zero,
        ← measure_inter_add_sdiff Set.univ measurableSet_Ico, univ_inter,
        ← compl_eq_univ_sdiff, hρ_compl, add_zero]
      dsimp [c]; rw [mul_comm _ (ρ (Ico 0 L)), mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top, mul_one]
    · rw [← measure_inter_add_sdiff (Ico a b) measurableSet_Ico,
        measure_mono_null (sdiff_subset_compl _ _) hρ_compl, add_zero,
        smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico, Ico_inter_Ico]
      by_cases hne : max a 0 ≤ min b L
      · rw [Real.volume_Ico,
          crossSection_slice_Ico_grid hL htrans (le_max_right a 0) hne (min_le_right b L)]
      · simp [Ico_eq_empty (not_lt.mpr (not_le.mp hne).le)]
  have := congrArg (fun m : Measure ℝ ↦ m A) htarget
  rwa [hρ_apply A hA, smul_apply, smul_eq_mul, Measure.restrict_apply hA, hc_eq] at this

private lemma crossSection_disintegration {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    {F T_set : Set X} (hF : MeasurableSet F) (hT : MeasurableSet T_set)
    {τ : X → ℝ} (hτ : Measurable τ) {L : ℝ} (hL : 0 < L)
    (hin : ∀ x ∈ F, ∀ t ∈ Ico 0 L, t +ᵥ x ∈ T_set ∧ τ (t +ᵥ x) = t)
    (hout : ∀ y ∈ T_set, τ y ∈ Ico 0 L ∧ (-τ y) +ᵥ y ∈ F) :
    let ν : Measure X := (ENNReal.ofReal L)⁻¹ • (μ.restrict T_set).map (fun y ↦ (-τ y) +ᵥ y)
    IsFiniteMeasure ν ∧ ν Fᶜ = 0 ∧
      (∀ t₁ ∈ Ico 0 L, ∀ t₂ ∈ Ico 0 L, t₁ ≠ t₂ →
        Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ ·) '' F)) ∧
      (∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 L →
        MeasurableSet (⋃ t ∈ A, (t +ᵥ · : X → X) '' F) ∧
          μ (⋃ t ∈ A, (t +ᵥ · : X → X) '' F) = ν F * volume A) ∧
      (∀ f : X → ℝ≥0∞, Measurable f →
        ∫⁻ y in T_set, f y ∂μ = ∫⁻ x in F, ∫⁻ t in Ico 0 L, f (t +ᵥ x) ∂volume ∂ν) := by
  let π : X → X := fun y ↦ (-τ y) +ᵥ y
  have hπ : Measurable π := hτ.neg.vadd measurable_id
  let ν : Measure X := (ENNReal.ofReal L)⁻¹ • (μ.restrict T_set).map π
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.map_apply hπ MeasurableSet.univ]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hL))
      ((measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _))⟩
  have hν_compl : ν Fᶜ = 0 := by
    have hemp : π ⁻¹' Fᶜ ∩ T_set = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y ⟨hyF, hyT⟩ ↦ hyF (hout y hyT).2
    rw [smul_apply, smul_eq_mul, Measure.map_apply hπ hF.compl,
      Measure.restrict_apply (hπ hF.compl), hemp, measure_empty, mul_zero]
  have hmap_prod : (μ.restrict T_set).map (fun y ↦ (π y, τ y)) =
      ν.prod (volume.restrict (Ico 0 L)) := by
    have hvol_fin : IsFiniteMeasure (volume.restrict (Ico 0 L)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]; simp⟩
    refine (Measure.prod_eq fun E A hE hA ↦ ?_).symm
    rw [Measure.map_apply (hπ.prodMk hτ) (hE.prod hA),
      Measure.restrict_apply ((hπ.prodMk hτ) (hE.prod hA))]
    have hset : (fun y ↦ (π y, τ y)) ⁻¹' (E ×ˢ A) ∩ T_set = T_set ∩ π ⁻¹' (E ∩ F) ∩ τ ⁻¹' A := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_prod]
      exact ⟨fun ⟨⟨hyE, hyA⟩, hyT⟩ ↦ ⟨⟨hyT, hyE, (hout y hyT).2⟩, hyA⟩,
        fun ⟨⟨hyT, hyE, _⟩, hyA⟩ ↦ ⟨⟨hyE, hyA⟩, hyT⟩⟩
    rw [hset, crossSection_slice_measure hT hτ hL hin hout (hE.inter hF) inter_subset_right hA,
      ← measure_inter_add_sdiff E hF, measure_mono_null (sdiff_subset_compl E F) hν_compl,
      add_zero, Measure.restrict_apply hA]
  refine ⟨hν_fin, hν_compl, crossSection_disjoint hin, fun A hA hAL ↦ ?_, fun f hf ↦ ?_⟩
  · rw [crossSection_iUnion_eq hin Subset.rfl hAL]
    exact ⟨(hT.inter (hπ hF)).inter (hτ hA), by
      rw [crossSection_slice_measure hT hτ hL hin hout hF Subset.rfl hA, inter_eq_left.mpr hAL]⟩
  · have hmeas_fun : Measurable (fun p : X × ℝ ↦ f (p.2 +ᵥ p.1)) :=
      hf.comp (measurable_snd.vadd measurable_fst)
    rw [setLIntegral_congr_fun hT (fun y _ ↦ by simp [π] :
      EqOn f (fun y ↦ (fun p : X × ℝ ↦ f (p.2 +ᵥ p.1)) (π y, τ y)) T_set)]
    change ∫⁻ y, (fun p : X × ℝ ↦ f (p.2 +ᵥ p.1)) ((fun z ↦ (π z, τ z)) y) ∂(μ.restrict T_set) = _
    rw [← lintegral_map hmeas_fun (hπ.prodMk hτ), hmap_prod,
      lintegral_prod _ hmeas_fun.aemeasurable, ← lintegral_add_compl _ hF,
      setLIntegral_measure_zero Fᶜ _ hν_compl, add_zero]

end CrossSectionDisintegration

/-! ### 2. Height Amplification, Zorn Exhaustion, and Lind's Continuous Rokhlin Tower Theorem -/

section ContinuousRokhlinTower

private lemma iterate_vadd_apply {X : Type*} [AddAction ℝ X] (c : ℝ) (n : ℕ) (x : X) :
    (c +ᵥ · : X → X)^[n] x = ((n : ℝ) * c) +ᵥ x := by
  induction n with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, ← add_vadd, Nat.cast_succ]; congr 1; ring

private lemma measurable_disjoint_iUnion_glue {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {C : ι → Set X} (hCm : ∀ i, MeasurableSet (C i)) (hC_disj : Pairwise (Disjoint on C))
    {g : ι → X → ℝ} (hgm : ∀ i, Measurable (g i)) {f : X → ℝ}
    (hf_in : ∀ (i : ι) {y : X}, y ∈ C i → f y = g i y)
    (hf_out : ∀ {y : X}, (∀ i, y ∉ C i) → f y = 0) :
    Measurable f := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : f ⁻¹' Iic c = (⋃ i, C i ∩ (g i ⁻¹' Iic c)) ∪
      ((⋃ i, C i)ᶜ ∩ if 0 ≤ c then Set.univ else ∅) := by
    ext y; by_cases hy : ∃ i, y ∈ C i
    · obtain ⟨i, hyi⟩ := hy
      have hyU : y ∈ ⋃ j, C j := mem_iUnion.mpr ⟨i, hyi⟩
      simp only [mem_preimage, hf_in i hyi, mem_union, mem_iUnion, mem_inter_iff,
        mem_compl_iff, hyU, not_true_eq_false, false_and, or_false]
      exact ⟨fun hc ↦ ⟨i, hyi, hc⟩, fun ⟨j, hyj, hc⟩ ↦ by
        have hji : j = i := by_contra fun hne ↦ Set.disjoint_left.mp (hC_disj hne) hyj hyi
        exact hji ▸ hc⟩
    · have hall : ∀ i, y ∉ C i := fun i hi ↦ hy ⟨i, hi⟩
      have hf0 : f y = 0 := hf_out hall
      by_cases hc : 0 ≤ c <;> simp [mem_preimage, hf0, hc, hall]
  rw [hset]
  exact (MeasurableSet.iUnion fun i ↦ (hCm i).inter (hgm i measurableSet_Iic)).union
    ((MeasurableSet.iUnion hCm).compl.inter (by split_ifs <;> simp))

private lemma flowFirstReturn_spec {X : Type*} [AddAction ℝ X]
    {S U : Set X} {τ : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ x ∈ S, ∀ t ∈ Ico 0 δ, t +ᵥ x ∈ U ∧ τ (t +ᵥ x) = t)
    (hout : ∀ y ∈ U, τ y ∈ Ico 0 δ ∧ (-τ y) +ᵥ y ∈ S) :
    (∀ x ∈ S, ∀ s ∈ Ioo 0 δ, s +ᵥ x ∉ S) ∧
    ∀ x ∈ S, firstReturnTime (δ +ᵥ ·) U x ≠ ⊤ →
      let r := (((firstReturnTime (δ +ᵥ ·) U x).toNat : ℝ) * δ) -
        τ ((((firstReturnTime (δ +ᵥ ·) U x).toNat : ℝ) * δ) +ᵥ x)
      δ ≤ r ∧ r +ᵥ x ∈ S ∧ ∀ u ∈ Ioo 0 r, u +ᵥ x ∉ S := by
  have hgap : ∀ x ∈ S, ∀ s ∈ Ioo 0 δ, s +ᵥ x ∉ S := fun x hx s hs hsS ↦
    hs.1.ne' <| (hin x hx s ⟨hs.1.le, hs.2⟩).2.symm.trans
      (by simpa using (hin (s +ᵥ x) hsS 0 ⟨le_rfl, hδ⟩).2)
  refine ⟨hgap, fun x hxS hkne ↦ ?_⟩
  let m := (firstReturnTime (δ +ᵥ ·) U x).toNat
  obtain ⟨hm1, hmU, hm_min⟩ := firstReturnTime_eq_nat_iff.mp (ENat.natCast_toNat hkne).symm
  rw [iterate_vadd_apply] at hmU
  intro r; dsimp only [r]
  have hτ_I := (hout _ hmU).1
  have hrS : r +ᵥ x ∈ S := by
    have h := (hout _ hmU).2
    dsimp [r, m] at h ⊢
    rw [sub_eq_add_neg, add_comm, add_vadd]
    exact h
  have hr_pos : 0 < r := by
    dsimp [r]; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp [m] at this; nlinarith [hτ_I.2]
  have hr_ge : δ ≤ r := by_contra fun hlt ↦ hgap x hxS r ⟨hr_pos, not_le.mp hlt⟩ hrS
  refine ⟨hr_ge, hrS, fun u hu huS ↦ ?_⟩
  have hu_ge : δ ≤ u := by_contra fun hlt ↦ hgap x hxS u ⟨hu.1, not_le.mp hlt⟩ huS
  let j := Nat.ceil (u / δ)
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos (hδ.trans_le hu_ge) hδ)).ne'
  have hju_ge : u ≤ (j : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (u / δ))
  have hju_lt : (j : ℝ) * δ < u + δ := by
    calc (j : ℝ) * δ < (u / δ + 1) * δ :=
          mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu.1.le hδ.le)) hδ
      _ = u + δ := by rw [add_mul, div_mul_cancel₀ u hδ.ne', one_mul]
  obtain ⟨hj_in_U, hτ_j⟩ := hin _ huS ((j : ℝ) * δ - u) ⟨by linarith, by linarith⟩
  rw [← add_vadd, sub_add_cancel] at hj_in_U hτ_j
  rcases lt_trichotomy j m with hjm | hjeq | hmj
  · exact hm_min j hj1 hjm (by rwa [iterate_vadd_apply])
  · have hu2 : u < (m : ℝ) * δ - τ (((m : ℝ) * δ) +ᵥ x) := hu.2
    rw [← hjeq, hτ_j] at hu2; linarith
  · have hmj1 : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hmj
    have hr_le : r ≤ (m : ℝ) * δ := by
      dsimp [r]; change (m : ℝ) * δ - τ (((m : ℝ) * δ) +ᵥ x) ≤ (m : ℝ) * δ; linarith [hτ_I.1]
    nlinarith [hu.2, hju_lt]

private lemma measure_tube_return_eq_top_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [AddAction ℝ X] [MeasurableConstVAdd ℝ X]
    [VAddInvariantMeasure ℝ X μ] {S U : Set X} (hU : MeasurableSet U) {τ : X → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hin : ∀ x ∈ S, ∀ t ∈ Ico 0 δ, t +ᵥ x ∈ U ∧ τ (t +ᵥ x) = t)
    (hout : ∀ y ∈ U, τ y ∈ Ico 0 δ ∧ (-τ y) +ᵥ y ∈ S) :
    μ (U ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' {x ∈ S | firstReturnTime (δ +ᵥ ·) U x = ⊤}) = 0 := by
  have hgap := (flowFirstReturn_spec hδ hin hout).1
  refine measure_mono_null (t := {y ∈ U | firstReturnTime (δ +ᵥ ·) U y = ⊤})
    (fun y ⟨hyU, hxS, hxtop⟩ ↦ ⟨hyU, firstReturnTime_eq_top_iff.mpr fun n hn1 hnU ↦ ?_⟩) ?_
  · rw [iterate_vadd_apply] at hnU
    have hy_eq : y = τ y +ᵥ ((-τ y) +ᵥ y) := by simp
    rw [hy_eq, ← add_vadd] at hnU
    let x := (-τ y) +ᵥ y
    let s := ((n : ℝ) * δ + τ y) - τ (((n : ℝ) * δ + τ y) +ᵥ x)
    have hs_pos : 0 < s := by
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      dsimp [s]; nlinarith [(hout _ hnU).1.2, (hout y hyU).1.1]
    have hsS : s +ᵥ x ∈ S := by
      have h := (hout _ hnU).2; dsimp [s, x]; rw [← add_vadd] at h; convert h using 2; ring
    have hs_ge : δ ≤ s := by_contra fun hlt ↦ hgap x hxS s ⟨hs_pos, not_le.mp hlt⟩ hsS
    let m := Nat.ceil (s / δ)
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (div_pos (hδ.trans_le hs_ge) hδ)).ne'
    have hmU : ((m : ℝ) * δ) +ᵥ x ∈ U := by
      have h1 : s ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (s / δ))
      have h2 : (m : ℝ) * δ < s + δ := by
        calc (m : ℝ) * δ < (s / δ + 1) * δ :=
              mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hs_pos.le hδ.le)) hδ
          _ = s + δ := by rw [add_mul, div_mul_cancel₀ s hδ.ne', one_mul]
      have h := (hin _ hsS ((m : ℝ) * δ - s) ⟨by linarith, by linarith⟩).1
      rwa [← add_vadd, sub_add_cancel] at h
    exact firstReturnTime_eq_top_iff.mp hxtop m hm1 (by rwa [iterate_vadd_apply])
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(measurePreserving_vadd δ μ).ae_firstReturnTime_ne_top hU.nullMeasurableSet]
      with y hy hmem using hy hmem.1 hmem.2

private lemma exists_amplified_crossSection_base {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    {S₀ U₀ : Set X} (hS₀m : MeasurableSet S₀) (hU₀m : MeasurableSet U₀) (hU₀_pos : 0 < μ U₀)
    {δ : ℝ} (hδ : 0 < δ) {τ₀ : X → ℝ} (hτ₀m : Measurable τ₀)
    (hin₀ : ∀ x ∈ S₀, ∀ t ∈ Ico 0 δ, t +ᵥ x ∈ U₀ ∧ τ₀ (t +ᵥ x) = t)
    (hout₀ : ∀ y ∈ U₀, τ₀ y ∈ Ico 0 δ ∧ (-τ₀ y) +ᵥ y ∈ S₀) (H : ℝ) :
    let ν₀ : Measure X := (ENNReal.ofReal δ)⁻¹ • (μ.restrict U₀).map (fun y ↦ (-τ₀ y) +ᵥ y)
    ∃ S₁ : Set X, MeasurableSet S₁ ∧ S₁ ⊆ S₀ ∧ 0 < ν₀ S₁ ∧
      ∀ x ∈ S₁, ∀ t ∈ Ioo 0 H, t +ᵥ x ∉ S₁ := by
  obtain ⟨hS₀_gap, hs₁_prop⟩ := flowFirstReturn_spec hδ hin₀ hout₀
  let π₀ : X → X := fun y ↦ (-τ₀ y) +ᵥ y
  have hπ₀m : Measurable π₀ := hτ₀m.neg.vadd measurable_id
  let ν₀ : Measure X := (ENNReal.ofReal δ)⁻¹ • (μ.restrict U₀).map π₀
  obtain ⟨_, hν₀_compl, _, hslice₀, _⟩ :=
    crossSection_disintegration (μ := μ) hS₀m hU₀m hτ₀m hδ hin₀ hout₀
  have hν₀_pos : 0 < ν₀ S₀ := by
    have hU₀_eq : (⋃ t ∈ Ico 0 δ, (t +ᵥ · : X → X) '' S₀) = U₀ := by
      rw [crossSection_iUnion_eq hin₀ Subset.rfl Subset.rfl]
      ext y; exact ⟨fun hy ↦ hy.1.1, fun hy ↦ ⟨⟨hy, (hout₀ y hy).2⟩, (hout₀ y hy).1⟩⟩
    have hmul : μ U₀ = ν₀ S₀ * volume (Ico 0 δ) := by
      rw [← hU₀_eq]
      exact (hslice₀ (Ico 0 δ) measurableSet_Ico Subset.rfl).2
    exact pos_iff_ne_zero.mpr fun h0 ↦ hU₀_pos.ne' (by rw [hmul, h0, zero_mul])
  let k₀ : X → ℕ∞ := firstReturnTime (δ +ᵥ ·) U₀
  have hk₀m : Measurable k₀ := measurable_firstReturnTime (measurable_const_vadd δ) hU₀m
  let decS : DecidablePred (fun x ↦ x ∈ S₀ ∧ k₀ x ≠ ⊤) := Classical.decPred _
  let s₁ : X → ℝ := fun x ↦ ((k₀ x).toNat : ℝ) * δ - τ₀ ((((k₀ x).toNat : ℝ) * δ) +ᵥ x)
  have hs₁m : Measurable s₁ := by
    have hkm : Measurable (fun x ↦ ((k₀ x).toNat : ℝ)) :=
      (measurable_of_countable (fun n : ℕ∞ ↦ (n.toNat : ℝ))).comp hk₀m
    exact (hkm.mul_const δ).sub (hτ₀m.comp ((hkm.mul_const δ).vadd measurable_id))
  let T_ret : X → X := fun x ↦ @ite _ (x ∈ S₀ ∧ k₀ x ≠ ⊤) (decS x) (s₁ x +ᵥ x) x
  have hT_ret_m : Measurable T_ret :=
    Measurable.ite (hS₀m.inter (hk₀m (measurableSet_singleton ⊤).compl))
      (hs₁m.vadd measurable_id) measurable_id
  have hret_null : ν₀ {x ∈ S₀ | k₀ x = ⊤} = 0 := by
    have h0 := measure_tube_return_eq_top_zero (μ := μ) hU₀m hδ hin₀ hout₀
    have hEm : MeasurableSet {x ∈ S₀ | k₀ x = ⊤} :=
      hS₀m.inter (hk₀m (measurableSet_singleton ⊤))
    have hmap : ((μ.restrict U₀).map π₀) {x ∈ S₀ | k₀ x = ⊤} = 0 := by
      rw [Measure.map_apply hπ₀m hEm, Measure.restrict_apply (hπ₀m hEm), inter_comm]
      exact h0
    change ((ENNReal.ofReal δ)⁻¹ • (μ.restrict U₀).map π₀) _ = 0
    rw [smul_apply, smul_eq_mul, hmap, mul_zero]
  have hAper_ret : IsAperiodic T_ret ν₀ := by
    rw [isAperiodic_iff]
    let C_set := {x : X | ∃ g : ℝ, g ≠ 0 ∧ g +ᵥ x = x}
    let P_set : ℕ → Set X := fun n ↦
      S₀ ∩ (⋂ j : ℕ, ⋂ (_ : j < n), {x | T_ret^[j] x ∈ S₀ ∧ k₀ (T_ret^[j] x) ≠ ⊤}) ∩
        {x | T_ret^[n] x = x}
    have hP_m : ∀ n, MeasurableSet (P_set n) := fun n ↦
      (hS₀m.inter <| MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        ((hT_ret_m.iterate j) hS₀m).inter
          ((hk₀m.comp (hT_ret_m.iterate j)) (measurableSet_singleton ⊤).compl)).inter
        (measurableSet_eq_fun (hT_ret_m.iterate n) measurable_id)
    have hP_sub : ∀ n ≥ 1, P_set n ⊆ S₀ ∩ C_set := fun n hn1 x ⟨⟨hxS, hall⟩, hnx⟩ ↦ by
      refine ⟨hxS, ?_⟩
      have hsum : ∀ m ≤ n, ∃ g : ℝ, (m : ℝ) * δ ≤ g ∧ T_ret^[m] x = g +ᵥ x := fun m hm ↦ by
        induction m with
        | zero => exact ⟨0, by simp, by simp⟩
        | succ j ih =>
          obtain ⟨g, hg, hj_eq⟩ := ih (Nat.le_of_succ_le hm)
          obtain ⟨hjS, hjk⟩ :=
            mem_iInter.mp (mem_iInter.mp hall j) (Nat.lt_of_succ_le hm)
          have hT_eq : T_ret (T_ret^[j] x) = s₁ (T_ret^[j] x) +ᵥ T_ret^[j] x := by
            dsimp [T_ret]; split_ifs with h; exacts [rfl, (h ⟨hjS, hjk⟩).elim]
          exact ⟨s₁ (T_ret^[j] x) + g,
            by rw [Nat.cast_succ]; linarith [(hs₁_prop _ hjS hjk).1],
            by rw [iterate_succ_apply', hT_eq, hj_eq, add_vadd]⟩
      obtain ⟨g, hg, hneq⟩ := hsum n le_rfl
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact ⟨g, (by nlinarith : 0 < g).ne', hneq.symm.trans hnx⟩
    have hP_null : ν₀ (⋃ n : ℕ, ⋃ (_ : 1 ≤ n), P_set n) = 0 :=
      measure_iUnion_null fun n ↦ measure_iUnion_null fun hn1 ↦ by
        have hP_tube : μ (U₀ ∩ π₀ ⁻¹' (P_set n)) = 0 :=
          measure_mono_null (t := C_set) (fun y ⟨_, hyP⟩ ↦ by
            obtain ⟨_, g, hg0, hgy⟩ := hP_sub n hn1 hyP
            exact ⟨g, hg0, by
              have : y = τ₀ y +ᵥ π₀ y := by simp [π₀]
              rw [this, ← add_vadd, add_comm g, add_vadd, hgy]⟩)
            (isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq.mp ‹IsAperiodicVAdd ℝ X μ›)
        have hmap : ((μ.restrict U₀).map π₀) (P_set n) = 0 := by
          rw [Measure.map_apply hπ₀m (hP_m n), Measure.restrict_apply (hπ₀m (hP_m n)), inter_comm]
          exact hP_tube
        change ((ENNReal.ofReal δ)⁻¹ • (μ.restrict U₀).map π₀) _ = 0
        rw [smul_apply, smul_eq_mul, hmap, mul_zero]
    refine measure_mono_null (fun x ⟨n, hn1, hnx⟩ ↦ ?_)
      (measure_union_null (measure_union_null hν₀_compl hret_null) hP_null)
    by_cases hxS : x ∈ S₀
    · by_cases hall : ∀ j < n, T_ret^[j] x ∈ S₀ ∧ k₀ (T_ret^[j] x) ≠ ⊤
      · exact Or.inr <| mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn1,
          ⟨⟨hxS, mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ hall j hj⟩, hnx⟩⟩⟩
      · left; right
        have hex : ∃ j, j < n ∧ ¬ (T_ret^[j] x ∈ S₀ ∧ k₀ (T_ret^[j] x) ≠ ⊤) := by
          by_contra hno; exact hall fun j hj ↦ by_contra fun hnot ↦ hno ⟨j, hj, hnot⟩
        classical
        let j₀ := Nat.find hex
        have hj₀_spec : j₀ < n ∧ ¬ (T_ret^[j₀] x ∈ S₀ ∧ k₀ (T_ret^[j₀] x) ≠ ⊤) :=
          Nat.find_spec hex
        have hj₀_min : ∀ i < j₀, T_ret^[i] x ∈ S₀ ∧ k₀ (T_ret^[i] x) ≠ ⊤ := fun i hi ↦
          by_contra fun hnot ↦ Nat.find_min hex hi ⟨hi.trans hj₀_spec.1, hnot⟩
        have hj₀S : ∀ m ≤ j₀, T_ret^[m] x ∈ S₀ := fun m hm ↦ by
          induction m with
          | zero => simpa using hxS
          | succ i _ =>
            obtain ⟨hiS, hik⟩ := hj₀_min i (Nat.lt_of_succ_le hm)
            have hT_eq : T_ret (T_ret^[i] x) = s₁ (T_ret^[i] x) +ᵥ T_ret^[i] x := by
              dsimp [T_ret]; split_ifs with h; exacts [rfl, (h ⟨hiS, hik⟩).elim]
            rw [iterate_succ_apply', hT_eq]; exact (hs₁_prop _ hiS hik).2.1
        have hj₀k : k₀ (T_ret^[j₀] x) = ⊤ :=
          by_contra fun hne ↦ hj₀_spec.2 ⟨hj₀S j₀ le_rfl, hne⟩
        have hfix : ∀ d : ℕ, T_ret^[j₀ + d] x = T_ret^[j₀] x := fun d ↦ by
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Nat.add_succ, iterate_succ_apply', ih]
            dsimp [T_ret]; split_ifs with h; exacts [(h.2 hj₀k).elim, rfl]
        obtain ⟨d, hnd⟩ := Nat.exists_eq_add_of_le hj₀_spec.1.le
        have hxeq : x = T_ret^[j₀] x := hnx.symm.trans (hnd ▸ hfix d)
        exact ⟨hxS, hxeq ▸ hj₀k⟩
    · exact Or.inl (Or.inl hxS)
  let K : ℕ := max 2 (Nat.ceil (H / δ) + 1)
  have hKH : H ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp <| (Nat.le_ceil (H / δ)).trans <|
    by exact_mod_cast (Nat.le_succ _).trans (le_max_right 2 _)
  obtain ⟨S₁, hS₁m, hS₁S₀, hν₀S₁_pos, hS₁_ret⟩ :=
    exists_measurable_subset_pos_le_firstReturnTime hT_ret_m K hS₀m hν₀_pos
  have hvisit : ∀ m : ℕ, ∀ x ∈ S₀, ∀ t : ℝ, 0 < t → t < (m : ℝ) * δ → t +ᵥ x ∈ S₀ →
      ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ T_ret^[j] x = t +ᵥ x := by
    intro m; induction m with
    | zero => intro _ _ t ht0 htm; simp at htm; linarith
    | succ m ih =>
      intro x hxS t ht0 htm htS
      have ht_ge : δ ≤ t := by_contra fun hlt ↦ hS₀_gap x hxS t ⟨ht0, not_le.mp hlt⟩ htS
      have hkne : k₀ x ≠ ⊤ := by
        let j := Nat.ceil (t / δ)
        have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (div_pos (hδ.trans_le ht_ge) hδ)).ne'
        have hjU : ((j : ℝ) * δ) +ᵥ x ∈ U₀ := by
          have h1 : t ≤ (j : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (t / δ))
          have h2 : (j : ℝ) * δ < t + δ := by
            calc (j : ℝ) * δ < (t / δ + 1) * δ :=
                  mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht0.le hδ.le)) hδ
              _ = t + δ := by rw [add_mul, div_mul_cancel₀ t hδ.ne', one_mul]
          have h := (hin₀ _ htS ((j : ℝ) * δ - t) ⟨by linarith, by linarith⟩).1
          rwa [← add_vadd, sub_add_cancel] at h
        exact firstReturnTime_ne_top_iff.mpr ⟨j, hj1, by rwa [iterate_vadd_apply]⟩
      obtain ⟨hs₁_ge, hTxS, hs₁_min⟩ := hs₁_prop x hxS hkne
      have hT_eq : T_ret x = s₁ x +ᵥ x := by
        dsimp [T_ret]; split_ifs with h; exacts [rfl, (h ⟨hxS, hkne⟩).elim]
      have hs₁_le_t : s₁ x ≤ t := by_contra fun hgt ↦ hs₁_min t ⟨ht0, not_le.mp hgt⟩ htS
      rcases eq_or_lt_of_le hs₁_le_t with hst_eq | hst_lt
      · have hm_pos : 0 < m := by_contra fun hm0 ↦ by
          rw [Nat.eq_zero_of_not_pos hm0] at htm; simp at htm; linarith
        exact ⟨1, le_rfl, Nat.succ_lt_succ hm_pos, by rw [iterate_one, hT_eq, hst_eq]⟩
      · obtain ⟨j, _, hjm, hj_eq⟩ := ih (T_ret x) (hT_eq.symm ▸ hTxS) (t - s₁ x)
          (sub_pos.mpr hst_lt) (by rw [Nat.cast_succ] at htm; linarith)
          (by rwa [hT_eq, ← add_vadd, sub_add_cancel])
        exact ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j), Nat.succ_lt_succ hjm,
          by rw [iterate_succ_apply, hj_eq, hT_eq, ← add_vadd, sub_add_cancel]⟩
  refine ⟨S₁, hS₁m, hS₁S₀, hν₀S₁_pos, fun x hxS₁ t ht htS₁ ↦ ?_⟩
  obtain ⟨j, hj1, hjK, hj_eq⟩ :=
    hvisit K x (hS₁S₀ hxS₁) t ht.1 (ht.2.trans_le hKH) (hS₁S₀ htS₁)
  exact natCast_le_firstReturnTime_iff.mp (hS₁_ret x hxS₁) j hj1 hjK (hj_eq.symm ▸ htS₁)

private lemma exists_crossSection_tube_with_height {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    (H : ℝ) (hH : 0 < H) {A : Set X} (hA : MeasurableSet A)
    (hA_inv : ∀ t : ℝ, (t +ᵥ · : X → X) ⁻¹' A = A) (hA_pos : 0 < μ A) :
    ∃ (S U : Set X) (τ : X → ℝ),
      MeasurableSet S ∧ MeasurableSet U ∧ S ⊆ A ∧ U ⊆ A ∧ 0 < μ U ∧ Measurable τ ∧
      (∀ x ∈ S, ∀ t ∈ Ico 0 H, t +ᵥ x ∈ U ∧ τ (t +ᵥ x) = t) ∧
      (∀ y ∈ U, τ y ∈ Ico 0 H ∧ (-τ y) +ᵥ y ∈ S) := by
  obtain ⟨S₀, U₀, δ, τ₀, hS₀m, hU₀m, hS₀A, _, hδ, hU₀_pos, hτ₀m, hin₀, hout₀⟩ :=
    exists_crossSection_tube_of_pos_invariant hA hA_inv hA_pos
  obtain ⟨S₁, hS₁m, hS₁S₀, hν₀S₁_pos, hS₁_gap⟩ :=
    exists_amplified_crossSection_base (μ := μ) hS₀m hU₀m hU₀_pos hδ hτ₀m hin₀ hout₀ H
  let π₀ : X → X := fun y ↦ (-τ₀ y) +ᵥ y
  have hπ₀m : Measurable π₀ := hτ₀m.neg.vadd measurable_id
  let U_sm : Set X := U₀ ∩ π₀ ⁻¹' S₁
  have hU_sm_m : MeasurableSet U_sm := hU₀m.inter (hπ₀m hS₁m)
  let M_step : ℕ := Nat.ceil (H / δ) + 1
  let piece : Fin M_step → Set X := fun m ↦
    ((-((m.val : ℝ) * δ)) +ᵥ · : X → X) ⁻¹' U_sm ∩
      {y | (m.val : ℝ) * δ + τ₀ ((-((m.val : ℝ) * δ)) +ᵥ y) < H}
  have hpiece_m : ∀ m : Fin M_step, MeasurableSet (piece m) := fun m ↦
    (measurable_const_vadd (-((m.val : ℝ) * δ)) hU_sm_m).inter <|
      ((measurable_const.add (hτ₀m.comp (measurable_const_vadd _))) measurableSet_Iio)
  let U₁ : Set X := ⋃ m : Fin M_step, piece m
  have hU₁m : MeasurableSet U₁ := MeasurableSet.iUnion hpiece_m
  have hpiece_in : ∀ x ∈ S₁, ∀ t ∈ Ico 0 H,
      let m := Nat.floor (t / δ)
      ∃ hm : m < M_step, t +ᵥ x ∈ piece ⟨m, hm⟩ ∧
        (m : ℝ) * δ + τ₀ ((-((m : ℝ) * δ)) +ᵥ (t +ᵥ x)) = t := by
    intro x hxS₁ t ht
    let m := Nat.floor (t / δ)
    have hm_le : (m : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht.1 hδ.le))
    have ht_lt_m : t < ((m : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
    have hm_lt : m < M_step := lt_of_le_of_lt (Nat.floor_le_ceil (t / δ))
      (Nat.lt_succ_of_le (Nat.ceil_mono ((div_lt_div_iff_of_pos_right hδ).mpr ht.2).le))
    have hsh : (-((m : ℝ) * δ)) +ᵥ (t +ᵥ x) = (t - (m : ℝ) * δ) +ᵥ x := by
      rw [← add_vadd]; congr 1; ring
    obtain ⟨hrU₀, hrτ⟩ := hin₀ x (hS₁S₀ hxS₁) (t - (m : ℝ) * δ) ⟨by linarith, by linarith⟩
    exact ⟨hm_lt, ⟨by rw [mem_preimage, hsh]; exact ⟨hrU₀, by
        change (-τ₀ ((t - (m : ℝ) * δ) +ᵥ x)) +ᵥ ((t - (m : ℝ) * δ) +ᵥ x) ∈ S₁
        rw [hrτ, neg_vadd_vadd]; exact hxS₁⟩,
      by rw [mem_ofPred_eq, hsh, hrτ]; linarith [ht.2]⟩, by rw [hsh, hrτ]; ring⟩
  have hpiece_unique : ∀ y, ∀ m₁ m₂ : Fin M_step, y ∈ piece m₁ → y ∈ piece m₂ → m₁ = m₂ := by
    intro y m₁ m₂ ⟨hm₁U, hm₁H⟩ ⟨hm₂U, hm₂H⟩
    let z₁ := (-((m₁.val : ℝ) * δ)) +ᵥ y; let z₂ := (-((m₂.val : ℝ) * δ)) +ᵥ y
    let x₁ := π₀ z₁; let x₂ := π₀ z₂
    let t₁ := (m₁.val : ℝ) * δ + τ₀ z₁; let t₂ := (m₂.val : ℝ) * δ + τ₀ z₂
    have ht₁I : t₁ ∈ Ico 0 H := ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      (hout₀ z₁ hm₁U.1).1.1, hm₁H⟩
    have ht₂I : t₂ ∈ Ico 0 H := ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      (hout₀ z₂ hm₂U.1).1.1, hm₂H⟩
    have hy₁ : t₁ +ᵥ x₁ = y := by dsimp [t₁, x₁, π₀, z₁]; simp [← add_vadd]
    have hy₂ : t₂ +ᵥ x₂ = y := by dsimp [t₂, x₂, π₀, z₂]; simp [← add_vadd]
    have ht_eq : t₁ = t₂ := by
      rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · exfalso
        have : (t₂ - t₁) +ᵥ x₂ = x₁ := by rw [sub_eq_neg_add, add_vadd, hy₂, ← hy₁, neg_vadd_vadd]
        exact hS₁_gap x₂ hm₂U.2 (t₂ - t₁) ⟨by linarith, by linarith [ht₁I.1, ht₂I.2]⟩
          (this.symm ▸ hm₁U.2)
      · exact heq
      · exfalso
        have : (t₁ - t₂) +ᵥ x₁ = x₂ := by rw [sub_eq_neg_add, add_vadd, hy₁, ← hy₂, neg_vadd_vadd]
        exact hS₁_gap x₁ hm₁U.2 (t₁ - t₂) ⟨by linarith, by linarith [ht₂I.1, ht₁I.2]⟩
          (this.symm ▸ hm₂U.2)
    apply Fin.ext; by_contra hne
    have hτ₁ := (hout₀ z₁ hm₁U.1).1; have hτ₂ := (hout₀ z₂ hm₂U.1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : ((m₁.val : ℝ) + 1) ≤ (m₂.val : ℝ) := by exact_mod_cast hlt
      dsimp [t₁, t₂] at ht_eq; nlinarith [hτ₁.2, hτ₂.1]
    · have hm : ((m₂.val : ℝ) + 1) ≤ (m₁.val : ℝ) := by exact_mod_cast hgt
      dsimp [t₁, t₂] at ht_eq; nlinarith [hτ₂.2, hτ₁.1]
  classical
  let τ₁ : X → ℝ := fun y ↦ Finset.univ.sum fun m : Fin M_step ↦
    (piece m).indicator (fun z ↦ (m.val : ℝ) * δ + τ₀ ((-((m.val : ℝ) * δ)) +ᵥ z)) y
  have hτ₁m : Measurable τ₁ := Finset.measurable_sum Finset.univ fun m _ ↦
    (measurable_const.add (hτ₀m.comp (measurable_const_vadd _))).indicator (hpiece_m m)
  have hτ₁_piece : ∀ m : Fin M_step, ∀ y ∈ piece m,
      τ₁ y = (m.val : ℝ) * δ + τ₀ ((-((m.val : ℝ) * δ)) +ᵥ y) := fun m y hy ↦ by
    dsimp [τ₁]; rw [Finset.sum_eq_single m (fun m' _ hm' ↦
      indicator_of_notMem (fun hy' ↦ hm' (hpiece_unique y m' m hy' hy)) _) (by simp)]
    exact indicator_of_mem hy _
  have hin₁ : ∀ x ∈ S₁, ∀ t ∈ Ico 0 H, t +ᵥ x ∈ U₁ ∧ τ₁ (t +ᵥ x) = t := fun x hx t ht ↦ by
    obtain ⟨hm_lt, hmem, hval⟩ := hpiece_in x hx t ht
    exact ⟨mem_iUnion.mpr ⟨⟨_, hm_lt⟩, hmem⟩, (hτ₁_piece ⟨_, hm_lt⟩ _ hmem).trans hval⟩
  have hout₁ : ∀ y ∈ U₁, τ₁ y ∈ Ico 0 H ∧ (-τ₁ y) +ᵥ y ∈ S₁ := by
    rintro y hyU₁; rcases mem_iUnion.mp hyU₁ with ⟨m, hym⟩
    rw [hτ₁_piece m y hym]
    refine ⟨⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le) (hout₀ _ hym.1.1).1.1, hym.2⟩, ?_⟩
    have h : (-τ₀ ((-((m.val : ℝ) * δ)) +ᵥ y)) +ᵥ ((-((m.val : ℝ) * δ)) +ᵥ y) ∈ S₁ := hym.1.2
    have heq : (-((m.val : ℝ) * δ + τ₀ ((-((m.val : ℝ) * δ)) +ᵥ y))) +ᵥ y =
        (-τ₀ ((-((m.val : ℝ) * δ)) +ᵥ y)) +ᵥ ((-((m.val : ℝ) * δ)) +ᵥ y) := by
      simp only [← add_vadd]; congr 1; ring
    exact heq ▸ h
  have hU₁A : U₁ ⊆ A := fun y hyU₁ ↦ by
    have hy_eq : τ₁ y +ᵥ ((-τ₁ y) +ᵥ y) = y := by simp
    have h := hS₀A (hS₁S₀ (hout₁ y hyU₁).2)
    rw [← hy_eq]; rwa [← hA_inv (τ₁ y), mem_preimage] at h
  have hU₁_pos : 0 < μ U₁ := by
    let η := min δ H
    have hsub : U_sm ∩ τ₀ ⁻¹' Ico 0 η ⊆ U₁ := fun y ⟨hyU_sm, hyτ⟩ ↦
      mem_iUnion.mpr ⟨⟨0, Nat.succ_pos _⟩, by simpa [piece] using hyU_sm,
        by simpa [piece] using hyτ.2.trans_le (min_le_right δ H)⟩
    have hmeas_sub := crossSection_slice_measure (μ := μ) hU₀m hτ₀m hδ hin₀ hout₀ hS₁m hS₁S₀
      (measurableSet_Ico (a := 0) (b := η))
    rw [inter_eq_left.mpr (Ico_subset_Ico le_rfl (min_le_left δ H)),
      Real.volume_Ico, sub_zero] at hmeas_sub
    exact (hmeas_sub ▸ ENNReal.mul_pos hν₀S₁_pos.ne'
      (ENNReal.ofReal_pos.mpr (lt_min hδ hH)).ne').trans_le (measure_mono hsub)
  exact ⟨S₁, U₁, τ₁, hS₁m, hU₁m, hS₁S₀.trans hS₀A, hU₁A, hU₁_pos, hτ₁m, hin₁, hout₁⟩

private lemma exists_global_crossSection_tube_with_height {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    (H : ℝ) (hH : 0 < H) :
    ∃ (S U : Set X) (τ : X → ℝ),
      MeasurableSet S ∧ MeasurableSet U ∧ Measurable τ ∧
      (∀ x ∈ S, ∀ t ∈ Ico 0 H, t +ᵥ x ∈ U ∧ τ (t +ᵥ x) = t) ∧
      (∀ y ∈ U, τ y ∈ Ico 0 H ∧ (-τ y) +ᵥ y ∈ S) ∧
      μ (Set.univ \ ⋃ k : ℤ, (((k : ℝ) * H) +ᵥ · : X → X) '' U) = 0 := by
  let flowSat : Set X → Set X := fun V ↦ ⋃ k : ℤ, (((k : ℝ) * H) +ᵥ · : X → X) '' V
  have hsat_meas : ∀ {V : Set X}, MeasurableSet V → MeasurableSet (flowSat V) := fun hV ↦
    MeasurableSet.iUnion fun k : ℤ ↦ by
      rw [vadd_image_eq_preimage]; exact measurable_const_vadd _ hV
  have hsat_sub : ∀ V : Set X, V ⊆ flowSat V := fun V y hy ↦ mem_iUnion.mpr ⟨0, y, hy, by simp⟩
  have hsat_inv_tube : ∀ {S V : Set X} {τ : X → ℝ},
      (∀ x ∈ S, ∀ t ∈ Ico 0 H, t +ᵥ x ∈ V ∧ τ (t +ᵥ x) = t) →
      (∀ y ∈ V, τ y ∈ Ico 0 H ∧ (-τ y) +ᵥ y ∈ S) →
      ∀ t : ℝ, (t +ᵥ · : X → X) ⁻¹' flowSat V = flowSat V := by
    intro S V τ hin hout t
    have hfwd : ∀ s : ℝ, ∀ z ∈ flowSat V, s +ᵥ z ∈ flowSat V := fun s z hz ↦ by
      rcases mem_iUnion.mp hz with ⟨k, y, hyV, rfl⟩
      let w := s + (k : ℝ) * H + τ y
      let k' : ℤ := Int.floor (w / H)
      have hu'I : w - (k' : ℝ) * H ∈ Ico 0 H :=
        ⟨sub_nonneg.mpr ((le_div_iff₀ hH).mp (Int.floor_le (w / H))),
          by linarith [(div_lt_iff₀ hH).mp (Int.lt_floor_add_one (w / H))]⟩
      refine mem_iUnion.mpr ⟨k', (w - (k' : ℝ) * H) +ᵥ ((-τ y) +ᵥ y),
        (hin _ (hout y hyV).2 _ hu'I).1, ?_⟩
      dsimp [w]; simp only [← add_vadd]; congr 1; ring
    ext z; exact ⟨fun hz ↦ by simpa using hfwd (-t) (t +ᵥ z) hz, fun hz ↦ hfwd t z hz⟩
  let Good : (Set X × Set X × (X → ℝ)) → Prop := fun p ↦
    MeasurableSet p.1 ∧ MeasurableSet p.2.1 ∧ 0 < μ p.2.1 ∧ Measurable p.2.2 ∧
      (∀ x ∈ p.1, ∀ t ∈ Ico 0 H, t +ᵥ x ∈ p.2.1 ∧ p.2.2 (t +ᵥ x) = t) ∧
      (∀ y ∈ p.2.1, p.2.2 y ∈ Ico 0 H ∧ (-p.2.2 y) +ᵥ y ∈ p.1)
  let Adm : Set (Set (Set X × Set X × (X → ℝ))) :=
    {ℱ | (∀ p ∈ ℱ, Good p) ∧ ℱ.Pairwise (Disjoint on fun p ↦ flowSat p.2.1)}
  obtain ⟨ℱ, hℱ_max⟩ := zorn_subset Adm fun c hc hchain ↦
    ⟨⋃₀ c, ⟨fun p ⟨ℱ, hℱc, hp⟩ ↦ (hc hℱc).1 p hp,
      fun p₁ ⟨ℱ₁, hℱ₁c, hp₁⟩ p₂ ⟨ℱ₂, hℱ₂c, hp₂⟩ hne ↦
        (hchain.total hℱ₁c hℱ₂c).elim (fun h12 ↦ (hc hℱ₂c).2 (h12 hp₁) hp₂ hne)
          (fun h21 ↦ (hc hℱ₁c).2 hp₁ (h21 hp₂) hne)⟩, fun _ ↦ subset_sUnion_of_mem⟩
  obtain ⟨hℱ_good, hℱ_disj⟩ := hℱ_max.prop
  have hℱ_cnt : Countable ℱ := by
    have hcnt : ({p : ℱ | 0 < μ (flowSat p.val.2.1)} : Set ℱ).Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun p ↦ hsat_meas
          (hℱ_good p.val p.property).2.1)
        (fun p₁ p₂ hne ↦ hℱ_disj p₁.property p₂.property (Subtype.coe_ne_coe.mpr hne))
    have huniv : ({p : ℱ | 0 < μ (flowSat p.val.2.1)} : Set ℱ) = Set.univ :=
      eq_univ_of_forall fun p ↦
        (hℱ_good p.val p.property).2.2.1.trans_le (measure_mono (hsat_sub p.val.2.1))
    rw [huniv] at hcnt
    exact countable_univ_iff.mp hcnt
  let S_all : Set X := ⋃ p : ℱ, p.val.1
  let U_all : Set X := ⋃ p : ℱ, p.val.2.1
  have hSm : MeasurableSet S_all := MeasurableSet.iUnion fun p ↦ (hℱ_good p.val p.property).1
  have hUm : MeasurableSet U_all := MeasurableSet.iUnion fun p ↦ (hℱ_good p.val p.property).2.1
  have hU_disj : Pairwise (Disjoint on fun p : ℱ ↦ p.val.2.1) := fun p₁ p₂ hne ↦
    (hℱ_disj p₁.property p₂.property (Subtype.coe_ne_coe.mpr hne)).mono (hsat_sub _) (hsat_sub _)
  classical
  let τ_all : X → ℝ := fun y ↦
    if h : ∃ p : ℱ, y ∈ p.val.2.1 then (Classical.choose h).val.2.2 y else 0
  have hτ_eq : ∀ (p : ℱ) {y : X}, y ∈ p.val.2.1 → τ_all y = p.val.2.2 y := fun p {y} hy ↦ by
    have hex : ∃ q : ℱ, y ∈ q.val.2.1 := ⟨p, hy⟩
    have hch : Classical.choose hex = p :=
      by_contra fun hne ↦ Set.disjoint_left.mp (hU_disj hne) (Classical.choose_spec hex) hy
    dsimp [τ_all]; split_ifs; rw [hch]
  have hτm : Measurable τ_all := measurable_disjoint_iUnion_glue
    (fun p : ℱ ↦ (hℱ_good p.val p.property).2.1) hU_disj (fun p ↦
        (hℱ_good p.val p.property).2.2.2.1) hτ_eq
    (fun hall ↦ by
      dsimp [τ_all]; split_ifs with h
      · exact (hall h.choose h.choose_spec).elim
      · rfl)
  have hin_all : ∀ x ∈ S_all, ∀ t ∈ Ico 0 H, t +ᵥ x ∈ U_all ∧ τ_all (t +ᵥ x) = t := by
    intro x hx t ht; rcases mem_iUnion.mp hx with ⟨p, hxp⟩
    obtain ⟨htU, htτ⟩ := (hℱ_good p.val p.property).2.2.2.2.1 x hxp t ht
    exact ⟨mem_iUnion.mpr ⟨p, htU⟩, (hτ_eq p htU).trans htτ⟩
  have hout_all : ∀ y ∈ U_all, τ_all y ∈ Ico 0 H ∧ (-τ_all y) +ᵥ y ∈ S_all := by
    intro y hy; rcases mem_iUnion.mp hy with ⟨p, hyp⟩; rw [hτ_eq p hyp]
    obtain ⟨hτI, hπS⟩ := (hℱ_good p.val p.property).2.2.2.2.2 y hyp
    exact ⟨hτI, mem_iUnion.mpr ⟨p, hπS⟩⟩
  have hsat_union : flowSat U_all = ⋃ p : ℱ, flowSat p.val.2.1 := by
    ext z; simp only [flowSat, U_all, image_iUnion, mem_iUnion]
    exact ⟨fun ⟨k, p, h⟩ ↦ ⟨p, k, h⟩, fun ⟨p, k, h⟩ ↦ ⟨k, p, h⟩⟩
  refine ⟨S_all, U_all, τ_all, hSm, hUm, hτm, hin_all, hout_all, ?_⟩
  by_contra hrem
  let A_rem : Set X := Set.univ \ flowSat U_all
  have hA_rem_m : MeasurableSet A_rem := MeasurableSet.univ.diff (hsat_meas hUm)
  have hA_rem_inv : ∀ t : ℝ, (t +ᵥ · : X → X) ⁻¹' A_rem = A_rem := fun t ↦ by
    rw [preimage_sdiff, preimage_univ, hsat_inv_tube hin_all hout_all t]
  obtain ⟨S_new, U_new, τ_new, hSnm, hUnm, _, hUnA, hUn_pos, hτnm, hinn, houtn⟩ :=
    exists_crossSection_tube_with_height H hH hA_rem_m hA_rem_inv (pos_iff_ne_zero.mpr hrem)
  have hdisj_new : Disjoint (flowSat U_all) (flowSat U_new) :=
    Set.disjoint_left.mpr fun z hzAll hzNew ↦ by
      rcases mem_iUnion.mp hzNew with ⟨k, y, hyUn, rfl⟩
      have hzA : ((k : ℝ) * H) +ᵥ y ∈ A_rem := by
        have h := hUnA hyUn; rwa [← hA_rem_inv ((k : ℝ) * H), mem_preimage] at h
      exact hzA.2 hzAll
  let p_new : Set X × Set X × (X → ℝ) := (S_new, U_new, τ_new)
  have hp_not_mem : p_new ∉ ℱ := fun hp ↦ hUn_pos.ne' <| by
    have hemp : U_new = ∅ := eq_empty_of_subset_empty fun y hy ↦ (hUnA hy).2 <| by
      rw [hsat_union]; exact mem_iUnion.mpr ⟨⟨p_new, hp⟩, hsat_sub _ hy⟩
    rw [hemp, measure_empty]
  have hins : insert p_new ℱ ∈ Adm :=
    ⟨fun q hq ↦ hq.elim (fun h ↦ h ▸ ⟨hSnm, hUnm, hUn_pos, hτnm, hinn, houtn⟩) (hℱ_good q),
      Set.pairwise_insert.mpr ⟨hℱ_disj, fun q hq _ ↦ by
        have hsub : flowSat q.2.1 ⊆ flowSat U_all := fun z hz ↦
          hsat_union ▸ mem_iUnion.mpr ⟨⟨q, hq⟩, hz⟩
        exact ⟨(hdisj_new.mono_left hsub).symm, hdisj_new.mono_left hsub⟩⟩⟩
  exact hp_not_mem (hℱ_max.eq_of_subset hins (subset_insert _ _) ▸ mem_insert _ _)

private lemma measure_compl_chopped_tower_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X]
    [VAddInvariantMeasure ℝ X μ] {L : ℝ} (hL : 0 < L) {M : ℕ} (hM1 : 1 ≤ M)
    {S U : Set X} (hSm : MeasurableSet S) (hUm : MeasurableSet U) {τ : X → ℝ} (hτm : Measurable τ)
    (hinU : ∀ x ∈ S, ∀ t ∈ Ico 0 ((M : ℝ) * L), t +ᵥ x ∈ U ∧ τ (t +ᵥ x) = t)
    (houtU : ∀ y ∈ U, τ y ∈ Ico 0 ((M : ℝ) * L) ∧ (-τ y) +ᵥ y ∈ S)
    (hsat_compl : μ (Set.univ \ ⋃ k : ℤ, (((k : ℝ) * ((M : ℝ) * L)) +ᵥ · : X → X) '' U) = 0) :
    let H : ℝ := (M : ℝ) * L
    let k_ret : X → ℕ∞ := firstReturnTime (H +ᵥ ·) U
    let r_ret : X → ℝ := fun x ↦ ((k_ret x).toNat : ℝ) * H - τ ((((k_ret x).toNat : ℝ) * H) +ᵥ x)
    let q_ret : X → ℕ := fun x ↦ Nat.floor (r_ret x / L)
    let S' : Set X := {x ∈ S | k_ret x ≠ ⊤}
    let U_L : Set X := U ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' S' ∩ τ ⁻¹' Ico 0 L
    let T_tower : Set X := ⋃ p : Σ m : ℕ, {k : ℕ // m < k},
      (((p.1 : ℝ) * L) +ᵥ · : X →
          X) '' (U_L ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' {x ∈ S' | q_ret x = p.2.val})
    (M : ℝ≥0∞) * μ (Set.univ \ T_tower) ≤ 1 := by
  intro H k_ret r_ret q_ret S' U_L T_tower
  have hH : 0 < H := mul_pos (Nat.cast_pos.mpr (by omega)) hL
  have hL_le_H : L ≤ H := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    dsimp [H]; nlinarith
  obtain ⟨hS_gap, hr_prop⟩ := flowFirstReturn_spec hH hinU houtU
  have hk_m : Measurable k_ret := measurable_firstReturnTime (measurable_const_vadd H) hUm
  have hr_m : Measurable r_ret := by
    have hkm : Measurable (fun x ↦ ((k_ret x).toNat : ℝ)) :=
      (measurable_of_countable (fun n : ℕ∞ ↦ (n.toNat : ℝ))).comp hk_m
    exact (hkm.mul_const H).sub (hτm.comp ((hkm.mul_const H).vadd measurable_id))
  have hq_m : Measurable q_ret := Nat.measurable_floor.comp (hr_m.div_const L)
  have hS'm : MeasurableSet S' := hSm.inter (hk_m (measurableSet_singleton ⊤).compl)
  have hU_L_m : MeasurableSet U_L :=
    (hUm.inter ((hτm.neg.vadd measurable_id) hS'm)).inter (hτm measurableSet_Ico)
  let Rem : Set X := ⋃ k : ℕ, (((k : ℝ) * L) +ᵥ · : X → X) ''
    (U_L ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' {x ∈ S' | q_ret x = k})
  have hRem_le : μ Rem ≤ μ U_L := by
    let slice : ℕ → Set X := fun k ↦ U_L ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' {x ∈ S' | q_ret x = k}
    have hslice_m : ∀ k, MeasurableSet (slice k) := fun k ↦
      hU_L_m.inter ((hτm.neg.vadd measurable_id) (hS'm.inter (hq_m (measurableSet_singleton k))))
    have hslice_disj : Pairwise (Disjoint on slice) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)
    calc μ Rem ≤ ∑' k : ℕ, μ ((((k : ℝ) * L) +ᵥ · : X → X) '' slice k) := measure_iUnion_le _
      _ = ∑' k : ℕ, μ (slice k) := tsum_congr fun k ↦ measure_vadd_image _ (hslice_m k)
      _ = μ (⋃ k : ℕ, slice k) := (measure_iUnion hslice_disj hslice_m).symm
      _ ≤ μ U_L := measure_mono (iUnion_subset fun _ _ hx ↦ hx.1)
  have hM_mul_U_L : (M : ℝ≥0∞) * μ U_L ≤ 1 := by
    let block : Fin M → Set X := fun j ↦ (((j.val : ℝ) * L) +ᵥ · : X → X) '' U_L
    have hblock_m : ∀ j : Fin M, MeasurableSet (block j) := fun j ↦ by
      dsimp [block]; rw [vadd_image_eq_preimage]; exact measurable_const_vadd _ hU_L_m
    have hblock_disj : Pairwise (Disjoint on block) := by
      suffices ∀ {i₁ i₂ : Fin M}, i₁.val < i₂.val → Disjoint (block i₁) (block i₂) from
        fun j₁ j₂ hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim this fun hgt ↦ (this hgt).symm
      intro i₁ i₂ hlt; refine Set.disjoint_left.mpr ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      let x₁ := (-τ y₁) +ᵥ y₁; let x₂ := (-τ y₂) +ᵥ y₂
      have hy₁_eq : τ y₁ +ᵥ x₁ = y₁ := by simp [x₁]
      have hy₂_eq : τ y₂ +ᵥ x₂ = y₂ := by simp [x₂]
      have hpos : 0 < ((i₂.val : ℝ) * L + τ y₂) - ((i₁.val : ℝ) * L + τ y₁) := by
        have hi : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast hlt
        nlinarith [hy₁.2.2, hy₂.2.1]
      have hlt_H : ((i₂.val : ℝ) * L + τ y₂) - ((i₁.val : ℝ) * L + τ y₁) < H := by
        have hi₂ : (i₂.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i₂.isLt
        dsimp [H]; nlinarith [hy₁.2.1, hy₂.2.2]
      have hx_eq : (((i₂.val : ℝ) * L + τ y₂) - ((i₁.val : ℝ) * L + τ y₁)) +ᵥ x₂ = x₁ := by
        have h : ((i₂.val : ℝ) * L + τ y₂) +ᵥ x₂ = ((i₁.val : ℝ) * L + τ y₁) +ᵥ x₁ := by
          simpa only [add_vadd, hy₁_eq, hy₂_eq] using heq
        have h2 := congrArg (((-((i₁.val : ℝ) * L + τ y₁)) +ᵥ · : X → X)) h
        simp only [← add_vadd, neg_add_cancel, zero_vadd] at h2
        convert h2 using 2; ring
      exact hS_gap x₂ hy₂.1.2.1 _ ⟨hpos, hlt_H⟩ (hx_eq ▸ hy₁.1.2.1)
    have hstep : ∀ j : Fin M, μ (block j) = μ U_L := fun j ↦
      measure_vadd_image ((j.val : ℝ) * L) hU_L_m
    calc (M : ℝ≥0∞) * μ U_L = ∑' j : Fin M, μ (block j) := by simp [hstep, tsum_fintype]
      _ = μ (⋃ j : Fin M, block j) := (measure_iUnion hblock_disj hblock_m).symm
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  let TH_inv : X ≃ᵐ X := MeasurableEquiv.vadd (-H)
  have hTH_inv_mp : MeasurePreserving TH_inv μ μ := measurePreserving_vadd (-H) μ
  have hiter_neg : ∀ n : ℕ, ∀ w : X, (TH_inv : X → X)^[n] w = ((-(n : ℝ) * H)) +ᵥ w := fun n w ↦ by
    have h := iterate_vadd_apply (-H) n w
    change ((-H) +ᵥ · : X → X)^[n] w = _
    rw [h]; congr 1; ring
  have hiter_pos : ∀ n : ℕ, ∀ w : X, (TH_inv.symm : X → X)^[n] w = ((n : ℝ) * H) +ᵥ w :=
    fun n w ↦ by
      have hfun : (TH_inv.symm : X → X) = (H +ᵥ · : X → X) := by ext z; simp [TH_inv]
      rw [hfun, iterate_vadd_apply]
  have hsat_eq : (⋃ k : ℤ, (((k : ℝ) * H) +ᵥ · : X → X) '' U) = orbitSaturation TH_inv U := by
    ext z; simp only [mem_iUnion, mem_orbitSaturation_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, y, hyU, rfl⟩
      cases k with
      | ofNat n =>
        refine Or.inl ⟨n, ?_⟩
        rw [hiter_neg n, ← add_vadd]
        convert hyU using 1; simp
      | negSucc n =>
        refine Or.inr ⟨n + 1, ?_⟩
        rw [hiter_pos (n + 1), ← add_vadd]
        convert hyU using 1; push_cast; ring_nf; simp
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
      · rw [hiter_neg n] at hn
        refine ⟨(n : ℤ), (-(n : ℝ) * H) +ᵥ z, hn, ?_⟩
        dsimp only; rw [← add_vadd]; push_cast; simp
      · rw [hiter_pos n] at hn
        refine ⟨-(n : ℤ), ((n : ℝ) * H) +ᵥ z, hn, ?_⟩
        dsimp only; rw [← add_vadd]; push_cast; simp
  have hexh_U : IsExhaustiveSet TH_inv μ U :=
    (isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hTH_inv_mp).mpr
      ⟨hUm, hsat_eq ▸ hsat_compl⟩
  have hback_sweep_compl : μ (Set.univ \ orbitSweep TH_inv U) = 0 :=
    ((isExhaustiveSet_iff_measure_compl_orbitSweep_eq_zero hTH_inv_mp).mp hexh_U).2
  let Bad_U : Set X := U ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' {x ∈ S | k_ret x = ⊤}
  have hBad_U_m : MeasurableSet Bad_U :=
    hUm.inter ((hτm.neg.vadd measurable_id) (hSm.inter (hk_m (measurableSet_singleton ⊤))))
  have hBad_U_null : μ Bad_U = 0 := measure_tube_return_eq_top_zero hUm hH hinU houtU
  let Bad_ret : Set X := ⋃ n : ℕ, (((-(n : ℝ) * H)) +ᵥ · : X → X) ⁻¹' Bad_U
  have hBad_null : μ Bad_ret = 0 := measure_iUnion_null fun n ↦ by
    rw [(measurePreserving_vadd (-(n : ℝ) * H) μ).measure_preimage hBad_U_m.nullMeasurableSet,
      hBad_U_null]
  have hgood_cov : orbitSweep TH_inv U \ Bad_ret ⊆ T_tower ∪ Rem := by
    rintro z ⟨hz_sw, hz_nbad⟩
    rcases mem_orbitSweep_iff.mp hz_sw with ⟨n₀, hn₀⟩
    suffices ∀ n : ℕ, ∀ w : X, w ∉ Bad_ret → ((-(n : ℝ) * H)) +ᵥ w ∈ U →
        ∃ x ∈ S', ∃ u ∈ Ico 0 (r_ret x), w = u +ᵥ x by
      rw [hiter_neg n₀ z] at hn₀
      obtain ⟨x, hxS', u, huI, rfl⟩ := this n₀ z hz_nbad hn₀
      let m := Nat.floor (u / L); let r := u - (m : ℝ) * L
      have hm_le : (m : ℝ) * L ≤ u := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg huI.1 hL.le))
      have hu_lt : u < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (u / L))
      have hrI : r ∈ Ico 0 L := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
      obtain ⟨hrU, hrτ⟩ := hinU x hxS'.1 r ⟨hrI.1, hrI.2.trans_le hL_le_H⟩
      have hrU_L : r +ᵥ x ∈ U_L :=
        ⟨⟨hrU, by rw [mem_preimage, hrτ, neg_vadd_vadd]; exact hxS'⟩,
          by rw [mem_preimage, hrτ]; exact hrI⟩
      have hu_eq : u +ᵥ x = ((m : ℝ) * L) +ᵥ (r +ᵥ x) := by
        dsimp [r]; rw [← add_vadd]; congr 1; ring
      by_cases hmq : m < q_ret x
      · exact Or.inl <| mem_iUnion.mpr ⟨⟨m, q_ret x, hmq⟩, r +ᵥ x,
          ⟨hrU_L, by rw [mem_preimage, hrτ, neg_vadd_vadd]; exact ⟨hxS', rfl⟩⟩, hu_eq.symm⟩
      · have hmq_eq : m = q_ret x := le_antisymm
          (Nat.floor_mono ((div_le_div_iff_of_pos_right hL).mpr huI.2.le)) (not_lt.mp hmq)
        rw [hmq_eq] at hu_eq
        exact Or.inr <| mem_iUnion.mpr ⟨q_ret x, r +ᵥ x,
          ⟨hrU_L, by rw [mem_preimage, hrτ, neg_vadd_vadd]; exact ⟨hxS', rfl⟩⟩, hu_eq.symm⟩
    intro n; induction n with
    | zero =>
      intro w hw_nbad hwU; simp only [Nat.cast_zero, neg_zero, zero_mul, zero_vadd] at hwU
      let x := (-τ w) +ᵥ w
      have hxS : x ∈ S := (houtU w hwU).2
      have hwBad : k_ret x = ⊤ → w ∈ Bad_U := fun htop ↦ ⟨hwU, hxS, htop⟩
      have hxS' : x ∈ S' := ⟨hxS, fun htop ↦ hw_nbad <| mem_iUnion.mpr ⟨0, by
        rw [mem_preimage]; simpa using hwBad htop⟩⟩
      exact ⟨x, hxS', τ w, ⟨(houtU w hwU).1.1,
        (houtU w hwU).1.2.trans_le (hr_prop x hxS'.1 hxS'.2).1⟩, by simp [x]⟩
    | succ n ih =>
      intro w hw_nbad hwU
      have hw'_nbad : (-H) +ᵥ w ∉ Bad_ret := fun hbad ↦ by
        rcases mem_iUnion.mp hbad with ⟨j, hj⟩
        refine hw_nbad (mem_iUnion.mpr ⟨j + 1, ?_⟩)
        rw [mem_preimage] at hj ⊢; convert hj using 1
        rw [← add_vadd]; congr 1; push_cast; ring
      have hw'_U : ((-(n : ℝ) * H)) +ᵥ ((-H) +ᵥ w) ∈ U := by
        convert hwU using 1; rw [← add_vadd]; congr 1; push_cast; ring
      obtain ⟨x₀, hx₀S', u₀, hu₀I, hw'_eq⟩ := ih ((-H) +ᵥ w) hw'_nbad hw'_U
      have hw_eq : w = (u₀ + H) +ᵥ x₀ := by
        simpa [← add_vadd, add_comm H u₀] using congrArg (H +ᵥ · : X → X) hw'_eq
      have hwalk : ∀ b : ℕ, ∀ x ∈ S', ∀ v : ℝ,
          (∀ j : ℕ, (((-(j : ℝ) * H)) +ᵥ (v +ᵥ x)) ∉ Bad_U) → 0 ≤ v → v < (b : ℝ) * H →
          ∃ x' ∈ S', ∃ u' ∈ Ico 0 (r_ret x'), v +ᵥ x = u' +ᵥ x' := by
        intro b; induction b with
        | zero => intro _ _ v _ hv0 hvb; simp at hvb; linarith
        | succ b ihb =>
          intro x hxS' v hv_nbad hv0 hvb
          by_cases hvr : v < r_ret x
          · exact ⟨x, hxS', v, ⟨hv0, hvr⟩, rfl⟩
          · have hvr_ge : r_ret x ≤ v := not_lt.mp hvr
            obtain ⟨hr_ge, hx₁S, _⟩ := hr_prop x hxS'.1 hxS'.2
            let x₁ := r_ret x +ᵥ x
            have hv_eq : v +ᵥ x = (v - r_ret x) +ᵥ x₁ := by
              dsimp [x₁]; rw [← add_vadd, sub_add_cancel]
            have hx₁S' : x₁ ∈ S' := ⟨hx₁S, fun htop ↦ by
              let m_f := Nat.floor ((v - r_ret x) / H)
              have hm_le : (m_f : ℝ) * H ≤ v - r_ret x :=
                (le_div_iff₀ hH).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hvr_ge) hH.le))
              have hm_lt : v - r_ret x < ((m_f : ℝ) + 1) * H :=
                (div_lt_iff₀ hH).mp (Nat.lt_floor_add_one ((v - r_ret x) / H))
              let rem_t := (v - r_ret x) - (m_f : ℝ) * H
              obtain ⟨hremU, hremτ⟩ := hinU x₁ hx₁S rem_t ⟨by dsimp [rem_t]; linarith,
                by dsimp [rem_t]; linarith⟩
              have hsh : (-(m_f : ℝ) * H) +ᵥ (v +ᵥ x) = rem_t +ᵥ x₁ := by
                rw [hv_eq, ← add_vadd]; dsimp [rem_t]; congr 1; ring
              exact hv_nbad m_f (hsh ▸ ⟨hremU,
                by rw [mem_preimage, hremτ, neg_vadd_vadd]; exact ⟨hx₁S, htop⟩⟩)⟩
            rw [hv_eq]
            exact ihb x₁ hx₁S' (v - r_ret x) (fun j ↦ by rw [← hv_eq]; exact hv_nbad j)
              (sub_nonneg.mpr hvr_ge) (by rw [Nat.cast_succ] at hvb; linarith)
      let B_steps := Nat.ceil ((u₀ + H) / H) + 1
      have hv_lt_B : u₀ + H < (B_steps : ℝ) * H := (div_lt_iff₀ hH).mp <| by
        have := Nat.le_ceil ((u₀ + H) / H); dsimp [B_steps]; push_cast; linarith
      rw [hw_eq]
      exact hwalk B_steps x₀ hx₀S' (u₀ + H)
        (fun j hj ↦ hw_nbad (mem_iUnion.mpr ⟨j, by
          rw [mem_preimage]; rwa [hw_eq]⟩))
        (by linarith [hu₀I.1]) hv_lt_B
  have hcompl_le_Rem : μ (Set.univ \ T_tower) ≤ μ U_L := by
    have hsub : Set.univ \ T_tower ⊆ (Set.univ \ orbitSweep TH_inv U) ∪ Bad_ret ∪ Rem :=
      fun z ⟨_, hz_notT⟩ ↦ by
        by_cases hz_sw : z ∈ orbitSweep TH_inv U
        · by_cases hz_bad : z ∈ Bad_ret
          · exact Or.inl (Or.inr hz_bad)
          · exact (hgood_cov ⟨hz_sw, hz_bad⟩).elim (fun hT ↦ (hz_notT hT).elim) Or.inr
        · exact Or.inl (Or.inl ⟨trivial, hz_sw⟩)
    calc μ (Set.univ \ T_tower) ≤
          μ ((Set.univ \ orbitSweep TH_inv U) ∪ Bad_ret ∪ Rem) := measure_mono hsub
      _ ≤ μ ((Set.univ \ orbitSweep TH_inv U) ∪ Bad_ret) + μ Rem := measure_union_le _ _
      _ = μ Rem := by rw [measure_union_null hback_sweep_compl hBad_null, zero_add]
      _ ≤ μ U_L := hRem_le
  exact (mul_le_mul_right hcompl_le_Rem (M : ℝ≥0∞)).trans hM_mul_U_L

/-- **Lind's Continuous Rokhlin Tower Theorem** (`Lind` 1975): for an aperiodic jointly measurable
measure-preserving `ℝ`-flow on a countably separated probability space `(X, μ)`, every height
`0 < L`, and every error tolerance `0 < ε`, there exist a measurable cross-section base `F : Set X`
and a finite transverse measure `ν : Measure X` supported on `F` such that the flow translates
`(t +ᵥ ·) '' F` (`t ∈ [0, L)`) are pairwise disjoint, cover `X` up to `< ε` in `μ`-measure, send
every measurable time slice `A ⊆ [0, L)` to a measurable set of `μ`-measure `ν F * volume A`, and
disintegrate `μ` on the tower `⋃ t ∈ [0, L), (t +ᵥ ·) '' F` as `ν × volume|_{[0, L)}`. -/
theorem exists_continuous_rokhlin_tower {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    {L : ℝ} (hL : 0 < L) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (F : Set X) (ν : Measure X),
      MeasurableSet F ∧ IsFiniteMeasure ν ∧ ν Fᶜ = 0 ∧
      (∀ t₁ ∈ Ico 0 L, ∀ t₂ ∈ Ico 0 L, t₁ ≠ t₂ →
        Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ ·) '' F)) ∧
      MeasurableSet (⋃ t ∈ Ico 0 L, (t +ᵥ · : X → X) '' F) ∧
      μ (Set.univ \ ⋃ t ∈ Ico 0 L, (t +ᵥ · : X → X) '' F) < ε ∧
      (∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 L →
        MeasurableSet (⋃ t ∈ A, (t +ᵥ · : X → X) '' F) ∧
          μ (⋃ t ∈ A, (t +ᵥ · : X → X) '' F) = ν F * volume A) ∧
      (∀ f : X → ℝ≥0∞, Measurable f →
        ∫⁻ y in (⋃ t ∈ Ico 0 L, (t +ᵥ · : X → X) '' F), f y ∂μ =
          ∫⁻ x in F, ∫⁻ t in Ico 0 L, f (t +ᵥ x) ∂volume ∂ν) := by
  obtain ⟨M, hM1, hMε⟩ : ∃ M : ℕ, 1 ≤ M ∧ (1 : ℝ≥0∞) < (M : ℝ≥0∞) * ε :=
    (eq_or_lt_of_le (le_top : ε ≤ ∞)).elim
      (fun htop ↦ ⟨1, le_rfl, by simp [htop]⟩) fun hε_lt ↦ by
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.one_ne_top hε.ne')
        exact ⟨max M 1, le_max_right M 1, (ENNReal.div_lt_iff (Or.inl hε.ne')
          (Or.inl hε_lt.ne)).mp (hM.trans_le (Nat.cast_le.mpr (le_max_left M 1)))⟩
  let H : ℝ := (M : ℝ) * L
  have hH : 0 < H := mul_pos (Nat.cast_pos.mpr (by omega)) hL
  have hL_le_H : L ≤ H := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    dsimp [H]; nlinarith
  obtain ⟨S, U, τ, hSm, hUm, hτm, hinU, houtU, hsat_compl⟩ :=
    exists_global_crossSection_tube_with_height (μ := μ) H hH
  obtain ⟨_, hr_prop⟩ := flowFirstReturn_spec hH hinU houtU
  let k_ret : X → ℕ∞ := firstReturnTime (H +ᵥ ·) U
  have hk_m : Measurable k_ret := measurable_firstReturnTime (measurable_const_vadd H) hUm
  let r_ret : X → ℝ := fun x ↦ ((k_ret x).toNat : ℝ) * H - τ ((((k_ret x).toNat : ℝ) * H) +ᵥ x)
  have hr_m : Measurable r_ret := by
    have hkm : Measurable (fun x ↦ ((k_ret x).toNat : ℝ)) :=
      (measurable_of_countable (fun n : ℕ∞ ↦ (n.toNat : ℝ))).comp hk_m
    exact (hkm.mul_const H).sub (hτm.comp ((hkm.mul_const H).vadd measurable_id))
  let q_ret : X → ℕ := fun x ↦ Nat.floor (r_ret x / L)
  have hq_m : Measurable q_ret := Nat.measurable_floor.comp (hr_m.div_const L)
  let S' : Set X := {x ∈ S | k_ret x ≠ ⊤}
  have hS'm : MeasurableSet S' := hSm.inter (hk_m (measurableSet_singleton ⊤).compl)
  let U_L : Set X := U ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' S' ∩ τ ⁻¹' Ico 0 L
  have hU_L_m : MeasurableSet U_L :=
    (hUm.inter ((hτm.neg.vadd measurable_id) hS'm)).inter (hτm measurableSet_Ico)
  let T_cell : ℕ → ℕ → Set X := fun m k ↦
    (((m : ℝ) * L) +ᵥ · : X → X) '' (U_L ∩ (fun y ↦ (-τ y) +ᵥ y) ⁻¹' {x ∈ S' | q_ret x = k})
  have hT_cell_m : ∀ m k, MeasurableSet (T_cell m k) := fun m k ↦ by
    dsimp [T_cell]; rw [vadd_image_eq_preimage]
    exact measurable_const_vadd _ <| hU_L_m.inter <|
      (hτm.neg.vadd measurable_id) (hS'm.inter (hq_m (measurableSet_singleton k)))
  have hT_cell_disj : Pairwise (Disjoint on fun p : Σ m : ℕ, {k : ℕ // m < k} ↦
      T_cell p.1 p.2.val) := by
    rintro ⟨m₁, k₁, hm₁⟩ ⟨m₂, k₂, hm₂⟩ hne
    suffices ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂),
        (⟨a₁, b₁, ha₁⟩ : Σ m : ℕ, {k : ℕ // m < k}) ≠ ⟨a₂, b₂, ha₂⟩ → a₁ ≤ a₂ →
        Disjoint (T_cell a₁ b₁) (T_cell a₂ b₂) from
      (le_total m₁ m₂).elim (this hm₁ hm₂ hne) fun hle ↦ (this hm₂ hm₁ hne.symm hle).symm
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne' hle; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y₁, ⟨hy₁U_L, hy₁q⟩, rfl⟩ ⟨y₂, ⟨hy₂U_L, hy₂q⟩, heq⟩
    let x₁ := (-τ y₁) +ᵥ y₁; let x₂ := (-τ y₂) +ᵥ y₂
    have hy₁_eq : τ y₁ +ᵥ x₁ = y₁ := by simp [x₁]
    have hy₂_eq : τ y₂ +ᵥ x₂ = y₂ := by simp [x₂]
    rcases eq_or_lt_of_le hle with rfl | ha_lt
    · have hy_eq : y₁ = y₂ := by
        simpa using (congrArg (((-((a₁ : ℝ) * L)) +ᵥ · : X → X)) heq).symm
      subst hy_eq
      have hb_eq : b₁ = b₂ := hy₁q.2.symm.trans hy₂q.2
      subst hb_eq; exact hne' rfl
    · have htime_pos : 0 < ((a₂ : ℝ) * L + τ y₂) - ((a₁ : ℝ) * L + τ y₁) := by
        have ha : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast ha_lt
        nlinarith [hy₁U_L.2.2, hy₂U_L.2.1]
      have htime_lt : ((a₂ : ℝ) * L + τ y₂) - ((a₁ : ℝ) * L + τ y₁) < r_ret x₂ := by
        have ha₂_le : (a₂ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast ha₂
        have hb₂_le : (b₂ : ℝ) * L ≤ r_ret x₂ := by
          rw [← hy₂q.2]
          exact (le_div_iff₀ hL).mp
            (Nat.floor_le (div_nonneg (hH.le.trans (hr_prop x₂ hy₂q.1.1 hy₂q.1.2).1) hL.le))
        nlinarith [hy₁U_L.2.1, hy₂U_L.2.2]
      have hx_shift : (((a₂ : ℝ) * L + τ y₂) - ((a₁ : ℝ) * L + τ y₁)) +ᵥ x₂ = x₁ := by
        have h : ((a₂ : ℝ) * L + τ y₂) +ᵥ x₂ = ((a₁ : ℝ) * L + τ y₁) +ᵥ x₁ := by
          simpa only [add_vadd, hy₁_eq, hy₂_eq] using heq
        have h2 := congrArg (((-((a₁ : ℝ) * L + τ y₁)) +ᵥ · : X → X)) h
        simp only [← add_vadd, neg_add_cancel, zero_vadd] at h2
        convert h2 using 2; ring
      exact (hr_prop x₂ hy₂q.1.1 hy₂q.1.2).2.2 _ ⟨htime_pos, htime_lt⟩ (hx_shift ▸ hy₁q.1.1)
  let F : Set X := ⋃ p : Σ m : ℕ, {k : ℕ // m < k},
    (((p.1 : ℝ) * L) +ᵥ · : X → X) '' {x ∈ S' | q_ret x = p.2.val}
  have hFm : MeasurableSet F := MeasurableSet.iUnion fun p ↦ by
    rw [vadd_image_eq_preimage]
    exact measurable_const_vadd _ (hS'm.inter (hq_m (measurableSet_singleton p.2.val)))
  let T_tower : Set X := ⋃ p : Σ m : ℕ, {k : ℕ // m < k}, T_cell p.1 p.2.val
  have hTm : MeasurableSet T_tower := MeasurableSet.iUnion fun p ↦ hT_cell_m p.1 p.2.val
  classical
  let τ_tower : X → ℝ := fun y ↦
    if h : ∃ p : Σ m : ℕ, {k : ℕ // m < k}, y ∈ T_cell p.1 p.2.val then
      τ ((-(((Classical.choose h).1 : ℝ) * L)) +ᵥ y)
    else 0
  have hτ_tower_eq : ∀ (p : Σ m : ℕ, {k : ℕ // m < k}) {y : X},
      y ∈ T_cell p.1 p.2.val → τ_tower y = τ ((-((p.1 : ℝ) * L)) +ᵥ y) := fun p {y} hy ↦ by
    have hex : ∃ q : Σ m : ℕ, {k : ℕ // m < k}, y ∈ T_cell q.1 q.2.val := ⟨p, hy⟩
    have hch : Classical.choose hex = p :=
      by_contra fun hne ↦ Set.disjoint_left.mp (hT_cell_disj hne) (Classical.choose_spec hex) hy
    dsimp [τ_tower]; split_ifs; rw [hch]
  have hτ_tower_m : Measurable τ_tower := measurable_disjoint_iUnion_glue
    (fun p : Σ m : ℕ, {k : ℕ // m < k} ↦ hT_cell_m p.1 p.2.val) hT_cell_disj
    (fun p ↦ hτm.comp (measurable_const_vadd _)) hτ_tower_eq
    (fun hall ↦ by
      dsimp [τ_tower]; split_ifs with h
      · exact (hall h.choose h.choose_spec).elim
      · rfl)
  have hin_tower : ∀ z ∈ F, ∀ t ∈ Ico 0 L, t +ᵥ z ∈ T_tower ∧ τ_tower (t +ᵥ z) = t := by
    rintro _ ⟨_, ⟨p, rfl⟩, ⟨x, ⟨hxS', hqx⟩, rfl⟩⟩ t ht
    obtain ⟨htU, htτ⟩ := hinU x hxS'.1 t ⟨ht.1, ht.2.trans_le hL_le_H⟩
    have htU_L : t +ᵥ x ∈ U_L :=
      ⟨⟨htU, by rw [mem_preimage, htτ, neg_vadd_vadd]; exact hxS'⟩,
        by rw [mem_preimage, htτ]; exact ht⟩
    have hcell : t +ᵥ (((p.1 : ℝ) * L) +ᵥ x) ∈ T_cell p.1 p.2.val :=
      ⟨t +ᵥ x, ⟨htU_L, by rw [mem_preimage, htτ, neg_vadd_vadd]; exact ⟨hxS', hqx⟩⟩, by
        change ((p.1 : ℝ) * L) +ᵥ (t +ᵥ x) = t +ᵥ (((p.1 : ℝ) * L) +ᵥ x)
        rw [← add_vadd, ← add_vadd, add_comm ((p.1 : ℝ) * L) t]⟩
    refine ⟨mem_iUnion.mpr ⟨p, hcell⟩, ?_⟩
    rw [hτ_tower_eq p hcell, ← add_vadd, ← add_vadd,
      show -((p.1 : ℝ) * L) + t + (p.1 : ℝ) * L = t by ring, htτ]
  have hout_tower : ∀ y ∈ T_tower, τ_tower y ∈ Ico 0 L ∧ (-τ_tower y) +ᵥ y ∈ F := by
    intro y hy; rcases mem_iUnion.mp hy with ⟨p, ⟨z, ⟨hzU_L, hzq⟩, rfl⟩⟩
    have hcell : ((p.1 : ℝ) * L) +ᵥ z ∈ T_cell p.1 p.2.val := ⟨z, ⟨hzU_L, hzq⟩, rfl⟩
    rw [hτ_tower_eq p hcell, neg_vadd_vadd]
    refine ⟨hzU_L.2, mem_iUnion.mpr ⟨p, (-τ z) +ᵥ z, hzq, ?_⟩⟩
    change ((p.1 : ℝ) * L) +ᵥ ((-τ z) +ᵥ z) = (-τ z) +ᵥ (((p.1 : ℝ) * L) +ᵥ z)
    rw [← add_vadd, ← add_vadd, add_comm ((p.1 : ℝ) * L) (-τ z)]
  have hT_eq_iUnion : (⋃ t ∈ Ico 0 L, (t +ᵥ · : X → X) '' F) = T_tower := by
    rw [crossSection_iUnion_eq hin_tower Subset.rfl Subset.rfl]
    ext y; exact ⟨fun hy ↦ hy.1.1, fun hy ↦ ⟨⟨hy, (hout_tower y hy).2⟩, (hout_tower y hy).1⟩⟩
  let ν : Measure X := (ENNReal.ofReal L)⁻¹ • (μ.restrict T_tower).map (fun y ↦ (-τ_tower y) +ᵥ y)
  obtain ⟨hν_fin, hν_compl, hdisj_F, hslice_F, hdisint_F⟩ :=
    crossSection_disintegration (μ := μ) hFm hTm hτ_tower_m hL hin_tower hout_tower
  have hcompl_lt_ε : μ (Set.univ \ T_tower) < ε := by
    have hmul_le := measure_compl_chopped_tower_le (μ := μ) hL hM1 hSm hUm hτm hinU houtU hsat_compl
    have hmul_lt : (M : ℝ≥0∞) * μ (Set.univ \ T_tower) < (M : ℝ≥0∞) * ε := hmul_le.trans_lt hMε
    exact lt_of_not_ge fun hge ↦ hmul_lt.not_ge (mul_le_mul_right hge (M : ℝ≥0∞))
  refine ⟨F, ν, hFm, hν_fin, hν_compl, hdisj_F, hT_eq_iUnion.symm ▸ hTm,
    hT_eq_iUnion.symm ▸ hcompl_lt_ε, hslice_F, fun f hf ↦ ?_⟩
  rw [hT_eq_iUnion]; exact hdisint_F f hf

end ContinuousRokhlinTower

end MeasureTheory
