module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import PaperLib.MeasureTheory.Function.OrliczSpace
public import PaperLib.MeasureTheory.Function.OrliczBanach
public import PaperLib.MeasureTheory.Function.OrliczMinkowski

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Orlicz Conditional Expectation, Extended Young Inverse, and Local Köthe Duality

This module extends the Orlicz-space conditional expectation theory with three constructions:

1. Strong measurability of the glued raw Orlicz conditional expectation `condExpOrliczRaw`
   (`stronglyMeasurable_condExpOrliczRaw`) and an a.e. vanishing criterion for Mathlib's
   `[0, ∞]`-valued conditional expectation `condLExp` (`ae_eq_zero_of_condLExp_eq_zero`).
2. The extended right-continuous generalized inverse `youngInvExt Φ : ℝ≥0∞ → ℝ≥0∞` of an
   extended Young function `Φ`, extending `youngInv Φ : ℝ≥0 → ℝ≥0` by its monotone limit at `∞`.
3. Local Köthe duality (`memOrlicz_indicator_of_forall_integrable_mul`): a measurable function
   whose product with every member of `L^Φ(μ)` is integrable on a finite-measure set `S` has its
   indicator `S.indicator u` in the dual Orlicz space `L^{Φ*}(μ)`.

## Main declarations

* `MeasureTheory.stronglyMeasurable_condExpOrliczRaw`,
  `MeasureTheory.ae_eq_zero_of_condLExp_eq_zero`.
* `MeasureTheory.youngInvExt`, `MeasureTheory.youngInvExt_def`,
  `MeasureTheory.youngInvExt_coe`, `MeasureTheory.youngInvExt_top`,
  `MeasureTheory.IsYoungFunction.monotone_youngInvExt`,
  `MeasureTheory.IsYoungFunction.extendYoung_youngInvExt_le`,
  `MeasureTheory.IsYoungFunction.youngInvExt_top_pos`,
  `MeasureTheory.IsYoungFunction.youngInvExt_eq_zero_iff`,
  `MeasureTheory.youngInvExt_powerYoung`,
  `MeasureTheory.youngInvExt_barrierYoung`.
* `MeasureTheory.memOrlicz_indicator_of_forall_integrable_mul`.

## Verification

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* S. Nojoumi, S. Shamsigamchi, *Ascent and descent of WCT operators on Orlicz spaces*,
  arXiv:2305.09364 (2023) (source licensed under CC BY 4.0).
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

public section

namespace MeasureTheory

/-! ### 1. Measurability of `condExpOrliczRaw` and vanishing of `condLExp` -/

section ExtendedCondExp

/-- The glued raw conditional expectation `condExpOrliczRaw μ hm g` is `m`-strongly measurable. -/
theorem stronglyMeasurable_condExpOrliczRaw {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : @Measure α m₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (g : α → E) :
    StronglyMeasurable[m] (condExpOrliczRaw μ hm g) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let S := spanningSets (μ.trim hm)
  let D := disjointed S
  let piece : ℕ → α → E := fun n ↦ (μ.restrict (S n))[g | m]
  have hS_m : ∀ n, MeasurableSet[m] (S n) := fun n ↦ measurableSet_spanningSets (μ.trim hm) n
  have hD_m : ∀ n, MeasurableSet[m] (D n) := MeasurableSet.disjointed hS_m
  have hpiece_sm : ∀ n, StronglyMeasurable[m] (piece n) := fun n ↦ stronglyMeasurable_condExp
  have heq_on : ∀ n x, x ∈ D n → condExpOrliczRaw μ hm g x = piece n x := by
    intro n x hx
    have hx_ex : ∃ k, x ∈ S k := Set.mem_iUnion.1 (iUnion_spanningSets (μ.trim hm) ▸ Set.mem_univ x)
    have hfind : Nat.find hx_ex = n := by
      refine le_antisymm (Nat.find_min' hx_ex (disjointed_subset S n hx)) ?_
      by_contra! hlt
      exact ((Set.mem_sdiff x).1 hx).2
        (Finset.le_sup (f := S) (Finset.mem_Iio.2 hlt) (Nat.find_spec hx_ex))
    rw [condExpOrliczRaw_apply]
    change (μ.restrict (S (Nat.find hx_ex)))[g | m] x = piece n x
    rw [hfind]
  have hD_union : (⋃ n, D n) = Set.univ := by
    rw [iUnion_disjointed, iUnion_spanningSets]
  have hmeas : Measurable[m] (condExpOrliczRaw μ hm g) := by
    intro s hs
    have hpre : condExpOrliczRaw μ hm g ⁻¹' s = ⋃ n, D n ∩ piece n ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hD_union ▸ Set.mem_univ x)
        exact ⟨n, hn, by rwa [← heq_on n x hn]⟩
      · rintro ⟨n, hn, hxs⟩
        rwa [heq_on n x hn]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦ (hD_m n).inter ((hpiece_sm n).measurable hs)
  have hsep : TopologicalSpace.IsSeparable (Set.range (condExpOrliczRaw μ hm g)) := by
    have hsub : Set.range (condExpOrliczRaw μ hm g) ⊆ ⋃ n, Set.range (piece n) := by
      rintro y ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hD_union ▸ Set.mem_univ x)
      exact Set.mem_iUnion.2 ⟨n, x, (heq_on n x hn).symm⟩
    exact (TopologicalSpace.isSeparable_iUnion.2 fun n ↦ (hpiece_sm n).isSeparable_range).mono hsub
  exact stronglyMeasurable_iff_measurable_separable.2 ⟨hmeas, hsep⟩

/-- Wherever the extended conditional expectation `μ⁻[g | m]` vanishes, `g` vanishes
`μ`-almost everywhere. -/
theorem ae_eq_zero_of_condLExp_eq_zero {α : Type*} {m m₀ : MeasurableSpace α}
    (μ : @Measure α m₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∀ᵐ x ∂μ, μ⁻[g | m] x = 0 → g x = 0 := by
  let A : Set α := {x | μ⁻[g | m] x = 0}
  have hA_m : MeasurableSet[m] A :=
    measurable_condLExp m μ g (measurableSet_singleton 0)
  have hzero : ∫⁻ x in A, g x ∂μ = 0 := by
    rw [← setLIntegral_condLExp hm μ g hA_m]
    calc ∫⁻ x in A, μ⁻[g | m] x ∂μ
        = ∫⁻ _ in A, (0 : ℝ≥0∞) ∂μ :=
          setLIntegral_congr_fun (hm _ hA_m) fun _ hx ↦ hx
      _ = 0 := lintegral_zero
  have hae : g =ᵐ[μ.restrict A] 0 := (lintegral_eq_zero_iff' hg.restrict).1 hzero
  exact (ae_restrict_iff' (hm _ hA_m)).1 hae

end ExtendedCondExp

/-! ### 2. Extended right-continuous Young inverse `youngInvExt` -/

section YoungInvExt

/-- Extended right-continuous generalized inverse `youngInvExt Φ : ℝ≥0∞ → ℝ≥0∞` of an extended
Young function `Φ : ℝ≥0 → ℝ≥0∞`, extending `youngInv Φ` to `∞` via its monotone supremum over
natural numbers. -/
noncomputable def youngInvExt (Φ : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y < ⊤ then (youngInv Φ y.toNNReal : ℝ≥0∞) else ⨆ N : ℕ, (youngInv Φ N : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.youngInvExt`. -/
theorem youngInvExt_def (Φ : ℝ≥0 → ℝ≥0∞) :
    youngInvExt Φ = fun y : ℝ≥0∞ ↦
      if y < ⊤ then (youngInv Φ y.toNNReal : ℝ≥0∞) else ⨆ N : ℕ, (youngInv Φ N : ℝ≥0∞) := by
  rfl

/-- Evaluation of `youngInvExt` at a finite argument `y : ℝ≥0`. -/
@[simp] theorem youngInvExt_coe (Φ : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0) :
    youngInvExt Φ (y : ℝ≥0∞) = (youngInv Φ y : ℝ≥0∞) := by
  simp [youngInvExt]

/-- Evaluation of `youngInvExt` at `⊤`. -/
@[simp] theorem youngInvExt_top (Φ : ℝ≥0 → ℝ≥0∞) :
    youngInvExt Φ ⊤ = ⨆ N : ℕ, (youngInv Φ N : ℝ≥0∞) := by
  simp [youngInvExt]

/-- `youngInvExt Φ` is monotone increasing on `ℝ≥0∞`. -/
theorem IsYoungFunction.monotone_youngInvExt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    Monotone (youngInvExt Φ) := by
  intro y₁ y₂ hy
  cases y₁ with
  | top =>
    have hy₂ : y₂ = ⊤ := top_le_iff.1 hy
    subst hy₂; exact le_rfl
  | coe r₁ =>
    cases y₂ with
    | top =>
      rw [youngInvExt_coe, youngInvExt_top]
      obtain ⟨N, hN⟩ := exists_nat_ge r₁
      calc (youngInv Φ r₁ : ℝ≥0∞)
          ≤ (youngInv Φ N : ℝ≥0∞) := ENNReal.coe_le_coe.2 (hΦ.monotone_youngInv hN)
        _ ≤ ⨆ k : ℕ, (youngInv Φ k : ℝ≥0∞) := le_iSup (fun k : ℕ ↦ (youngInv Φ k : ℝ≥0∞)) N
    | coe r₂ =>
      rw [youngInvExt_coe, youngInvExt_coe]
      exact ENNReal.coe_le_coe.2 (hΦ.monotone_youngInv (ENNReal.coe_le_coe.1 hy))

/-- Extended left-inverse inequality: `extendYoung Φ (youngInvExt Φ y) ≤ y` for all `y : ℝ≥0∞`. -/
theorem IsYoungFunction.extendYoung_youngInvExt_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (y : ℝ≥0∞) : extendYoung Φ (youngInvExt Φ y) ≤ y := by
  cases y with
  | top => exact le_top
  | coe r =>
    rw [youngInvExt_coe, extendYoung_coe]
    exact hΦ.apply_youngInv_le r

/-- For any extended Young function `Φ`, `youngInvExt Φ ⊤` is strictly positive. -/
theorem IsYoungFunction.youngInvExt_top_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    0 < youngInvExt Φ ⊤ := by
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
  obtain ⟨N, hN⟩ := exists_nat_ge (Φ x₁).toNNReal
  have hx₁_le : x₁ ≤ youngInv Φ N :=
    (hΦ.le_youngInv_apply hx₁_lt).trans (hΦ.monotone_youngInv hN)
  rw [youngInvExt_top]
  calc (0 : ℝ≥0∞) < (x₁ : ℝ≥0∞) := ENNReal.coe_pos.2 hx₁_pos
    _ ≤ (youngInv Φ N : ℝ≥0∞) := ENNReal.coe_le_coe.2 hx₁_le
    _ ≤ ⨆ k : ℕ, (youngInv Φ k : ℝ≥0∞) := le_iSup (fun k : ℕ ↦ (youngInv Φ k : ℝ≥0∞)) N

/-- `youngInvExt Φ y = 0` if and only if `y = 0` and `Φ` vanishes only at `0`. -/
theorem IsYoungFunction.youngInvExt_eq_zero_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (y : ℝ≥0∞) :
    youngInvExt Φ y = 0 ↔ y = 0 ∧ ∀ x : ℝ≥0, 0 < x → 0 < Φ x := by
  constructor
  · intro h0
    cases y with
    | top => exact absurd h0 hΦ.youngInvExt_top_pos.ne'
    | coe r =>
      rw [youngInvExt_coe, ENNReal.coe_eq_zero] at h0
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := pos_iff_ne_zero.2 hr_ne
        obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
        let θ : ℝ≥0 := if Φ x₁ = 0 then 1 else min 1 (r / (Φ x₁).toNNReal)
        have hθ_pos : 0 < θ := by
          dsimp [θ]
          split_ifs with hΦx
          · exact zero_lt_one
          · have hpos : 0 < (Φ x₁).toNNReal :=
              ENNReal.toNNReal_pos hΦx hx₁_lt.ne
            exact lt_min zero_lt_one (div_pos hr_pos hpos)
        have hθ_le : θ ≤ 1 := by
          dsimp [θ]
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        have hΦθ : Φ (θ * x₁) ≤ (r : ℝ≥0∞) := by
          calc Φ (θ * x₁) ≤ (θ : ℝ≥0∞) * Φ x₁ := hΦ.map_mul_le hθ_le x₁
            _ ≤ (r : ℝ≥0∞) := by
              dsimp [θ]
              split_ifs with hΦx
              · simp [hΦx]
              · have hpos : (Φ x₁).toNNReal ≠ 0 :=
                  (ENNReal.toNNReal_pos hΦx hx₁_lt.ne).ne'
                rw [← ENNReal.coe_toNNReal hx₁_lt.ne, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
                calc min 1 (r / (Φ x₁).toNNReal) * (Φ x₁).toNNReal
                    ≤ (r / (Φ x₁).toNNReal) * (Φ x₁).toNNReal :=
                      mul_le_mul_left (min_le_right _ _) _
                  _ = r := div_mul_cancel₀ r hpos
        have hle_inv : θ * x₁ ≤ youngInv Φ r := by
          have hlt : Φ (θ * x₁) < ∞ := hΦθ.trans_lt ENNReal.coe_lt_top
          calc θ * x₁ ≤ youngInv Φ (Φ (θ * x₁)).toNNReal := hΦ.le_youngInv_apply hlt
            _ ≤ youngInv Φ r := hΦ.monotone_youngInv
                ((ENNReal.toNNReal_le_toNNReal hlt.ne ENNReal.coe_ne_top).2
                  (by simpa using hΦθ))
        rw [h0] at hle_inv
        exact (mul_pos hθ_pos hx₁_pos).not_ge hle_inv
      subst hr0
      exact ⟨rfl, hΦ.youngInv_zero_eq_zero_iff.1 h0⟩
  · rintro ⟨rfl, hpos⟩
    change youngInvExt Φ ((0 : ℝ≥0) : ℝ≥0∞) = 0
    rw [youngInvExt_coe, ENNReal.coe_eq_zero]
    exact hΦ.youngInv_zero_eq_zero_iff.2 hpos

/-- Exact extended inverse of `powerYoung p` (`0 < p`):
`youngInvExt (powerYoung p) y = y ^ (1 / p)`. -/
theorem youngInvExt_powerYoung {p : ℝ} (hp : 0 < p) (y : ℝ≥0∞) :
    youngInvExt (powerYoung p) y = y ^ (1 / p) := by
  cases y with
  | coe r =>
    rw [youngInvExt_coe, youngInv_powerYoung hp,
      ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hp.le)]
  | top =>
    rw [youngInvExt_top, ENNReal.top_rpow_of_pos (one_div_pos.2 hp)]
    by_contra hne
    set L := ⨆ k : ℕ, (youngInv (powerYoung p) k : ℝ≥0∞)
    lift L to ℝ≥0 using hne with M hM
    obtain ⟨N, hN⟩ := exists_nat_ge ((M + 1) ^ p)
    have hle : M + 1 ≤ (N : ℝ≥0) ^ (1 / p) := by
      calc M + 1 = ((M + 1) ^ p) ^ (1 / p) := by
            rw [← NNReal.rpow_mul, mul_one_div_cancel hp.ne', NNReal.rpow_one]
        _ ≤ (N : ℝ≥0) ^ (1 / p) := NNReal.rpow_le_rpow hN (one_div_nonneg.2 hp.le)
    have hM1 : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      calc ((M + 1 : ℝ≥0) : ℝ≥0∞)
          ≤ (((N : ℝ≥0) ^ (1 / p) : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hle
        _ = (youngInv (powerYoung p) N : ℝ≥0∞) := by rw [youngInv_powerYoung hp]
        _ ≤ L := le_iSup (fun k : ℕ ↦ (youngInv (powerYoung p) k : ℝ≥0∞)) N
        _ = (M : ℝ≥0∞) := hM.symm
    exact (lt_add_one M).not_ge (ENNReal.coe_le_coe.1 hM1)

/-- Exact extended inverse of `barrierYoung`: `youngInvExt barrierYoung y = 1`. -/
theorem youngInvExt_barrierYoung (y : ℝ≥0∞) :
    youngInvExt barrierYoung y = 1 := by
  cases y with
  | coe r => rw [youngInvExt_coe, youngInv_barrierYoung, ENNReal.coe_one]
  | top =>
    rw [youngInvExt_top]
    have hcongr : (fun N : ℕ ↦ (youngInv barrierYoung N : ℝ≥0∞)) = fun _ ↦ 1 := by
      ext N; rw [youngInv_barrierYoung, ENNReal.coe_one]
    rw [hcongr, ciSup_const]

end YoungInvExt

/-! ### 3. Local Köthe duality via Banach–Steinhaus -/

section LocalKotheDuality

private lemma youngComplement_eq_iSup_rat {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (s : ℝ≥0) :
    youngComplement Φ s =
      ⨆ q : {r : ℚ // 0 ≤ r ∧ Φ (Real.toNNReal (r : ℝ)) < ∞},
        ((Real.toNNReal (q.val : ℝ) : ℝ≥0∞) * (s : ℝ≥0∞) - Φ (Real.toNNReal (q.val : ℝ))) := by
  refine le_antisymm ?_ (iSup_le fun q ↦ by
    rw [youngComplement_apply]
    exact le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ t) (Real.toNNReal (q.val : ℝ)))
  rw [youngComplement_apply]
  refine iSup_le fun t ↦ ?_
  by_cases hΦt : Φ t = ∞
  · rw [hΦt, tsub_eq_zero_of_le le_top]; exact zero_le
  by_cases ht0 : t = 0
  · subst ht0; simp [hΦ.map_zero]
  have hΦt_lt : Φ t < ∞ := lt_top_iff_ne_top.2 hΦt
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
  have hpick : ∀ n : ℕ, ∃ q : ℚ,
      (t : ℝ) * (1 - 1 / ((n : ℝ) + 2)) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) := fun n ↦ by
    have hlt : (t : ℝ) * (1 - 1 / ((n : ℝ) + 2)) < (t : ℝ) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by linarith
      have htR : (0 : ℝ) < (t : ℝ) := ht_pos
      nlinarith
    exact exists_rat_btwn hlt
  choose q hq_lo hq_hi using hpick
  have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by
    have h1 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have h0 : (0 : ℝ) ≤ (t : ℝ) * (1 - 1 / ((n : ℝ) + 2)) := mul_nonneg t.val_nonneg h1
    exact_mod_cast (h0.trans_lt (hq_lo n)).le
  have hq_le_t : ∀ n, Real.toNNReal (q n : ℝ) ≤ t := fun n ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.2 (hq_nonneg n))]
    exact (hq_hi n).le
  have hq_Φ_lt : ∀ n, Φ (Real.toNNReal (q n : ℝ)) < ∞ := fun n ↦
    (hΦ.monotone (hq_le_t n)).trans_lt hΦt_lt
  have hq_tend_real : Tendsto (fun n ↦ (Real.toNNReal (q n : ℝ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n ↦ (Real.toNNReal (q n : ℝ) : ℝ))
      (g := fun n ↦ (t : ℝ) * (1 - 1 / ((n : ℝ) + 2)))
      (h := fun _ ↦ (t : ℝ)) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
      have h1 : Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop
          (𝓝 ((t : ℝ) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
      simpa using h1
    · dsimp only; rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 (hq_nonneg n))]; exact (hq_lo n).le
    · dsimp only; rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 (hq_nonneg n))]; exact (hq_hi n).le
  have hq_tend : Tendsto (fun n ↦ Real.toNNReal (q n : ℝ)) atTop (𝓝 t) :=
    (NNReal.tendsto_coe).1 hq_tend_real
  have hq_tend_within : Tendsto (fun n ↦ Real.toNNReal (q n : ℝ)) atTop (𝓝[≤] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
      (Eventually.of_forall hq_le_t)
  have hΦ_tend : Tendsto (fun n ↦ Φ (Real.toNNReal (q n : ℝ))) atTop (𝓝 (Φ t)) :=
    (hΦ.continuousWithinAt_Iic t).tendsto.comp hq_tend_within
  have hmul_tend : Tendsto (fun n ↦ (Real.toNNReal (q n : ℝ) : ℝ≥0∞) * (s : ℝ≥0∞)) atTop
      (𝓝 ((t : ℝ≥0∞) * (s : ℝ≥0∞))) :=
    ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.tendsto t |>.comp hq_tend)
      (Or.inr ENNReal.coe_ne_top)
  have hsub_tend : Tendsto
      (fun n ↦ (Real.toNNReal (q n : ℝ) : ℝ≥0∞) * (s : ℝ≥0∞) - Φ (Real.toNNReal (q n : ℝ)))
      atTop (𝓝 ((t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ t)) :=
    ENNReal.Tendsto.sub hmul_tend hΦ_tend (Or.inr hΦt)
  refine le_of_tendsto hsub_tend (Eventually.of_forall fun n ↦ ?_)
  exact le_iSup
    (fun r : {r : ℚ // 0 ≤ r ∧ Φ (Real.toNNReal (r : ℝ)) < ∞} ↦
      ((Real.toNNReal (r.val : ℝ) : ℝ≥0∞) * (s : ℝ≥0∞) - Φ (Real.toNNReal (r.val : ℝ))))
    ⟨q n, hq_nonneg n, hq_Φ_lt n⟩

private noncomputable def kothePickMax {α : Type*} (Φ : ℝ≥0 → ℝ≥0∞) (q : ℕ → ℝ≥0) (s : α → ℝ≥0) :
    ℕ → α → ℝ≥0
  | 0, _ => 0
  | N + 1, y =>
    let prev := kothePickMax Φ q s N y
    if ((prev : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ prev) < ((q N : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q N)) then
      q N
    else
      prev

private lemma measurable_kothePickMax {α : Type*} {m₀ : MeasurableSpace α}
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (q : ℕ → ℝ≥0) {s : α → ℝ≥0}
    (hs : Measurable[m₀] s) : ∀ N, Measurable[m₀] (kothePickMax Φ q s N)
  | 0 => measurable_const
  | N + 1 => by
    have ih := measurable_kothePickMax hΦ q hs N
    have hL : Measurable[m₀] fun y ↦
        ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (kothePickMax Φ q s N y)) :=
      ((ENNReal.continuous_coe.measurable.comp ih).mul
        (ENNReal.continuous_coe.measurable.comp hs)).sub
        (hΦ.measurable.comp ih)
    have hR : Measurable[m₀] fun y ↦ ((q N : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q N)) :=
      (measurable_const.mul (ENNReal.continuous_coe.measurable.comp hs)).sub measurable_const
    exact Measurable.ite (measurableSet_lt hL hR) measurable_const ih

private lemma kothePickMax_phi_le {α : Type*} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (q : ℕ → ℝ≥0) (s : α → ℝ≥0) :
    ∀ N y, Φ (kothePickMax Φ q s N y) ≤ (kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)
  | 0, _ => by simp [kothePickMax, hΦ.map_zero]
  | N + 1, y => by
    dsimp [kothePickMax]
    split_ifs with hlt
    · have hpos : (0 : ℝ≥0∞) < (q N : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q N) :=
        lt_of_le_of_lt zero_le hlt
      exact (tsub_pos_iff_lt.1 hpos).le
    · exact kothePickMax_phi_le hΦ q s N y

private lemma iSup_fin_succ {α : Type*} [CompleteLattice α] {N : ℕ} (f : ℕ → α) :
    (⨆ j : Fin (N + 1), f j) = (⨆ j : Fin N, f j) ⊔ f N := by
  refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le ?_ ?_)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact le_sup_right
    · exact (le_iSup (fun k : Fin N ↦ f k) i).trans le_sup_left
  · exact iSup_le fun i ↦ le_iSup (fun k : Fin (N + 1) ↦ f k) i.castSucc
  · exact le_iSup (fun k : Fin (N + 1) ↦ f k) (Fin.last N)

private lemma kothePickMax_val_eq {α : Type*} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (q : ℕ → ℝ≥0) (s : α → ℝ≥0) :
    ∀ N y,
      ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (kothePickMax Φ q s N y)) =
        ⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j))
  | 0, _ => by simp [kothePickMax, hΦ.map_zero]
  | N + 1, y => by
    have ih := kothePickMax_val_eq hΦ q s N y
    rw [iSup_fin_succ (fun n ↦ (q n : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q n)), ← ih]
    dsimp [kothePickMax]
    split_ifs with hlt
    · exact (sup_eq_right.2 hlt.le).symm
    · exact (sup_eq_left.2 (not_lt.1 hlt)).symm

private lemma kothePickMax_phi_le_sum {α : Type*} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (q : ℕ → ℝ≥0) (s : α → ℝ≥0) :
    ∀ N y, Φ (kothePickMax Φ q s N y) ≤ ∑ j ∈ Finset.range N, Φ (q j)
  | 0, _ => by simp [kothePickMax, hΦ.map_zero]
  | N + 1, y => by
    dsimp [kothePickMax]
    rw [Finset.sum_range_succ]
    split_ifs
    · exact le_add_self
    · exact (kothePickMax_phi_le_sum hΦ q s N y).trans le_self_add

private lemma lintegral_mul_le_of_forall_integrable_real {α : Type*}
    {m₀ : MeasurableSpace α} {μ : @Measure α m₀} {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {S : Set α} (hS : MeasurableSet[m₀] S) (hμS : μ S < ∞)
    {w : α → ℝ} (hw : Measurable[m₀] w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hint : ∀ g : α → ℝ, MemOrlicz Φ g μ → Integrable (fun y ↦ w y * g y) (μ.restrict S)) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ g : α → ℝ, MemOrlicz Φ g μ → (∀ y, 0 ≤ g y) →
      ∫⁻ y in S, ENNReal.ofReal (w y) * ENNReal.ofReal (g y) ∂μ ≤
        (M : ℝ≥0∞) * eLuxemburgNorm Φ g μ := by
  let oneS : OrliczLp ℝ (youngComplement Φ) hΦ.youngComplement μ :=
    OrliczLp.indicatorConst S hS hμS (1 : ℝ)
  have hS_int_bound : ∀ f : OrliczLp ℝ Φ hΦ μ,
      ∫⁻ y in S, ‖f y‖ₑ ∂μ ≤ 2 * eLuxemburgNorm Φ f μ * ‖oneS‖ₑ := fun f ↦ by
    have h1 : ∫⁻ y in S, ‖f y‖ₑ ∂μ =
        ∫⁻ y, ‖f y‖ₑ * ‖S.indicator (fun _ : α ↦ (1 : ℝ)) y‖ₑ ∂μ := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ S <;> simp [hy]
    rw [h1]
    have h2 := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ (OrliczLp.aestronglyMeasurable f)
      ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hS)
    have h3 : eLuxemburgNorm (youngComplement Φ) (S.indicator fun _ : α ↦ (1 : ℝ)) μ = ‖oneS‖ₑ := by
      rw [OrliczLp.enorm_def]
      exact eLuxemburgNorm_congr_ae (OrliczLp.coeFn_indicatorConst S hS hμS (1 : ℝ)).symm
    rwa [h3] at h2
  let wN : ℕ → α → ℝ := fun N ↦ (S ∩ {y | w y ≤ N}).indicator w
  have hwN_meas : ∀ N, Measurable[m₀] (wN N) := fun N ↦
    hw.indicator (hS.inter (hw measurableSet_Iic))
  have hwN_bound : ∀ N y, ‖wN N y‖ ≤ (N : ℝ) := fun N y ↦ by
    dsimp [wN]
    by_cases hy : y ∈ S ∩ {y | w y ≤ N}
    · rw [Set.indicator_of_mem hy, abs_of_nonneg (hw_nonneg y)]
      exact hy.2
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact Nat.cast_nonneg N
  have hwN_le_w : ∀ N y, ‖wN N y‖ ≤ w y := fun N y ↦ by
    dsimp [wN]
    by_cases hy : y ∈ S ∩ {y | w y ≤ N}
    · rw [Set.indicator_of_mem hy, abs_of_nonneg (hw_nonneg y)]
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact hw_nonneg y
  have hfin_S : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hμS.ne
  have hf_int_S : ∀ f : OrliczLp ℝ Φ hΦ μ, Integrable (⇑f) (μ.restrict S) := fun f ↦ by
    have hmem : MemOrlicz Φ (⇑f) (μ.restrict S) := by
      refine memOrlicz_iff.2 ⟨(OrliczLp.aestronglyMeasurable f).restrict, ?_⟩
      have hle : eLuxemburgNorm Φ (⇑f) (μ.restrict S) ≤ eLuxemburgNorm Φ (⇑f) μ := by
        rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
        refine le_iInf₂ fun c hc ↦ le_iInf fun hbound ↦ ?_
        exact iInf₂_le_of_le c hc (iInf_le _ ((setLIntegral_le_lintegral S _).trans hbound))
      exact hle.trans_lt (OrliczLp.eLuxemburgNorm_lt_top f)
    exact hmem.integrable_of_isFiniteMeasure hΦ
  have hmul_int : ∀ (N : ℕ) (f : OrliczLp ℝ Φ hΦ μ),
      Integrable (fun y ↦ wN N y * f y) (μ.restrict S) := fun N f ↦ by
    have haes : AEStronglyMeasurable (fun y ↦ wN N y * f y) (μ.restrict S) :=
      ((hwN_meas N).aestronglyMeasurable.restrict).mul (OrliczLp.aestronglyMeasurable f).restrict
    refine ((hf_int_S f).norm.const_mul (N : ℝ)).mono' haes (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hwN_bound N y) (norm_nonneg _)
  let L : ℕ → OrliczLp ℝ Φ hΦ μ →L[ℝ] ℝ := fun N ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ y in S, wN N y * f y ∂μ
        map_add' := fun f g ↦ by
          have hcongr : (fun y ↦ wN N y * (f + g) y) =ᵐ[μ.restrict S]
              fun y ↦ wN N y * f y + wN N y * g y :=
            (ae_restrict_of_ae (OrliczLp.coeFn_add f g)).mono fun y hy ↦ by
              dsimp only
              rw [hy, Pi.add_apply, mul_add]
          rw [integral_congr_ae hcongr, integral_add (hmul_int N f) (hmul_int N g)]
        map_smul' := fun c f ↦ by
          have hcongr : (fun y ↦ wN N y * (c • f) y) =ᵐ[μ.restrict S]
              fun y ↦ c * (wN N y * f y) :=
            (ae_restrict_of_ae (OrliczLp.coeFn_smul c f)).mono fun y hy ↦ by
              simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢
              rw [hy]; ring
          rw [integral_congr_ae hcongr, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      ((N : ℝ) * (2 * ‖oneS‖)) fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : ‖∫ y in S, wN N y * f y ∂μ‖ ≤ ∫ y in S, (N : ℝ) * ‖f y‖ ∂μ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hf_int_S f).norm.const_mul (N : ℝ)) (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hwN_bound N y) (norm_nonneg _)
        have h2 : ∫ y in S, ‖f y‖ ∂μ ≤ 2 * ‖oneS‖ * ‖f‖ := by
          have hlt_rhs : 2 * eLuxemburgNorm Φ f μ * ‖oneS‖ₑ ≠ ∞ :=
            ENNReal.mul_ne_top
              (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (OrliczLp.eLuxemburgNorm_ne_top f))
              (by rw [OrliczLp.enorm_def]; exact OrliczLp.eLuxemburgNorm_ne_top oneS)
          have htoReal := ENNReal.toReal_mono hlt_rhs (hS_int_bound f)
          rw [← integral_norm_eq_lintegral_eNorm
            (OrliczLp.aestronglyMeasurable f).restrict] at htoReal
          simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, OrliczLp.enorm_def] at htoReal
          rw [← OrliczLp.norm_def f, ← OrliczLp.norm_def oneS] at htoReal
          linarith
        calc ‖∫ y in S, wN N y * f y ∂μ‖ ≤ ∫ y in S, (N : ℝ) * ‖f y‖ ∂μ := h1
          _ = (N : ℝ) * ∫ y in S, ‖f y‖ ∂μ := integral_const_mul _ _
          _ ≤ (N : ℝ) * (2 * ‖oneS‖ * ‖f‖) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
          _ = (N : ℝ) * (2 * ‖oneS‖) * ‖f‖ := by ring
  have hpt : ∀ f : OrliczLp ℝ Φ hΦ μ, ∃ C : ℝ, ∀ N : ℕ, ‖L N f‖ ≤ C := fun f ↦ by
    have hf_w : Integrable (fun y ↦ w y * f y) (μ.restrict S) := hint f (OrliczLp.memOrlicz f)
    refine ⟨∫ y in S, w y * ‖f y‖ ∂μ, fun N ↦ ?_⟩
    have hf_wnorm : Integrable (fun y ↦ w y * ‖f y‖) (μ.restrict S) := by
      refine hf_w.norm.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (hw_nonneg y)]
    change ‖∫ y in S, wN N y * f y ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hf_wnorm (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hwN_le_w N y) (norm_nonneg _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  let M : ℝ≥0 := ⟨max C 1, le_trans zero_le_one (le_max_right C 1)⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hLN_le : ∀ N, ‖L N‖ ≤ (M : ℝ) := fun N ↦ (hC N).trans (le_max_left C 1)
  refine ⟨M, hM_pos, fun g hg hg_nonneg ↦ ?_⟩
  let gLp : OrliczLp ℝ Φ hΦ μ := hg.toOrliczLp hΦ g
  have hstep : ∀ N : ℕ,
      ∫⁻ y in S, ENNReal.ofReal (wN N y * g y) ∂μ ≤ (M : ℝ≥0∞) * eLuxemburgNorm Φ g μ := fun N ↦ by
    have hcongr : (fun y ↦ wN N y * gLp y) =ᵐ[μ.restrict S] fun y ↦ wN N y * g y :=
      (ae_restrict_of_ae (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ) hg)).mono fun y hy ↦ by
        dsimp only [gLp]
        rw [hy]
    have hg_int : Integrable (fun y ↦ wN N y * g y) (μ.restrict S) :=
      (hmul_int N gLp).congr hcongr
    have hnonneg : ∀ y, 0 ≤ wN N y * g y := fun y ↦ by
      refine mul_nonneg ?_ (hg_nonneg y)
      dsimp [wN]
      by_cases hy : y ∈ S ∩ {y | w y ≤ N}
      · rw [Set.indicator_of_mem hy]; exact hw_nonneg y
      · rw [Set.indicator_of_notMem hy]
    have hint_le : ∫ y in S, wN N y * g y ∂μ ≤ (M : ℝ) * (eLuxemburgNorm Φ g μ).toReal := by
      calc ∫ y in S, wN N y * g y ∂μ
          = ∫ y in S, wN N y * gLp y ∂μ := (integral_congr_ae hcongr).symm
        _ = L N gLp := rfl
        _ ≤ ‖L N gLp‖ := le_abs_self _
        _ ≤ ‖L N‖ * ‖gLp‖ := (L N).le_opNorm gLp
        _ ≤ (M : ℝ) * ‖gLp‖ := mul_le_mul_of_nonneg_right (hLN_le N) (norm_nonneg _)
        _ = (M : ℝ) * (eLuxemburgNorm Φ g μ).toReal := by rw [OrliczLp.norm_toOrliczLp hg]
    calc ∫⁻ y in S, ENNReal.ofReal (wN N y * g y) ∂μ
        = ENNReal.ofReal (∫ y in S, wN N y * g y ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal ((M : ℝ) * (eLuxemburgNorm Φ g μ).toReal) :=
          ENNReal.ofReal_le_ofReal hint_le
      _ = (M : ℝ≥0∞) * eLuxemburgNorm Φ g μ := by
          rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal hg.eLuxemburgNorm_lt_top.ne]
  have hmeas_N : ∀ N, AEMeasurable (fun y ↦ ENNReal.ofReal (wN N y * g y)) (μ.restrict S) :=
    fun N ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (((hwN_meas N).aemeasurable.restrict).mul hg.aestronglyMeasurable.aemeasurable.restrict)
  have hmono : ∀ᵐ y ∂μ.restrict S, Monotone (fun N ↦ ENNReal.ofReal (wN N y * g y)) := by
    refine Eventually.of_forall fun y N₁ N₂ hN ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg y)
    dsimp [wN]
    refine Set.indicator_le_indicator_of_subset ?_ hw_nonneg y
    intro z hz
    exact ⟨hz.1, hz.2.trans ((Nat.cast_le (α := ℝ)).2 hN)⟩
  have hsup_eq : ∀ y ∈ S,
      (⨆ N : ℕ, ENNReal.ofReal (wN N y * g y)) = ENNReal.ofReal (w y) * ENNReal.ofReal (g y) := by
    intro y hy
    refine le_antisymm (iSup_le fun N ↦ ?_) ?_
    · rw [← ENNReal.ofReal_mul (hw_nonneg y)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg_nonneg y))
      by_cases hyN : y ∈ S ∩ {z | w z ≤ N}
      · simp [wN, hyN]
      · simp [wN, hyN, hw_nonneg y]
    · obtain ⟨N, hN⟩ := exists_nat_ge (w y)
      rw [← ENNReal.ofReal_mul (hw_nonneg y)]
      have hmem : y ∈ S ∩ {z | w z ≤ N} := ⟨hy, hN⟩
      calc ENNReal.ofReal (w y * g y)
          = ENNReal.ofReal (wN N y * g y) := by simp [wN, hmem]
        _ ≤ ⨆ k : ℕ, ENNReal.ofReal (wN k y * g y) :=
            le_iSup (fun k ↦ ENNReal.ofReal (wN k y * g y)) N
  calc ∫⁻ y in S, ENNReal.ofReal (w y) * ENNReal.ofReal (g y) ∂μ
      = ∫⁻ y in S, ⨆ N : ℕ, ENNReal.ofReal (wN N y * g y) ∂μ :=
        setLIntegral_congr_fun hS fun y hy ↦ (hsup_eq y hy).symm
    _ = ⨆ N : ℕ, ∫⁻ y in S, ENNReal.ofReal (wN N y * g y) ∂μ :=
        lintegral_iSup' hmeas_N hmono
    _ ≤ (M : ℝ≥0∞) * eLuxemburgNorm Φ g μ := iSup_le hstep

/-- **Local Köthe duality for Orlicz spaces.** If `S` has finite measure and `u : α → 𝕜` is
measurable such that `u * f` is integrable on `S` for every `f ∈ L^Φ(μ)`, then `S.indicator u`
belongs to the complementary Orlicz space `L^{Φ*}(μ)`. -/
theorem memOrlicz_indicator_of_forall_integrable_mul {α 𝕜 : Type*} [RCLike 𝕜]
    {m₀ : MeasurableSpace α} {μ : @Measure α m₀} {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {S : Set α} (hS : MeasurableSet[m₀] S) (hμS : μ S < ∞)
    {u : α → 𝕜} (hu : Measurable[m₀] u)
    (hint : ∀ f : α → 𝕜, MemOrlicz Φ f μ → Integrable (fun y ↦ u y * f y) (μ.restrict S)) :
    MemOrlicz (youngComplement Φ) (S.indicator u) μ := by
  let phase : α → 𝕜 := fun y ↦ if u y = 0 then 0 else star (u y) / ((‖u y‖ : ℝ) : 𝕜)
  have hphase_meas : Measurable[m₀] phase :=
    Measurable.ite (hu (measurableSet_singleton 0)) measurable_const
      ((RCLike.continuous_conj.measurable.comp hu).div
        (RCLike.continuous_ofReal.measurable.comp hu.norm))
  have hphase_norm : ∀ y, ‖phase y‖ ≤ 1 := fun y ↦ by
    dsimp [phase]
    split_ifs with hu0
    · simp
    · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hu0)]
  have hu_phase : ∀ y, u y * phase y = ((‖u y‖ : ℝ) : 𝕜) := fun y ↦ by
    dsimp [phase]
    split_ifs with hu0
    · simp [hu0]
    · rw [mul_div_assoc', RCLike.mul_conj]
      have hne : ((‖u y‖ : ℝ) : 𝕜) ≠ 0 := by
        simpa [norm_eq_zero] using hu0
      rw [sq, mul_div_cancel_right₀ _ hne]
  have hint_real : ∀ g : α → ℝ, MemOrlicz Φ g μ →
      Integrable (fun y ↦ ‖u y‖ * g y) (μ.restrict S) := fun g hg ↦ by
    let f : α → 𝕜 := fun y ↦ phase y * ((g y : ℝ) : 𝕜)
    have hf_aes : AEStronglyMeasurable f μ :=
      hphase_meas.aestronglyMeasurable.mul
        (RCLike.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    have hf_norm_le : ∀ y, ‖f y‖₊ ≤ ‖g y‖₊ := fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      calc ‖phase y * ((g y : ℝ) : 𝕜)‖ = ‖phase y‖ * ‖g y‖ := by
            rw [norm_mul, RCLike.norm_ofReal]; rfl
        _ ≤ 1 * ‖g y‖ := mul_le_mul_of_nonneg_right (hphase_norm y) (norm_nonneg _)
        _ = ‖g y‖ := one_mul _
    have hf_mem : MemOrlicz Φ f μ :=
      memOrlicz_iff.2 ⟨hf_aes,
        (eLuxemburgNorm_mono_ae hΦ.monotone (Eventually.of_forall hf_norm_le)).trans_lt
          hg.eLuxemburgNorm_lt_top⟩
    have huf_eq : (fun y ↦ RCLike.re (u y * f y)) = fun y ↦ ‖u y‖ * g y := by
      ext y
      dsimp [f]
      rw [← mul_assoc, hu_phase y, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    rw [← huf_eq]
    exact RCLike.reCLM.integrable_comp (hint f hf_mem)
  obtain ⟨M, hM_pos, hbound⟩ := lintegral_mul_le_of_forall_integrable_real hΦ hS hμS hu.norm
    (fun _ ↦ norm_nonneg _) hint_real
  have hQ_nonempty : Nonempty {r : ℚ // 0 ≤ r ∧ Φ (Real.toNNReal (r : ℝ)) < ∞} :=
    ⟨⟨0, le_rfl, by simp [hΦ.map_zero]⟩⟩
  obtain ⟨e, he_surj⟩ :=
    exists_surjective_nat {r : ℚ // 0 ≤ r ∧ Φ (Real.toNNReal (r : ℝ)) < ∞}
  let q : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal ((e n).val : ℝ)
  have hq_lt : ∀ n, Φ (q n) < ∞ := fun n ↦ (e n).property.2
  have hcompl_eq : ∀ r : ℝ≥0, youngComplement Φ r =
      ⨆ n : ℕ, ((q n : ℝ≥0∞) * (r : ℝ≥0∞) - Φ (q n)) := fun r ↦ by
    rw [youngComplement_eq_iSup_rat hΦ r]
    exact (he_surj.iSup_comp (fun x : {r : ℚ // 0 ≤ r ∧ Φ (Real.toNNReal (r : ℝ)) < ∞} ↦
      ((Real.toNNReal (x.val : ℝ) : ℝ≥0∞) * (r : ℝ≥0∞) - Φ (Real.toNNReal (x.val : ℝ))))).symm
  let s : α → ℝ≥0 := fun y ↦ ‖u y‖₊ / M
  have hs_meas : Measurable[m₀] s := hu.nnNorm.div_const M
  have hN_bound : ∀ N : ℕ,
      ∫⁻ y in S, (⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j))) ∂μ ≤ 1 := fun N ↦ by
    let gNN : α → ℝ≥0 := S.indicator (kothePickMax Φ q s N)
    let gR : α → ℝ := fun y ↦ (gNN y : ℝ)
    have hgNN_meas : Measurable[m₀] gNN :=
      (measurable_kothePickMax hΦ q hs_meas N).indicator hS
    have hgR_aes : AEStronglyMeasurable gR μ :=
      (NNReal.continuous_coe.measurable.comp hgNN_meas).aestronglyMeasurable
    have hsum_lt : (∑ j ∈ Finset.range N, Φ (q j)) < ∞ :=
      ENNReal.sum_lt_top.2 fun j _ ↦ hq_lt j
    let I : ℝ≥0∞ := ∫⁻ y, Φ (gNN y) ∂μ
    have hI_eq_S : I = ∫⁻ y in S, Φ (kothePickMax Φ q s N y) ∂μ := by
      dsimp [I, gNN]
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ S <;> simp [hy, hΦ.map_zero]
    have hI_lt : I < ∞ := by
      rw [hI_eq_S]
      calc ∫⁻ y in S, Φ (kothePickMax Φ q s N y) ∂μ
          ≤ ∫⁻ _ in S, (∑ j ∈ Finset.range N, Φ (q j)) ∂μ :=
            setLIntegral_mono' hS fun y _ ↦ kothePickMax_phi_le_sum hΦ q s N y
        _ = (∑ j ∈ Finset.range N, Φ (q j)) * μ S := setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top hsum_lt hμS
    have hgR_mod : orliczModular Φ gR μ = I := by
      rw [orliczModular_def]
      refine lintegral_congr fun y ↦ ?_
      have hnn : ‖gR y‖₊ = gNN y := by ext; simp [gR]
      rw [hnn]
    have hgR_mem : MemOrlicz Φ gR μ :=
      memOrlicz_iff.2 ⟨hgR_aes, eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ (hgR_mod ▸ hI_lt)⟩
    have ha_eq : ∀ y ∈ S,
        (kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) =
          (M : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ‖u y‖ * ENNReal.ofReal (gR y)) := fun y hy ↦ by
      have h1 : ENNReal.ofReal ‖u y‖ = (‖u y‖₊ : ℝ≥0∞) := by
        rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      have h2 : ENNReal.ofReal (gR y) = (kothePickMax Φ q s N y : ℝ≥0∞) := by
        simp [gR, gNN, hy]
      rw [h1, h2]
      dsimp [s]
      rw [ENNReal.coe_div hM_pos.ne', div_eq_mul_inv]
      ring
    have hval_le : ∫⁻ y in S,
        ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (kothePickMax Φ q s N y)) ∂μ ≤ 1 := by
      by_cases hI1 : I ≤ 1
      · have hnorm_le : eLuxemburgNorm Φ gR μ ≤ 1 :=
          (eLuxemburgNorm_le_one_iff hΦ hgR_aes).2 (hgR_mod ▸ hI1)
        have hM_mul := (hbound gR hgR_mem fun _ ↦ (gNN _).val_nonneg).trans
          (mul_le_mul_right hnorm_le (M : ℝ≥0∞))
        rw [mul_one] at hM_mul
        calc ∫⁻ y in S,
              ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (kothePickMax Φ q s N y)) ∂μ
            ≤ ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ :=
              setLIntegral_mono' hS fun _ _ ↦ tsub_le_self
          _ = (M : ℝ≥0∞)⁻¹ * ∫⁻ y in S, ENNReal.ofReal ‖u y‖ * ENNReal.ofReal (gR y) ∂μ := by
              rw [← lintegral_const_mul' _ _
                (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hM_pos.ne'))]
              exact setLIntegral_congr_fun hS ha_eq
          _ ≤ (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := mul_le_mul_right hM_mul _
          _ = 1 := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hM_pos.ne') ENNReal.coe_ne_top
      · have hI_gt : 1 < I := not_le.1 hI1
        have hI_ne0 : I ≠ 0 := (zero_lt_one.trans hI_gt).ne'
        let θ : ℝ≥0 := I.toNNReal⁻¹
        have hI_nn_pos : 0 < I.toNNReal := ENNReal.toNNReal_pos hI_ne0 hI_lt.ne
        have hI_nn_ge1 : 1 ≤ I.toNNReal := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hI_lt.ne]
          exact hI_gt.le
        have hθ_le : θ ≤ 1 := inv_le_one_of_one_le₀ hI_nn_ge1
        have hθ_mul_I : (θ : ℝ≥0∞) * I = 1 := by
          rw [ENNReal.coe_inv hI_nn_pos.ne', ENNReal.coe_toNNReal hI_lt.ne]
          exact ENNReal.inv_mul_cancel hI_ne0 hI_lt.ne
        let θgR : α → ℝ := fun y ↦ (θ : ℝ) * gR y
        have hθgR_aes : AEStronglyMeasurable θgR μ := hgR_aes.const_mul (θ : ℝ)
        have hθ_mod : orliczModular Φ θgR μ ≤ 1 := by
          rw [orliczModular_def]
          calc ∫⁻ y, Φ ‖θgR y‖₊ ∂μ
              = ∫⁻ y, Φ (θ * gNN y) ∂μ := lintegral_congr fun y ↦ by
                  have hnn : ‖θgR y‖₊ = θ * gNN y := by ext; simp [θgR, gR]
                  rw [hnn]
            _ ≤ ∫⁻ y, (θ : ℝ≥0∞) * Φ (gNN y) ∂μ :=
                lintegral_mono fun y ↦ hΦ.map_mul_le hθ_le (gNN y)
            _ = (θ : ℝ≥0∞) * I := lintegral_const_mul' _ _ ENNReal.coe_ne_top
            _ = 1 := hθ_mul_I
        have hθ_norm : eLuxemburgNorm Φ θgR μ ≤ 1 :=
          (eLuxemburgNorm_le_one_iff hΦ hθgR_aes).2 hθ_mod
        have hθ_mem : MemOrlicz Φ θgR μ :=
          memOrlicz_iff.2 ⟨hθgR_aes, hθ_norm.trans_lt ENNReal.one_lt_top⟩
        have hθ_bound :=
          (hbound θgR hθ_mem fun y ↦ mul_nonneg θ.val_nonneg (gNN y).val_nonneg).trans
            (mul_le_mul_right hθ_norm (M : ℝ≥0∞))
        rw [mul_one] at hθ_bound
        have hθ_pull : (θ : ℝ≥0∞) * ∫⁻ y in S, ENNReal.ofReal ‖u y‖ * ENNReal.ofReal (gR y) ∂μ ≤
            (M : ℝ≥0∞) := by
          rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          refine (lintegral_congr fun y ↦ ?_).le.trans hθ_bound
          dsimp only [θgR]
          rw [ENNReal.ofReal_mul θ.coe_nonneg, ENNReal.ofReal_coe_nnreal (p := θ)]
          ring
        have ha_le_I : ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ ≤ I := by
          have hstep1 : (θ : ℝ≥0∞) *
              ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ ≤ 1 := by
            have hrew : ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ =
                (M : ℝ≥0∞)⁻¹ * ∫⁻ y in S, ENNReal.ofReal ‖u y‖ * ENNReal.ofReal (gR y) ∂μ := by
              rw [← lintegral_const_mul' _ _
                (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hM_pos.ne'))]
              exact setLIntegral_congr_fun hS ha_eq
            rw [hrew, ← mul_assoc, mul_comm (θ : ℝ≥0∞) (M : ℝ≥0∞)⁻¹, mul_assoc]
            calc (M : ℝ≥0∞)⁻¹ *
                  ((θ : ℝ≥0∞) * ∫⁻ y in S, ENNReal.ofReal ‖u y‖ * ENNReal.ofReal (gR y) ∂μ)
                ≤ (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := mul_le_mul_right hθ_pull _
              _ = 1 := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hM_pos.ne') ENNReal.coe_ne_top
          calc ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ
              = I * ((θ : ℝ≥0∞) *
                  ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ) := by
                rw [← mul_assoc, mul_comm I (θ : ℝ≥0∞), hθ_mul_I, one_mul]
            _ ≤ I * 1 := mul_le_mul_right hstep1 I
            _ = I := mul_one I
        have hadd_eq :
            (∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) -
              Φ (kothePickMax Φ q s N y)) ∂μ) + I =
              ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞)) ∂μ := by
          rw [hI_eq_S, ← lintegral_add_left]
          · exact setLIntegral_congr_fun hS fun y _ ↦
              tsub_add_cancel_of_le (kothePickMax_phi_le hΦ q s N y)
          · exact ((ENNReal.continuous_coe.measurable.comp
              (measurable_kothePickMax hΦ q hs_meas N)).mul
              (ENNReal.continuous_coe.measurable.comp hs_meas)).sub
              (hΦ.measurable.comp (measurable_kothePickMax hΦ q hs_meas N))
        have hle_zero : ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) -
            Φ (kothePickMax Φ q s N y)) ∂μ ≤ 0 := by
          have h1 : (∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) -
              Φ (kothePickMax Φ q s N y)) ∂μ) + I ≤ 0 + I := by
            rw [hadd_eq, zero_add]; exact ha_le_I
          exact (ENNReal.add_le_add_iff_right hI_lt.ne).1 h1
        exact hle_zero.trans zero_le
    calc ∫⁻ y in S, (⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j))) ∂μ
        = ∫⁻ y in S, ((kothePickMax Φ q s N y : ℝ≥0∞) * (s y : ℝ≥0∞) -
            Φ (kothePickMax Φ q s N y)) ∂μ :=
          lintegral_congr fun y ↦ (kothePickMax_val_eq hΦ q s N y).symm
      _ ≤ 1 := hval_le
  have hsup_meas : ∀ N : ℕ,
      Measurable[m₀] fun y ↦ ⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j)) := fun N ↦
    Measurable.iSup fun j ↦
      (measurable_const.mul (ENNReal.continuous_coe.measurable.comp hs_meas)).sub measurable_const
  have hsup_mono : Monotone fun (N : ℕ) (y : α) ↦
      ⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j)) := fun N₁ N₂ hN y ↦
    iSup_le fun j ↦
      le_iSup (fun k : Fin N₂ ↦ (q k : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q k))
        ⟨j.val, lt_of_lt_of_le j.isLt hN⟩
  have hsup_all : ∀ y,
      (⨆ N : ℕ, ⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j))) =
        youngComplement Φ (s y) := fun y ↦ by
    rw [hcompl_eq (s y)]
    refine le_antisymm (iSup_le fun N ↦ iSup_le fun j ↦
      le_iSup (fun n : ℕ ↦ (q n : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q n)) j.val)
      (iSup_le fun n ↦ ?_)
    exact le_iSup_of_le (n + 1)
      (le_iSup (fun j : Fin (n + 1) ↦ (q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j))
        ⟨n, Nat.lt_succ_self n⟩)
  have hmod_le_one : ∫⁻ y, youngComplement Φ (‖S.indicator u y‖₊ / M) ∂μ ≤ 1 := by
    have hrew : ∫⁻ y, youngComplement Φ (‖S.indicator u y‖₊ / M) ∂μ =
        ∫⁻ y in S, youngComplement Φ (s y) ∂μ := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ S
      · simp [hy, s]
      · simp [hy]
    rw [hrew]
    calc ∫⁻ y in S, youngComplement Φ (s y) ∂μ
        = ∫⁻ y in S, ⨆ N : ℕ, ⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j)) ∂μ :=
          lintegral_congr fun y ↦ (hsup_all y).symm
      _ = ⨆ N : ℕ, ∫⁻ y in S, (⨆ j : Fin N, ((q j : ℝ≥0∞) * (s y : ℝ≥0∞) - Φ (q j))) ∂μ :=
          lintegral_iSup hsup_meas hsup_mono
      _ ≤ 1 := iSup_le hN_bound
  have hind_aes : AEStronglyMeasurable (S.indicator u) μ := (hu.indicator hS).aestronglyMeasurable
  refine memOrlicz_iff.2 ⟨hind_aes, ?_⟩
  exact ((eLuxemburgNorm_le_coe_iff hΦ.youngComplement hind_aes hM_pos).2 hmod_le_one).trans_lt
    ENNReal.coe_lt_top

end LocalKotheDuality

end MeasureTheory
