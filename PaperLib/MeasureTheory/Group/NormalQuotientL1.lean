/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.NormalQuotientWeil
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Count.Topology
public import TauCeti.MeasureTheory.Measure.Localization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Non-Commutative Normal-Subgroup Weil Quotient Formula on `L¹(G)` and Local Null Transfer

Building on `PaperLib.MeasureTheory.Group.NormalQuotientWeil`, this module extends Weil's
quotient integral formula from `C_c(G, E)` to all Bochner-integrable functions `f ∈ L¹(G, E)`
without assuming σ-finiteness or second countability of `G`, establishes Bourbaki local null and
local almost-everywhere transfer along `G → G ⧸ N`, and provides concrete abelian and
non-commutative quotient witnesses.

## Main declarations

- `MeasureTheory.LocallyAE`, `MeasureTheory.Measure.IsLocallyNull.mono`,
  `MeasureTheory.locallyAE_iff_ae`, `MeasureTheory.Measure.isLocallyNull_iff_isCompact`: local
  almost-everywhere truth via `Measure.IsLocallyNull` and compact exhaustion on regular Borel
  spaces.
- `MeasureTheory.normalQuotientLIntegral`,
  `MeasureTheory.lowerSemicontinuous_normalQuotientLIntegral_indicator_isOpen`,
  `MeasureTheory.lintegral_normalQuotientLIntegral_indicator_isOpen`: orbit-averaged lower
  Lebesgue integral and the open-set Weil formula.
- `MeasureTheory.ae_measure_coset_eq_zero`, `MeasureTheory.ae_of_ae_normalQuotientHaar`,
  `MeasureTheory.Measure.isLocallyNull_preimage_mk_of_measure_eq_zero`,
  `MeasureTheory.locallyAE_of_ae_quotient`: null-set fiber transfer and local null pullback along
  `G → G ⧸ N` without σ-finiteness.
- `MeasureTheory.Integrable.ae_integrable_coset`,
  `MeasureTheory.Integrable.integrable_normalQuotientIntegral`,
  `MeasureTheory.Integrable.integral_normalQuotientIntegral_eq`: Weil's quotient integral formula
  for `L¹(G, E)` valued in any real Banach space `E`.
- `MeasureTheory.witness_multiplicative_prod_real`,
  `MeasureTheory.witness_noncommutative_normal_quotient`: concrete quotient witnesses on
  `Multiplicative (ℝ × ℝ)` and `Multiplicative ℝ × GL (Fin 2) (ZMod 2)`.

## References

* Arash Ghaani Farashahi, *Banach Convolution Modules of Group Algebras on Covariant Functions
  of Characters of Normal Subgroups*, arXiv:2103.04929 (2021) (source licensed under CC BY 4.0).
-/

open Set Filter Function TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace MeasureTheory

public section

/-! ### Bourbaki local nullity and local almost-everywhere predicates -/

section LocallyNullAndAE

/-- A predicate `P : α → Prop` holds **locally `μ`-almost everywhere** if `{x | ¬ P x}` is
locally `μ`-null (`μ.IsLocallyNull`). -/
def LocallyAE {α : Type*} [MeasurableSpace α] (P : α → Prop) (μ : Measure α) : Prop :=
  μ.IsLocallyNull {x | ¬ P x}

theorem locallyAE_def {α : Type*} [MeasurableSpace α] (P : α → Prop) (μ : Measure α) :
    LocallyAE P μ ↔ μ.IsLocallyNull {x | ¬ P x} := Iff.rfl

/-- Every `μ`-almost-everywhere property holds locally `μ`-almost everywhere. -/
theorem locallyAE_of_ae {α : Type*} [MeasurableSpace α] {P : α → Prop} {μ : Measure α}
    (hP : ∀ᵐ x ∂μ, P x) : LocallyAE P μ :=
  μ.isLocallyNull_of_measure_eq_zero (ae_iff.mp hP)

/-- Local nullity is downward closed under set inclusion. -/
theorem Measure.IsLocallyNull.mono {α : Type*} [MeasurableSpace α] {s₁ s₂ : Set α}
    {μ : Measure α} (hs₂ : μ.IsLocallyNull s₂) (hsub : s₁ ⊆ s₂) : μ.IsLocallyNull s₁ :=
  μ.isLocallyNull_iff_forall.mpr fun t ht hfin ↦
    measure_mono_null (Set.inter_subset_inter_left t hsub)
      ((μ.isLocallyNull_iff_forall.mp hs₂) t ht hfin)

/-- Local almost-everywhere truth is preserved under pointwise implication. -/
theorem LocallyAE.mono {α : Type*} [MeasurableSpace α] {P Q : α → Prop} {μ : Measure α}
    (hP : LocallyAE P μ) (hPQ : ∀ x, P x → Q x) : LocallyAE Q μ :=
  Measure.IsLocallyNull.mono hP fun x hQx hPx ↦ hQx (hPQ x hPx)

@[simp]
theorem locallyAE_iff_ae {α : Type*} [MeasurableSpace α] (P : α → Prop) (μ : Measure α)
    [SigmaFinite μ] : LocallyAE P μ ↔ ∀ᵐ x ∂μ, P x := by
  rw [locallyAE_def, μ.isLocallyNull_iff, ae_iff]

/-- On a locally compact Hausdorff space with a regular Borel measure, a subset is locally null if
and only if its intersection with every compact set has measure zero. -/
theorem Measure.isLocallyNull_iff_isCompact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [BorelSpace α] (s : Set α) (μ : Measure α) [μ.Regular] :
    μ.IsLocallyNull s ↔ ∀ K : Set α, IsCompact K → μ (s ∩ K) = 0 := by
  rw [μ.isLocallyNull_iff_forall]
  refine ⟨fun hs K hK ↦ hs K hK.isClosed.measurableSet hK.measure_lt_top, fun hs t ht hfin ↦ ?_⟩
  by_cases hμt0 : μ t = 0
  · exact measure_mono_null Set.inter_subset_right hμt0
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
    by_cases hε_top : ε = ∞
    · simp [hε_top]
    · obtain ⟨K, hKt, hKc, hKlt⟩ := ht.exists_lt_isCompact_of_ne_top hfin.ne
        (ENNReal.sub_lt_self hfin.ne hμt0 hε.ne')
      have hK_fin : μ K ≠ ∞ := ((measure_mono hKt).trans_lt hfin).ne
      have hle : μ t ≤ μ K + ε := tsub_le_iff_right.mp hKlt.le
      have hdiff : μ (t \ K) ≤ ε := by
        rw [measure_sdiff hKt hKc.isClosed.nullMeasurableSet hK_fin]
        exact tsub_le_iff_right.mpr (by rw [add_comm]; exact hle)
      have hsub : s ∩ t ⊆ (s ∩ K) ∪ (t \ K) := fun x ⟨hxs, hxt⟩ ↦
        by_cases (fun hxK : x ∈ K ↦ Or.inl ⟨hxs, hxK⟩) (fun hxK ↦ Or.inr ⟨hxt, hxK⟩)
      calc
        μ (s ∩ t) ≤ μ ((s ∩ K) ∪ (t \ K)) := measure_mono hsub
        _ ≤ μ (s ∩ K) + μ (t \ K) := measure_union_le _ _
        _ = 0 + μ (t \ K) := by rw [hs K hKc]
        _ ≤ 0 + ε := add_le_add_right hdiff 0

end LocallyNullAndAE

/-! ### Orbit-averaged lower Lebesgue integral and open-set Weil formula -/

section QuotientLIntegral

variable {G : Type*} [Group G] [MeasurableSpace G] {N : Subgroup G}

/-- The orbit-averaged Lebesgue integral on `G ⧸ N` obtained by integrating an `ℝ≥0∞`-valued
function `f` along the left coset `x * N` with respect to a measure `μN` on `N`. -/
@[expose] noncomputable def normalQuotientLIntegral (μN : Measure N) (f : G → ℝ≥0∞) (x : G ⧸ N) :
    ℝ≥0∞ :=
  ∫⁻ s : N, f (Quotient.out x * (s : G)) ∂μN

theorem normalQuotientLIntegral_def (μN : Measure N) (f : G → ℝ≥0∞) (x : G ⧸ N) :
    normalQuotientLIntegral μN f x = ∫⁻ s : N, f (Quotient.out x * (s : G)) ∂μN := rfl

@[simp, grind =]
theorem normalQuotientLIntegral_zero (μN : Measure N) (x : G ⧸ N) :
    normalQuotientLIntegral μN (0 : G → ℝ≥0∞) x = 0 := by simp [normalQuotientLIntegral_def]

/-- Orbit-averaged lower Lebesgue integration commutes with countable sums of a.e. measurable
functions. -/
theorem normalQuotientLIntegral_tsum {ι : Type*} [Countable ι] (μN : Measure N)
    {f : ι → G → ℝ≥0∞} {x : G ⧸ N}
    (hf : ∀ i, AEMeasurable (fun s : N ↦ f i (Quotient.out x * (s : G))) μN) :
    normalQuotientLIntegral μN (fun g ↦ ∑' i, f i g) x =
      ∑' i, normalQuotientLIntegral μN (f i) x := by
  simpa [normalQuotientLIntegral_def] using lintegral_tsum hf

/-- Orbit-averaged lower Lebesgue integral of a measurable indicator function `s.indicator 1`. -/
theorem normalQuotientLIntegral_indicator_one [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] (μN : Measure N) {s : Set G} (hs : MeasurableSet s) (x : G ⧸ N) :
    normalQuotientLIntegral μN (s.indicator 1) x = μN {h : N | Quotient.out x * (h : G) ∈ s} := by
  rw [normalQuotientLIntegral_def]
  have hcont : Continuous fun h : N ↦ Quotient.out x * (h : G) :=
    continuous_const.mul continuous_subtypeVal
  have hmeas : MeasurableSet {h : N | Quotient.out x * (h : G) ∈ s} := hs.preimage hcont.measurable
  have hind : (fun h : N ↦ s.indicator (1 : G → ℝ≥0∞) (Quotient.out x * (h : G))) =
      {h : N | Quotient.out x * (h : G) ∈ s}.indicator 1 := funext fun h ↦ by
    by_cases hh : Quotient.out x * (h : G) ∈ s <;> simp [hh]
  rw [hind, lintegral_indicator_one hmeas]

@[simp, grind =]
theorem normalQuotientLIntegral_mk [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    (μN : Measure N) [μN.IsMulLeftInvariant] (f : G → ℝ≥0∞) (g : G) :
    normalQuotientLIntegral μN f (g : G ⧸ N) = ∫⁻ s : N, f (g * (s : G)) ∂μN := by
  rw [normalQuotientLIntegral_def]
  have hrel : g⁻¹ * Quotient.out (g : G ⧸ N) ∈ N := by
    rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' (g : G ⧸ N)).symm
  let s₀ : N := ⟨g⁻¹ * Quotient.out (g : G ⧸ N), hrel⟩
  simp_rw [show ∀ s : N, Quotient.out (g : G ⧸ N) * (s : G) = g * ((s₀ * s : N) : G) from
    fun s ↦ by simp [s₀, mul_assoc]]
  have h_mul : MeasurableEmbedding fun s : N ↦ s₀ * s :=
    (Homeomorph.mulLeft s₀).toMeasurableEquiv.measurableEmbedding
  have himg := h_mul.lintegral_map (μ := μN) (fun s' : N ↦ f (g * (s' : G)))
  rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self s₀] at himg
  exact himg.symm

end QuotientLIntegral

section DirectedLIntegral

private lemma finset_sum_iSup_le_iSup_sum {α ι : Type*} [Nonempty ι] (s : Finset α)
    (φ : α → ι → ℝ≥0∞)
    (hdir : ∀ i j : ι, ∃ k : ι, ∀ a ∈ s, φ a i ≤ φ a k ∧ φ a j ≤ φ a k) :
    ∑ a ∈ s, ⨆ i, φ a i ≤ ⨆ i, ∑ a ∈ s, φ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdir_s : ∀ i j : ι, ∃ k : ι, ∀ b ∈ s, φ b i ≤ φ b k ∧ φ b j ≤ φ b k := fun i j ↦
      (hdir i j).imp fun k hk b hb ↦ hk b (Finset.mem_insert_of_mem hb)
    calc
      ∑ b ∈ insert a s, ⨆ i, φ b i = (⨆ i, φ a i) + ∑ b ∈ s, ⨆ i, φ b i := Finset.sum_insert ha
      _ ≤ (⨆ i, φ a i) + ⨆ j, ∑ b ∈ s, φ b j := add_le_add_right (ih hdir_s) _
      _ = ⨆ i, ⨆ j, (φ a i + ∑ b ∈ s, φ b j) := by
            rw [ENNReal.iSup_add]; congr 1 with i; exact ENNReal.add_iSup _
      _ ≤ ⨆ k, ∑ b ∈ insert a s, φ b k := by
            refine iSup_le fun i ↦ iSup_le fun j ↦ ?_
            obtain ⟨k, hk⟩ := hdir i j
            refine le_iSup_of_le k ?_; rw [Finset.sum_insert ha]
            exact add_le_add (hk a (Finset.mem_insert_self a s)).1
              (Finset.sum_le_sum fun b hb ↦ (hk b (Finset.mem_insert_of_mem hb)).2)

private noncomputable def lscStepApprox {Y : Type*} (n : ℕ) (f : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Ico 1 (n * (n + 1) + 1),
    ((n + 1 : ℝ≥0∞))⁻¹ * Set.indicator {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f z} 1 y

private lemma lscStepApprox_le {Y : Type*} (n : ℕ) (f : Y → ℝ≥0∞) (y : Y) :
    lscStepApprox n f y ≤ f y := by
  classical
  let c : ℝ≥0∞ := ((n + 1 : ℝ≥0∞))⁻¹
  let S : Finset ℕ :=
    (Finset.Ico 1 (n * (n + 1) + 1)).filter fun k ↦ ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f y
  have hsum : lscStepApprox n f y = (S.card : ℝ≥0∞) * c := by
    have hterm : ∀ k ∈ Finset.Ico 1 (n * (n + 1) + 1),
        c * Set.indicator {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f z} 1 y =
          if ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f y then c else 0 := fun k _ ↦ by
      by_cases hk : ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f y <;> simp [hk]
    rw [lscStepApprox, Finset.sum_congr rfl hterm, ← Finset.sum_filter]; simp [S]
  rw [hsum]
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hcard : S.card ≤ m := by
      simpa using Finset.card_le_card fun k hk ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1,
          Finset.le_max' S k hk⟩
    calc
      (S.card : ℝ≥0∞) * c ≤ (m : ℝ≥0∞) * c := mul_le_mul_left (Nat.cast_le.mpr hcard) c
      _ = (m : ℝ≥0∞) / (n + 1 : ℝ≥0∞) := by rw [div_eq_mul_inv]
      _ ≤ f y := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

private lemma le_liminf_lscStepApprox {Y : Type*} (f : Y → ℝ≥0∞) (y : Y) :
    f y ≤ liminf (fun n ↦ lscStepApprox n f y) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne : r ≠ ∞ := hr.ne_top
  obtain ⟨b, hrb, hbf⟩ : ∃ b : ℝ≥0, r < (b : ℝ≥0∞) ∧ (b : ℝ≥0∞) < f y := by
    by_cases hfy : f y = ∞
    · refine ⟨r.toNNReal + 1, ?_, by simp [hfy]⟩
      rw [← ENNReal.coe_toNNReal hr_ne]; exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    · have hlt : r.toNNReal < (f y).toNNReal := (ENNReal.toNNReal_lt_toNNReal hr_ne hfy).mpr hr
      refine ⟨(r.toNNReal + (f y).toNNReal) / 2, ?_, ?_⟩
      · rw [← ENNReal.coe_toNNReal hr_ne]
        exact ENNReal.coe_lt_coe.mpr (left_lt_add_div_two.mpr hlt)
      · rw [← ENNReal.coe_toNNReal hfy]
        exact ENNReal.coe_lt_coe.mpr (add_div_two_lt_right.mpr hlt)
  let a : ℝ≥0 := r.toNNReal
  have ha_eq : (a : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr_ne
  have hab : (a : ℝ) < (b : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp (ha_eq ▸ hrb)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt a.coe_nonneg hab
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (b : ℝ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  have hev : ∀ᶠ n in atTop, r ≤ lscStepApprox n f y := by
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
    have hn₁ : (b : ℝ) < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hns : N₂ + 1 ≤ n + 1 := Nat.succ_le_succ (le_trans (le_max_right _ _) hn)
    have hn₂ : (1 : ℝ) / ((n : ℝ) + 1) < (b : ℝ) - (a : ℝ) :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hns)).trans_lt hN₂
    let m : ℕ := ⌊(a : ℝ) * ((n : ℝ) + 1)⌋₊ + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm_ge : (a : ℝ) < (m : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hn_pos]; push_cast [m]; exact Nat.lt_floor_add_one _
    have hm_le_b : (m : ℝ) / ((n : ℝ) + 1) < (b : ℝ) := by
      have hfl : (⌊(a : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ (a : ℝ) * ((n : ℝ) + 1) :=
        Nat.floor_le (by positivity)
      calc
        (m : ℝ) / ((n : ℝ) + 1)
            = ((⌊(a : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) := by push_cast [m]; rfl
        _ ≤ ((a : ℝ) * ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1) := by gcongr
        _ = (a : ℝ) + 1 / ((n : ℝ) + 1) := by rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne']
        _ < (b : ℝ) := by linarith
    have hm_le_bound : m ≤ n * (n + 1) := by
      exact_mod_cast ((div_lt_iff₀ hn_pos).mp (hm_le_b.trans hn₁)).le
    have hconv : ∀ q : ℕ, ((q : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) =
        ENNReal.ofReal ((q : ℝ) / ((n : ℝ) + 1)) := fun q ↦ by
      rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hterm : ∀ k ∈ Finset.Icc 1 m, ((n + 1 : ℝ≥0∞))⁻¹ ≤ ((n + 1 : ℝ≥0∞))⁻¹ *
        Set.indicator {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f z} 1 y := by
      intro k hk
      have hk_real : ((k : ℝ) / ((n : ℝ) + 1)) < (b : ℝ) :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) hn_pos.le) hm_le_b
      have hk_lt : ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f y := by
        rw [hconv k]
        exact ((ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hk_real).trans (by simpa using hbf)
      simp [hk_lt]
    have hlow : (m : ℝ≥0∞) * ((n + 1 : ℝ≥0∞))⁻¹ ≤ lscStepApprox n f y := by
      calc
        (m : ℝ≥0∞) * ((n + 1 : ℝ≥0∞))⁻¹ = ∑ _k ∈ Finset.Icc 1 m, ((n + 1 : ℝ≥0∞))⁻¹ := by simp
        _ ≤ ∑ k ∈ Finset.Icc 1 m, ((n + 1 : ℝ≥0∞))⁻¹ *
              Set.indicator {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < f z} 1 y :=
              Finset.sum_le_sum hterm
        _ ≤ lscStepApprox n f y := Finset.sum_le_sum_of_subset fun k hk ↦
              Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk).1,
                Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans hm_le_bound)⟩
    have hr_le : r ≤ (m : ℝ≥0∞) * ((n + 1 : ℝ≥0∞))⁻¹ := by
      rw [← ha_eq, ← div_eq_mul_inv, hconv m]; simpa using ENNReal.ofReal_le_ofReal hm_ge.le
    exact hr_le.trans hlow
  exact le_liminf_of_le (by isBoundedDefault) hev

private lemma lintegral_iSup_of_directed_continuous {Y ι : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [μ.Regular] [Nonempty ι]
    {g : ι → Y → ℝ≥0∞} (hg : ∀ i, Continuous (g i)) (hdir : Directed (· ≤ ·) g) :
    ∫⁻ y : Y, (⨆ i, g i y) ∂μ = ⨆ i, ∫⁻ y : Y, g i y ∂μ := by
  have hlsc : ∀ i, LowerSemicontinuous (g i) := fun i ↦ (hg i).lowerSemicontinuous
  let F : Y → ℝ≥0∞ := fun y ↦ ⨆ i, g i y
  have hF_lsc : LowerSemicontinuous F := lowerSemicontinuous_iSup hlsc
  refine le_antisymm ?_ (iSup_le fun i ↦ lintegral_mono fun y ↦ le_iSup (fun j ↦ g j y) i)
  have hmeas_lt : ∀ t : ℝ≥0∞, μ {y : Y | t < F y} = ⨆ i, μ {y : Y | t < g i y} := by
    intro t
    have hU_open : IsOpen {y : Y | t < F y} := hF_lsc.isOpen_preimage t
    have hU_eq : {y : Y | t < F y} = ⋃ i, {y : Y | t < g i y} := by ext y; simp [F, lt_iSup_iff]
    refine le_antisymm ?_ (iSup_le fun i ↦ measure_mono fun y hy ↦ lt_of_lt_of_le hy
      (le_iSup (fun j ↦ g j y) i))
    rw [hU_open.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hKc ↦ ?_
    rw [hU_eq] at hKU
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun i ↦ {y : Y | t < g i y})
      (fun i ↦ (hlsc i).isOpen_preimage t) hKU
    obtain ⟨i₀, hi₀⟩ := hdir.finset_le s
    refine le_iSup_of_le i₀ (measure_mono fun y hy ↦ ?_)
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact lt_of_lt_of_le hyi (hi₀ i hi y)
  have hlintegral_step : ∀ {h : Y → ℝ≥0∞} (_ : LowerSemicontinuous h) (n : ℕ),
      ∫⁻ y : Y, lscStepApprox n h y ∂μ =
        ∑ k ∈ Finset.Ico 1 (n * (n + 1) + 1),
          ((n + 1 : ℝ≥0∞))⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < h y} := by
    intro h hh n
    have hmeas_h : ∀ k ∈ Finset.Ico 1 (n * (n + 1) + 1), Measurable fun y : Y ↦
        ((n + 1 : ℝ≥0∞))⁻¹ * Set.indicator {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < h z} 1 y :=
      fun k _ ↦ (measurable_const.indicator (hh.isOpen_preimage _).measurableSet).const_mul _
    simp_rw [lscStepApprox]; rw [lintegral_finsetSum _ hmeas_h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hopen : IsOpen {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < h z} := hh.isOpen_preimage _
    rw [lintegral_const_mul _ (f := {z : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < h z}.indicator 1)
      (measurable_const.indicator hopen.measurableSet), lintegral_indicator_one hopen.measurableSet]
  have hstep_le : ∀ n : ℕ, ∫⁻ y : Y, lscStepApprox n F y ∂μ ≤ ⨆ i, ∫⁻ y : Y, g i y ∂μ := by
    intro n
    calc
      ∫⁻ y : Y, lscStepApprox n F y ∂μ
          = ∑ k ∈ Finset.Ico 1 (n * (n + 1) + 1),
              ((n + 1 : ℝ≥0∞))⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < F y} :=
            hlintegral_step hF_lsc n
      _ = ∑ k ∈ Finset.Ico 1 (n * (n + 1) + 1),
            ⨆ i, ((n + 1 : ℝ≥0∞))⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < g i y} :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hmeas_lt, ENNReal.mul_iSup]
      _ ≤ ⨆ i, ∑ k ∈ Finset.Ico 1 (n * (n + 1) + 1),
            ((n + 1 : ℝ≥0∞))⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) < g i y} := by
            refine finset_sum_iSup_le_iSup_sum _ _ fun i j ↦ ?_
            obtain ⟨m, him, hjm⟩ := hdir i j
            exact ⟨m, fun k _ ↦
              ⟨mul_le_mul_right (measure_mono fun y hy ↦ lt_of_lt_of_le hy (him y)) _,
               mul_le_mul_right (measure_mono fun y hy ↦ lt_of_lt_of_le hy (hjm y)) _⟩⟩
      _ ≤ ⨆ i, ∫⁻ y : Y, g i y ∂μ := by
            refine iSup_le fun i ↦ le_iSup_of_le i ?_
            rw [← hlintegral_step (hlsc i) n]; exact lintegral_mono (lscStepApprox_le n (g i))
  calc
    ∫⁻ y : Y, F y ∂μ ≤ ∫⁻ y : Y, liminf (fun n ↦ lscStepApprox n F y) atTop ∂μ :=
      lintegral_mono (le_liminf_lscStepApprox F)
    _ ≤ liminf (fun n ↦ ∫⁻ y : Y, lscStepApprox n F y ∂μ) atTop :=
      lintegral_liminf_le fun n ↦ Finset.measurable_sum _ fun k _ ↦
        (measurable_const.indicator (hF_lsc.isOpen_preimage _).measurableSet).const_mul _
    _ ≤ ⨆ i, ∫⁻ y : Y, g i y ∂μ :=
      liminf_le_of_le (by isBoundedDefault) fun b hb ↦
        hb.exists.elim fun n hn ↦ hn.trans (hstep_le n)

end DirectedLIntegral

section OpenAndNull

private lemma isOpen_measure_eq_iSup_isCompact_of_isHaarMeasure {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    {W : Set H} (hW : IsOpen W) :
    μH W = ⨆ (K : Set H) (_ : K ⊆ W) (_ : IsCompact K), μH K := by
  let μ₀ : Measure H := Measure.haar
  rw [Measure.measure_isHaarMeasure_eq_smul_of_isOpen μH μ₀ hW, hW.measure_eq_iSup_isCompact μ₀,
    ENNReal.smul_def, smul_eq_mul]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hKc ↦ ?_
  have hcK := Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure μH μ₀ hKc.closure
  rw [hcK]; rfl

private lemma t2Space_quotient_of_isClosed' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

private lemma normalQuotientLIntegral_indicator_isOpen_eq_iSup (hN : IsClosed (N : Set G))
    (μN : Measure N) [μN.IsHaarMeasure] {U : Set G} (hU : IsOpen U) (x : G ⧸ N) :
    normalQuotientLIntegral μN (U.indicator 1) x =
      ⨆ φ : {φ : C_c(G, ℝ) // ∀ g : G, 0 ≤ φ g ∧ φ g ≤ U.indicator 1 g},
        ENNReal.ofReal (normalQuotientIntegral μN (⇑φ.val) x) := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [normalQuotientLIntegral_mk]
    let W : Set N := {s : N | g * (s : G) ∈ U}
    have hW_open : IsOpen W := hU.preimage (continuous_const.mul continuous_subtypeVal)
    have hW_eq : ∫⁻ s : N, U.indicator (1 : G → ℝ≥0∞) (g * (s : G)) ∂μN = μN W := by
      have hind : (fun s : N ↦ U.indicator (1 : G → ℝ≥0∞) (g * (s : G))) = W.indicator 1 :=
        funext fun s ↦ by by_cases hs : g * (s : G) ∈ U <;> simp [W, hs]
      rw [hind, lintegral_indicator_one hW_open.measurableSet]
    rw [hW_eq]
    refine le_antisymm ?_ ?_
    · rw [isOpen_measure_eq_iSup_isCompact_of_isHaarMeasure μN hW_open]
      refine iSup_le fun K ↦ iSup_le fun hKW ↦ iSup_le fun hKc ↦ ?_
      have hKG_sub : ((fun s : N ↦ g * (s : G)) '' K) ⊆ U := by
        rintro _ ⟨s, hs, rfl⟩; exact hKW hs
      obtain ⟨f, hf_one, hf_zero, hf_supp, hf_Icc⟩ := exists_continuous_one_zero_of_isCompact
        (hKc.image (continuous_const.mul continuous_subtypeVal)) hU.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr hKG_sub)
      let φ : {φ : C_c(G, ℝ) // ∀ a : G, 0 ≤ φ a ∧ φ a ≤ U.indicator 1 a} :=
        ⟨⟨f, hf_supp⟩, fun a ↦ ⟨(hf_Icc a).1,
          by_cases (fun ha : a ∈ U ↦ by simp [ha, (hf_Icc a).2])
            (fun ha ↦ by simp [ha, hf_zero ha])⟩⟩
      refine le_iSup_of_le φ ?_
      rw [normalQuotientIntegral_mk]
      change μN K ≤ ENNReal.ofReal (∫ s : N, f (g * (s : G)) ∂μN)
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_cosetRestrict hN μN f.continuous
          hf_supp g) (ae_of_all _ fun s ↦ (hf_Icc _).1),
        ← lintegral_indicator_one hKc.isClosed.measurableSet]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ K
      · have h1 : f (g * (s : G)) = 1 := hf_one ⟨s, hs, rfl⟩
        simp [hs, h1]
      · simp [hs]
    · refine iSup_le fun φ ↦ ?_
      rw [normalQuotientIntegral_mk]
      change ENNReal.ofReal (∫ s : N, (φ.val : G → ℝ) (g * (s : G)) ∂μN) ≤ μN W
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun s : N ↦ (φ.val : G → ℝ) (g * (s : G)))
          (integrable_cosetRestrict hN μN φ.val.continuous φ.val.hasCompactSupport g)
          (ae_of_all _ fun s ↦ (φ.property _).1), ← lintegral_indicator_one hW_open.measurableSet]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : g * (s : G) ∈ U
      · simpa [W, hs] using ENNReal.ofReal_le_one.mpr (by simpa [hs] using (φ.property (g *
          (s : G))).2)
      · have hle : (φ.val : G → ℝ) (g * (s : G)) ≤ 0 := by
          simpa [hs] using (φ.property (g * (s : G))).2
        simpa [W, hs] using (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_zero

/-- The orbit-averaged indicator of any open set `U ⊆ G` is lower semicontinuous on `G ⧸ N`. -/
theorem lowerSemicontinuous_normalQuotientLIntegral_indicator_isOpen (hN : IsClosed (N : Set G))
    (μN : Measure N) [μN.IsHaarMeasure] {U : Set G} (hU : IsOpen U) :
    LowerSemicontinuous (normalQuotientLIntegral μN (U.indicator 1)) := by
  rw [funext (normalQuotientLIntegral_indicator_isOpen_eq_iSup hN μN hU)]
  exact lowerSemicontinuous_iSup fun φ ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN φ.val.continuous
        φ.val.hasCompactSupport)).lowerSemicontinuous

variable [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

/-- **Open-set Weil formula**: for every open set `U ⊆ G`, integrating `normalQuotientLIntegral μN`
of `U.indicator 1` against `normalQuotientHaar` yields `μG U`. -/
theorem lintegral_normalQuotientLIntegral_indicator_isOpen (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular]
    [μN.IsHaarMeasure] {U : Set G} (hU : IsOpen U) :
    ∫⁻ x : G ⧸ N, normalQuotientLIntegral μN (U.indicator 1) x
        ∂(normalQuotientHaar hN μG μN) = μG U := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed' hN
  have : (normalQuotientHaar hN μG μN).Regular := normalQuotientHaar_regular hN μG μN
  let I := {φ : C_c(G, ℝ) // ∀ g : G, 0 ≤ φ g ∧ φ g ≤ U.indicator 1 g}
  have : Nonempty I := ⟨⟨0, fun g ↦ ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) g⟩⟩⟩
  let q : I → G ⧸ N → ℝ≥0∞ := fun φ x ↦ ENNReal.ofReal (normalQuotientIntegral μN (⇑φ.val) x)
  have hq_dir : Directed (· ≤ ·) q := by
    intro φ₁ φ₂
    let fFun : G → ℝ := fun g ↦ max (φ₁.val g) (φ₂.val g)
    have hf_cont : Continuous fFun := φ₁.val.continuous.max φ₂.val.continuous
    have hf_supp : HasCompactSupport fFun :=
      HasCompactSupport.intro' (φ₁.val.hasCompactSupport.union φ₂.val.hasCompactSupport)
        ((isClosed_tsupport _).union (isClosed_tsupport _)) fun g hg ↦ by
          simp [fFun, image_eq_zero_of_notMem_tsupport fun h ↦ hg (Or.inl h),
            image_eq_zero_of_notMem_tsupport fun h ↦ hg (Or.inr h)]
    let ψ : I := ⟨⟨⟨fFun, hf_cont⟩, hf_supp⟩, fun g ↦
      ⟨le_max_of_le_left (φ₁.property g).1, max_le (φ₁.property g).2 (φ₂.property g).2⟩⟩
    refine ⟨ψ, fun x ↦ ENNReal.ofReal_le_ofReal (integral_mono
        (integrable_cosetRestrict hN μN φ₁.val.continuous φ₁.val.hasCompactSupport _)
        (integrable_cosetRestrict hN μN hf_cont hf_supp _) fun s ↦ le_max_left _ _),
      fun x ↦ ENNReal.ofReal_le_ofReal (integral_mono
        (integrable_cosetRestrict hN μN φ₂.val.continuous φ₂.val.hasCompactSupport _)
        (integrable_cosetRestrict hN μN hf_cont hf_supp _) fun s ↦ le_max_right _ _)⟩
  calc
    ∫⁻ x : G ⧸ N, normalQuotientLIntegral μN (U.indicator 1) x ∂(normalQuotientHaar hN μG μN)
        = ∫⁻ x : G ⧸ N, (⨆ φ : I, q φ x) ∂(normalQuotientHaar hN μG μN) :=
          lintegral_congr (normalQuotientLIntegral_indicator_isOpen_eq_iSup hN μN hU)
    _ = ⨆ φ : I, ∫⁻ x : G ⧸ N, q φ x ∂(normalQuotientHaar hN μG μN) :=
          lintegral_iSup_of_directed_continuous (fun φ ↦ ENNReal.continuous_ofReal.comp
            (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN φ.val.continuous
              φ.val.hasCompactSupport)) hq_dir
    _ = ⨆ φ : I, ∫⁻ g : G, ENNReal.ofReal (φ.val g) ∂μG := by
          refine iSup_congr fun φ ↦ ?_
          have hq_int : Integrable (normalQuotientIntegral μN (⇑φ.val))
              (normalQuotientHaar hN μG μN) :=
            (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN φ.val.continuous
              φ.val.hasCompactSupport).integrable_of_hasCompactSupport
              (hasCompactSupport_normalQuotientIntegral hN μN φ.val.hasCompactSupport)
          rw [← ofReal_integral_eq_lintegral_ofReal hq_int
              (ae_of_all _ (normalQuotientIntegral_nonneg μN fun g ↦ (φ.property g).1)),
            integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN (f := ⇑φ.val)
              φ.val.continuous φ.val.hasCompactSupport]
          exact ofReal_integral_eq_lintegral_ofReal (f := ⇑φ.val)
            (φ.val.continuous.integrable_of_hasCompactSupport φ.val.hasCompactSupport)
            (ae_of_all _ fun g ↦ (φ.property g).1)
    _ = μG U := by
          refine le_antisymm (iSup_le fun φ ↦ ?_) ?_
          · rw [← lintegral_indicator_one hU.measurableSet]
            refine lintegral_mono fun g ↦ ?_
            by_cases hg : g ∈ U
            · simpa [hg] using ENNReal.ofReal_le_one.mpr (by simpa [hg] using (φ.property g).2)
            · have hle : φ.val g ≤ 0 := by simpa [hg] using (φ.property g).2
              simpa [hg] using (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_zero
          · rw [hU.measure_eq_iSup_isCompact μG]
            refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hKc ↦ ?_
            obtain ⟨f, hf_one, hf_zero, hf_supp, hf_Icc⟩ :=
              exists_continuous_one_zero_of_isCompact hKc hU.isClosed_compl
                (Set.disjoint_compl_right_iff_subset.mpr hKU)
            let φ : I := ⟨⟨f, hf_supp⟩, fun g ↦ ⟨(hf_Icc g).1,
              by_cases (fun hg : g ∈ U ↦ by simp [hg, (hf_Icc g).2])
                (fun hg ↦ by simp [hg, hf_zero hg])⟩⟩
            refine le_iSup_of_le φ ?_
            rw [← lintegral_indicator_one hKc.isClosed.measurableSet]
            refine lintegral_mono fun g ↦ ?_
            by_cases hg : g ∈ K
            · rw [Set.indicator_of_mem hg, Pi.one_apply]
              change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f g)
              simp [hf_one hg]
            · simp [hg]

/-- **Null-set transfer**: if `A ⊆ G` has `μG A = 0`, then for `normalQuotientHaar`-a.e.
`x : G ⧸ N`, the fiber `{s : N | Quotient.out x * (s : G) ∈ A}` has `μN`-measure zero. -/
theorem ae_measure_coset_eq_zero (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular]
    [μN.IsHaarMeasure] {A : Set G} (hA : μG A = 0) :
    ∀ᵐ x ∂(normalQuotientHaar hN μG μN), μN {s : N | Quotient.out x * (s : G) ∈ A} = 0 := by
  have hU_exists : ∀ n : ℕ, ∃ U : Set G, A ⊆ U ∧ IsOpen U ∧ μG U < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun n ↦ Set.exists_isOpen_lt_of_lt A _ (hA ▸ ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  choose U hAU hU_open hU_lt using hU_exists
  let F : ℕ → G ⧸ N → ℝ≥0∞ := fun n ↦ normalQuotientLIntegral μN ((U n).indicator 1)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (lowerSemicontinuous_normalQuotientLIntegral_indicator_isOpen hN μN (hU_open n)).measurable
  let Ginf : G ⧸ N → ℝ≥0∞ := fun x ↦ ⨅ n, F n x
  have hGinf_zero : ∫⁻ x : G ⧸ N, Ginf x ∂(normalQuotientHaar hN μG μN) = 0 := by
    refine le_antisymm ?_ zero_le
    have hbound : ∀ n : ℕ,
        ∫⁻ x : G ⧸ N, Ginf x ∂(normalQuotientHaar hN μG μN) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      calc
        ∫⁻ x : G ⧸ N, Ginf x ∂(normalQuotientHaar hN μG μN)
            ≤ ∫⁻ x : G ⧸ N, F n x ∂(normalQuotientHaar hN μG μN) :=
              lintegral_mono fun x ↦ iInf_le (fun k ↦ F k x) n
        _ = μG (U n) := lintegral_normalQuotientLIntegral_indicator_isOpen hN μG μN (hU_open n)
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hU_lt n).le
    exact ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall hbound)
  filter_upwards [(lintegral_eq_zero_iff (Measurable.iInf hF_meas)).mp hGinf_zero] with x hx
  change Ginf x = 0 at hx
  refine le_antisymm ?_ zero_le
  rw [← hx]
  refine le_iInf fun n ↦ ?_
  rw [show F n x = μN {s : N | Quotient.out x * (s : G) ∈ U n} from
    normalQuotientLIntegral_indicator_one μN (hU_open n).measurableSet x]
  exact measure_mono fun s hs ↦ hAU n hs

/-- Transfer of `μG`-almost-everywhere properties to `normalQuotientHaar`-almost every
`N`-coset. -/
theorem ae_of_ae_normalQuotientHaar (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    {P : G → Prop} (hP : ∀ᵐ g ∂μG, P g) :
    ∀ᵐ x ∂(normalQuotientHaar hN μG μN), ∀ᵐ s : N ∂μN, P (Quotient.out x * (s : G)) := by
  filter_upwards [ae_measure_coset_eq_zero hN μG μN (ae_iff.mp hP)]
    with x hx
  rwa [ae_iff]

/-- **Local null-set pullback**: without assuming σ-finiteness of `G`, the preimage in `G` of any
`normalQuotientHaar`-null subset of `G ⧸ N` is locally `μG`-null. -/
theorem Measure.isLocallyNull_preimage_mk_of_measure_eq_zero (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular]
    [μN.IsHaarMeasure] {T : Set (G ⧸ N)} (hT : normalQuotientHaar hN μG μN T = 0) :
    μG.IsLocallyNull ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' T) := by
  let ν := normalQuotientHaar hN μG μN
  have : ν.Regular := normalQuotientHaar_regular hN μG μN
  rw [Measure.isLocallyNull_iff_isCompact]
  intro K hKc
  choose V hVc hVnhds using fun g : G ↦ exists_compact_mem_nhds g
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun g ↦ interior (V g))
    (fun _ ↦ isOpen_interior) fun g _ ↦
      mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr (hVnhds g)⟩
  let W : Set G := ⋃ g ∈ t, interior (V g)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hW_fin : μG W < ∞ :=
    (measure_mono (iUnion₂_mono fun _ _ ↦ interior_subset)).trans_lt
      (t.isCompact_biUnion fun g _ ↦ hVc g).measure_lt_top
  let g : G ⧸ N → ℝ≥0∞ := normalQuotientLIntegral μN (W.indicator 1)
  have hg_meas : Measurable g :=
    (lowerSemicontinuous_normalQuotientLIntegral_indicator_isOpen hN μN hW_open).measurable
  have hg_int : ∫⁻ x, g x ∂ν = μG W :=
    lintegral_normalQuotientLIntegral_indicator_isOpen hN μG μN hW_open
  have h_anti_tend : Tendsto (fun M : ℕ ↦ ∫⁻ x, (g x - min (g x) M) ∂ν) atTop (𝓝 0) := by
    have h0 : ∫⁻ x, (g x - min (g x) (0 : ℕ)) ∂ν ≠ ∞ :=
      ne_top_of_le_ne_top (hg_int ▸ hW_fin.ne) (lintegral_mono fun _ ↦ tsub_le_self)
    have h_pt : ∀ᵐ x ∂ν, Tendsto (fun M : ℕ ↦ g x - min (g x) M) atTop (𝓝 0) := by
      filter_upwards [ae_lt_top hg_meas (hg_int ▸ hW_fin.ne)] with x hx
      obtain ⟨M₀, hM₀⟩ := ENNReal.exists_nat_gt hx.ne
      exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ by
        rw [min_eq_left (hM₀.le.trans (Nat.cast_le.mpr hM)), tsub_self]
    simpa using lintegral_tendsto_of_tendsto_of_antitone
      (fun M ↦ (hg_meas.sub (hg_meas.min measurable_const)).aemeasurable)
      (ae_of_all _ fun x m n hmn ↦ tsub_le_tsub_left (min_le_min_left _ (Nat.cast_le.mpr hmn)) _)
      h0 h_pt
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
  by_cases hε_top : ε = ∞
  · simp [hε_top]
  · have hε_pos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε.toReal / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos hε_pos)
    obtain ⟨M, hM⟩ :=
      ((tendsto_order.mp h_anti_tend).2 (ENNReal.ofReal (ε.toReal / 2)) hhalf_pos).exists
    let δ : ℝ≥0∞ := ENNReal.ofReal (ε.toReal / (2 * ((M : ℝ) + 1)))
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (div_pos hε_pos (by positivity))
    obtain ⟨V₀, hTV₀, hV₀_open, hV₀_lt⟩ := Set.exists_isOpen_lt_of_lt T δ (hT ▸ hδ_pos)
    let U : Set G := (QuotientGroup.mk : G → G ⧸ N) ⁻¹' V₀
    have hUW_open : IsOpen (U ∩ W) := (hV₀_open.preimage QuotientGroup.continuous_mk).inter hW_open
    have h_pt_le : ∀ x : G ⧸ N, normalQuotientLIntegral μN ((U ∩ W).indicator 1) x ≤
        V₀.indicator (fun _ ↦ (M : ℝ≥0∞)) x + (g x - min (g x) M) := by
      intro x
      by_cases hx : x ∈ V₀
      · rw [Set.indicator_of_mem hx]
        have h1 : normalQuotientLIntegral μN ((U ∩ W).indicator 1) x ≤ g x :=
          lintegral_mono fun s ↦ Set.indicator_le_indicator_of_subset Set.inter_subset_right
            (fun _ ↦ zero_le) _
        have h2 : g x ≤ (M : ℝ≥0∞) + (g x - min (g x) M) :=
          le_trans le_add_tsub (add_le_add_left (min_le_right (g x) M) (g x - min (g x) M))
        exact h1.trans h2
      · have hzero : normalQuotientLIntegral μN ((U ∩ W).indicator 1) x = 0 := by
          rw [normalQuotientLIntegral_def]
          have hs0 : ∀ s : N, (U ∩ W).indicator (1 : G → ℝ≥0∞) (Quotient.out x * (s : G)) = 0 :=
            fun s ↦ Set.indicator_of_notMem (fun hmem ↦ hx (by
              have hmk : ((Quotient.out x * (s : G) : G) : G ⧸ N) = x := by
                rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
                  (QuotientGroup.eq_one_iff (s : G)).mpr s.property, mul_one]
              simpa [U, hmk] using hmem.1)) _
          simp [hs0]
        rw [hzero]; exact zero_le
    have hM_mul : (M : ℝ≥0∞) * ν V₀ ≤ ENNReal.ofReal (ε.toReal / 2) := by
      calc
        (M : ℝ≥0∞) * ν V₀ ≤ ((M : ℝ≥0∞) + 1) * δ :=
          mul_le_mul le_self_add hV₀_lt.le zero_le zero_le
        _ = ENNReal.ofReal (((M : ℝ) + 1) * (ε.toReal / (2 * ((M : ℝ) + 1)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (Nat.cast_nonneg M) zero_le_one,
            ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (ε.toReal / 2) := by
          have hne : (M : ℝ) + 1 ≠ 0 := by positivity
          congr 1; field_simp [hne]
    calc
      μG (((QuotientGroup.mk : G → G ⧸ N) ⁻¹' T) ∩ K)
          ≤ μG (U ∩ W) := measure_mono (Set.inter_subset_inter (Set.preimage_mono hTV₀) ht)
      _ = ∫⁻ x, normalQuotientLIntegral μN ((U ∩ W).indicator 1) x ∂ν :=
          (lintegral_normalQuotientLIntegral_indicator_isOpen hN μG μN hUW_open).symm
      _ ≤ ∫⁻ x, (V₀.indicator (fun _ ↦ (M : ℝ≥0∞)) x + (g x - min (g x) M)) ∂ν :=
          lintegral_mono h_pt_le
      _ = (M : ℝ≥0∞) * ν V₀ + ∫⁻ x, (g x - min (g x) M) ∂ν := by
          rw [lintegral_add_left (measurable_const.indicator hV₀_open.measurableSet),
            lintegral_indicator hV₀_open.measurableSet, setLIntegral_const]
      _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add hM_mul hM.le
      _ = 0 + ε := by
          rw [zero_add, ← ENNReal.ofReal_add (half_pos hε_pos).le (half_pos hε_pos).le, add_halves,
            ENNReal.ofReal_toReal hε_top]

/-- **Local almost-everywhere pullback**: without assuming σ-finiteness of `G`, any property
holding `normalQuotientHaar`-almost everywhere on `G ⧸ N` pulls back to a property holding
locally `μG`-almost everywhere on `G`. -/
theorem locallyAE_of_ae_quotient (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] {Q : G ⧸ N → Prop}
    (hQ : ∀ᵐ x ∂(normalQuotientHaar hN μG μN), Q x) :
    LocallyAE (fun g : G ↦ Q (g : G ⧸ N)) μG :=
  Measure.isLocallyNull_preimage_mk_of_measure_eq_zero hN μG μN (ae_iff.mp hQ)

end OpenAndNull

/-! ### `L¹` Weil quotient integral formula -/

section WeilL1

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [N.Normal] [MeasurableSpace (G ⧸ N)]
  [BorelSpace (G ⧸ N)] [NormedSpace ℝ E] [CompleteSpace E] in
private lemma ae_tendsto_of_lintegral_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → E} (hf : Integrable f μ) {φ : ℕ → α → E}
    (hφ_int : ∀ n, Integrable (φ n) μ)
    (hφ_err : ∀ n, ∫⁻ g, ‖f g - φ n g‖ₑ ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ g ∂μ, Tendsto (fun n ↦ φ n g) atTop (𝓝 (f g)) := by
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hsub_meas : ∀ n, AEMeasurable (fun g ↦ ‖f g - φ n g‖ₑ) μ := fun n ↦
    (hf.aestronglyMeasurable.sub (hφ_int n).aestronglyMeasurable).eNorm
  have hsum_int : ∫⁻ g, (∑' n, ‖f g - φ n g‖ₑ) ∂μ < ∞ := by
    rw [lintegral_tsum hsub_meas]; exact lt_of_le_of_lt (tsum_le_tsum hφ_err) hgeom
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hsub_meas) hsum_int.ne] with g hg
  have hen : Tendsto (fun n ↦ ‖f g - φ n g‖ₑ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hg.ne
  have hreal : Tendsto (fun n ↦ ‖f g - φ n g‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, toReal_eNorm] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(tendsto_order.mp hreal).2 ε hε] with n hn
  rwa [dist_comm, dist_eq_norm]

omit [T2Space G] [CompleteSpace E] in
private lemma exists_hasCompactSupport_lintegral_sub_le_locallyCompact {μG : Measure G}
    [μG.Regular] {f : G → E} (hf : Integrable f μG) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : G → E, HasCompactSupport φ ∧ ∫⁻ g, ‖f g - φ g‖ₑ ∂μG ≤ ε ∧
      Continuous φ ∧ Integrable φ μG := by
  obtain ⟨φ, hφ_supp, hφ_lp, hφ_cont, hφ_mem⟩ :=
    (memLp_one_iff_integrable.mpr hf).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      ENNReal.one_ne_top hε
  refine ⟨φ, hφ_supp, ?_, hφ_cont, memLp_one_iff_integrable.mp hφ_mem⟩
  rwa [eLpNorm_one_eq_lintegral_eNorm
    ((memLp_one_iff_integrable.mpr hf).sub hφ_mem).aestronglyMeasurable] at hφ_lp

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma exists_normalQuotientLIntegral_majorant {μG : Measure G} {f : G → E}
    (hf : Integrable f μG) (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure]
    {φ : ℕ → G → E} (hφ_cont : ∀ n, Continuous (φ n))
    (hφ_supp : ∀ n, HasCompactSupport (φ n)) (hφ_int : ∀ n, Integrable (φ n) μG)
    (hφ_err : ∀ n, ∫⁻ g, ‖f g - φ n g‖ₑ ∂μG ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∃ M : G → ℝ≥0∞, Measurable M ∧ (∀ n g, ‖φ n g‖ₑ ≤ M g) ∧
      Measurable (normalQuotientLIntegral μN M) ∧
      ∫⁻ x, normalQuotientLIntegral μN M x ∂(normalQuotientHaar hN μG μN) < ∞ := by
  have : (normalQuotientHaar hN μG μN).Regular := normalQuotientHaar_regular hN μG μN
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num)
  let ψ : ℕ → G → E := fun k ↦ match k with
    | 0 => φ 0
    | n + 1 => φ (n + 1) - φ n
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦ by
    cases k with
    | zero => exact hφ_cont 0
    | succ n => exact (hφ_cont (n + 1)).sub (hφ_cont n)
  have hψ_supp : ∀ k, HasCompactSupport (ψ k) := fun k ↦ by
    cases k with
    | zero => exact hφ_supp 0
    | succ n => exact (hφ_supp (n + 1)).sub (hφ_supp n)
  let M : G → ℝ≥0∞ := fun g ↦ ∑' k, ‖ψ k g‖ₑ
  have hφ_le_M : ∀ (n : ℕ) (g : G), ‖φ n g‖ₑ ≤ M g := by
    intro n g
    have htele : φ n g = ∑ k ∈ Finset.range (n + 1), ψ k g := by
      induction n with
      | zero => simp [ψ]
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [ψ]
    rw [htele]; exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
  have hψ_sum_lt_top : ∑' k, ∫⁻ g, ‖ψ k g‖ₑ ∂μG < ∞ := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine ENNReal.add_lt_top.mpr ⟨(hφ_int 0).hasFiniteIntegral, ?_⟩
    have hstep : ∀ n : ℕ, ∫⁻ g, ‖ψ (n + 1) g‖ₑ ∂μG ≤
        (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      intro n
      have htri : ∀ g, ‖ψ (n + 1) g‖ₑ ≤ ‖f g - φ n g‖ₑ + ‖f g - φ (n + 1) g‖ₑ := fun g ↦ by
        rw [show ψ (n + 1) g = (f g - φ n g) - (f g - φ (n + 1) g) by simp [ψ]]; exact eNorm_sub_le
      calc
        ∫⁻ g, ‖ψ (n + 1) g‖ₑ ∂μG
            ≤ ∫⁻ g, (‖f g - φ n g‖ₑ + ‖f g - φ (n + 1) g‖ₑ) ∂μG := lintegral_mono htri
        _ = ∫⁻ g, ‖f g - φ n g‖ₑ ∂μG + ∫⁻ g, ‖f g - φ (n + 1) g‖ₑ ∂μG :=
              lintegral_add_left'
                (hf.aestronglyMeasurable.sub (hφ_int n).aestronglyMeasurable).eNorm _
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ (n + 1) := add_le_add (hφ_err n) (hφ_err (n + 1))
    refine lt_of_le_of_lt (tsum_le_tsum hstep) ?_
    rw [tsum_add, ENNReal.tsum_geometric_add_one]
    exact ENNReal.add_lt_top.mpr ⟨hgeom, ENNReal.mul_lt_top (by norm_num)
      (ENNReal.inv_lt_top.mpr (by norm_num))⟩
  let qψ : ℕ → G ⧸ N → ℝ≥0∞ :=
    fun k x ↦ ENNReal.ofReal (normalQuotientIntegral μN (fun g ↦ ‖ψ k g‖) x)
  have hqψ_meas : ∀ k, Measurable (qψ k) := fun k ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN (hψ_cont k).norm
        (hψ_supp k).norm)).measurable
  have hqM_eq : ∀ x : G ⧸ N, normalQuotientLIntegral μN M x = ∑' k, qψ k x := by
    intro x
    rw [normalQuotientLIntegral_tsum μN fun k ↦
      ((hψ_cont k).comp
        (continuous_const.mul continuous_subtypeVal)).eNorm.measurable.aemeasurable]
    refine tsum_congr fun k ↦ ?_
    have hint :=
      integrable_cosetRestrict hN μN (hψ_cont k).norm (hψ_supp k).norm (Quotient.out x)
    dsimp only [qψ]
    rw [normalQuotientIntegral_def,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simp [normalQuotientLIntegral_def, ofReal_norm]
  have hqM_meas : Measurable (normalQuotientLIntegral μN M) :=
    (funext hqM_eq) ▸ Measurable.tsum hqψ_meas
  have hqM_int : ∫⁻ x, normalQuotientLIntegral μN M x ∂(normalQuotientHaar hN μG μN) < ∞ := by
    rw [lintegral_congr hqM_eq, lintegral_tsum fun k ↦ (hqψ_meas k).aemeasurable]
    have hterm : ∀ k, ∫⁻ x, qψ k x ∂(normalQuotientHaar hN μG μN) = ∫⁻ g, ‖ψ k g‖ₑ ∂μG := by
      intro k
      have hq_int := (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN
        (hψ_cont k).norm (hψ_supp k).norm).integrable_of_hasCompactSupport
        (μ := normalQuotientHaar hN μG μN)
        (hasCompactSupport_normalQuotientIntegral hN μN (hψ_supp k).norm)
      dsimp only [qψ]
      rw [← ofReal_integral_eq_lintegral_ofReal hq_int
        (ae_of_all _ (normalQuotientIntegral_nonneg μN fun _ ↦ norm_nonneg _)),
        integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN (hψ_cont k).norm
          (hψ_supp k).norm,
        ofReal_integral_eq_lintegral_ofReal
          ((hψ_cont k).norm.integrable_of_hasCompactSupport (hψ_supp k).norm)
          (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simp [ofReal_norm]
    simp_rw [hterm]; exact hψ_sum_lt_top
  exact ⟨M, Measurable.tsum fun k ↦ (hψ_cont k).eNorm.measurable, hφ_le_M, hqM_meas, hqM_int⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [N.Normal] [MeasurableSpace (G ⧸ N)]
  [BorelSpace (G ⧸ N)] [CompleteSpace E] in
private lemma integrable_and_tendsto_integral_of_enorm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → E} {f : α → E} {B : α → ℝ≥0∞}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hB_meas : Measurable B) (hB_fin : ∫⁻ a, B a ∂μ < ∞)
    (hF_le : ∀ n a, ‖F n a‖ₑ ≤ B a)
    (h_conv : ∀ᵐ a ∂μ, Tendsto (fun n ↦ F n a) atTop (𝓝 (f a))) :
    Integrable f μ ∧ Tendsto (fun n ↦ ∫ a, F n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  have hB_int : Integrable (fun a ↦ (B a).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hB_meas.aemeasurable hB_fin.ne
  have hae_B_fin : ∀ᵐ a ∂μ, B a < ∞ := ae_lt_top hB_meas hB_fin.ne
  have hbound : ∀ n, ∀ᵐ a ∂μ, ‖F n a‖ ≤ (B a).toReal := by
    intro n; filter_upwards [hae_B_fin] with a ha
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono ha.ne (hF_le n a)
  have hf_bound : ∀ᵐ a ∂μ, ‖f a‖ ≤ (B a).toReal := by
    filter_upwards [h_conv, hae_B_fin] with a hlim ha
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun n ↦ ?_)
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono ha.ne (hF_le n a)
  exact ⟨hB_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hF_meas h_conv) hf_bound,
    tendsto_integral_of_dominated_convergence (fun a ↦ (B a).toReal) hF_meas hB_int hbound h_conv⟩

private theorem integrable_normal_weil_aux {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hN : IsClosed (N : Set G)) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular]
    [μN.IsHaarMeasure] :
    (∀ᵐ x ∂(normalQuotientHaar hN μG μN),
        Integrable (fun s : N ↦ f (Quotient.out x * (s : G))) μN) ∧
      Integrable (normalQuotientIntegral μN f) (normalQuotientHaar hN μG μN) ∧
      ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(normalQuotientHaar hN μG μN) =
        ∫ g : G, f g ∂μG := by
  let ν := normalQuotientHaar hN μG μN
  have : ν.Regular := normalQuotientHaar_regular hN μG μN
  have h2_ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ φ : G → E, HasCompactSupport φ ∧
      ∫⁻ g, ‖f g - φ g‖ₑ ∂μG ≤ (2⁻¹ : ℝ≥0∞) ^ n ∧ Continuous φ ∧ Integrable φ μG := fun n ↦
    exists_hasCompactSupport_lintegral_sub_le_locallyCompact hf (pow_ne_zero n h2_ne)
  choose φ hφ_supp hφ_err hφ_cont hφ_int using hex
  have hae_conv_fiber : ∀ᵐ x ∂ν, ∀ᵐ s : N ∂μN,
      Tendsto (fun n ↦ φ n (Quotient.out x * (s : G))) atTop
        (𝓝 (f (Quotient.out x * (s : G)))) :=
    ae_of_ae_normalQuotientHaar hN μG μN
      (P := fun g ↦ Tendsto (fun n ↦ φ n g) atTop (𝓝 (f g)))
      (ae_tendsto_of_lintegral_sub_le hf hφ_int hφ_err)
  obtain ⟨M, hM_meas, hφ_le_M, hqM_meas, hqM_int⟩ :=
    exists_normalQuotientLIntegral_majorant hf hN μN hφ_cont hφ_supp hφ_int hφ_err
  have hfiber_both : ∀ᵐ x ∂ν,
      Integrable (fun s : N ↦ f (Quotient.out x * (s : G))) μN ∧
        Tendsto (fun n ↦ normalQuotientIntegral μN (φ n) x) atTop
          (𝓝 (normalQuotientIntegral μN f x)) := by
    filter_upwards [hae_conv_fiber, ae_lt_top hqM_meas hqM_int.ne] with x hx_conv hx_fin
    exact integrable_and_tendsto_integral_of_enorm_le
      (fun n ↦ (integrable_cosetRestrict hN μN (hφ_cont n) (hφ_supp n)
        (Quotient.out x)).aestronglyMeasurable)
      (hM_meas.comp (continuous_const.mul continuous_subtypeVal).measurable) hx_fin
      (fun n _ ↦ hφ_le_M n _) hx_conv
  have hqφ_meas : ∀ n, AEStronglyMeasurable (normalQuotientIntegral μN (φ n)) ν := fun n ↦
    ((continuous_normalQuotientIntegral_of_hasCompactSupport hN μN (hφ_cont n)
      (hφ_supp n)).integrable_of_hasCompactSupport
      (hasCompactSupport_normalQuotientIntegral hN μN (hφ_supp n))).aestronglyMeasurable
  obtain ⟨hqf_int, htend_quot⟩ := integrable_and_tendsto_integral_of_enorm_le hqφ_meas hqM_meas
    hqM_int (fun n x ↦ (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun _ ↦ hφ_le_M n _)) (hfiber_both.mono fun _ h ↦ h.2)
  have htend_G : Tendsto (fun n ↦ ∫ g, φ n g ∂μG) atTop (𝓝 (∫ g, f g ∂μG)) := by
    have hnorm : Tendsto (fun n ↦ ‖∫ g, (f g - φ n g) ∂μG‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
      calc
        ‖∫ g, (f g - φ n g) ∂μG‖ ≤ (∫⁻ g, ‖f g - φ n g‖ₑ ∂μG).toReal := by
          rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono ((hf.sub (hφ_int n)).hasFiniteIntegral.ne)
            (eNorm_integral_le_lintegral_eNorm _)
        _ ≤ ((2⁻¹ : ℝ≥0∞) ^ n).toReal :=
          ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) (hφ_err n)
        _ = (2⁻¹ : ℝ) ^ n := by rw [ENNReal.toReal_pow]; norm_num
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(tendsto_order.mp hnorm).2 ε hε] with n hn
    rwa [dist_comm, dist_eq_norm, ← integral_sub hf (hφ_int n)]
  have heq_n : ∀ n, ∫ x, normalQuotientIntegral μN (φ n) x ∂ν = ∫ g, φ n g ∂μG := fun n ↦
    integral_normalQuotientIntegral_eq_of_hasCompactSupport_vector hN μG μN (hφ_cont n) (hφ_supp n)
  simp_rw [heq_n] at htend_quot
  exact ⟨hfiber_both.mono fun _ h ↦ h.1, hqf_int, tendsto_nhds_unique htend_quot htend_G⟩

/-- For any `f ∈ L¹(G, E)`, the fiber restriction `s ↦ f (Quotient.out x * s)` is `μN`-integrable
for `normalQuotientHaar`-almost every `x : G ⧸ N`. -/
theorem Integrable.ae_integrable_coset {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hN : IsClosed (N : Set G)) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular]
    [μN.IsHaarMeasure] :
    ∀ᵐ x ∂(normalQuotientHaar hN μG μN),
      Integrable (fun s : N ↦ f (Quotient.out x * (s : G))) μN :=
  (integrable_normal_weil_aux hf hN μN).1

/-- For any `f ∈ L¹(G, E)`, its orbit average `normalQuotientIntegral μN f` is integrable with
respect to `normalQuotientHaar`. -/
theorem Integrable.integrable_normalQuotientIntegral {μG : Measure G} {f : G → E}
    (hf : Integrable f μG) (hN : IsClosed (N : Set G)) (μN : Measure N) [μG.IsHaarMeasure]
    [μG.Regular] [μN.IsHaarMeasure] :
    Integrable (normalQuotientIntegral μN f) (normalQuotientHaar hN μG μN) :=
  (integrable_normal_weil_aux hf hN μN).2.1

/-- **Non-commutative normal-subgroup Weil `L¹` quotient integral formula**: for any real Banach
space `E` and any `f ∈ L¹(G, E)` (without σ-finiteness assumptions), integrating
`normalQuotientIntegral μN f` against `normalQuotientHaar` yields `∫ g, f g ∂μG`. -/
theorem Integrable.integral_normalQuotientIntegral_eq {μG : Measure G} {f : G → E}
    (hf : Integrable f μG) (hN : IsClosed (N : Set G)) (μN : Measure N) [μG.IsHaarMeasure]
    [μG.Regular] [μN.IsHaarMeasure] :
    ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(normalQuotientHaar hN μG μN) =
      ∫ g : G, f g ∂μG :=
  (integrable_normal_weil_aux hf hN μN).2.2

end WeilL1

/-! ### Concrete witnesses -/

section Witnesses

private noncomputable def tentFun (t : ℝ) : ℝ := max (1 - |t|) 0

private lemma continuous_tentFun : Continuous tentFun :=
  (continuous_const.sub continuous_abs).max continuous_const

private lemma tentFun_eq_zero_of_notMem_Icc {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) :
    tentFun t = 0 := by
  have habs : 1 ≤ |t| := by
    by_contra h; push Not at h
    exact ht (abs_lt.mp h |>.imp le_of_lt le_of_lt)
  simp [tentFun, sub_nonpos.mpr habs]

private lemma integral_tentFun : ∫ t : ℝ, tentFun t ∂volume = 1 := by
  have hsupp : Function.support tentFun ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht ↦ by
    by_contra h; exact ht (tentFun_eq_zero_of_notMem_Icc h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Set.Icc (-1 : ℝ) 1)
      (fun t ht ↦ Function.notMem_support.mp fun h ↦ ht (hsupp h)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-1 : ℝ)) (b := 0) (c := 1)
    (continuous_tentFun.intervalIntegrable _ _) (continuous_tentFun.intervalIntegrable _ _)
  have hL : ∫ x in (-1 : ℝ)..0, tentFun x = 1 / 2 := by
    have heq : Set.EqOn tentFun (fun x : ℝ ↦ 1 + x) (Set.uIcc (-1 : ℝ) 0) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      have hnn : 0 ≤ 1 + x := by linarith [hx.1]
      simp [tentFun, abs_of_nonpos hx.2, sub_neg_eq_add, hnn]
    have hadd := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 0)
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
      (continuous_const.intervalIntegrable (-1) 0) (continuous_id.intervalIntegrable (-1) 0)
    have hid : ∫ x in (-1 : ℝ)..0, x = -1 / 2 := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x ↦ by
        convert (HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)).div_const 2 using 1
        · ext t; simp
        · simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable _ _)]
      norm_num
    rw [intervalIntegral.integral_congr heq, hadd, hid]
    simp; norm_num
  have hR : ∫ x in (0 : ℝ)..1, tentFun x = 1 / 2 := by
    have heq : Set.EqOn tentFun (fun x : ℝ ↦ 1 - x) (Set.uIcc (0 : ℝ) 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hnn : 0 ≤ 1 - x := by linarith [hx.2]
      simp [tentFun, abs_of_nonneg hx.1, hnn]
    have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
      (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)
    have hid : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x ↦ by
        convert (HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)).div_const 2 using 1
        · ext t; simp
        · simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable _ _)]
      norm_num
    rw [intervalIntegral.integral_congr heq, hsub, hid]
    simp; norm_num
  linarith

private def toMultMeas : ℝ ≃ᵐ Multiplicative ℝ :=
  MeasurableEquiv.mk ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun _ h ↦ h) (fun _ h ↦ h)

private def toMultProdMeas : ℝ × ℝ ≃ᵐ Multiplicative (ℝ × ℝ) :=
  MeasurableEquiv.mk ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun _ h ↦ h) (fun _ h ↦ h)

private def toMultProdHomeo : (ℝ × ℝ) ≃ₜ Multiplicative (ℝ × ℝ) where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma integral_map_continuousMulEquiv {G H E : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : G ≃ₜ* H) (μ : Measure G) (f : H → E) :
    ∫ y : H, f y ∂Measure.map e μ = ∫ x : G, f (e x) ∂μ :=
  integral_map_equiv e.toHomeomorph.toMeasurableEquiv f

private def fstMultiplicativeHom : Multiplicative (ℝ × ℝ) →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).1
  map_one' := rfl
  map_mul' _ _ := rfl

private def secondFactorEquiv : Multiplicative ℝ ≃ₜ* fstMultiplicativeHom.ker where
  toFun y := ⟨Multiplicative.ofAdd (0, Multiplicative.toAdd y), rfl⟩
  invFun s := Multiplicative.ofAdd (Multiplicative.toAdd (s : Multiplicative (ℝ × ℝ))).2
  left_inv _ := rfl
  right_inv s := Subtype.ext (Multiplicative.toAdd.injective (Prod.ext s.property.symm rfl))
  map_mul' _ _ := Subtype.ext (Multiplicative.toAdd.injective (Prod.ext (add_zero 0).symm rfl))
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtypeVal

private def quotientFirstFactorEquiv :
    Multiplicative ℝ ≃ₜ* (Multiplicative (ℝ × ℝ) ⧸ fstMultiplicativeHom.ker) where
  toFun x := ((Multiplicative.ofAdd (Multiplicative.toAdd x, 0) : Multiplicative (ℝ × ℝ)) :
    Multiplicative (ℝ × ℝ) ⧸ fstMultiplicativeHom.ker)
  invFun := Quotient.lift (fun p : Multiplicative (ℝ × ℝ) ↦
    Multiplicative.ofAdd (Multiplicative.toAdd p).1) fun a b hab ↦ by
      have hs : Multiplicative.ofAdd (-(Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1) =
          (1 : Multiplicative ℝ) := QuotientGroup.leftRel_apply.mp hab
      exact congrArg Multiplicative.ofAdd
        (eq_of_neg_add_eq_zero (Multiplicative.toAdd.injective hs))
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun p ↦
    Quotient.sound (QuotientGroup.leftRel_apply.mpr
      (show fstMultiplicativeHom _ = 1 from Multiplicative.toAdd.injective (neg_add_cancel _)))
  map_mul' _ _ := Quotient.sound (QuotientGroup.leftRel_apply.mpr
    (show fstMultiplicativeHom _ = 1 from
      Multiplicative.toAdd.injective (by simp [fstMultiplicativeHom])))
  continuous_toFun := QuotientGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := Continuous.quotient_lift
    (f := fun p : Multiplicative (ℝ × ℝ) ↦ Multiplicative.ofAdd (Multiplicative.toAdd p).1)
    continuous_fst _

/-- **Concrete witness on `Multiplicative (ℝ × ℝ)` modulo `{1} × Multiplicative ℝ`**: with Lebesgue
measure on `ℝ × ℝ` and on the vertical kernel factor, `normalQuotientHaar` identifies with Lebesgue
measure on `Multiplicative ℝ`, and integrating the product tent function yields `1`. -/
theorem witness_multiplicative_prod_real :
    ∃ (N : Subgroup (Multiplicative (ℝ × ℝ))) (hN : IsClosed (N : Set (Multiplicative (ℝ × ℝ))))
      (μG : Measure (Multiplicative (ℝ × ℝ))) (μN : Measure N)
      (_ : μG.IsHaarMeasure) (_ : μN.IsHaarMeasure),
      let f : Multiplicative (ℝ × ℝ) → ℝ := fun p ↦
        max (1 - |(Multiplicative.toAdd p).1|) 0 * max (1 - |(Multiplicative.toAdd p).2|) 0
      (∀ x : ℝ, normalQuotientIntegral μN f
          ((Multiplicative.ofAdd (x, 0) : Multiplicative (ℝ × ℝ)) :
            Multiplicative (ℝ × ℝ) ⧸ N) = max (1 - |x|) 0) ∧
        ∫ q : Multiplicative (ℝ × ℝ) ⧸ N,
          normalQuotientIntegral μN f q ∂(normalQuotientHaar hN μG μN) = 1 := by
  let G := Multiplicative (ℝ × ℝ)
  let N : Subgroup G := fstMultiplicativeHom.ker
  have hN : IsClosed (N : Set G) := isClosed_singleton.preimage continuous_fst
  let μ₁ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
  have hμ₁ : μ₁.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hvolprod : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure volume volume
  let μG : Measure G := ((volume : Measure (ℝ × ℝ)) : Measure G)
  have hμG : μG.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure (ℝ × ℝ))
  let μN : Measure N := Measure.map secondFactorEquiv μ₁
  have hμN : μN.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ₁ secondFactorEquiv
  refine ⟨N, hN, μG, μN, hμG, hμN, ?_⟩
  dsimp only
  let f : G → ℝ := fun p ↦
    tentFun (Multiplicative.toAdd p).1 * tentFun (Multiplicative.toAdd p).2
  let ν : Measure (G ⧸ N) := Measure.map quotientFirstFactorEquiv μ₁
  have hν_haar : ν.IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map μ₁ quotientFirstFactorEquiv
  have hν_reg : ν.Regular := by
    have : SecondCountableTopology (G ⧸ N) := QuotientGroup.instSecondCountableTopology (N := N)
    infer_instance
  have hμ₁_map : μ₁ = Measure.map toMultMeas volume := by
    ext s hs; rw [Measure.map_apply toMultMeas.measurable hs]; rfl
  have hμG_map : μG = Measure.map toMultProdMeas volume := by
    ext s hs; rw [Measure.map_apply toMultProdMeas.measurable hs]; rfl
  have hweil_ν : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ q : G ⧸ N, normalQuotientIntegral μN φ q ∂ν = ∫ g : G, φ g ∂μG := by
    intro φ hφc hφs
    dsimp only [ν]; rw [integral_map_continuousMulEquiv]
    have hinner : ∀ x : Multiplicative ℝ,
        normalQuotientIntegral μN φ (quotientFirstFactorEquiv x) =
          ∫ y : ℝ, φ (Multiplicative.ofAdd (Multiplicative.toAdd x, y)) ∂volume := fun x ↦ by
      change normalQuotientIntegral μN φ
        ((Multiplicative.ofAdd (Multiplicative.toAdd x, 0) : G) : G ⧸ N) = _
      rw [normalQuotientIntegral_mk]
      dsimp only [N, μN]; rw [integral_map_continuousMulEquiv, hμ₁_map,
        integral_map_equiv toMultMeas]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hmul : Multiplicative.ofAdd (Multiplicative.toAdd x, (0 : ℝ)) *
          (secondFactorEquiv (toMultMeas y) : G) =
          Multiplicative.ofAdd (Multiplicative.toAdd x, y) := by
        change Multiplicative.ofAdd (Multiplicative.toAdd x, (0 : ℝ)) *
          Multiplicative.ofAdd ((0 : ℝ), y) = _
        rw [← ofAdd_add, Prod.mk_add_mk, add_zero, zero_add]
      dsimp only; rw [hmul]
    simp_rw [hinner]
    rw [hμ₁_map, integral_map_equiv toMultMeas, hμG_map, integral_map_equiv toMultProdMeas]
    change ∫ x : ℝ, (∫ y : ℝ, φ (Multiplicative.ofAdd (x, y)) ∂volume) ∂volume =
      ∫ p : ℝ × ℝ, φ (Multiplicative.ofAdd p) ∂volume
    have hcomp_int : Integrable (fun p : ℝ × ℝ ↦ φ (Multiplicative.ofAdd p))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (hφc.comp toMultProdHomeo.continuous).integrable_of_hasCompactSupport
        (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ)))
        (hφs.comp_homeomorph toMultProdHomeo)
    rw [Measure.volume_eq_prod]
    exact (integral_prod (fun p : ℝ × ℝ ↦ φ (Multiplicative.ofAdd p)) hcomp_int).symm
  have huniq : normalQuotientHaar hN μG μN = ν :=
    (normalQuotientHaar_unique hN μG μN ν hweil_ν).symm
  have hslice : ∀ x : ℝ, normalQuotientIntegral μN f
      ((Multiplicative.ofAdd (x, 0) : G) : G ⧸ N) = tentFun x := fun x ↦ by
    rw [normalQuotientIntegral_mk]
    dsimp only [N, μN]; rw [integral_map_continuousMulEquiv, hμ₁_map,
      integral_map_equiv toMultMeas]
    have hpt : ∀ y : ℝ, f (Multiplicative.ofAdd (x, (0 : ℝ)) *
        (secondFactorEquiv (toMultMeas y) : G)) = tentFun x * tentFun y := fun y ↦ by
      have hmul : Multiplicative.ofAdd (x, (0 : ℝ)) * (secondFactorEquiv (toMultMeas y) : G) =
          Multiplicative.ofAdd (x, y) := by
        change Multiplicative.ofAdd (x, (0 : ℝ)) * Multiplicative.ofAdd ((0 : ℝ), y) = _
        rw [← ofAdd_add, Prod.mk_add_mk, add_zero, zero_add]
      change f (Multiplicative.ofAdd (x, (0 : ℝ)) * (secondFactorEquiv (toMultMeas y) : G)) = _
      rw [hmul]; rfl
    simp_rw [hpt, integral_const_mul, integral_tentFun, mul_one]
  refine ⟨hslice, ?_⟩
  rw [huniq]; dsimp only [ν]; rw [integral_map_continuousMulEquiv, hμ₁_map,
    integral_map_equiv toMultMeas]
  change ∫ x : ℝ, normalQuotientIntegral μN f
    ((Multiplicative.ofAdd (x, 0) : G) : G ⧸ N) ∂volume = 1
  simp_rw [hslice]; exact integral_tentFun

/-- **Non-commutative concrete witness**: on the non-abelian locally compact group
`Multiplicative ℝ × GL (Fin 2) (ZMod 2)` modulo the non-abelian compact normal subgroup
`{1} × GL (Fin 2) (ZMod 2)` equipped with counting measure (mass `6`), `normalQuotientHaar`
identifies with Lebesgue measure on `Multiplicative ℝ`, and integrating the right-invariant tent
lift yields `6`. -/
theorem witness_noncommutative_normal_quotient :
    let _ : TopologicalSpace (GL (Fin 2) (ZMod 2)) := ⊥
    have _ : DiscreteTopology (GL (Fin 2) (ZMod 2)) := ⟨rfl⟩
    have _ : IsTopologicalGroup (GL (Fin 2) (ZMod 2)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let _ : MeasurableSpace (GL (Fin 2) (ZMod 2)) := ⊤
    have _ : BorelSpace (GL (Fin 2) (ZMod 2)) := ⟨borel_eq_top_of_discrete.symm⟩
    have _ : DiscreteMeasurableSpace (GL (Fin 2) (ZMod 2)) := ⟨fun _ ↦ trivial⟩
    let G := Multiplicative ℝ × GL (Fin 2) (ZMod 2)
    let N : Subgroup G := (MonoidHom.fst (Multiplicative ℝ) (GL (Fin 2) (ZMod 2))).ker
    let hN : IsClosed (N : Set G) := isClosed_singleton.preimage continuous_fst
    let μ₁ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
    let μG : Measure G := Measure.prod μ₁ (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
    have : μ₁.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
    have : (Measure.count : Measure (GL (Fin 2) (ZMod 2))).IsHaarMeasure :=
      Measure.count_isHaarMeasure
    have : μG.IsHaarMeasure :=
      Measure.prod.instIsHaarMeasure μ₁ (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
    ∃ (μN : Measure N) (_ : μN.IsHaarMeasure),
      let f : G → ℝ := fun g ↦ max (1 - |Multiplicative.toAdd g.1|) 0
      (∃ a b : G, a * b ≠ b * a) ∧
        (∀ x : ℝ, normalQuotientIntegral μN f
            ((Multiplicative.ofAdd x, (1 : GL (Fin 2) (ZMod 2))) : G ⧸ N) =
            6 * max (1 - |x|) 0) ∧
        ∫ q : G ⧸ N, normalQuotientIntegral μN f q ∂(normalQuotientHaar hN μG μN) = 6 := by
  intro _ _ _ _ _ _ G N hN μ₁ μG _ _ _
  have hμ₁ : μ₁.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hcnt : (Measure.count : Measure (GL (Fin 2) (ZMod 2))).IsHaarMeasure :=
    Measure.count_isHaarMeasure
  have hμG : μG.IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure μ₁ (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
  let nonCommKernelEquiv : GL (Fin 2) (ZMod 2) ≃ₜ* N :=
    { toFun := fun u ↦ ⟨(1, u), rfl⟩
      invFun := fun s ↦ (s : G).2
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ Subtype.ext (Prod.ext s.property.symm rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl)
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtypeVal }
  let nonCommQuotientEquiv : Multiplicative ℝ ≃ₜ* (G ⧸ N) :=
    { toFun := fun x ↦ (((x, (1 : GL (Fin 2) (ZMod 2))) : G) : G ⧸ N)
      invFun := Quotient.lift (fun g : G ↦ g.1)
        fun _ _ hab ↦ inv_mul_eq_one.mp (QuotientGroup.leftRel_apply.mp hab)
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H g =>
          change (((g.1, (1 : GL (Fin 2) (ZMod 2))) : G) : G ⧸ N) = (g : G ⧸ N)
          rw [QuotientGroup.eq]
          change ((g.1, (1 : GL (Fin 2) (ZMod 2))) : G)⁻¹ * g ∈ N
          rw [MonoidHom.mem_ker]; exact inv_mul_cancel g.1
      map_mul' := fun a b ↦ by
        change (((a * b, (1 : GL (Fin 2) (ZMod 2))) : G) : G ⧸ N) =
          (((a, (1 : GL (Fin 2) (ZMod 2))) * (b, (1 : GL (Fin 2) (ZMod 2))) : G) : G ⧸ N)
        rw [QuotientGroup.eq]
        change ((a * b, (1 : GL (Fin 2) (ZMod 2))) : G)⁻¹ *
          ((a, (1 : GL (Fin 2) (ZMod 2))) * (b, (1 : GL (Fin 2) (ZMod 2)))) ∈ N
        rw [MonoidHom.mem_ker]; simp
      continuous_toFun := QuotientGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)
      continuous_invFun := Continuous.quotient_lift (f := fun g : G ↦ g.1) continuous_fst _ }
  let μN : Measure N :=
    Measure.map nonCommKernelEquiv (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
  have hμN : μN.IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
      nonCommKernelEquiv
  refine ⟨μN, hμN, ?_⟩
  dsimp only
  let f : G → ℝ := fun g ↦ tentFun (Multiplicative.toAdd g.1)
  have hnoncomm : ∃ a b : G, a * b ≠ b * a := by
    let m₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let m₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
    let u₁ : GL (Fin 2) (ZMod 2) := ⟨m₁, m₁, by decide, by decide⟩
    let u₂ : GL (Fin 2) (ZMod 2) := ⟨m₂, m₂, by decide, by decide⟩
    refine ⟨(1, u₁), (1, u₂), fun heq ↦ ?_⟩
    have hval : (u₁ * u₂).val 0 0 = (u₂ * u₁).val 0 0 :=
      congrArg (fun p : G ↦ p.2.val 0 0) heq
    revert hval; decide
  have hμ₁_map : μ₁ = Measure.map toMultMeas volume := by
    ext s hs; rw [Measure.map_apply toMultMeas.measurable hs]; rfl
  let ν : Measure (G ⧸ N) := Measure.map nonCommQuotientEquiv μ₁
  have hν_haar : ν.IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map μ₁ nonCommQuotientEquiv
  have hμ₁_reg : μ₁.Regular := by
    let toMultHomeo : ℝ ≃ₜ Multiplicative ℝ :=
      ⟨⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_id, continuous_id⟩
    rw [hμ₁_map]
    exact Measure.Regular.map toMultHomeo
  have hν_reg : ν.Regular := Measure.Regular.map nonCommQuotientEquiv.toHomeomorph
  have hweil_ν : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ q : G ⧸ N, normalQuotientIntegral μN φ q ∂ν = ∫ g : G, φ g ∂μG := by
    intro φ hφc hφs
    dsimp only [ν]; rw [integral_map_continuousMulEquiv]
    have hinner : ∀ x : Multiplicative ℝ,
        normalQuotientIntegral μN φ (nonCommQuotientEquiv x) =
          ∫ u : GL (Fin 2) (ZMod 2), φ (x, u) ∂Measure.count := fun x ↦ by
      change normalQuotientIntegral μN φ (((x, (1 : GL (Fin 2) (ZMod 2))) : G) : G ⧸ N) = _
      rw [normalQuotientIntegral_mk]
      dsimp only [N, μN]; rw [integral_map_continuousMulEquiv]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hmul : ((x, (1 : GL (Fin 2) (ZMod 2))) : G) * (nonCommKernelEquiv u : G) = (x, u) :=
        Prod.ext (mul_one x) (one_mul u)
      dsimp only; rw [hmul]
    simp_rw [hinner]
    have : SFinite μ₁ := by rw [hμ₁_map]; infer_instance
    exact (integral_prod φ (hφc.integrable_of_hasCompactSupport (μ := μG) hφs)).symm
  have huniq : normalQuotientHaar hN μG μN = ν :=
    (normalQuotientHaar_unique hN μG μN ν hweil_ν).symm
  have hf_inv : ∀ (g : G) (s : N), f (g * (s : G)) = f g := fun g s ↦ by
    have hs1 : (s : G).1 = 1 := s.property
    change tentFun (Multiplicative.toAdd (g.1 * (s : G).1)) = tentFun (Multiplicative.toAdd g.1)
    rw [hs1, mul_one]
  have : IsFiniteMeasure (Measure.count : Measure (GL (Fin 2) (ZMod 2))) :=
    ⟨Measure.count_apply_lt_top.mpr Set.finite_univ⟩
  have hker_meas : Measurable (nonCommKernelEquiv : GL (Fin 2) (ZMod 2) → N) :=
    ((continuous_const.prodMk continuous_id).subtype_mk _).measurable
  have hfinN :
      IsFiniteMeasure (Measure.map (nonCommKernelEquiv : GL (Fin 2) (ZMod 2) → N)
        (Measure.count : Measure (GL (Fin 2) (ZMod 2)))) :=
    Measure.isFiniteMeasure_map (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
      (f := (nonCommKernelEquiv : GL (Fin 2) (ZMod 2) → N))
  change IsFiniteMeasure μN at hfinN
  have hcard : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by decide
  have hmassN : μN.real Set.univ = 6 := by
    dsimp only [μN]
    rw [Measure.real_def, Measure.map_apply hker_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.count_apply MeasurableSet.univ]
    simp [hcard]
  have hslice : ∀ x : ℝ, normalQuotientIntegral μN f
      ((Multiplicative.ofAdd x, (1 : GL (Fin 2) (ZMod 2))) : G ⧸ N) = 6 * tentFun x := fun x ↦ by
    rw [normalQuotientIntegral_eq_const_mul_of_rightInvariant μN f hf_inv, descendCoset_mk, hmassN]
    rfl
  refine ⟨hnoncomm, hslice, ?_⟩
  rw [huniq]; dsimp only [ν]; rw [integral_map_continuousMulEquiv, hμ₁_map,
    integral_map_equiv toMultMeas]
  change ∫ x : ℝ, normalQuotientIntegral μN f
    ((Multiplicative.ofAdd x, (1 : GL (Fin 2) (ZMod 2))) : G ⧸ N) ∂volume = 6
  simp_rw [hslice, integral_const_mul, integral_tentFun, mul_one]

end Witnesses

end

end MeasureTheory
