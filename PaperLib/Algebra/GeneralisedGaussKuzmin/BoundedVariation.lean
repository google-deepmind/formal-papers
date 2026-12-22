module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
public import PaperLib.Dynamics.IntervalMap.BirkhoffCone
public import PaperLib.Dynamics.IntervalMap.GeneratingPartition

import PaperLib.Algebra.ContinuedFractions.Cylinders
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Bounded-Variation Spectral Gap and BV-vs-$L^1$ Correlation Decay for the Gauss Map

This module establishes the bounded-variation (BV) spectral gap for the classical Gauss–Kuzmin
normalized Markov operator `GenContFract.gaussMarkovOp` on
`BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`, and deduces exponential decay of correlations for
arbitrary bounded-variation observables against `L^1(GenContFract.gaussMeasure)`:

1. **Canonical closed-interval extension (`GenContFract.extIccGauss`)**: extends
   `w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ` to `[0, 1]` by setting `extIccGauss w 1` to
   the left limit of `w` at `1` (and `0` outside `[0, 1]`), preserving total variation
   `eVariationOn (extIccGauss w) (Icc 0 1) = eVariationOn w univ`, uniform norm, positivity,
   linearity, and constant `1`.
2. **BV Markov operator (`GenContFract.gaussMarkovCLM`) and Lasota–Yorke inequality**: defines
   `gaussMarkovCLM` on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`, proves positivity, fixed point
   `gaussMarkovCLM (const 1) = const 1`, expectation invariance under
   `Dynamics.restrictIcoMeasure gaussMeasure`, and the explicit Lasota–Yorke inequality with
   contraction factor `19 / 24 < 1`.
3. **Uniform covering lower bound (`GenContFract.gaussMarkovCLM_covering_lower_bound`)**: proves
   Liverani's uniform covering condition on finite collections of open subintervals of `(0, 1)` by
   embedding continued-fraction cylinders inside each interval.
4. **BV spectral gap and BV-vs-$L^1$ correlation decay**: applies
   `PaperLib.Dynamics.existsUnique_bv_eigenfunction_and_spectral_gap` to obtain the spectral gap
   for `gaussMarkovCLM` (`GenContFract.gaussMarkovCLM_spectral_gap`), and proves exponential decay
   of correlations for `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ` and for any `f : ℝ → ℝ` with
   `BoundedVariationOn f (Set.Icc 0 1)` against any `Integrable g gaussMeasure` across all `n : ℕ`.
5. **Non-vacuity witness**: verifies that `Set.indicator (Set.Icc 0 (1 / 2)) 1` has bounded
   variation on `[0, 1]` yet is discontinuous on `[0, 1]`.

## Main declarations

- `GenContFract.extIccGauss`, `GenContFract.eVariationOn_extIccGauss_Icc`: canonical closed-interval
  extension and exact variation preservation.
- `GenContFract.gaussMarkovLasotaYorkeConst`, `GenContFract.gaussMarkovCLM`,
  `GenContFract.gaussMarkovCLM_const_one`,
  `GenContFract.integral_gaussMarkovCLM_restrictIcoMeasure`,
  `GenContFract.variation_gaussMarkovCLM_le`, `GenContFract.gaussMarkovCLM_covering_lower_bound`:
  BV Markov operator, expectation invariance, Lasota–Yorke inequality (`ρ = 19 / 24`), and uniform
  covering bound.
- `GenContFract.gaussMarkovCLM_spectral_gap`: unique invariant BV eigenfunction `const 1` and
  exponential spectral gap on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`.
- `GenContFract.exists_abs_integral_comp_iterate_gaussMap_mul_sub_le_bv`,
  `GenContFract.exists_abs_integral_comp_iterate_gaussMap_mul_sub_le_of_boundedVariationOn`:
  BV-vs-$L^1(\mathrm{gaussMeasure})$ exponential decay of correlations for all `n : ℕ` and all
  `Integrable g gaussMeasure`.
- `GenContFract.stepIndicator_boundedVariationOn_Icc_and_not_continuousOn`: discontinuous BV
  witness separating BV correlation decay from Lipschitz correlation decay.
-/

public section

open Filter Function MeasureTheory Set Topology
open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation
open scoped ENNReal NNReal

namespace GenContFract

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

/-! ### 1. Canonical Closed-Interval Extension `extIccGauss` -/

section Extension

private noncomputable def extendIcoLocal (f : Set.Ico (0 : ℝ) 1 → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

private lemma measurable_extendIcoLocal {f : Set.Ico (0 : ℝ) 1 → ℝ} (hf : Measurable f) :
    Measurable (extendIcoLocal f) := fun s hs ↦ by
  have himg : MeasurableSet (Subtype.val '' (f ⁻¹' s)) :=
    (MeasurableEmbedding.subtypeVal (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
      ).measurableSet_image.mpr (hs.preimage hf)
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [show extendIcoLocal f ⁻¹' s = (Subtype.val '' (f ⁻¹' s)) ∪ (Set.Ico (0 : ℝ) 1)ᶜ by
      ext x; simp only [mem_preimage, mem_union, mem_image, mem_compl_iff]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · dsimp only [extendIcoLocal]; rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact ⟨fun h ↦ Or.inl ⟨⟨x, hx⟩, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨⟨_, _⟩, hfy, hyx⟩ ↦ by subst hyx; exact hfy) (absurd hx)⟩
      · dsimp only [extendIcoLocal]; rw [dite_eq_right_of_eq_false (eq_false hx)]
        exact ⟨fun _ ↦ Or.inr hx, fun _ ↦ h0⟩]
    exact himg.union measurableSet_Ico.compl
  · rw [show extendIcoLocal f ⁻¹' s = Subtype.val '' (f ⁻¹' s) by
      ext x; simp only [mem_preimage, mem_image]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · dsimp only [extendIcoLocal]; rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨_, _⟩, hfy, hyx⟩ ↦ by subst hyx; exact hfy⟩
      · dsimp only [extendIcoLocal]; rw [dite_eq_right_of_eq_false (eq_false hx)]
        exact ⟨fun h ↦ absurd h h0, fun ⟨⟨_, hy⟩, _, hyx⟩ ↦ absurd (hyx ▸ hy) hx⟩]
    exact himg

/-- Canonical extension of `w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ` to `ℝ`, agreeing with
`w` on `[0, 1)`, taking its left limit at `1`, and vanishing outside `[0, 1]`. -/
noncomputable def extIccGauss (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : ℝ) : ℝ :=
  if x = 1 then Function.leftLim (fun y ↦ if hy : y ∈ Set.Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) 1
  else if hx : x ∈ Set.Ico (0 : ℝ) 1 then w ⟨x, hx⟩ else 0

/-- Definitional unfolding of `GenContFract.extIccGauss`. -/
theorem extIccGauss_def (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : ℝ) :
    extIccGauss w x =
      if x = 1 then
        Function.leftLim (fun y ↦ if hy : y ∈ Set.Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) 1
      else if hx : x ∈ Set.Ico (0 : ℝ) 1 then w ⟨x, hx⟩ else 0 := by rfl

@[simp, grind =]
theorem extIccGauss_of_mem_Ico (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : extIccGauss w x = w ⟨x, hx⟩ := by
  simp [extIccGauss_def, hx, hx.2.ne]

@[simp, grind =]
theorem extIccGauss_one (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    extIccGauss w 1 =
      Function.leftLim (fun y ↦ if hy : y ∈ Set.Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) 1 := by
  simp [extIccGauss_def]

@[simp, grind =]
theorem extIccGauss_of_notMem_Icc (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : extIccGauss w x = 0 := by
  have hne : x ≠ 1 := fun h ↦ hx (by subst h; exact ⟨zero_le_one, le_rfl⟩)
  have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ hx (Ico_subset_Icc_self h)
  simp [extIccGauss_def, hne, hnot]

private lemma eVariationOn_extendIco_Ico (w : BV01) :
    eVariationOn (extendIcoLocal w) (Ico (0 : ℝ) 1) = eVariationOn w univ := by
  rw [← eVariationOn_subtype_eq (extendIcoLocal w) (Ico (0 : ℝ) 1)]
  exact eVariationOn.congr (f := fun x : Ico01 ↦ extendIcoLocal w x.val) (g := ⇑w)
    fun x _ ↦ by simp [extendIcoLocal, x.property]

private lemma nhdsWithin_Ico_one_eq : 𝓝[Ico (0 : ℝ) 1] (1 : ℝ) = 𝓝[<] 1 :=
  le_antisymm (nhdsWithin_mono 1 Ico_subset_Iio_self) (nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ico_self))

private lemma nhdsLT_one_neBot : (𝓝[<] (1 : ℝ)).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩

private lemma eventually_mem_Ico_nhdsLT : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ico (0 : ℝ) 1 :=
  Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ico_self

private lemma le_of_tendsto_nhdsLT {f : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f (𝓝[<] 1) (𝓝 a)) (hle : ∀ᶠ y in 𝓝[<] 1, f y ≤ b) : a ≤ b :=
  le_of_tendsto_of_frequently hf fun h ↦ nhdsLT_one_neBot.ne (Filter.empty_mem_iff_bot.mp
    (by filter_upwards [hle, h] with y h1 h2; exact absurd h1 h2))

private lemma ge_of_tendsto_nhdsLT {f : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f (𝓝[<] 1) (𝓝 a)) (hge : ∀ᶠ y in 𝓝[<] 1, b ≤ f y) : b ≤ a :=
  ge_of_tendsto_of_frequently hf fun h ↦ nhdsLT_one_neBot.ne (Filter.empty_mem_iff_bot.mp
    (by filter_upwards [hge, h] with y h1 h2; exact absurd h1 h2))

/-- Left-limit convergence of `extIccGauss w` to `extIccGauss w 1` as `x → 1⁻`. -/
theorem tendsto_extIccGauss_left (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    Tendsto (extIccGauss w) (𝓝[<] 1) (𝓝 (extIccGauss w 1)) := by
  have hbv : BoundedVariationOn (extendIcoLocal w) (Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, eVariationOn_extendIco_Ico]; exact w.eVariationOn_ne_top
  obtain ⟨_, hl⟩ := hbv.exists_tendsto_left 1
  rw [show Ico (0 : ℝ) 1 ∩ Iio 1 = Ico 0 1 from inter_eq_left.mpr Ico_subset_Iio_self,
    nhdsWithin_Ico_one_eq] at hl
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  have hlim : Function.leftLim (extendIcoLocal w) 1 = _ := leftLim_eq_of_tendsto hl
  rw [extIccGauss_one]
  change Tendsto (extIccGauss w) (𝓝[<] 1) (𝓝 (Function.leftLim (extendIcoLocal w) 1))
  rw [hlim]
  refine hl.congr' ?_
  filter_upwards [eventually_mem_Ico_nhdsLT] with y hy
  simp only [extendIcoLocal, hy, ↓reduceDIte, extIccGauss_of_mem_Ico w hy]

/-- On `[0, 1]`, `extIccGauss (const c)` equals `c`. -/
theorem extIccGauss_const (c : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extIccGauss (BoundedVariationFun.const c) x = c := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine tendsto_nhds_unique' nhdsLT_one_neBot (tendsto_extIccGauss_left _) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with y hy
    rw [extIccGauss_of_mem_Ico _ hy, BoundedVariationFun.const_apply]
  · rw [extIccGauss_of_mem_Ico _ ⟨hx.1, hx1⟩, BoundedVariationFun.const_apply]

/-- Additivity of `extIccGauss` on `ℝ`. -/
theorem extIccGauss_add (w₁ w₂ : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : ℝ) :
    extIccGauss (w₁ + w₂) x = extIccGauss w₁ x + extIccGauss w₂ x := by
  by_cases hx1 : x = 1
  · subst hx1
    refine tendsto_nhds_unique' nhdsLT_one_neBot (tendsto_extIccGauss_left _) ?_
    refine ((tendsto_extIccGauss_left w₁).add (tendsto_extIccGauss_left w₂)).congr' ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with y hy
    simp [extIccGauss_of_mem_Ico _ hy]
  · by_cases hx : x ∈ Ico (0 : ℝ) 1
    · simp [extIccGauss_of_mem_Ico _ hx]
    · have hnot : x ∉ Icc (0 : ℝ) 1 := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 hx1⟩
      simp [extIccGauss_of_notMem_Icc _ hnot]

/-- Scalar homogeneity of `extIccGauss` on `ℝ`. -/
theorem extIccGauss_smul (c : ℝ) (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : ℝ) :
    extIccGauss (c • w) x = c * extIccGauss w x := by
  by_cases hx1 : x = 1
  · subst hx1
    refine tendsto_nhds_unique' nhdsLT_one_neBot (tendsto_extIccGauss_left _) ?_
    refine (tendsto_const_nhds.mul (tendsto_extIccGauss_left w)).congr' ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with y hy
    simp [extIccGauss_of_mem_Ico _ hy]
  · by_cases hx : x ∈ Ico (0 : ℝ) 1
    · simp [extIccGauss_of_mem_Ico _ hx]
    · have hnot : x ∉ Icc (0 : ℝ) 1 := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 hx1⟩
      simp [extIccGauss_of_notMem_Icc _ hnot]

/-- Preservation of nonnegativity under `extIccGauss`. -/
theorem extIccGauss_nonneg {w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ}
    (hw : ∀ y, 0 ≤ w y) (x : ℝ) : 0 ≤ extIccGauss w x := by
  by_cases hx1 : x = 1
  · subst hx1
    refine ge_of_tendsto_nhdsLT (tendsto_extIccGauss_left w) ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with y hy
    rw [extIccGauss_of_mem_Ico _ hy]; exact hw ⟨y, hy⟩
  · by_cases hx : x ∈ Ico (0 : ℝ) 1
    · rw [extIccGauss_of_mem_Ico _ hx]; exact hw ⟨x, hx⟩
    · have hnot : x ∉ Icc (0 : ℝ) 1 := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 hx1⟩
      rw [extIccGauss_of_notMem_Icc _ hnot]

/-- Uniform bound `|extIccGauss w x| ≤ w.supNorm` for all `x : ℝ`. -/
theorem abs_extIccGauss_le_supNorm (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : ℝ) :
    |extIccGauss w x| ≤ w.supNorm := by
  by_cases hx1 : x = 1
  · subst hx1
    refine le_of_tendsto_nhdsLT (tendsto_extIccGauss_left w).abs ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with y hy
    rw [extIccGauss_of_mem_Ico _ hy]
    simpa only [Real.norm_eq_abs] using w.norm_apply_le_supNorm ⟨y, hy⟩
  · by_cases hx : x ∈ Ico (0 : ℝ) 1
    · rw [extIccGauss_of_mem_Ico _ hx]
      simpa only [Real.norm_eq_abs] using w.norm_apply_le_supNorm ⟨x, hx⟩
    · have hnot : x ∉ Icc (0 : ℝ) 1 := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 hx1⟩
      rw [extIccGauss_of_notMem_Icc _ hnot, abs_zero]; exact w.supNorm_nonneg

/-- Borel measurability of `extIccGauss w` on `ℝ`. -/
theorem measurable_extIccGauss (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    Measurable (extIccGauss w) := by
  have heq : extIccGauss w =
      fun x ↦ if x = 1 then extIccGauss w 1 else extendIcoLocal w x := by
    ext x; by_cases hx : x = 1 <;> simp [extIccGauss_def, extendIcoLocal, hx]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 1) measurable_const
    (measurable_extendIcoLocal (measurable_boundedVariationFun w))

/-- Exact extended-variation preservation `eVariationOn (extIccGauss w) (Icc 0 1) =
eVariationOn w univ`. -/
theorem eVariationOn_extIccGauss_Icc (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    eVariationOn (extIccGauss w) (Set.Icc 0 1) = eVariationOn w Set.univ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hIic : Icc (0 : ℝ) 1 ∩ Iic 1 = Icc 0 1 := inter_eq_left.mpr fun _ hx ↦ hx.2
  have hIio : Icc (0 : ℝ) 1 ∩ Iio 1 = Ico 0 1 := by
    ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun ⟨⟨h0, _⟩, h1'⟩ ↦ ⟨h0, h1'⟩, fun ⟨h0, h1'⟩ ↦ ⟨⟨h0, h1'.le⟩, h1'⟩⟩
  have hne : (𝓝[Icc (0 : ℝ) 1 ∩ Iio 1] (1 : ℝ)).NeBot := by
    rw [hIio, nhdsWithin_Ico_one_eq]; exact nhdsLT_one_neBot
  have htend : Tendsto (extIccGauss w) (𝓝[Icc (0 : ℝ) 1 ∩ Iio 1] 1) (𝓝 (extIccGauss w 1)) := by
    rw [hIio, nhdsWithin_Ico_one_eq]; exact tendsto_extIccGauss_left w
  have heq := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist hne h1 htend
  rw [hIic, hIio, edist_self, add_zero] at heq; rw [heq]
  have hcongr : EqOn (extIccGauss w) (extendIcoLocal w) (Ico 0 1) := fun y hy ↦ by
    rw [extIccGauss_of_mem_Ico _ hy]; simp [extendIcoLocal, hy]
  rw [eVariationOn.congr hcongr, eVariationOn_extendIco_Ico]

/-- `extIccGauss w` has bounded variation on `[0, 1]`. -/
theorem boundedVariationOn_extIccGauss_Icc (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    BoundedVariationOn (extIccGauss w) (Set.Icc 0 1) := by
  rw [BoundedVariationOn, eVariationOn_extIccGauss_Icc]; exact w.eVariationOn_ne_top

end Extension

/-! ### 2. `gaussMarkovCLM`, Expectation Invariance, and Lasota–Yorke Inequality -/

section LasotaYorkeAndCLM

private noncomputable def gaussWeight (j : ℕ) (x : ℝ) : ℝ :=
  (1 + x) / ((1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x))

private noncomputable def gaussBranchPt (j : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + (j : ℝ) + x)

private noncomputable def gaussWeightSup (j : ℕ) : ℝ :=
  if j = 0 then 1 / 2 else if j = 1 then 2 / 9 else 1 / 10

private noncomputable def gaussWeightVar (j : ℕ) : ℝ :=
  if j < 2 then 1 / 6 else 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))

private lemma gaussWeight_nonneg (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ gaussWeight j x := by
  rw [gaussWeight]
  have : 0 ≤ x := hx.1; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; positivity

private lemma antitoneOn_gaussBranchPt (j : ℕ) : AntitoneOn (gaussBranchPt j) (Icc 0 1) := by
  intro x hx y _ hxy; rw [gaussBranchPt, gaussBranchPt]
  exact one_div_le_one_div_of_le (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]) (by linarith)

private lemma mapsTo_gaussBranchPt (j : ℕ) :
    MapsTo (gaussBranchPt j) (Icc 0 1) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
  intro x hx; rw [gaussBranchPt, mem_Icc]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact ⟨one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2]),
    one_div_le_one_div_of_le (by linarith) (by linarith [hx.1])⟩

private lemma gaussWeight_zero_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussWeight 0 x = 1 / (2 + x) := by
  rw [gaussWeight, Nat.cast_zero, add_zero]
  have h1 : 1 + x ≠ 0 := by linarith [hx.1]
  field_simp [h1]; ring

private lemma gaussWeight_one_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussWeight 1 x = 1 / (3 + x) - 1 / ((2 + x) * (3 + x)) := by
  rw [gaussWeight, Nat.cast_one]
  have h2 : (1 : ℝ) + 1 + x ≠ 0 := by linarith [hx.1]
  have h3 : (1 : ℝ) + 1 + 1 + x ≠ 0 := by linarith [hx.1]
  have h2' : 2 + x ≠ 0 := by linarith [hx.1]
  have h3' : 3 + x ≠ 0 := by linarith [hx.1]
  field_simp [h2, h3, h2', h3']; ring

private lemma monotoneOn_gaussWeight_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    MonotoneOn (gaussWeight j) (Icc 0 1) := by
  intro x hx y hy hxy
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hdenx : 0 < (1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x) := by nlinarith [hx.1]
  have hdeny : 0 < (1 + (j : ℝ) + y) * (1 + (j : ℝ) + 1 + y) := by nlinarith [hy.1]
  rw [gaussWeight, gaussWeight, div_le_div_iff₀ hdenx hdeny]
  have hdiff : (1 + y) * ((1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x)) -
      (1 + x) * ((1 + (j : ℝ) + y) * (1 + (j : ℝ) + 1 + y)) =
      (y - x) * ((j : ℝ) * ((j : ℝ) + 1) - (1 + x) * (1 + y)) := by ring
  have hpos1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hpos2 : 0 ≤ (j : ℝ) * ((j : ℝ) + 1) - (1 + x) * (1 + y) := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  linarith [mul_nonneg hpos1 hpos2]

private lemma gaussWeight_le_sup (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussWeight j x ≤ gaussWeightSup j := by
  rcases j with _ | _ | k
  · simp only [gaussWeightSup, ↓reduceIte]
    rw [gaussWeight_zero_eq x hx]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hx.1])
  · simp only [gaussWeightSup, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    rw [gaussWeight, Nat.cast_one, div_le_div_iff₀ (by nlinarith [hx.1]) (by norm_num)]
    nlinarith [hx.1, hx.2]
  · simp only [gaussWeightSup, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
    have hle := monotoneOn_gaussWeight_of_two_le (j := k + 2) (by omega) hx
      ⟨zero_le_one, le_rfl⟩ hx.2
    have hjr : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    rw [gaussWeight] at hle
    have h10 : (1 + (1 : ℝ)) / ((1 + ((k + 2 : ℕ) : ℝ) + 1) *
        (1 + ((k + 2 : ℕ) : ℝ) + 1 + 1)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact hle.trans h10

private lemma gaussWeightSup_add_var_le (j : ℕ) :
    gaussWeightSup j + gaussWeightVar j ≤ 2 / 3 := by
  rcases j with _ | _ | k
  · norm_num [gaussWeightSup, gaussWeightVar]
  · norm_num [gaussWeightSup, gaussWeightVar]
  · simp only [gaussWeightSup, gaussWeightVar, show k + 2 ≠ 0 by omega,
      show k + 2 ≠ 1 by omega, show ¬ k + 2 < 2 by omega, ↓reduceIte]
    have h1 : 1 / ((((k + 2 : ℕ) : ℝ) + 2) * (((k + 2 : ℕ) : ℝ) + 3)) ≤ 1 / 20 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; nlinarith
    linarith

private lemma gaussWeightSup_le_two_thirds (j : ℕ) : gaussWeightSup j ≤ 2 / 3 := by
  have hnn : 0 ≤ gaussWeightVar j := by dsimp only [gaussWeightVar]; split_ifs <;> positivity
  linarith [gaussWeightSup_add_var_le j]

private lemma eVariationOn_antitoneOn_Icc {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1)) :
    eVariationOn f (Icc 0 1) = ENNReal.ofReal (f 0 - f 1) := by
  have hneg : MonotoneOn (-f) (Icc 0 1) := fun x hx y hy hxy ↦ neg_le_neg (hf hx hy hxy)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have heq := hneg.eVariationOn_eq h0 h1
  rw [inter_self, eVariationOn.neg] at heq
  simpa [sub_eq_add_neg, add_comm] using heq

private lemma eVariationOn_gaussWeight_le (j : ℕ) :
    eVariationOn (gaussWeight j) (Icc 0 1) ≤ ENNReal.ofReal (gaussWeightVar j) := by
  rcases j with _ | _ | k
  · have hanti : AntitoneOn (fun x : ℝ ↦ 1 / (2 + x)) (Icc 0 1) := fun x hx _ _ hxy ↦
      one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)
    rw [eVariationOn.congr gaussWeight_zero_eq, eVariationOn_antitoneOn_Icc hanti]
    norm_num [gaussWeightVar]
  · have hanti1 : AntitoneOn (fun x : ℝ ↦ 1 / (3 + x)) (Icc 0 1) := fun x hx _ _ hxy ↦
      one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)
    have hanti2 : AntitoneOn (fun x : ℝ ↦ 1 / ((2 + x) * (3 + x))) (Icc 0 1) :=
      fun x hx _ _ hxy ↦ one_div_le_one_div_of_le (by nlinarith [hx.1]) (by nlinarith [hx.1])
    rw [eVariationOn.congr gaussWeight_one_eq]
    refine eVariationOn.sub_le.trans ?_
    rw [eVariationOn_antitoneOn_Icc hanti1, eVariationOn_antitoneOn_Icc hanti2,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [gaussWeightVar]
  · have heq := (monotoneOn_gaussWeight_of_two_le (j := k + 2) (by omega)).eVariationOn_eq
      (a := (0 : ℝ)) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [inter_self] at heq; rw [heq]; apply ENNReal.ofReal_le_ofReal
    simp only [gaussWeightVar, show ¬ k + 2 < 2 by omega, ↓reduceIte, gaussWeight]
    have hj : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hsub : (1 + (1 : ℝ)) / ((1 + ((k + 2 : ℕ) : ℝ) + 1) *
        (1 + ((k + 2 : ℕ) : ℝ) + 1 + 1)) -
        (1 + (0 : ℝ)) / ((1 + ((k + 2 : ℕ) : ℝ) + 0) * (1 + ((k + 2 : ℕ) : ℝ) + 1 + 0)) =
        (((k + 2 : ℕ) : ℝ) - 1) / ((((k + 2 : ℕ) : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) + 2) *
          (((k + 2 : ℕ) : ℝ) + 3)) := by
      field_simp [(by linarith : ((k + 2 : ℕ) : ℝ) + 1 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 2 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 3 ≠ 0)]; ring
    have hrhs : 1 / ((((k + 2 : ℕ) : ℝ) + 2) * (((k + 2 : ℕ) : ℝ) + 3)) =
        (((k + 2 : ℕ) : ℝ) + 1) / ((((k + 2 : ℕ) : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) + 2) *
          (((k + 2 : ℕ) : ℝ) + 3)) := by
      field_simp [(by linarith : ((k + 2 : ℕ) : ℝ) + 1 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 2 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 3 ≠ 0)]
    rw [hsub, hrhs]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma sum_eVariationOn_Icc_branches_le (u : ℝ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) ≤
      eVariationOn u (Icc 0 1) := by
  induction M with
  | zero => simp
  | succ M _ =>
    have hsplit : ∀ k : ℕ, 1 ≤ k →
        ∑ j ∈ Finset.range k, eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
          eVariationOn u (Icc (1 / ((k : ℝ) + 1)) 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · simp; norm_num
        · rw [Finset.sum_range_succ, ih (Nat.succ_pos k)]
          have h1 : (1 : ℝ) / ((k + 1 + 1 : ℕ) + 1 : ℝ) ≤ 1 / ((k + 1 : ℕ) + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
          have h2 : (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; push_cast; linarith
          have hadd := eVariationOn.Icc_add_Icc u h1 h2 (mem_univ (1 / (((k + 1 : ℕ) : ℝ) + 1)))
          simp only [univ_inter] at hadd
          have hcast : ((k + 1 : ℕ) : ℝ) + 2 = ((k + 1 + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [add_comm, hcast, hadd]
    rw [hsplit (M + 1) (Nat.succ_pos M)]
    exact eVariationOn.mono u (Icc_subset_Icc (by positivity) le_rfl)

private lemma gaussMeasure_Ico_branch_pos (j : ℕ) :
    0 < (Dynamics.restrictIcoMeasure gaussMeasure
      (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by
  have hm : MeasurableSet (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) :
      Set Ico01) := measurableSet_Ico.preimage measurable_subtypeVal
  rw [Dynamics.restrictIcoMeasure_apply _ hm]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have himg : (Subtype.val : Ico01 → ℝ) ''
      (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
      Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) := by
    rw [Subtype.image_preimage_coe]
    refine inter_eq_right.mpr (Ico_subset_Ico (by positivity) ?_)
    rw [div_le_one (by positivity)]; linarith
  rw [himg, ← measureReal_def]
  have hIco : gaussMeasure.real (Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
      gaussMeasure.real (Set.Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
    have hdiff1 : Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) =
        Set.Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) \ {1 / ((j : ℝ) + 1)} := by
      ext x; simp only [mem_Ico, mem_sdiff_singleton, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
    have hdiff2 : Set.Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) =
        Set.Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) \ {1 / ((j : ℝ) + 2)} := by
      ext x; simp only [mem_Ioc, mem_sdiff_singleton, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩,
        fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 hne.symm, h2⟩⟩
    rw [hdiff1, hdiff2, measureReal_def, measureReal_def,
      measure_sdiff_null (gaussMeasure_singleton _),
      measure_sdiff_null (gaussMeasure_singleton _)]
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by linarith
  rw [hIco, gaussMeasure_def, genGaussMeasure_real_Ioc zero_lt_one (by positivity)
    (one_div_le_one_div_of_le hj1 (by linarith))
    (by rw [div_le_one hj1]; linarith)]
  have hlt : 1 / ((j : ℝ) + 2) < 1 / ((j : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hj1 (by linarith)
  exact sub_pos.mpr (strictMonoOn_genGaussCDF_Ici zero_lt_one
    (by rw [mem_Ici]; positivity) (by rw [mem_Ici]; positivity) hlt)

/-- Explicit `L^1` constant `B` in the `m = 1`, `ρ = 19 / 24` Lasota–Yorke inequality for
`GenContFract.gaussMarkovCLM`. -/
noncomputable def gaussMarkovLasotaYorkeConst : ℝ :=
  1 / 8 + ∑ j ∈ Finset.range 6,
    (if j < 2 then (1 : ℝ) / 6 else 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) /
      (Dynamics.restrictIcoMeasure gaussMeasure
        (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal

/-- Definitional formula for `GenContFract.gaussMarkovLasotaYorkeConst`. -/
theorem gaussMarkovLasotaYorkeConst_def :
    gaussMarkovLasotaYorkeConst =
      1 / 8 + ∑ j ∈ Finset.range 6,
        (if j < 2 then (1 : ℝ) / 6 else 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) /
          (Dynamics.restrictIcoMeasure gaussMeasure
            (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by rfl

/-- Positivity of `GenContFract.gaussMarkovLasotaYorkeConst`. -/
theorem gaussMarkovLasotaYorkeConst_pos : 0 < gaussMarkovLasotaYorkeConst := by
  rw [gaussMarkovLasotaYorkeConst_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.range 6,
      (if j < 2 then (1 : ℝ) / 6 else 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) /
        (Dynamics.restrictIcoMeasure gaussMeasure
          (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal :=
    Finset.sum_nonneg fun j _ ↦
      div_nonneg (by split_ifs <;> positivity) (gaussMeasure_Ico_branch_pos j).le
  linarith

private lemma gaussMeasure_compl_Ico : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {1} := by
    intro x hx; by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩
  exact measure_mono_null hsub
    (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))

private lemma isProbabilityMeasure_restrictIco_gauss :
    IsProbabilityMeasure (Dynamics.restrictIcoMeasure gaussMeasure) :=
  Dynamics.isProbabilityMeasure_restrictIcoMeasure gaussMeasure_compl_Ico

private lemma sup_branch_extIccGauss_le (w : BV01) (j : ℕ) {y : ℝ}
    (hy : y ∈ Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :
    |extIccGauss w y| ≤
      (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
        (1 / (Dynamics.restrictIcoMeasure gaussMeasure
          (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
          ∫ x, |w x| ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let J : Set Ico01 := Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))
  have hJ_meas : MeasurableSet J := measurableSet_Ico.preimage measurable_subtypeVal
  have hJ_pos : 0 < (ν J).toReal := gaussMeasure_Ico_branch_pos j
  have hbvJ : BoundedVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :=
    (boundedVariationOn_extIccGauss_Icc w).mono
      (Icc_subset_Icc (by positivity) (by rw [div_le_one (by positivity)]; linarith))
  have hpt : ∀ z ∈ J, |extIccGauss w y| ≤ |w z| +
      (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by
    intro z hz
    have hd := hbvJ.dist_le hy (Ico_subset_Icc_self hz)
    rw [Real.dist_eq, extIccGauss_of_mem_Ico w z.property] at hd
    have htri : |extIccGauss w y| ≤ |w z| + |extIccGauss w y - w z| := by
      simpa using abs_add_le (w z) (extIccGauss w y - w z)
    linarith
  have hint : (ν J).toReal * |extIccGauss w y| ≤
      ∫ z in J, |w z| ∂ν +
        (ν J).toReal *
          (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by
    set Vj : ℝ :=
      (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal
    have h1 := setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
      ((integrable_boundedVariationFun w).abs.add (integrable_const Vj)).integrableOn hJ_meas hpt
    have hadd := integral_add (μ := ν.restrict J)
      (integrable_boundedVariationFun w).abs.integrableOn
      (integrableOn_const (C := Vj) (measure_ne_top ν _))
    change ∫ z in J, |extIccGauss w y| ∂ν ≤ ∫ z in J, (|w z| + Vj) ∂ν at h1
    rw [hadd, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h1
    simp only [Measure.real_def] at h1; exact h1
  have hint_le : ∫ z in J, |w z| ∂ν ≤ ∫ z, |w z| ∂ν :=
    setIntegral_le_integral (integrable_boundedVariationFun w).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)
  calc |extIccGauss w y|
      ≤ (∫ z in J, |w z| ∂ν + (ν J).toReal *
          (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) /
          (ν J).toReal := (le_div_iff₀' hJ_pos).mpr hint
    _ = (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
          (1 / (ν J).toReal) * ∫ z in J, |w z| ∂ν := by field_simp [hJ_pos.ne']; ring
    _ ≤ _ := by gcongr

private lemma eVariationOn_gaussMarkovTerm_le (w : BV01) (j : ℕ) :
    eVariationOn (fun x ↦ gaussWeight j x * extIccGauss w (gaussBranchPt j x)) (Icc 0 1) ≤
      ENNReal.ofReal (gaussWeightSup j) *
          eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) +
        ENNReal.ofReal (if j < 6 then
            (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
              (1 / (Dynamics.restrictIcoMeasure gaussMeasure
                (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
                ∫ x, |w x| ∂(Dynamics.restrictIcoMeasure gaussMeasure)
          else w.supNorm) * eVariationOn (gaussWeight j) (Icc 0 1) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  let u := extIccGauss w
  let S_j : ℝ := if j < 6 then
      (eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
        (1 / (ν (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
          ∫ x, |w x| ∂ν
    else w.supNorm
  have hS_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ‖u (gaussBranchPt j x)‖ₑ ≤ ENNReal.ofReal S_j := by
    intro x hx; rw [Real.eNorm_eq_ofReal_abs]; apply ENNReal.ofReal_le_ofReal
    have hy := mapsTo_gaussBranchPt j hx
    dsimp only [S_j]; split_ifs
    · exact sup_branch_extIccGauss_le w j hy
    · exact abs_extIccGauss_le_supNorm w (gaussBranchPt j x)
  have hw_bdd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖gaussWeight j x‖ₑ ≤ ENNReal.ofReal (gaussWeightSup j) := fun x hx ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gaussWeight_nonneg j hx)]
    exact ENNReal.ofReal_le_ofReal (gaussWeight_le_sup j hx)
  have hmul := eVariation_mul_le (f := gaussWeight j) (g := fun x ↦ u (gaussBranchPt j x))
    hw_bdd hS_bdd
  have hcomp : eVariationOn (fun x ↦ u (gaussBranchPt j x)) (Icc 0 1) ≤
      eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :=
    eVariationOn.comp_le_of_antitoneOn u (gaussBranchPt j) (antitoneOn_gaussBranchPt j)
      (mapsTo_gaussBranchPt j)
  exact hmul.trans (add_le_add (by gcongr) le_rfl)

private lemma sum_gaussWeightVar_tail_le (M : ℕ) :
    ∑ j ∈ Finset.range M, (if 6 ≤ j then gaussWeightVar j else 0) ≤ 1 / 8 := by
  rcases le_or_gt M 6 with hM6 | hM6
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have : j < 6 := lt_of_lt_of_le (Finset.mem_range.mp hj) hM6
      simp [show ¬ 6 ≤ j by omega]]
    norm_num
  · have hsub : ∀ j : ℕ, 6 ≤ j →
        gaussWeightVar j = 1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3) := fun j hj ↦ by
      simp only [gaussWeightVar, show ¬ j < 2 by omega, ↓reduceIte]
      have h1 : (j : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (j : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [← Finset.sum_filter, show (Finset.range M).filter (fun j ↦ 6 ≤ j) = Finset.Ico 6 M by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    calc ∑ j ∈ Finset.Ico 6 M, gaussWeightVar j
        = ∑ j ∈ Finset.Ico 6 M, (1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3)) :=
          Finset.sum_congr rfl fun j hj ↦ hsub j (Finset.mem_Ico.mp hj).1
      _ = ∑ k ∈ Finset.range (M - 6),
            (1 / ((k : ℝ) + 8) - 1 / (((k + 1 : ℕ) : ℝ) + 8)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast; ring_nf
      _ = 1 / ((0 : ℝ) + 8) - 1 / (((M - 6 : ℕ) : ℝ) + 8) := by
          simpa only [Nat.cast_zero] using
            Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 8)) (M - 6)
      _ ≤ 1 / 8 := by
          have : (0 : ℝ) < 1 / (((M - 6 : ℕ) : ℝ) + 8) := by positivity
          linarith

private lemma eVariationOn_gaussMarkovOp_extIccGauss_Icc_le (w : BV01) :
    eVariationOn (gaussMarkovOp (extIccGauss w)) (Icc 0 1) ≤
      ENNReal.ofReal ((19 / 24 : ℝ) * w.variation +
        gaussMarkovLasotaYorkeConst * ∫ x, |w x| ∂(Dynamics.restrictIcoMeasure gaussMeasure)) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let u := extIccGauss w
  let T : ℕ → ℝ → ℝ := fun j x ↦ gaussWeight j x * u (gaussBranchPt j x)
  let F : ℕ → ℝ → ℝ := fun M x ↦ ∑ j ∈ Finset.range M, T j x
  have hF_lim : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun M ↦ F M x) atTop
      (𝓝 (gaussMarkovOp u x)) := fun x hx ↦ by
    rw [gaussMarkovOp_apply]
    have hsum := summable_genGaussMarkovOp_term (N := 1) le_rfl
      (fun y _ ↦ abs_extIccGauss_le_supNorm w y) hx
    have htsum : (fun j : ℕ ↦ (((1 : ℕ) : ℝ) + x) /
        ((((1 : ℕ) : ℝ) + j + x) * (((1 : ℕ) : ℝ) + j + 1 + x)) *
          u (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + j + x))) = fun j ↦ T j x := by
      ext j; simp only [T, gaussWeight, gaussBranchPt, Nat.cast_one]
    rw [htsum] at hsum; exact hsum.hasSum.tendsto_sum_nat
  have hIabs_nn : 0 ≤ ∫ x, |w x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  let V : ℕ → ℝ := fun j ↦
    (eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal
  have hV_fin : ∀ j : ℕ, eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) ≠ ⊤ :=
    fun j ↦ ne_top_of_le_ne_top (boundedVariationOn_extIccGauss_Icc w)
      (eVariationOn.mono u (Icc_subset_Icc (by positivity)
        (by rw [div_le_one (by positivity)]; linarith)))
  have hV_sum : ∀ M, ∑ j ∈ Finset.range M, V j ≤ w.variation := fun M ↦ by
    have h1 := sum_eVariationOn_Icc_branches_le u M
    rw [← ENNReal.toReal_sum (fun j _ ↦ hV_fin j)]
    exact (ENNReal.toReal_mono (boundedVariationOn_extIccGauss_Icc w) h1).trans_eq
      (congrArg ENNReal.toReal (eVariationOn_extIccGauss_Icc w))
  have hW_nn : ∀ j : ℕ, 0 ≤ gaussWeightVar j := fun j ↦ by
    dsimp only [gaussWeightVar]; split_ifs <;> positivity
  have hF_var : ∀ M : ℕ, eVariationOn (F M) (Icc 0 1) ≤
      ENNReal.ofReal ((19 / 24 : ℝ) * w.variation +
        gaussMarkovLasotaYorkeConst * ∫ x, |w x| ∂ν) := fun M ↦ by
    have hsum_le : eVariationOn (F M) (Icc 0 1) ≤
        ∑ j ∈ Finset.range M, eVariationOn (T j) (Icc 0 1) := by
      clear hF_lim
      induction M with
      | zero =>
        have h0 : F 0 = fun _ ↦ (0 : ℝ) := by ext x; simp [F]
        rw [h0, eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2)]
        simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have heq : F (M + 1) = F M + T M := by ext x; simp [F, Finset.sum_range_succ]
        rw [heq]; exact eVariationOn.add_le.trans (add_le_add ih le_rfl)
    let μJ : ℕ → ℝ := fun j ↦
      (ν (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal
    let S : ℕ → ℝ := fun j ↦
      if j < 6 then V j + (1 / μJ j) * ∫ x, |w x| ∂ν else w.supNorm
    let term : ℕ → ℝ := fun j ↦ gaussWeightSup j * V j + S j * gaussWeightVar j
    have hS_nn : ∀ j : ℕ, 0 ≤ S j := fun j ↦ by
      dsimp only [S]; split_ifs
      · exact add_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (one_div_nonneg.mpr (gaussMeasure_Ico_branch_pos j).le) hIabs_nn)
      · exact w.supNorm_nonneg
    have hSup_nn : ∀ j : ℕ, 0 ≤ gaussWeightSup j := fun j ↦ by
      dsimp only [gaussWeightSup]; split_ifs <;> norm_num
    have hterm_nn : ∀ j : ℕ, 0 ≤ term j := fun j ↦
      add_nonneg (mul_nonneg (hSup_nn j) ENNReal.toReal_nonneg) (mul_nonneg (hS_nn j) (hW_nn j))
    have hterm_le : ∀ j : ℕ, eVariationOn (T j) (Icc 0 1) ≤ ENNReal.ofReal (term j) := fun j ↦ by
      refine (eVariationOn_gaussMarkovTerm_le w j).trans ?_
      rw [ENNReal.ofReal_add (mul_nonneg (hSup_nn j) ENNReal.toReal_nonneg)
          (mul_nonneg (hS_nn j) (hW_nn j)),
        ENNReal.ofReal_mul (hSup_nn j), ENNReal.ofReal_mul (hS_nn j),
        ENNReal.ofReal_toReal (hV_fin j)]
      have hWj := eVariationOn_gaussWeight_le j
      exact add_le_add le_rfl (by gcongr)
    refine hsum_le.trans ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nn j]
    apply ENNReal.ofReal_le_ofReal
    have hsup_le : w.supNorm ≤ w.variation + ∫ x, |w x| ∂ν :=
      supNorm_le_variation_add_integral_abs (ν := ν) w
    have hsplit : ∀ j : ℕ, term j ≤
        (2 / 3) * V j + (if j < 6 then (gaussWeightVar j / μJ j) * ∫ x, |w x| ∂ν else 0) +
          (if 6 ≤ j then gaussWeightVar j else 0) * (w.variation + ∫ x, |w x| ∂ν) := fun j ↦ by
      dsimp only [term, S]
      by_cases hj6 : j < 6
      · simp only [hj6, ↓reduceIte, show ¬ 6 ≤ j by omega, zero_mul, add_zero]
        have h1 : gaussWeightSup j * V j + V j * gaussWeightVar j =
            (gaussWeightSup j + gaussWeightVar j) * V j := by ring
        have h2 : (gaussWeightSup j + gaussWeightVar j) * V j ≤ (2 / 3) * V j :=
          mul_le_mul_of_nonneg_right (gaussWeightSup_add_var_le j) ENNReal.toReal_nonneg
        have h3 : ((1 / μJ j) * ∫ x, |w x| ∂ν) * gaussWeightVar j =
            (gaussWeightVar j / μJ j) * ∫ x, |w x| ∂ν := by ring
        linarith [add_mul (V j) ((1 / μJ j) * ∫ x, |w x| ∂ν) (gaussWeightVar j)]
      · simp only [hj6, ↓reduceIte, show 6 ≤ j by omega]
        have h1 : gaussWeightSup j * V j ≤ (2 / 3) * V j :=
          mul_le_mul_of_nonneg_right (gaussWeightSup_le_two_thirds j) ENNReal.toReal_nonneg
        have h2 : w.supNorm * gaussWeightVar j ≤
            gaussWeightVar j * (w.variation + ∫ x, |w x| ∂ν) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsup_le (hW_nn j)
        linarith
    have hsum_term := Finset.sum_le_sum fun j (_ : j ∈ Finset.range M) ↦ hsplit j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_term
    have hfactor :
        (∑ j ∈ Finset.range M, if j < 6 then (gaussWeightVar j / μJ j) * ∫ x, |w x| ∂ν else 0) =
          (∑ j ∈ Finset.range M, if j < 6 then gaussWeightVar j / μJ j else 0) *
            ∫ x, |w x| ∂ν := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hfactor] at hsum_term
    have hfirst : (2 / 3 : ℝ) * ∑ j ∈ Finset.range M, V j ≤ (2 / 3) * w.variation :=
      mul_le_mul_of_nonneg_left (hV_sum M) (by norm_num)
    have hB_sum : ∑ j ∈ Finset.range M, (if j < 6 then gaussWeightVar j / μJ j else 0) ≤
        gaussMarkovLasotaYorkeConst - 1 / 8 := by
      have hB_eq : gaussMarkovLasotaYorkeConst - 1 / 8 =
          ∑ j ∈ Finset.range 6, gaussWeightVar j / μJ j := by
        rw [gaussMarkovLasotaYorkeConst_def, add_sub_cancel_left]; rfl
      rw [hB_eq, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_range]; exact hj.2
      · exact div_nonneg (hW_nn j) (gaussMeasure_Ico_branch_pos j).le
    have hB_part : (∑ j ∈ Finset.range M, (if j < 6 then gaussWeightVar j / μJ j else 0)) *
        ∫ x, |w x| ∂ν ≤ (gaussMarkovLasotaYorkeConst - 1 / 8) * ∫ x, |w x| ∂ν :=
      mul_le_mul_of_nonneg_right hB_sum hIabs_nn
    have htail_mul := mul_le_mul_of_nonneg_right (sum_gaussWeightVar_tail_le M)
      (add_nonneg w.variation_nonneg hIabs_nn)
    have h_var_coeff : (2 / 3 : ℝ) * w.variation + (1 / 8) * w.variation =
        (19 / 24 : ℝ) * w.variation := by ring
    linarith [hsum_term, hfirst, hB_part, htail_mul, h_var_coeff]
  have hlim := TauCeti.eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall hF_var) hF_lim
  simpa only [liminf_const] using hlim

private lemma boundedVariationOn_gaussMarkovOp_Ico (w : BV01) :
    BoundedVariationOn (fun x : Ico01 ↦ gaussMarkovOp (extIccGauss w) x.val) univ := by
  have h1 := eVariationOn_gaussMarkovOp_extIccGauss_Icc_le w
  have hsub : eVariationOn (fun x : Ico01 ↦ gaussMarkovOp (extIccGauss w) x.val) univ ≤
      eVariationOn (gaussMarkovOp (extIccGauss w)) (Icc 0 1) := by
    rw [eVariationOn_subtype_eq]; exact eVariationOn.mono _ Ico_subset_Icc_self
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub.trans h1)

/-- The normalized Gauss–Kuzmin Markov operator `GenContFract.gaussMarkovOp` acting as a bounded
linear operator on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`. -/
noncomputable def gaussMarkovCLM :
    BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ →L[ℝ]
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun x ↦ gaussMarkovOp (extIccGauss w) x.val,
        boundedVariationOn_gaussMarkovOp_Ico w⟩
      map_add' := fun w₁ w₂ ↦ BoundedVariationFun.ext fun x ↦ by
        simp only [BoundedVariationFun.mk_apply, BoundedVariationFun.add_apply, gaussMarkovOp_def]
        have heq : EqOn (extIccGauss (w₁ + w₂)) (extIccGauss w₁ + extIccGauss w₂) (Icc 0 1) :=
          fun y _ ↦ extIccGauss_add w₁ w₂ y
        rw [eqOn_genGaussMarkovOp (N := 1) le_rfl heq (Ico_subset_Icc_self x.property)]
        exact genGaussMarkovOp_add (N := 1) le_rfl
          (fun y _ ↦ abs_extIccGauss_le_supNorm w₁ y)
          (fun y _ ↦ abs_extIccGauss_le_supNorm w₂ y) (Ico_subset_Icc_self x.property)
      map_smul' := fun c w ↦ BoundedVariationFun.ext fun x ↦ by
        simp only [BoundedVariationFun.mk_apply, BoundedVariationFun.smul_apply, smul_eq_mul,
          RingHom.id_apply, gaussMarkovOp_def]
        have heq : EqOn (extIccGauss (c • w)) (c • extIccGauss w) (Icc 0 1) :=
          fun y _ ↦ extIccGauss_smul c w y
        rw [eqOn_genGaussMarkovOp (N := 1) le_rfl heq (Ico_subset_Icc_self x.property)]
        exact genGaussMarkovOp_smul 1 c (extIccGauss w) x.val }
    (1 + 19 / 24 + gaussMarkovLasotaYorkeConst) fun w ↦ by
      let ν := Dynamics.restrictIcoMeasure gaussMeasure
      have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
      let g : BV01 := ⟨fun x ↦ gaussMarkovOp (extIccGauss w) x.val,
        boundedVariationOn_gaussMarkovOp_Ico w⟩
      change ‖g‖ ≤ (1 + 19 / 24 + gaussMarkovLasotaYorkeConst) * ‖w‖
      have hsup : g.supNorm ≤ w.supNorm :=
        (BoundedVariationFun.supNorm_le_iff w.supNorm_nonneg).mpr fun x ↦ by
          simpa only [Real.norm_eq_abs, g, BoundedVariationFun.mk_apply, gaussMarkovOp_def] using
            abs_genGaussMarkovOp_le (N := 1) le_rfl
              (fun y _ ↦ abs_extIccGauss_le_supNorm w y) (Ico_subset_Icc_self x.property)
      have hvar_sub :
          eVariationOn g univ ≤ eVariationOn (gaussMarkovOp (extIccGauss w)) (Icc 0 1) := by
        change eVariationOn (fun x : Ico01 ↦ gaussMarkovOp (extIccGauss w) x.val) univ ≤ _
        rw [eVariationOn_subtype_eq]; exact eVariationOn.mono _ Ico_subset_Icc_self
      have hIabs_nn : 0 ≤ ∫ x, |w x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
      have hvar : g.variation ≤ (19 / 24 : ℝ) * w.variation +
          gaussMarkovLasotaYorkeConst * ∫ x, |w x| ∂ν := by
        rw [BoundedVariationFun.variation_def]
        exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg (by norm_num)
          w.variation_nonneg) (mul_nonneg gaussMarkovLasotaYorkeConst_pos.le hIabs_nn))
          (hvar_sub.trans (eVariationOn_gaussMarkovOp_extIccGauss_Icc_le w))
      have hL1 : ∫ x, |w x| ∂ν ≤ w.supNorm := by
        calc ∫ x, |w x| ∂ν ≤ ∫ _, w.supNorm ∂ν :=
              integral_mono (integrable_boundedVariationFun w).norm (integrable_const _) fun x ↦ by
                simpa only [Real.norm_eq_abs] using w.norm_apply_le_supNorm x
          _ = w.supNorm := by rw [integral_const, probReal_univ, one_smul]
      rw [g.norm_def]
      have hB0 : 0 ≤ gaussMarkovLasotaYorkeConst := gaussMarkovLasotaYorkeConst_pos.le
      nlinarith [w.supNorm_le_norm, w.variation_le_norm, hsup, hvar, hL1]

/-- Definitional formula for `GenContFract.gaussMarkovCLM`. -/
theorem gaussMarkovCLM_def (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (x : Set.Ico (0 : ℝ) 1) :
    gaussMarkovCLM w x = gaussMarkovOp (extIccGauss w) x.val := by rfl

@[simp, grind =]
theorem gaussMarkovCLM_apply (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (x : Set.Ico (0 : ℝ) 1) :
    gaussMarkovCLM w x = gaussMarkovOp (extIccGauss w) x.val := by rfl

/-- `gaussMarkovCLM` fixes the constant function `1`. -/
theorem gaussMarkovCLM_const_one :
    gaussMarkovCLM (BoundedVariationFun.const 1) = BoundedVariationFun.const 1 := by
  ext x
  rw [gaussMarkovCLM_apply, BoundedVariationFun.const_apply, gaussMarkovOp_def]
  have heq : EqOn (extIccGauss (BoundedVariationFun.const 1)) (fun _ ↦ (1 : ℝ)) (Icc 0 1) :=
    fun y hy ↦ extIccGauss_const 1 hy
  rw [eqOn_genGaussMarkovOp (N := 1) le_rfl heq (Ico_subset_Icc_self x.property)]
  exact genGaussMarkovOp_fun_one (N := 1) le_rfl (Ico_subset_Icc_self x.property)

/-- `gaussMarkovCLM` preserves pointwise nonnegativity on `[0, 1)`. -/
theorem gaussMarkovCLM_nonneg {w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ}
    (hw : ∀ x, 0 ≤ w x) (x : Set.Ico (0 : ℝ) 1) : 0 ≤ gaussMarkovCLM w x := by
  rw [gaussMarkovCLM_apply, gaussMarkovOp_def]
  have hmem := genGaussMarkovOp_mem_Icc (N := 1) le_rfl (m := 0) (M := w.supNorm)
    (fun y _ ↦ ⟨extIccGauss_nonneg hw y, (le_abs_self _).trans (abs_extIccGauss_le_supNorm w y)⟩)
    (Ico_subset_Icc_self x.property)
  exact hmem.1

/-- `gaussMarkovCLM` preserves expectation with respect to
`Dynamics.restrictIcoMeasure gaussMeasure`. -/
theorem integral_gaussMarkovCLM_restrictIcoMeasure
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    ∫ x, gaussMarkovCLM w x ∂(Dynamics.restrictIcoMeasure gaussMeasure) =
      ∫ x, w x ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have hlift : Measure.map Subtype.val ν = gaussMeasure :=
    Dynamics.liftIcoMeasure_restrictIcoMeasure gaussMeasure_compl_Ico
  have hL : ∫ x, gaussMarkovCLM w x ∂ν = ∫ y, extIccGauss (gaussMarkovCLM w) y ∂gaussMeasure := by
    rw [← hlift, integral_map measurable_subtypeVal.aemeasurable
      (by rw [hlift]; exact (measurable_extIccGauss _).aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (extIccGauss_of_mem_Ico _ x.property).symm)
  have hR : ∫ x, w x ∂ν = ∫ y, extIccGauss w y ∂gaussMeasure := by
    rw [← hlift, integral_map measurable_subtypeVal.aemeasurable
      (by rw [hlift]; exact (measurable_extIccGauss _).aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (extIccGauss_of_mem_Ico _ x.property).symm)
  rw [hL, hR, integral_gaussMeasure_real, integral_gaussMeasure_real,
    ← setIntegral_congr_set Ico_ae_eq_Icc]
  have heq : ∫ y in Ico (0 : ℝ) 1, extIccGauss (gaussMarkovCLM w) y * gaussDensity y =
      ∫ y in Ico (0 : ℝ) 1, gaussMarkovOp (extIccGauss w) y * gaussDensity y :=
    setIntegral_congr_fun measurableSet_Ico fun y hy ↦ by
      rw [extIccGauss_of_mem_Ico _ hy, gaussMarkovCLM_apply]
  rw [heq, setIntegral_congr_set Ico_ae_eq_Icc]
  have hker : ∀ y, gaussDensity y = genGaussNormConst 1 * gaussKernel y := fun y ↦ by
    rw [gaussDensity_def, genGaussDensity_def, gaussKernel_def, genGaussKernel_def, div_eq_mul_inv]
  simp_rw [hker, ← mul_assoc, mul_comm _ (genGaussNormConst 1), mul_assoc, integral_const_mul]
  congr 1
  rw [gaussMarkovOp_def]
  simp_rw [gaussKernel_def]
  simpa only [Nat.cast_one] using setIntegral_genGaussMarkovOp_mul_kernel (N := 1) le_rfl
    (measurable_extIccGauss w).aestronglyMeasurable (fun y _ ↦ abs_extIccGauss_le_supNorm w y)

/-- **Lasota–Yorke inequality** for `GenContFract.gaussMarkovCLM` with `m = 1` and `ρ = 19 / 24`.
-/
theorem variation_gaussMarkovCLM_le (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    (gaussMarkovCLM w).variation ≤
      (19 / 24 : ℝ) * w.variation +
        gaussMarkovLasotaYorkeConst *
          ∫ x, |w x| ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  have hIabs_nn : 0 ≤ ∫ x, |w x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  have hsub : eVariationOn (gaussMarkovCLM w) univ ≤
      eVariationOn (gaussMarkovOp (extIccGauss w)) (Icc 0 1) := by
    rw [eVariationOn.congr (f := ⇑(gaussMarkovCLM w))
      (g := fun x : Ico01 ↦ gaussMarkovOp (extIccGauss w) x.val)
      (fun x _ ↦ gaussMarkovCLM_apply w x), eVariationOn_subtype_eq]
    exact eVariationOn.mono _ Ico_subset_Icc_self
  rw [BoundedVariationFun.variation_def]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg (by norm_num) w.variation_nonneg)
    (mul_nonneg gaussMarkovLasotaYorkeConst_pos.le hIabs_nn))
    (hsub.trans (eVariationOn_gaussMarkovOp_extIccGauss_Icc_le w))

end LasotaYorkeAndCLM

/-! ### 3. Uniform Covering Lower Bound -/

section Covering

private lemma gaussMarkovCLM_ge_branch (d : ℕ) (hd : 1 ≤ d) {w : BV01} (hw : ∀ y, 0 ≤ w y)
    {x : Ico01} (hx : 0 < x.val ∨ 2 ≤ d) :
    ∃ (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1),
      y = gaussBranch (d : ℝ) x.val ∧ 0 < y ∧
      (1 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) * w ⟨y, hy⟩ ≤ gaussMarkovCLM w x := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdx_pos : 0 < (d : ℝ) + x.val := by linarith [x.property.1]
  have hy_pos : 0 < gaussBranch (d : ℝ) x.val := by
    rw [gaussBranch_eq_inv]; exact inv_pos.mpr hdx_pos
  have hy_lt1 : gaussBranch (d : ℝ) x.val < 1 := by
    rw [gaussBranch_eq_inv]
    refine inv_lt_one_of_one_lt₀ ?_
    rcases hx with hx0 | hd2
    · linarith
    · have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith [x.property.1]
  have hy_mem : gaussBranch (d : ℝ) x.val ∈ Set.Ico (0 : ℝ) 1 := ⟨hy_pos.le, hy_lt1⟩
  refine ⟨gaussBranch (d : ℝ) x.val, hy_mem, rfl, hy_pos, ?_⟩
  rw [gaussMarkovCLM_apply, gaussMarkovOp_apply]
  have hsum : Summable fun j : ℕ ↦
      ((1 + x.val) / ((1 + (j : ℝ) + x.val) * (1 + (j : ℝ) + 1 + x.val))) *
        extIccGauss w (1 / (1 + (j : ℝ) + x.val)) := by
    simpa only [Nat.cast_one] using summable_genGaussMarkovOp_term (N := 1) le_rfl
      (fun z _ ↦ abs_extIccGauss_le_supNorm w z) (Ico_subset_Icc_self x.property)
  have hterm_ge := hsum.le_tsum (d - 1) fun j _ ↦
    mul_nonneg (gaussWeight_nonneg j (Ico_subset_Icc_self x.property)) (extIccGauss_nonneg hw _)
  have hsub : 1 + ((d - 1 : ℕ) : ℝ) + x.val = (d : ℝ) + x.val := by
    rw [Nat.cast_sub hd, Nat.cast_one]; linarith
  have hbr : (1 : ℝ) / (1 + ((d - 1 : ℕ) : ℝ) + x.val) = gaussBranch (d : ℝ) x.val := by
    rw [hsub, gaussBranch_def, genGaussBranch_def, one_div]
  have hw_ge : 1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) ≤
      (1 + x.val) / ((1 + ((d - 1 : ℕ) : ℝ) + x.val) * (1 + ((d - 1 : ℕ) : ℝ) + 1 + x.val)) := by
    rw [hsub]
    have h1 : 1 + ((d - 1 : ℕ) : ℝ) + 1 + x.val = (d : ℝ) + 1 + x.val := by linarith
    rw [h1, div_le_div_iff₀ (by positivity) (by nlinarith [x.property.1])]
    have hden_le : ((d : ℝ) + x.val) * ((d : ℝ) + 1 + x.val) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 2) :=
      mul_le_mul (by linarith [x.property.2]) (by linarith [x.property.2])
          (by linarith [x.property.1]) (by linarith)
    have hpos_prod : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 2) := by positivity
    nlinarith [x.property.1, hden_le, hpos_prod]
  have hext : extIccGauss w (1 / (1 + ((d - 1 : ℕ) : ℝ) + x.val)) =
      w ⟨gaussBranch (d : ℝ) x.val, hy_mem⟩ := by
    rw [hbr, extIccGauss_of_mem_Ico w hy_mem]
  rw [hext] at hterm_ge
  exact (mul_le_mul_of_nonneg_right hw_ge (hw _)).trans hterm_ge

private lemma pow_gaussMarkovCLM_nonneg {w : BV01} (hw : ∀ y, 0 ≤ w y) :
    ∀ k y, 0 ≤ ((gaussMarkovCLM ^ k) w) y
  | 0, y => by simpa only [pow_zero, one_apply_eq_self] using hw y
  | k + 1, y => by
    rw [pow_succ', mul_apply_eq_comp]
    exact gaussMarkovCLM_nonneg (pow_gaussMarkovCLM_nonneg hw k) y

private lemma pow_gaussMarkovCLM_ge_cylinderParamEval :
    ∀ (n : ℕ) (a : ℕ → ℕ), (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) →
      ∀ (w : BV01), (∀ y, 0 ≤ w y) → ∀ (x : Ico01), (n = 0 ∨ 0 < x.val ∨ 2 ≤ a n) →
      ∃ hy : cylinderParamEval a n x.val ∈ Set.Ico (0 : ℝ) 1,
        (∏ j ∈ Finset.range n, 1 / (((a (j + 1) : ℝ) + 1) * ((a (j + 1) : ℝ) + 2))) *
          w ⟨cylinderParamEval a n x.val, hy⟩ ≤ ((gaussMarkovCLM ^ n) w) x
  | 0, a, _, w, _, x, _ => by
    refine ⟨by simpa only [cylinderParamEval_zero] using x.property, ?_⟩
    simp only [Finset.prod_range_zero, one_mul, pow_zero, one_apply_eq_self,
      cylinderParamEval_zero]
    exact le_rfl
  | n + 1, a, ha, w, hw, x, hx_cond => by
    have ha_n : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have ha_last : 1 ≤ a (n + 1) := ha (n + 1) (by omega) le_rfl
    have hx' : 0 < x.val ∨ 2 ≤ a (n + 1) := by
      rcases hx_cond with h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨y1, hy1_mem, hy1_eq, hy1_pos, hstep1⟩ :=
      gaussMarkovCLM_ge_branch (a (n + 1)) ha_last (pow_gaussMarkovCLM_nonneg hw n) hx'
    have ih_cond : n = 0 ∨ 0 < y1 ∨ 2 ≤ a n := Or.inr (Or.inl hy1_pos)
    obtain ⟨hy_mem, hstep_n⟩ :=
      pow_gaussMarkovCLM_ge_cylinderParamEval n a ha_n w hw ⟨y1, hy1_mem⟩ ih_cond
    have hpos_den : 0 < (a (n + 1) : ℝ) + x.val := by
      have : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha_last
      linarith [x.property.1]
    have hparam_eq : cylinderParamEval a (n + 1) x.val = cylinderParamEval a n y1 := by
      rw [cylinderParamEval_succ a n hpos_den, hy1_eq]
    refine ⟨hparam_eq ▸ hy_mem, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, Finset.prod_range_succ, mul_comm _ (1 / _), mul_assoc]
    have hcoeff_nn : 0 ≤ 1 / (((a (n + 1) : ℝ) + 1) * ((a (n + 1) : ℝ) + 2)) := by positivity
    have hsub_eq : w ⟨cylinderParamEval a (n + 1) x.val, hparam_eq ▸ hy_mem⟩ =
        w ⟨cylinderParamEval a n y1, hy_mem⟩ := by
      congr 1; exact Subtype.ext hparam_eq
    rw [hsub_eq]
    exact (mul_le_mul_of_nonneg_left hstep_n hcoeff_nn).trans hstep1

private lemma exists_closedCylinder_subset_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ (d : ℕ → ℕ) (n₀ : ℕ), 1 ≤ n₀ ∧ (∀ k, 1 ≤ k → 1 ≤ d k) ∧
      closedCylinder d n₀ ⊆ Set.Ioo a b := by
  obtain ⟨z, hirr, haz, hzb⟩ := exists_irrational_btwn hab
  have hz_mem : z ∈ Set.Ico (0 : ℝ) 1 := ⟨ha0.trans haz.le, hzb.trans_le hb1⟩
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit z k :=
    (irrational_iff_forall_one_le_cfDigit hz_mem).mp hirr
  set δ : ℝ := min (z - a) (b - z)
  have hδ : 0 < δ := lt_min (sub_pos.mpr haz) (sub_pos.mpr hzb)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨cfDigit z, n₀ + 1, Nat.succ_pos n₀, hd, fun y hy ↦ ?_⟩
  have hdn : ∀ j, 1 ≤ j → j ≤ n₀ + 1 → 1 ≤ cfDigit z j := fun j hj _ ↦ hd j hj
  have hz_cyl : z ∈ closedCylinder (cfDigit z) (n₀ + 1) :=
    (mem_closedCylinder_iff_of_irrational hz_mem hirr hdn).mpr fun _ _ _ ↦ rfl
  have hdist : |y - z| ≤ Metric.diam (closedCylinder (cfDigit z) (n₀ + 1)) := by
    simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem
      (isCompact_closedCylinder _ _).isBounded hy hz_cyl
  have hq : ((n₀ + 1 : ℕ) : ℝ) ≤ cfDenSeq (cfDigit z) (n₀ + 1) := by
    exact_mod_cast le_cfDenSeq hdn
  have hq1 : (1 : ℝ) ≤ cfDenSeq (cfDigit z) (n₀ + 1) := by
    exact_mod_cast one_le_cfDenSeq hdn
  have hdiam_lt : Metric.diam (closedCylinder (cfDigit z) (n₀ + 1)) < δ := by
    calc Metric.diam (closedCylinder (cfDigit z) (n₀ + 1))
        ≤ 1 / (cfDenSeq (cfDigit z) (n₀ + 1) : ℝ) ^ 2 := diam_closedCylinder_le_one_div_sq hdn
      _ ≤ 1 / ((n₀ : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hsq : ((n₀ + 1 : ℕ) : ℝ) ≤ (cfDenSeq (cfDigit z) (n₀ + 1) : ℝ) ^ 2 := by nlinarith
          simpa [Nat.cast_add, Nat.cast_one] using hsq
      _ < δ := hn₀
  have habs_lt : |y - z| < δ := hdist.trans_lt hdiam_lt
  have h1 := (abs_lt.mp habs_lt).1
  have h2 := (abs_lt.mp habs_lt).2
  exact ⟨by linarith [min_le_left (z - a) (b - z)], by linarith [min_le_right (z - a) (b - z)]⟩

/-- **Uniform covering lower bound** for `GenContFract.gaussMarkovCLM` on finite collections of
open subintervals of `[0, 1)`. -/
theorem gaussMarkovCLM_covering_lower_bound (K : ℕ) (hK : 1 ≤ K) (a b : Fin K → ℝ)
    (hab : ∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ N ≥ 1, m ∣ N ∧ ∃ c₀ > 0, ∀ (j : Fin K)
      (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ),
      (∀ x, 0 ≤ w x) →
      (∀ y : Set.Ico (0 : ℝ) 1, y.val ∈ Set.Ioo (a j) (b j) → (1 : ℝ) / 4 ≤ w y) →
      ∀ x, c₀ ≤ ((gaussMarkovCLM ^ N) w) x := by
  have hex : ∀ j : Fin K, ∃ (d : ℕ → ℕ) (n₀ : ℕ), 1 ≤ n₀ ∧ (∀ k, 1 ≤ k → 1 ≤ d k) ∧
      closedCylinder d n₀ ⊆ Set.Ioo (a j) (b j) := fun j ↦
    exists_closedCylinder_subset_Ioo (hab j).1 (hab j).2.1 (hab j).2.2
  choose d n₀ hn₀ hd hsub using hex
  set M0 : ℕ := Finset.univ.sup n₀ + 1
  have hM0_pos : 1 ≤ M0 := Nat.succ_pos _
  set N : ℕ := m * M0
  have hN_pos : 1 ≤ N := Nat.mul_pos hm hM0_pos
  have hn₀_lt_N : ∀ j : Fin K, n₀ j < N := fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))
      (Nat.le_mul_of_pos_left M0 hm)
  let c : Fin K → ℕ → ℕ := fun j k ↦ if k ≤ n₀ j then d j k else 2
  have hc_pos : ∀ j k, 1 ≤ k → 1 ≤ c j k := fun j k hk ↦ by
    dsimp only [c]; split_ifs
    · exact hd j k hk
    · omega
  have hc_last : ∀ j, c j N = 2 := fun j ↦ by
    have hnot : ¬ N ≤ n₀ j := not_le.mpr (hn₀_lt_N j)
    simp [c, hnot]
  let p : Fin K → ℝ := fun j ↦
    ∏ k ∈ Finset.range N, 1 / (((c j (k + 1) : ℝ) + 1) * ((c j (k + 1) : ℝ) + 2))
  have hp_pos : ∀ j, 0 < p j := fun j ↦ Finset.prod_pos fun k _ ↦ by positivity
  have hfin_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  set pmin : ℝ := Finset.univ.inf' hfin_ne p
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hp_pos j
  refine ⟨N, hN_pos, dvd_mul_right m M0, (1 / 4) * pmin, by positivity, fun j w hw hge x ↦ ?_⟩
  have hcj : ∀ k, 1 ≤ k → k ≤ N → 1 ≤ c j k := fun k hk _ ↦ hc_pos j k hk
  obtain ⟨hy_mem, hpow_ge⟩ := pow_gaussMarkovCLM_ge_cylinderParamEval N (c j) hcj w hw x
    (Or.inr (Or.inr (by rw [hc_last j])))
  have hy_closed : cylinderParamEval (c j) N x.val ∈ closedCylinder (c j) N := by
    rw [closedCylinder_eq_image hcj]
    exact ⟨x.val, Ico_subset_Icc_self x.property, rfl⟩
  have hclosed_sub : closedCylinder (c j) N ⊆ Set.Ioo (a j) (b j) := by
    refine (closedCylinder_mono_subset (hn₀_lt_N j).le hcj).trans ?_
    have hcongr : closedCylinder (c j) (n₀ j) = closedCylinder (d j) (n₀ j) :=
      closedCylinder_congr fun k _ hk2 ↦ by simp [c, hk2]
    rw [hcongr]
    exact hsub j
  have hy_Ioo : cylinderParamEval (c j) N x.val ∈ Set.Ioo (a j) (b j) := hclosed_sub hy_closed
  have hquarter : (1 : ℝ) / 4 ≤ w ⟨cylinderParamEval (c j) N x.val, hy_mem⟩ := hge _ hy_Ioo
  calc (1 / 4) * pmin ≤ (1 / 4) * p j :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) (by norm_num)
    _ = p j * (1 / 4) := by ring
    _ ≤ p j * w ⟨cylinderParamEval (c j) N x.val, hy_mem⟩ :=
        mul_le_mul_of_nonneg_left hquarter (hp_pos j).le
    _ ≤ ((gaussMarkovCLM ^ N) w) x := hpow_ge

end Covering

/-! ### 4. BV Spectral Gap and BV-vs-$L^1$ Correlation Decay -/

section SpectralGapAndDecay

/-- **BV Spectral Gap for `gaussMarkovCLM`**: `const 1` is the unique invariant BV density under
`gaussMarkovCLM` with unit `gaussMeasure` integral, and `(gaussMarkovCLM ^ n) w` converges
exponentially in BV norm to `(∫ w dν) • const 1` for all `n : ℕ`. -/
theorem gaussMarkovCLM_spectral_gap :
    let ν := Dynamics.restrictIcoMeasure gaussMeasure
    (gaussMarkovCLM (BoundedVariationFun.const 1) = BoundedVariationFun.const 1) ∧
    (∫ y, (BoundedVariationFun.const (α := Set.Ico (0 : ℝ) 1) (1 : ℝ)) y ∂ν = 1) ∧
    (∀ h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
      gaussMarkovCLM h = h → ∫ y, h y ∂ν = 1 → h = BoundedVariationFun.const 1) ∧
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
      ‖(gaussMarkovCLM ^ n) w - (∫ y, w y ∂ν) • BoundedVariationFun.const 1‖ ≤ C * θ ^ n * ‖w‖ := by
  intro ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  have hν_atom : ∀ y : Ico01, ν {y} = 0 := fun y ↦ by
    rw [Dynamics.restrictIcoMeasure_apply _ (measurableSet_singleton y), Set.image_singleton]
    exact gaussMeasure_singleton y.val
  have hLY : ∃ m ≥ 1, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ B ≥ 0,
      ∀ w, ((gaussMarkovCLM ^ m) w).variation ≤ ρ * w.variation + B * ∫ x, |w x| ∂ν :=
    ⟨1, le_rfl, 19 / 24, ⟨by norm_num, by norm_num⟩, gaussMarkovLasotaYorkeConst,
      gaussMarkovLasotaYorkeConst_pos.le,
      fun w ↦ by rw [pow_one]; exact variation_gaussMarkovCLM_le w⟩
  obtain ⟨h, _, _, _, huniq, _, C, hC_pos, θ, hθ_mem, hspec⟩ :=
    existsUnique_bv_eigenfunction_and_spectral_gap hν_atom gaussMarkovCLM
      (fun w hw x ↦ gaussMarkovCLM_nonneg hw x) integral_gaussMarkovCLM_restrictIcoMeasure hLY
      gaussMarkovCLM_covering_lower_bound
  have hconst_int : ∫ x, (BoundedVariationFun.const (α := Ico01) (1 : ℝ)) x ∂ν = 1 := by
    simp [integral_const, probReal_univ]
  have hh_eq : h = BoundedVariationFun.const 1 :=
    (huniq (BoundedVariationFun.const 1) gaussMarkovCLM_const_one hconst_int).symm
  rw [hh_eq] at hspec
  have hνL : (bvIntegralCLM ν).comp gaussMarkovCLM = bvIntegralCLM ν := by
    ext w; exact integral_gaussMarkovCLM_restrictIcoMeasure w
  refine ⟨gaussMarkovCLM_const_one, hconst_int,
    fun h' hh' hi' ↦ (huniq h' hh' hi').trans hh_eq,
    max C 2, lt_of_lt_of_le hC_pos (le_max_left _ _), θ, hθ_mem, fun w n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_apply_eq_self, mul_one]
    have hint_le : |∫ y, w y ∂ν| ≤ ‖w‖ := by
      simpa only [bvIntegralCLM_apply, Real.norm_eq_abs, one_mul] using
        ((bvIntegralCLM ν).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (norm_bvIntegralCLM_le_one ν) (norm_nonneg w))
    have hconst_norm : ‖(BoundedVariationFun.const (α := Ico01) (1 : ℝ))‖ = 1 := by
      rw [BoundedVariationFun.norm_def, BoundedVariationFun.variation_const, add_zero,
        BoundedVariationFun.supNorm_const, Real.norm_eq_abs, abs_one]
    calc ‖w - (∫ y, w y ∂ν) • BoundedVariationFun.const 1‖
        ≤ ‖w‖ + ‖(∫ y, w y ∂ν) • (BoundedVariationFun.const (α := Ico01) (1 : ℝ))‖ :=
          norm_sub_le _ _
      _ = ‖w‖ + |∫ y, w y ∂ν| * ‖(BoundedVariationFun.const (α := Ico01) (1 : ℝ))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * ‖w‖ := by rw [hconst_norm, mul_one]; linarith
      _ ≤ max C 2 * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)
  · let R := spectralRemainder gaussMarkovCLM (BoundedVariationFun.const 1)
      (bvIntegralCLM ν)
    have hpow := spectralRemainder_pow gaussMarkovCLM_const_one hconst_int hνL hn
    rw [show (gaussMarkovCLM ^ n) w - (∫ y, w y ∂ν) • BoundedVariationFun.const 1 =
      (R ^ n) w from by rw [hpow]; rfl]
    have h1 := ((R ^ n).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hspec n) (norm_nonneg w))
    exact h1.trans (by have := hθ_mem.1.le; gcongr; exact le_max_left _ _)

private lemma integral_extIccGauss_comp_gaussMap_mul (u : BV01) {v : ℝ → ℝ} {Mv : ℝ}
    (hv_meas : Measurable v) (hv_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |v x| ≤ Mv) :
    ∫ y, extIccGauss u y * v (gaussMap y) ∂gaussMeasure =
      ∫ x, extIccGauss (gaussMarkovCLM u) x * v x ∂gaussMeasure := by
  rw [integral_gaussMeasure_real, integral_gaussMeasure_real]
  have hker : ∀ y, gaussDensity y = genGaussNormConst 1 * gaussKernel y := fun y ↦ by
    rw [gaussDensity_def, genGaussDensity_def, gaussKernel_def, genGaussKernel_def, div_eq_mul_inv]
  have hL_eq : (fun y ↦ extIccGauss u y * v (gaussMap y) * gaussDensity y) =
      fun y ↦ genGaussNormConst 1 * (v (gaussMap y) * (extIccGauss u y * gaussKernel y)) := by
    ext y; rw [hker]; ring
  have hR_eq : (fun x ↦ extIccGauss (gaussMarkovCLM u) x * v x * gaussDensity x) =
      fun x ↦ genGaussNormConst 1 * (v x * (extIccGauss (gaussMarkovCLM u) x * gaussKernel x)) := by
    ext x; rw [hker]; ring
  rw [hL_eq, hR_eq, integral_const_mul, integral_const_mul]
  congr 1
  have hker_eq : (gaussKernel : ℝ → ℝ) = genGaussKernel 1 := funext gaussKernel_def
  have hmap_eq : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) :=
    funext fun x ↦ by rw [gaussMap_def, Nat.cast_one]
  have hker_meas : AEStronglyMeasurable (fun y ↦ extIccGauss u y * gaussKernel y)
      (volume.restrict (Icc 0 1)) := by
    rw [hker_eq]
    exact (measurable_extIccGauss u).aestronglyMeasurable.mul
      ((continuousOn_genGaussKernel zero_lt_one).aestronglyMeasurable measurableSet_Icc)
  have hker_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |extIccGauss u y * gaussKernel y| ≤ u.supNorm * 1 :=
    fun y hy ↦ by
      rw [abs_mul, gaussKernel_def, abs_of_pos (genGaussKernel_pos zero_lt_one hy.1)]
      exact mul_le_mul (abs_extIccGauss_le_supNorm u y)
        (by simpa using genGaussKernel_le_inv zero_lt_one hy.1)
        (genGaussKernel_nonneg zero_le_one hy.1) u.supNorm_nonneg
  rw [hmap_eq, setIntegral_comp_genGaussMap_mul (N := 1) le_rfl hker_meas hker_bdd hv_meas hv_bdd]
  have hcongr_op : ∀ x ∈ Icc (0 : ℝ) 1,
      v x * genGaussTransferOp 1 (fun y ↦ extIccGauss u y * gaussKernel y) x =
        v x * (gaussMarkovOp (extIccGauss u) x * gaussKernel x) := fun x hx ↦ by
    rw [gaussMarkovOp_def, hker_eq]
    simpa only [Nat.cast_one] using congrArg (v x * ·)
      (genGaussMarkovOp_mul_kernel (N := 1) le_rfl (extIccGauss u) hx).symm
  rw [setIntegral_congr_fun measurableSet_Icc hcongr_op, ← setIntegral_congr_set Ico_ae_eq_Icc]
  have hcongr_clm : ∫ x in Ico (0 : ℝ) 1, v x * (gaussMarkovOp (extIccGauss u) x * gaussKernel x) =
      ∫ x in Ico (0 : ℝ) 1, v x * (extIccGauss (gaussMarkovCLM u) x * gaussKernel x) :=
    setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      rw [extIccGauss_of_mem_Ico _ hx, gaussMarkovCLM_apply]
  rw [hcongr_clm, setIntegral_congr_set Ico_ae_eq_Icc]

private lemma measurable_gaussMap_local : Measurable (gaussMap : ℝ → ℝ) := by
  have h : (gaussMap : ℝ → ℝ) = fun x ↦ Int.fract (1 / x) := funext fun x ↦ by
    rw [gaussMap_def, genGaussMap_def]
  rw [h]
  exact measurable_fract.comp (measurable_const.div measurable_id)

private lemma integral_extIccGauss_comp_iterate_gaussMap_mul (n : ℕ) :
    ∀ (u : BV01) {v : ℝ → ℝ} {Mv : ℝ},
      Measurable v → (∀ x ∈ Icc (0 : ℝ) 1, |v x| ≤ Mv) →
      ∫ y, extIccGauss u y * v (gaussMap^[n] y) ∂gaussMeasure =
        ∫ x, extIccGauss ((gaussMarkovCLM ^ n) u) x * v x ∂gaussMeasure := by
  induction n with
  | zero => intro u v _ _ _; simp only [Function.iterate_zero_apply, pow_zero, one_apply_eq_self]
  | succ n ih =>
    intro u v Mv hv_meas hv_bdd
    have hv'_meas : Measurable (fun x ↦ v (gaussMap^[n] x)) :=
      hv_meas.comp (measurable_gaussMap_local.iterate n)
    have hv'_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |v (gaussMap^[n] x)| ≤ Mv := fun x hx ↦ by
      rcases n with _ | m
      · simpa using hv_bdd x hx
      · rw [Function.iterate_succ_apply']; exact hv_bdd _ (gaussMap_mem_Icc _)
    calc ∫ y, extIccGauss u y * v (gaussMap^[n + 1] y) ∂gaussMeasure
        = ∫ y, extIccGauss u y * (fun x ↦ v (gaussMap^[n] x)) (gaussMap y) ∂gaussMeasure := by
            simp only [Function.iterate_succ_apply]
      _ = ∫ x, extIccGauss (gaussMarkovCLM u) x * v (gaussMap^[n] x) ∂gaussMeasure :=
            integral_extIccGauss_comp_gaussMap_mul u hv'_meas hv'_bdd
      _ = ∫ x, extIccGauss ((gaussMarkovCLM ^ n) (gaussMarkovCLM u)) x * v x ∂gaussMeasure :=
            ih (gaussMarkovCLM u) hv_meas hv_bdd
      _ = ∫ x, extIccGauss ((gaussMarkovCLM ^ (n + 1)) u) x * v x ∂gaussMeasure := by
            rw [pow_succ, mul_apply_eq_comp]

private lemma integral_extIccGauss_eq_restrictIco (w : BV01) :
    ∫ x, extIccGauss w x ∂gaussMeasure = ∫ y, w y ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  have hlift : Measure.map Subtype.val (Dynamics.restrictIcoMeasure gaussMeasure) = gaussMeasure :=
    Dynamics.liftIcoMeasure_restrictIcoMeasure gaussMeasure_compl_Ico
  conv_lhs => rw [← hlift]
  rw [integral_map measurable_subtypeVal.aemeasurable
    (by rw [hlift]; exact (measurable_extIccGauss w).aestronglyMeasurable)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ extIccGauss_of_mem_Ico w y.property)

private lemma measurePreserving_gaussMap_self :
    MeasurePreserving (gaussMap : ℝ → ℝ) gaussMeasure gaussMeasure := by
  have hmap : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) :=
    funext fun x ↦ by rw [gaussMap_def, Nat.cast_one]
  rw [hmap, gaussMeasure_def]
  simpa only [Nat.cast_one] using measurePreserving_genGaussMap (N := 1) le_rfl

private lemma abs_integral_comp_iterate_gaussMap_mul_sub_le_bounded
    {C θ : ℝ} (hspec : ∀ (w : BV01) (n : ℕ),
      ‖(gaussMarkovCLM ^ n) w - (∫ y, w y ∂(Dynamics.restrictIcoMeasure gaussMeasure)) •
        BoundedVariationFun.const 1‖ ≤ C * θ ^ n * ‖w‖)
    (w : BV01) {v : ℝ → ℝ} {Mv : ℝ} (hv_meas : Measurable v)
    (hv_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |v x| ≤ Mv) (n : ℕ) :
    |∫ x, extIccGauss w x * v (gaussMap^[n] x) ∂gaussMeasure -
        (∫ x, extIccGauss w x ∂gaussMeasure) * (∫ x, v x ∂gaussMeasure)| ≤
      C * θ ^ n * ‖w‖ * ∫ x, |v x| ∂gaussMeasure := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  set μw : ℝ := ∫ y, w y ∂ν
  have hμw : ∫ x, extIccGauss w x ∂gaussMeasure = μw := integral_extIccGauss_eq_restrictIco w
  set r : BV01 := (gaussMarkovCLM ^ n) w - μw • BoundedVariationFun.const 1
  have hr_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      extIccGauss r x = extIccGauss ((gaussMarkovCLM ^ n) w) x - μw := fun x hx ↦ by
    have hsm : extIccGauss (μw • BoundedVariationFun.const 1) x = μw := by
      rw [extIccGauss_smul, extIccGauss_const 1 hx, mul_one]
    have hsub : ((gaussMarkovCLM ^ n) w) = r + μw • BoundedVariationFun.const 1 := by
      dsimp only [r]; abel
    rw [hsub, extIccGauss_add, hsm]; ring
  have hv_int : Integrable v gaussMeasure := by
    refine Integrable.of_bound hv_meas.aestronglyMeasurable Mv ?_
    filter_upwards [ae_iff.mpr gaussMeasure_compl_Icc] with x hx
    simpa only [Real.norm_eq_abs] using hv_bdd x hx
  have hpow_int : Integrable (fun x ↦ extIccGauss ((gaussMarkovCLM ^ n) w) x * v x) gaussMeasure :=
    Integrable.mono' (hv_int.abs.const_mul ((gaussMarkovCLM ^ n) w).supNorm)
      ((measurable_extIccGauss _).aestronglyMeasurable.mul hv_meas.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_extIccGauss_le_supNorm _ x) (abs_nonneg _))
  have hprod_int : Integrable (fun x ↦ extIccGauss r x * v x) gaussMeasure :=
    Integrable.mono' (hv_int.abs.const_mul r.supNorm)
      ((measurable_extIccGauss r).aestronglyMeasurable.mul hv_meas.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_extIccGauss_le_supNorm r x) (abs_nonneg _))
  have hL : ∫ x, extIccGauss w x * v (gaussMap^[n] x) ∂gaussMeasure -
      (∫ x, extIccGauss w x ∂gaussMeasure) * (∫ x, v x ∂gaussMeasure) =
      ∫ x, extIccGauss r x * v x ∂gaussMeasure := by
    rw [integral_extIccGauss_comp_iterate_gaussMap_mul n w hv_meas hv_bdd, hμw,
      ← integral_const_mul, ← integral_sub hpow_int (hv_int.const_mul μw)]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr gaussMeasure_compl_Icc] with x hx
    rw [hr_eq x hx]; ring
  have hr_bdd : ∀ x, |extIccGauss r x * v x| ≤ ‖r‖ * |v x| := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_extIccGauss_le_supNorm r x).trans r.supNorm_le_norm) (abs_nonneg _)
  calc |∫ x, extIccGauss w x * v (gaussMap^[n] x) ∂gaussMeasure -
          (∫ x, extIccGauss w x ∂gaussMeasure) * (∫ x, v x ∂gaussMeasure)|
      = |∫ x, extIccGauss r x * v x ∂gaussMeasure| := congrArg abs hL
    _ ≤ ∫ x, |extIccGauss r x * v x| ∂gaussMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖r‖ * |v x| ∂gaussMeasure :=
        integral_mono hprod_int.abs (hv_int.abs.const_mul ‖r‖) hr_bdd
    _ = ‖r‖ * ∫ x, |v x| ∂gaussMeasure := integral_const_mul _ _
    _ ≤ (C * θ ^ n * ‖w‖) * ∫ x, |v x| ∂gaussMeasure :=
        mul_le_mul_of_nonneg_right (hspec w n) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- **BV-vs-$L^1$ Exponential Decay of Correlations** for `BoundedVariationFun (Ico 0 1) ℝ`
against any `Integrable g gaussMeasure` across all `n : ℕ`. -/
theorem exists_abs_integral_comp_iterate_gaussMap_mul_sub_le_bv :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) {g : ℝ → ℝ},
        Integrable g gaussMeasure → ∀ n : ℕ,
        |∫ x, extIccGauss w x * g (gaussMap^[n] x) ∂gaussMeasure -
            (∫ x, extIccGauss w x ∂gaussMeasure) * (∫ x, g x ∂gaussMeasure)| ≤
          C * θ ^ n * ‖w‖ * ∫ x, |g x| ∂gaussMeasure := by
  obtain ⟨_, _, _, C, hC, θ, hθ, hspec⟩ := gaussMarkovCLM_spectral_gap
  refine ⟨C, hC, θ, hθ, fun w g hg n ↦ ?_⟩
  let g' : ℝ → ℝ := hg.aestronglyMeasurable.mk g
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.measurable_mk
  have hg'_ae : g =ᵐ[gaussMeasure] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hmp : MeasurePreserving (gaussMap^[n] : ℝ → ℝ) gaussMeasure gaussMeasure :=
    measurePreserving_gaussMap_self.iterate n
  have hg'_comp_ae : (fun x ↦ g (gaussMap^[n] x)) =ᵐ[gaussMeasure] fun x ↦ g' (gaussMap^[n] x) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hg'_ae
  have hg'_int : Integrable g' gaussMeasure := hg.congr hg'_ae
  have hg'_comp_int : Integrable (fun x ↦ g' (gaussMap^[n] x)) gaussMeasure :=
    hmp.integrable_comp_of_integrable hg'_int
  let gM : ℕ → ℝ → ℝ := fun M x ↦ if |g' x| ≤ (M : ℝ) then g' x else 0
  have hgM_meas : ∀ M, Measurable (gM M) := fun M ↦
    hg'_meas.ite (measurableSet_le (continuous_abs.measurable.comp hg'_meas) measurable_const)
      measurable_const
  have hgM_bdd : ∀ M, ∀ x ∈ Icc (0 : ℝ) 1, |gM M x| ≤ (M : ℝ) := fun M x _ ↦ by
    dsimp only [gM]; split_ifs with h <;> [exact h; simp]
  have hgM_le : ∀ M x, |gM M x| ≤ |g' x| := fun M x ↦ by
    dsimp only [gM]; split_ifs <;> [exact le_rfl; simp]
  have hgM_lim : ∀ x, Tendsto (fun M ↦ gM M x) atTop (𝓝 (g' x)) := fun x ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge |g' x|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
    have hle : |g' x| ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
    simp [gM, hle]
  have hL_tend : Tendsto (fun M ↦ ∫ x, extIccGauss w x * gM M (gaussMap^[n] x) ∂gaussMeasure)
      atTop (𝓝 (∫ x, extIccGauss w x * g' (gaussMap^[n] x) ∂gaussMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ w.supNorm * |g' (gaussMap^[n] x)|) (fun M ↦ ?_)
      (hg'_comp_int.abs.const_mul w.supNorm) (fun M ↦ ?_) ?_
    · exact ((measurable_extIccGauss w).mul
        ((hgM_meas M).comp (measurable_gaussMap_local.iterate n))).aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_extIccGauss_le_supNorm w x) (hgM_le M _) (abs_nonneg _)
          w.supNorm_nonneg
    · exact ae_of_all _ fun x ↦ tendsto_const_nhds.mul (hgM_lim (gaussMap^[n] x))
  have hR_tend : Tendsto (fun M ↦ ∫ x, gM M x ∂gaussMeasure) atTop
      (𝓝 (∫ x, g' x ∂gaussMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |g' x|)
      (fun M ↦ (hgM_meas M).aestronglyMeasurable) hg'_int.abs
      (fun M ↦ ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hgM_le M x)
      (ae_of_all _ hgM_lim)
  have hbound_tend : Tendsto (fun M ↦ C * θ ^ n * ‖w‖ * ∫ x, |gM M x| ∂gaussMeasure) atTop
      (𝓝 (C * θ ^ n * ‖w‖ * ∫ x, |g' x| ∂gaussMeasure)) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun x ↦ |g' x|)
      (fun M ↦ (continuous_abs.measurable.comp (hgM_meas M)).aestronglyMeasurable) hg'_int.abs
      (fun M ↦ ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hgM_le M x)
      (ae_of_all _ fun x ↦ (hgM_lim x).abs))
  have hlim_le : |∫ x, extIccGauss w x * g' (gaussMap^[n] x) ∂gaussMeasure -
      (∫ x, extIccGauss w x ∂gaussMeasure) * (∫ x, g' x ∂gaussMeasure)| ≤
      C * θ ^ n * ‖w‖ * ∫ x, |g' x| ∂gaussMeasure :=
    le_of_tendsto_of_tendsto'
      ((hL_tend.sub (tendsto_const_nhds.mul hR_tend)).abs) hbound_tend fun M ↦
      abs_integral_comp_iterate_gaussMap_mul_sub_le_bounded hspec w (hgM_meas M) (hgM_bdd M) n
  have hcongr1 : ∫ x, extIccGauss w x * g (gaussMap^[n] x) ∂gaussMeasure =
      ∫ x, extIccGauss w x * g' (gaussMap^[n] x) ∂gaussMeasure :=
    integral_congr_ae (hg'_comp_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hcongr2 : ∫ x, g x ∂gaussMeasure = ∫ x, g' x ∂gaussMeasure := integral_congr_ae hg'_ae
  have hcongr3 : ∫ x, |g x| ∂gaussMeasure = ∫ x, |g' x| ∂gaussMeasure :=
    integral_congr_ae (hg'_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rwa [hcongr1, hcongr2, hcongr3]

/-- **BV-vs-$L^1$ Exponential Decay of Correlations** for any `f : ℝ → ℝ` with
`BoundedVariationOn f (Set.Icc 0 1)` against any `Integrable g gaussMeasure` across all `n : ℕ`. -/
theorem exists_abs_integral_comp_iterate_gaussMap_mul_sub_le_of_boundedVariationOn :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {f g : ℝ → ℝ}, BoundedVariationOn f (Set.Icc 0 1) →
        Integrable g gaussMeasure → ∀ n : ℕ,
        |∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure -
            (∫ x, f x ∂gaussMeasure) * (∫ x, g x ∂gaussMeasure)| ≤
          C * θ ^ n *
            ((⨆ x : Set.Icc (0 : ℝ) 1, |f x|) +
              (eVariationOn f (Set.Icc 0 1)).toReal) *
            ∫ x, |g x| ∂gaussMeasure := by
  obtain ⟨C, hC, θ, hθ, hbv⟩ := exists_abs_integral_comp_iterate_gaussMap_mul_sub_le_bv
  refine ⟨C, hC, θ, hθ, fun {f g} hf hg n ↦ ?_⟩
  have hbv_Ico : BoundedVariationOn (fun x : Ico01 ↦ f x.val) univ := by
    rw [BoundedVariationOn, eVariationOn_subtype_eq]
    exact ne_top_of_le_ne_top hf (eVariationOn.mono f Ico_subset_Icc_self)
  let w : BV01 := ⟨fun x : Ico01 ↦ f x.val, hbv_Ico⟩
  have hae_f : f =ᵐ[gaussMeasure] extIccGauss w := by
    filter_upwards [ae_iff.mpr gaussMeasure_compl_Ico] with x hx
    rw [extIccGauss_of_mem_Ico w hx]; rfl
  have hbdd_abs : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ |f x.val|) := by
    refine ⟨|f 0| + (eVariationOn f (Icc 0 1)).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hd := hf.dist_le x.property ⟨le_rfl, zero_le_one⟩
    rw [Real.dist_eq] at hd
    have htri : |f x.val| ≤ |f 0| + |f x.val - f 0| := by
        simpa using abs_add_le (f 0) (f x.val - f 0)
    linarith
  have hsup_le : w.supNorm ≤ ⨆ x : Set.Icc (0 : ℝ) 1, |f x| :=
    (w.supNorm_le_iff (le_ciSup_of_le hbdd_abs ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (abs_nonneg _))).mpr
      fun x ↦ by
        rw [Real.norm_eq_abs]
        exact le_ciSup hbdd_abs ⟨x.val, Ico_subset_Icc_self x.property⟩
  have hvar_le : w.variation ≤ (eVariationOn f (Icc 0 1)).toReal := by
    rw [BoundedVariationFun.variation_def]
    change (eVariationOn (fun x : Ico01 ↦ f x.val) univ).toReal ≤ _
    rw [eVariationOn_subtype_eq]
    exact ENNReal.toReal_mono hf (eVariationOn.mono f Ico_subset_Icc_self)
  have hnorm_le : ‖w‖ ≤ (⨆ x : Set.Icc (0 : ℝ) 1, |f x|) + (eVariationOn f (Icc 0 1)).toReal := by
    rw [w.norm_def]; exact add_le_add hsup_le hvar_le
  have hcongr1 : ∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure =
      ∫ x, extIccGauss w x * g (gaussMap^[n] x) ∂gaussMeasure :=
    integral_congr_ae (hae_f.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hcongr2 : ∫ x, f x ∂gaussMeasure = ∫ x, extIccGauss w x ∂gaussMeasure :=
    integral_congr_ae hae_f
  rw [hcongr1, hcongr2]
  refine (hbv w hg n).trans ?_
  have hpre : 0 ≤ C * θ ^ n := mul_nonneg hC.le (pow_nonneg hθ.1.le n)
  have hL1 : 0 ≤ ∫ x, |g x| ∂gaussMeasure := integral_nonneg fun _ ↦ abs_nonneg _
  gcongr

end SpectralGapAndDecay

/-! ### 5. Non-Vacuity Discontinuous BV Witness -/

section Witness

/-- Non-vacuity witness separating BV correlation decay from Lipschitz correlation decay:
`Set.indicator (Set.Icc 0 (1 / 2)) 1` has bounded variation on `[0, 1]` yet is discontinuous on
`[0, 1]`. -/
theorem stepIndicator_boundedVariationOn_Icc_and_not_continuousOn :
    let f : ℝ → ℝ := Set.indicator (Set.Icc 0 (1 / 2)) 1
    BoundedVariationOn f (Set.Icc 0 1) ∧ ¬ ContinuousOn f (Set.Icc 0 1) := by
  intro f
  have hanti : AntitoneOn f (Icc 0 1) := by
    intro x hx y _ hxy; dsimp only [f]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)
    · have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx.1, hxy.trans hy.2⟩
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hy]
      simp only [Pi.one_apply, le_refl]
    · rw [Set.indicator_of_notMem hy, Set.indicator_apply]; split_ifs <;> norm_num
  refine ⟨?_, fun hcont ↦ ?_⟩
  · rw [BoundedVariationOn, eVariationOn_antitoneOn_Icc hanti]; exact ENNReal.ofReal_ne_top
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont (1 / 2) (by norm_num)) (1 / 2) (by norm_num)
  set x : ℝ := min 1 (1 / 2 + δ / 2)
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  have hx_gt : (1 / 2 : ℝ) < x := lt_min (by norm_num) (by linarith)
  have hx_not : x ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt_of_ge h.2 hx_gt
  have hdist_x : dist x (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]
    linarith [min_le_right (1 : ℝ) (1 / 2 + δ / 2)]
  have hdist_fx := hδ hx_Icc hdist_x
  have hf1 : f (1 / 2) = 1 := by simp [f]
  have hfx : f x = 0 := Set.indicator_of_notMem hx_not _
  rw [hf1, hfx, Real.dist_eq] at hdist_fx
  norm_num at hdist_fx

end Witness

end GenContFract
