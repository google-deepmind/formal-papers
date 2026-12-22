module

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Conformable Fractional Derivatives, Integrals, and Calculus
Extends `PaperLib.Analysis.FractionalCalculus.Conformable` with within-set (`s ⊆ ℝ`) and
right-limit-at-zero (`t = 0`) Khalil–Anderson conformable derivatives, iterated derivatives,
time reparametrization (`φ_α(t) = t ^ α / α`, `ψ_α(u) = (α * u) ^ (1 / α)`), fractional integrals,
conformable FTC, integration by parts, the Mean Value Theorem, and boundary/eigenfunction witnesses.

## Main declarations
- Derivatives & bridges: `Real.conformableDerivWithin`, `Real.conformableDeriv`,
  `Real.HasConformableDerivWithinAt`, `Real.HasConformableDerivAt`,
  `Real.hasConformableDerivAt_iff_root`, `Real.conformableDeriv_eq_root`.
- Iteration & calculus: `Real.iteratedConformableDeriv`, `Real.ConformableDiffOrderOn`,
  `Real.iteratedConformableDeriv_eqOn_Ioi`, `Real.conformableTime`, `Real.conformableIntegral`,
  `Real.hasConformableDerivAt_conformableIntegral`, `Real.conformableIntegral_conformableDeriv`.

## References
* Douglas R. Anderson, *Taylor's formula and integral inequalities for conformable fractional
  derivatives*, arXiv:1409.5888 (2014) (source licensed under CC BY 3.0). -/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Real

/-! ### Conformable Fractional Derivative -/

section ConformableDeriv

/-- Conformable fractional derivative of `f` of order `α` at `t` within `s` (`0` for `t < 0`). -/
@[expose] noncomputable def conformableDerivWithin (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ)
    (t : ℝ) : ℝ :=
  if 0 < t then limUnder (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s))
    (fun ε ↦ conformableDiffQuot α f t ε)
  else if t = 0 then limUnder (𝓝[s ∩ Ioi 0] 0) (fun τ ↦ limUnder
    (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ τ + ε * τ ^ (1 - α)) (𝓟 s))
    (fun ε ↦ conformableDiffQuot α f τ ε)) else 0
/-- Definitional unfolding of `Real.conformableDerivWithin`. -/
lemma conformableDerivWithin_def (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    conformableDerivWithin α f s t = if 0 < t then
      limUnder (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s))
        (fun ε ↦ (f (t + ε * t ^ (1 - α)) - f t) / ε)
    else if t = 0 then limUnder (𝓝[s ∩ Ioi 0] 0) (fun τ ↦ limUnder
      (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ τ + ε * τ ^ (1 - α)) (𝓟 s))
      (fun ε ↦ (f (τ + ε * τ ^ (1 - α)) - f τ) / ε)) else 0 := by
  simp only [conformableDerivWithin, conformableDiffQuot_real_apply]
/-- Global conformable fractional derivative of `f` of order `α` at `t` (`s = Ici 0`). -/
@[expose] noncomputable def conformableDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  conformableDerivWithin α f (Ici 0) t
/-- Definitional unfolding of `Real.conformableDeriv`. -/
lemma conformableDeriv_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    conformableDeriv α f t = conformableDerivWithin α f (Ici 0) t := rfl

/-- `f` has conformable fractional derivative `d` of order `α` within `s` at `t`. -/
@[expose] def HasConformableDerivWithinAt (α : ℝ) (f : ℝ → ℝ) (d : ℝ) (s : Set ℝ)
    (t : ℝ) : Prop :=
  if 0 < t then Tendsto (conformableDiffQuot α f t)
    (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s)) (𝓝 d)
  else if t = 0 then ∃ D : ℝ → ℝ, (∀ᶠ τ in 𝓝[s ∩ Ioi 0] 0,
    Tendsto (conformableDiffQuot α f τ)
      (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ τ + ε * τ ^ (1 - α)) (𝓟 s)) (𝓝 (D τ))) ∧
    Tendsto D (𝓝[s ∩ Ioi 0] 0) (𝓝 d) else False
/-- `f` has conformable fractional derivative `d` of order `α` at `t` (`s = Ici 0`). -/
@[expose] def HasConformableDerivAt (α : ℝ) (f : ℝ → ℝ) (d t : ℝ) : Prop :=
  HasConformableDerivWithinAt α f d (Ici 0) t
/-- Characterization of `HasConformableDerivAt` via `HasConformableDerivWithinAt`. -/
lemma hasConformableDerivAt_iff_within (α : ℝ) (f : ℝ → ℝ) (d t : ℝ) :
    HasConformableDerivAt α f d t ↔ HasConformableDerivWithinAt α f d (Ici 0) t := Iff.rfl
/-- `f` is conformably differentiable of order `α` within `s` at `t`. -/
@[expose] def ConformableDifferentiableWithinAt (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  ∃ d, HasConformableDerivWithinAt α f d s t
/-- `f` is conformably differentiable of order `α` at `t` (`s = Ici 0`). -/
@[expose] def ConformableDifferentiableAt (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ d, HasConformableDerivAt α f d t
/-- `f` is conformably differentiable of order `α` on `s`. -/
@[expose] def ConformableDifferentiableOn (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ConformableDifferentiableWithinAt α f s t

variable {α : ℝ} {f g : ℝ → ℝ} {d df dg : ℝ} {s s₁ s₂ : Set ℝ} {t : ℝ}

/-- Totalization of `conformableDerivWithin` to `0` for `t < 0`. -/
@[grind =] theorem conformableDerivWithin_of_neg (ht : t < 0) :
    conformableDerivWithin α f s t = 0 := by
  simp only [conformableDerivWithin_def, not_lt_of_gt ht, ht.ne, ↓reduceIte]
/-- Branch formula of `conformableDerivWithin` for `0 < t`. -/
theorem conformableDerivWithin_of_pos (ht : 0 < t) : conformableDerivWithin α f s t =
    limUnder (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s))
      (fun ε ↦ (f (t + ε * t ^ (1 - α)) - f t) / ε) := by
  simp only [conformableDerivWithin_def, ht, ↓reduceIte]
/-- Right-limit characterization of `conformableDerivWithin` at `t = 0`. -/
theorem conformableDerivWithin_zero_eq (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    conformableDerivWithin α f s 0 = limUnder (𝓝[s ∩ Ioi 0] 0) (conformableDerivWithin α f s) := by
  simp only [conformableDerivWithin_def, lt_irrefl, ↓reduceIte, limUnder]; congr 1
  exact Filter.map_congr <|
    eventually_nhdsWithin_of_forall fun _ hτ ↦ (Real.conformableDerivWithin_of_pos hτ.2).symm
/-- Totalization of `conformableDeriv` to `0` for `t < 0`. -/
@[grind =] theorem conformableDeriv_of_neg (ht : t < 0) : conformableDeriv α f t = 0 :=
  conformableDerivWithin_of_neg ht
/-- `HasConformableDerivWithinAt` implies `ConformableDifferentiableWithinAt`. -/
theorem HasConformableDerivWithinAt.conformableDifferentiableWithinAt
    (h : HasConformableDerivWithinAt α f d s t) :
    ConformableDifferentiableWithinAt α f s t := ⟨d, h⟩
/-- `HasConformableDerivAt` implies `ConformableDifferentiableAt`. -/
theorem HasConformableDerivAt.conformableDifferentiableAt (h : HasConformableDerivAt α f d t) :
    ConformableDifferentiableAt α f t := ⟨d, h⟩
/-- `HasConformableDerivWithinAt` enforces `0 ≤ t`. -/
theorem HasConformableDerivWithinAt.nonneg (h : HasConformableDerivWithinAt α f d s t) : 0 ≤ t :=
  not_lt.mp fun ht ↦ by simp [HasConformableDerivWithinAt, not_lt_of_gt ht, ht.ne] at h
/-- `HasConformableDerivAt` enforces `0 ≤ t`. -/
theorem HasConformableDerivAt.nonneg (h : HasConformableDerivAt α f d t) : 0 ≤ t :=
  HasConformableDerivWithinAt.nonneg h

private lemma comap_conformable_mem_nhds {α t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t) :
    𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s) = 𝓝[≠] 0 :=
  inf_of_le_left (inf_le_left.trans ((show ContinuousAt (fun ε ↦ t + ε * t ^ (1 - α)) 0 by
    fun_prop).tendsto.mono_right (by simpa using hs)).le_comap)
/-- For `t > 0` and `s ∈ 𝓝 t`, `Real.HasConformableDerivWithinAt` agrees with
`_root_.HasConformableDerivAt`. -/
theorem hasConformableDerivWithinAt_iff_root (ht : 0 < t) (hs : s ∈ 𝓝 t) :
    HasConformableDerivWithinAt α f d s t ↔ _root_.HasConformableDerivAt α f d t := by
  simp only [HasConformableDerivWithinAt, ht, ↓reduceIte, comap_conformable_mem_nhds hs,
    _root_.hasConformableDerivAt_iff]
/-- For `t > 0`, `Real.HasConformableDerivAt` agrees with `_root_.HasConformableDerivAt`. -/
theorem hasConformableDerivAt_iff_root (ht : 0 < t) :
    HasConformableDerivAt α f d t ↔ _root_.HasConformableDerivAt α f d t :=
  hasConformableDerivWithinAt_iff_root ht (Ici_mem_nhds ht)
/-- At `t = 0`, `Real.HasConformableDerivAt` is the right-hand limit of
`_root_.HasConformableDerivAt` along `𝓝[>] 0`. -/
theorem hasConformableDerivAt_zero_iff_root :
    HasConformableDerivAt α f d 0 ↔
      ∃ D : ℝ → ℝ, (∀ᶠ τ in 𝓝[Ioi 0] 0, _root_.HasConformableDerivAt α f (D τ) τ) ∧
        Tendsto D (𝓝[Ioi 0] 0) (𝓝 d) := by
  simp only [HasConformableDerivAt, HasConformableDerivWithinAt, lt_irrefl, ↓reduceIte,
    inter_eq_right.mpr Ioi_subset_Ici_self]
  constructor <;> rintro ⟨D, h1, h2⟩ <;> refine ⟨D, ?_, h2⟩ <;>
    filter_upwards [h1, self_mem_nhdsWithin] with τ hτ (hτ_pos : 0 < τ)
  · rwa [comap_conformable_mem_nhds (Ici_mem_nhds hτ_pos), ← _root_.hasConformableDerivAt_iff] at hτ
  · rwa [comap_conformable_mem_nhds (Ici_mem_nhds hτ_pos), ← _root_.hasConformableDerivAt_iff]
/-- For `t > 0`, `Real.ConformableDifferentiableAt` agrees with
`_root_.ConformableDifferentiableAt`. -/
theorem conformableDifferentiableAt_iff_root (ht : 0 < t) :
    ConformableDifferentiableAt α f t ↔ _root_.ConformableDifferentiableAt α f t := by
  simp only [ConformableDifferentiableAt, _root_.ConformableDifferentiableAt,
    hasConformableDerivAt_iff_root ht]

private noncomputable def conformableAffineHomeo (α : ℝ) {t : ℝ} (ht : 0 < t) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulRight₀ (t ^ (1 - α)) (rpow_pos_of_pos ht _).ne').trans (Homeomorph.addLeft t)
private lemma rpow_one_sub_mul_sub_one (ht : 0 < t) (α x : ℝ) :
    t ^ (1 - α) * (t ^ (α - 1) * x) = x := by
  rw [← mul_assoc, ← rpow_add ht, show (1 - α) + (α - 1) = 0 by ring, rpow_zero, one_mul]
private lemma rpow_sub_one_mul_one_sub (ht : 0 < t) (α x : ℝ) :
    t ^ (α - 1) * (t ^ (1 - α) * x) = x := by
  rw [← mul_assoc, ← rpow_add ht, show (α - 1) + (1 - α) = 0 by ring, rpow_zero, one_mul]
private lemma conformableFilter_map (α : ℝ) (s : Set ℝ) {t : ℝ} (ht : 0 < t) :
    Filter.map (conformableAffineHomeo α ht)
      (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s)) = 𝓝[s \ {t}] t := by
  let e := conformableAffineHomeo α ht
  have he0 : e 0 = t := by simp [e, conformableAffineHomeo]
  have hnhds : Filter.comap e (𝓝 t) = 𝓝 0 := by
    rw [← he0, ← e.map_nhds_eq 0, Filter.comap_map e.injective]
  have hne : e ⁻¹' ({t}ᶜ) = ({0}ᶜ : Set ℝ) := by
    ext ε; simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, ← he0, e.injective.eq_iff]
  have hcom : 𝓝[≠] 0 ⊓ Filter.comap (⇑e) (𝓟 s) = Filter.comap (⇑e) (𝓝[s \ {t}] t) := by
    simp_rw [nhdsWithin, sdiff_eq, ← Filter.inf_principal, Filter.comap_inf, Filter.comap_principal]
    rw [hnhds, hne, inf_assoc, inf_comm (𝓟 {0}ᶜ)]
  exact (congrArg (Filter.map e) hcom).trans (Filter.map_comap_of_surjective e.surjective _)

/-- **Exact equivalence with classical derivative for `t > 0`**. -/
theorem hasConformableDerivWithinAt_iff_hasDerivWithinAt (ht : 0 < t) :
    HasConformableDerivWithinAt α f d s t ↔ HasDerivWithinAt f (t ^ (α - 1) * d) s t := by
  simp only [HasConformableDerivWithinAt, ht, ↓reduceIte]
  let e := conformableAffineHomeo α ht; have hc_pos : 0 < t ^ (1 - α) := rpow_pos_of_pos ht _
  have hcomp : Tendsto (conformableDiffQuot α f t)
        (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s)) (𝓝 d) ↔
      Tendsto (fun y ↦ t ^ (1 - α) * slope f t y) (𝓝[s \ {t}] t) (𝓝 d) := by
    rw [← conformableFilter_map α s ht, Filter.tendsto_map'_iff]; refine Filter.tendsto_congr' ?_
    filter_upwards [inf_le_left (b := Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s))
      self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have het : e ε - t = ε * t ^ (1 - α) := by simp [e, conformableAffineHomeo]
    rw [conformableDiffQuot_real_apply]
    change (f (e ε) - f t) / ε = t ^ (1 - α) * slope f t (e ε)
    simp only [slope_def_field, het]; field_simp [hε, hc_pos.ne']
  rw [hcomp, hasDerivWithinAt_iff_tendsto_slope]
  exact ⟨fun h ↦ ((tendsto_const_nhds (x := t ^ (α - 1))).mul h).congr
      fun y ↦ rpow_sub_one_mul_one_sub ht α _,
    fun h ↦ (rpow_one_sub_mul_sub_one ht α d) ▸ ((tendsto_const_nhds (x := t ^ (1 - α))).mul h)⟩
/-- **Exact equivalence with classical derivative for `t > 0`** (`Ici 0` version). -/
theorem hasConformableDerivAt_iff_hasDerivAt (ht : 0 < t) :
    HasConformableDerivAt α f d t ↔ HasDerivAt f (t ^ (α - 1) * d) t := by
  rw [hasConformableDerivAt_iff_root ht, _root_.hasConformableDerivAt_iff_hasDerivAt ht,
    smul_eq_mul]
/-- Equivalence of `ConformableDifferentiableWithinAt` and `DifferentiableWithinAt` (`t > 0`). -/
theorem conformableDifferentiableWithinAt_iff_differentiableWithinAt (ht : 0 < t) :
    ConformableDifferentiableWithinAt α f s t ↔ DifferentiableWithinAt ℝ f s t :=
  ⟨fun ⟨_, hd⟩ ↦ ((hasConformableDerivWithinAt_iff_hasDerivWithinAt ht).mp
      hd).differentiableWithinAt,
    fun hd ↦ ⟨t ^ (1 - α) * derivWithin f s t, (hasConformableDerivWithinAt_iff_hasDerivWithinAt
      ht).mpr (by rw [rpow_sub_one_mul_one_sub ht]; exact hd.hasDerivWithinAt)⟩⟩
/-- Equivalence of `ConformableDifferentiableAt` and `DifferentiableAt` for `t > 0`. -/
theorem conformableDifferentiableAt_iff_differentiableAt (ht : 0 < t) :
    ConformableDifferentiableAt α f t ↔ DifferentiableAt ℝ f t := by
  rw [conformableDifferentiableAt_iff_root ht,
    _root_.conformableDifferentiableAt_iff_differentiableAt ht]

private lemma hasConformableDerivWithinAt_zero_iff :
    HasConformableDerivWithinAt α f d s 0 ↔
      ∃ D : ℝ → ℝ, (∀ᶠ τ in 𝓝[s ∩ Ioi 0] 0, HasDerivWithinAt f (τ ^ (α - 1) * D τ) s τ) ∧
        Tendsto D (𝓝[s ∩ Ioi 0] 0) (𝓝 d) := by
  simp only [HasConformableDerivWithinAt, lt_irrefl, ↓reduceIte]
  constructor <;> rintro ⟨D, h1, h2⟩ <;> refine ⟨D, ?_, h2⟩ <;>
    filter_upwards [h1, self_mem_nhdsWithin] with τ hτ hτm <;>
    have hp : 0 < τ := hτm.2 <;> [exact (hasConformableDerivWithinAt_iff_hasDerivWithinAt hp).mp
      (by simpa [HasConformableDerivWithinAt, hp] using hτ);
      simpa [HasConformableDerivWithinAt, hp] using
        (hasConformableDerivWithinAt_iff_hasDerivWithinAt hp).mpr hτ]
/-- Uniqueness of `conformableDerivWithin` at `t > 0` under `UniqueDiffWithinAt`. -/
theorem HasConformableDerivWithinAt.conformableDerivWithin_of_pos
    (h : HasConformableDerivWithinAt α f d s t) (ht : 0 < t) (hs : UniqueDiffWithinAt ℝ s t) :
    conformableDerivWithin α f s t = d := by
  have : (𝓝[≠] 0 ⊓ Filter.comap (fun ε ↦ t + ε * t ^ (1 - α)) (𝓟 s)).NeBot :=
    neBot_iff.mpr fun hbot ↦ (accPt_principal_iff_nhdsWithin.mp hs.accPt).ne
      ((conformableFilter_map α s ht).symm.trans (by rw [hbot, Filter.map_bot]))
  simp only [conformableDerivWithin, HasConformableDerivWithinAt, ht, ↓reduceIte] at h ⊢
  exact h.limUnder_eq
private lemma hasConformableDerivWithinAt_zero_tendsto (h : HasConformableDerivWithinAt α f d s 0)
    (hs : ∀ᶠ τ in 𝓝[s ∩ Ioi 0] 0, UniqueDiffWithinAt ℝ s τ) :
    Tendsto (conformableDerivWithin α f s) (𝓝[s ∩ Ioi 0] 0) (𝓝 d) := by
  rcases hasConformableDerivWithinAt_zero_iff.mp h with ⟨D, hD_ev, hD_tend⟩
  refine hD_tend.congr' ?_
  filter_upwards [hD_ev, hs, self_mem_nhdsWithin] with τ hDτ hsτ hτ
  exact (((hasConformableDerivWithinAt_iff_hasDerivWithinAt hτ.2).mpr
    hDτ).conformableDerivWithin_of_pos hτ.2 hsτ).symm
private lemma sdiff_zero_eq_inter_Ioi (hs₀ : s ⊆ Ici 0) : s \ {0} = s ∩ Ioi 0 := by
  ext x; simp only [Set.mem_sdiff, mem_singleton_iff, mem_inter_iff, mem_Ioi]
  exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, lt_of_le_of_ne (hs₀ hx) (Ne.symm hne)⟩, fun ⟨hx, hp⟩ ↦ ⟨hx, hp.ne'⟩⟩
/-- Uniqueness of `conformableDerivWithin` on `s ⊆ Ici 0` with `UniqueDiffOn ℝ s`. -/
theorem HasConformableDerivWithinAt.conformableDerivWithin
    (h : HasConformableDerivWithinAt α f d s t) (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (ht : t ∈ s) : conformableDerivWithin α f s t = d := by
  rcases h.nonneg.eq_or_lt with rfl | ht_pos
  · have hnb : (𝓝[s ∩ Ioi 0] (0 : ℝ)).NeBot :=
      (sdiff_zero_eq_inter_Ioi hs₀) ▸ accPt_principal_iff_nhdsWithin.mp (hs 0 ht).accPt
    rw [conformableDerivWithin_zero_eq]
    exact (hasConformableDerivWithinAt_zero_tendsto h
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hs τ hτ.1)).limUnder_eq
  · exact h.conformableDerivWithin_of_pos ht_pos (hs t ht)
/-- Uniqueness of `conformableDeriv`. -/
theorem HasConformableDerivAt.conformableDeriv (h : HasConformableDerivAt α f d t) :
    conformableDeriv α f t = d := h.conformableDerivWithin Subset.rfl (uniqueDiffOn_Ici 0) h.nonneg
/-- For `t > 0`, when `f` is conformably differentiable at `t`, `Real.conformableDeriv` agrees
with `_root_.conformableDeriv`. -/
theorem conformableDeriv_eq_root (ht : 0 < t)
    (hf : _root_.ConformableDifferentiableAt α f t) :
    conformableDeriv α f t = _root_.conformableDeriv α f t :=
  ((hasConformableDerivAt_iff_root ht).mpr hf.hasConformableDerivAt).conformableDeriv
/-- Formula `conformableDerivWithin α f s t = t ^ (1 - α) * derivWithin f s t` (`t > 0`). -/
theorem conformableDerivWithin_eq_rpow_mul_derivWithin (ht : 0 < t)
    (hs : UniqueDiffWithinAt ℝ s t) (hf : DifferentiableWithinAt ℝ f s t) :
    conformableDerivWithin α f s t = t ^ (1 - α) * derivWithin f s t :=
  ((hasConformableDerivWithinAt_iff_hasDerivWithinAt ht).mpr
    (by rw [rpow_sub_one_mul_one_sub ht]; exact hf.hasDerivWithinAt)).conformableDerivWithin_of_pos
    ht hs
/-- Explicit formula `conformableDeriv α f t = t ^ (1 - α) * deriv f t` (`t > 0`). -/
theorem conformableDeriv_eq_rpow_mul_deriv (ht : 0 < t) (hf : DifferentiableAt ℝ f t) :
    conformableDeriv α f t = t ^ (1 - α) * deriv f t := by
  rw [conformableDeriv_eq_root ht ((_root_.conformableDifferentiableAt_iff_differentiableAt ht).mpr
    hf), _root_.conformableDeriv_eq_mul_deriv α f ht]
/-- Extract `HasDerivWithinAt` from `HasConformableDerivWithinAt` for `t > 0`. -/
theorem HasConformableDerivWithinAt.hasDerivWithinAt (h : HasConformableDerivWithinAt α f d s t)
    (ht : 0 < t) : HasDerivWithinAt f (t ^ (α - 1) * d) s t :=
  (hasConformableDerivWithinAt_iff_hasDerivWithinAt ht).mp h
/-- Extract `HasDerivAt` from `HasConformableDerivAt` for `t > 0`. -/
theorem HasConformableDerivAt.hasDerivAt (h : HasConformableDerivAt α f d t) (ht : 0 < t) :
    HasDerivAt f (t ^ (α - 1) * d) t := (hasConformableDerivAt_iff_hasDerivAt ht).mp h
/-- `HasConformableDerivWithinAt` implies `ContinuousWithinAt` for `t > 0`. -/
theorem HasConformableDerivWithinAt.continuousWithinAt (h : HasConformableDerivWithinAt α f d s t)
    (ht : 0 < t) : ContinuousWithinAt f s t := (h.hasDerivWithinAt ht).continuousWithinAt
/-- `ConformableDifferentiableWithinAt` implies `ContinuousWithinAt` for `t > 0`. -/
theorem ConformableDifferentiableWithinAt.continuousWithinAt
    (h : ConformableDifferentiableWithinAt α f s t) (ht : 0 < t) : ContinuousWithinAt f s t :=
  let ⟨_, hd⟩ := h; hd.continuousWithinAt ht
/-- `HasConformableDerivAt` implies `ContinuousAt` for `t > 0`. -/
theorem HasConformableDerivAt.continuousAt (h : HasConformableDerivAt α f d t) (ht : 0 < t) :
    ContinuousAt f t := (h.hasDerivAt ht).continuousAt
/-- At order `α = 1`, `conformableDerivWithin` coincides with `derivWithin` for `t > 0`. -/
theorem conformableDerivWithin_one_eq_derivWithin (ht : 0 < t) (hs : UniqueDiffWithinAt ℝ s t)
    (hf : DifferentiableWithinAt ℝ f s t) : conformableDerivWithin 1 f s t = derivWithin f s t := by
  rw [conformableDerivWithin_eq_rpow_mul_derivWithin ht hs hf, sub_self, rpow_zero, one_mul]
/-- At order `α = 1`, `conformableDeriv` coincides with `deriv` for `t > 0`. -/
theorem conformableDeriv_one_eq_deriv (ht : 0 < t) (hf : DifferentiableAt ℝ f t) :
    conformableDeriv 1 f t = deriv f t := by
  rw [conformableDeriv_eq_root ht ((_root_.conformableDifferentiableAt_iff_differentiableAt ht).mpr
    hf), _root_.conformableDeriv_one_eq_deriv f ht]

/-! #### Algebraic rules for conformable derivatives -/

private lemma hasConformableDerivWithinAt_lift {g : ℝ → ℝ} {dg : ℝ} {s' : Set ℝ} {c : ℝ → ℝ}
    (h : HasConformableDerivWithinAt α f df s t) (hc : ContinuousAt c df) (hcd : dg = c df)
    (hle : 𝓝[s' ∩ Ioi 0] 0 ≤ 𝓝[s ∩ Ioi 0] 0)
    (hpos : ∀ {τ d'}, 0 < τ → HasDerivWithinAt f (τ ^ (α - 1) * d') s τ →
      HasDerivWithinAt g (τ ^ (α - 1) * c d') s' τ) :
    HasConformableDerivWithinAt α g dg s' t := by
  subst hcd; rcases h.nonneg.eq_or_lt with rfl | ht
  · rcases hasConformableDerivWithinAt_zero_iff.mp h with ⟨D, hD, hDt⟩
    exact hasConformableDerivWithinAt_zero_iff.mpr ⟨c ∘ D,
      ((hD.filter_mono hle).and self_mem_nhdsWithin).mono fun _ ⟨hτ, hm⟩ ↦ hpos hm.2 hτ,
      hc.tendsto.comp (hDt.mono_left hle)⟩
  · exact (hasConformableDerivWithinAt_iff_hasDerivWithinAt ht).mpr
      (hpos ht (h.hasDerivWithinAt ht))
/-- Domain restriction monotonicity for `HasConformableDerivWithinAt`. -/
theorem HasConformableDerivWithinAt.mono (h : HasConformableDerivWithinAt α f d s₂ t)
    (hs : s₁ ⊆ s₂) : HasConformableDerivWithinAt α f d s₁ t :=
  hasConformableDerivWithinAt_lift h continuousAt_id rfl
    (nhdsWithin_mono 0 (inter_subset_inter_left _ hs)) fun _ hd ↦ hd.mono hs
/-- Restrict `HasConformableDerivAt` to `HasConformableDerivWithinAt` on any subset `s`. -/
theorem HasConformableDerivAt.hasConformableDerivWithinAt (h : HasConformableDerivAt α f d t)
    {s : Set ℝ} : HasConformableDerivWithinAt α f d s t :=
  hasConformableDerivWithinAt_lift h continuousAt_id rfl
    (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx.2.le, hx.2⟩)
    fun hτ hd ↦ (hd.hasDerivAt (Ici_mem_nhds hτ)).hasDerivWithinAt
/-- Congruence for `HasConformableDerivWithinAt` along `EqOn f g s`. -/
theorem HasConformableDerivWithinAt.congr (h : HasConformableDerivWithinAt α f d s t)
    (hfg : EqOn f g s) (ht : t = 0 ∨ t ∈ s) : HasConformableDerivWithinAt α g d s t := by
  rcases h.nonneg.eq_or_lt with rfl | hpos
  · rcases hasConformableDerivWithinAt_zero_iff.mp h with ⟨D, hD, hDt⟩
    exact hasConformableDerivWithinAt_zero_iff.mpr ⟨D, (hD.and self_mem_nhdsWithin).mono
      fun _ ⟨hτ, hτm⟩ ↦ hτ.congr (fun y hy ↦ (hfg hy).symm) (hfg hτm.1).symm, hDt⟩
  · exact (hasConformableDerivWithinAt_iff_hasDerivWithinAt hpos).mpr
      ((h.hasDerivWithinAt hpos).congr (fun y hy ↦ (hfg hy).symm)
        (hfg (ht.resolve_left hpos.ne')).symm)
/-- Congruence for `HasConformableDerivAt` along `EqOn f g (Ici 0)`. -/
theorem HasConformableDerivAt.congr (h : HasConformableDerivAt α f d t)
    (hfg : EqOn f g (Ici 0)) : HasConformableDerivAt α g d t :=
  HasConformableDerivWithinAt.congr h hfg (Or.inr h.nonneg)
/-- Congruence for `conformableDerivWithin` along `EqOn f g s`. -/
theorem conformableDerivWithin_congr (hfg : EqOn f g s) (ht : t = 0 ∨ t ∈ s) :
    conformableDerivWithin α f s t = conformableDerivWithin α g s t := by
  have hp : ∀ τ > 0, τ ∈ s → conformableDerivWithin α f s τ = conformableDerivWithin α g s τ :=
    fun τ hτ hτs ↦ by
      simp only [Real.conformableDerivWithin_of_pos hτ, limUnder]
      congr 1; refine Filter.map_congr (eventually_of_mem (inf_le_right (a := 𝓝[≠] (0 : ℝ))
        (mem_comap.mpr ⟨s, Subset.rfl, Subset.rfl⟩)) fun ε hε ↦ by dsimp; rw [hfg hε, hfg hτs])
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [conformableDerivWithin_of_neg hneg, conformableDerivWithin_of_neg hneg]
  · simp only [conformableDerivWithin_zero_eq, limUnder]; congr 1
    exact Filter.map_congr (eventually_nhdsWithin_of_forall fun τ hτ ↦ hp τ hτ.2 hτ.1)
  · exact hp t hpos (ht.resolve_left hpos.ne')
/-- Constant function rule for `HasConformableDerivWithinAt`. -/
theorem hasConformableDerivWithinAt_const (ht : 0 ≤ t) (c : ℝ) :
    HasConformableDerivWithinAt α (fun _ ↦ c) 0 s t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact hasConformableDerivWithinAt_zero_iff.mpr ⟨fun _ ↦ 0,
      eventually_nhdsWithin_of_forall fun τ _ ↦ by simpa using hasDerivWithinAt_const τ s c,
      tendsto_const_nhds⟩
  · simpa [hasConformableDerivWithinAt_iff_hasDerivWithinAt hpos] using hasDerivWithinAt_const t s c
/-- Constant function rule for `HasConformableDerivAt`. -/
theorem hasConformableDerivAt_const (ht : 0 ≤ t) (c : ℝ) :
    HasConformableDerivAt α (fun _ ↦ c) 0 t := hasConformableDerivWithinAt_const ht c
/-- Constant function rule for `conformableDeriv`. -/
@[simp] theorem conformableDeriv_const (α c t : ℝ) : conformableDeriv α (fun _ ↦ c) t = 0 := by
  rcases le_or_gt 0 t with ht | ht
  · exact (hasConformableDerivAt_const ht c).conformableDeriv
  · exact conformableDeriv_of_neg ht
/-- Zero function rule for `conformableDeriv`. -/
@[simp, grind =] theorem conformableDeriv_zero (α t : ℝ) : conformableDeriv α 0 t = 0 :=
  conformableDeriv_const α 0 t
/-- Sum rule for `HasConformableDerivWithinAt`. -/
theorem HasConformableDerivWithinAt.add (hf : HasConformableDerivWithinAt α f df s t)
    (hg : HasConformableDerivWithinAt α g dg s t) :
    HasConformableDerivWithinAt α (f + g) (df + dg) s t := by
  rcases hf.nonneg.eq_or_lt with rfl | hpos
  · rcases hasConformableDerivWithinAt_zero_iff.mp hf with ⟨Df, hDf, hDft⟩
    rcases hasConformableDerivWithinAt_zero_iff.mp hg with ⟨Dg, hDg, hDgt⟩
    exact hasConformableDerivWithinAt_zero_iff.mpr ⟨Df + Dg, (hDf.and hDg).mono fun _ ⟨hf', hg'⟩ ↦
      by simpa only [Pi.add_apply, mul_add] using hf'.add hg', hDft.add hDgt⟩
  · rw [hasConformableDerivWithinAt_iff_hasDerivWithinAt hpos, mul_add]
    exact (hf.hasDerivWithinAt hpos).add (hg.hasDerivWithinAt hpos)
/-- Scalar multiplication rule for `HasConformableDerivWithinAt`. -/
theorem HasConformableDerivWithinAt.const_mul (c : ℝ)
    (hf : HasConformableDerivWithinAt α f df s t) :
    HasConformableDerivWithinAt α (fun x ↦ c * f x) (c * df) s t :=
  hasConformableDerivWithinAt_lift hf (continuous_const_mul c).continuousAt rfl le_rfl
    fun _ hd ↦ by rw [mul_left_comm]; exact hd.const_mul c
/-- Negation rule for `HasConformableDerivWithinAt`. -/
theorem HasConformableDerivWithinAt.neg (hf : HasConformableDerivWithinAt α f df s t) :
    HasConformableDerivWithinAt α (-f) (-df) s t := by
  simpa [Pi.neg_def, neg_one_mul] using hf.const_mul (-1)
/-- Subtraction rule for `HasConformableDerivWithinAt`. -/
theorem HasConformableDerivWithinAt.sub (hf : HasConformableDerivWithinAt α f df s t)
    (hg : HasConformableDerivWithinAt α g dg s t) :
    HasConformableDerivWithinAt α (f - g) (df - dg) s t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
/-- Finite sum rule for `HasConformableDerivWithinAt`. -/
theorem hasConformableDerivWithinAt_sum {ι : Type*} {I : Finset ι} {α : ℝ} {f : ι → ℝ → ℝ}
    {df : ι → ℝ} {s : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i ∈ I, HasConformableDerivWithinAt α (f i) (df i) s t) :
    HasConformableDerivWithinAt α (fun x ↦ ∑ i ∈ I, f i x) (∑ i ∈ I, df i) s t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasConformableDerivWithinAt_const ht 0
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Product rule for `HasConformableDerivWithinAt` at `t > 0`. -/
theorem HasConformableDerivWithinAt.mul (hf : HasConformableDerivWithinAt α f df s t)
    (hg : HasConformableDerivWithinAt α g dg s t) (ht : 0 < t) :
    HasConformableDerivWithinAt α (fun x ↦ f x * g x) (df * g t + f t * dg) s t := by
  rw [hasConformableDerivWithinAt_iff_hasDerivWithinAt ht]
  convert (hf.hasDerivWithinAt ht).mul (hg.hasDerivWithinAt ht) using 1; ring
/-- Power rule for `HasConformableDerivWithinAt` at `t > 0`. -/
theorem HasConformableDerivWithinAt.pow (hf : HasConformableDerivWithinAt α f df s t)
    (ht : 0 < t) (n : ℕ) :
    HasConformableDerivWithinAt α (fun x ↦ f x ^ n) ((n : ℝ) * f t ^ (n - 1) * df) s t := by
  rw [hasConformableDerivWithinAt_iff_hasDerivWithinAt ht]
  convert (hf.hasDerivWithinAt ht).fun_pow n using 1; ring
/-- Sum rule for `HasConformableDerivAt`. -/
theorem HasConformableDerivAt.add (hf : HasConformableDerivAt α f df t)
    (hg : HasConformableDerivAt α g dg t) : HasConformableDerivAt α (f + g) (df + dg) t :=
  HasConformableDerivWithinAt.add hf hg
/-- Negation rule for `HasConformableDerivAt`. -/
theorem HasConformableDerivAt.neg (hf : HasConformableDerivAt α f df t) :
    HasConformableDerivAt α (-f) (-df) t := HasConformableDerivWithinAt.neg hf
/-- Subtraction rule for `HasConformableDerivAt`. -/
theorem HasConformableDerivAt.sub (hf : HasConformableDerivAt α f df t)
    (hg : HasConformableDerivAt α g dg t) : HasConformableDerivAt α (f - g) (df - dg) t :=
  HasConformableDerivWithinAt.sub hf hg
/-- Scalar multiplication rule for `HasConformableDerivAt`. -/
theorem HasConformableDerivAt.const_mul (c : ℝ) (hf : HasConformableDerivAt α f df t) :
    HasConformableDerivAt α (fun x ↦ c * f x) (c * df) t :=
  HasConformableDerivWithinAt.const_mul c hf
/-- Finite sum rule for `HasConformableDerivAt`. -/
theorem hasConformableDerivAt_sum {ι : Type*} {I : Finset ι} {α : ℝ} {f : ι → ℝ → ℝ}
    {df : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ∀ i ∈ I, HasConformableDerivAt α (f i) (df i) t) :
    HasConformableDerivAt α (fun x ↦ ∑ i ∈ I, f i x) (∑ i ∈ I, df i) t :=
  hasConformableDerivWithinAt_sum ht hf
/-- Product rule for `HasConformableDerivAt` at `t > 0`. -/
theorem HasConformableDerivAt.mul (hf : HasConformableDerivAt α f df t)
    (hg : HasConformableDerivAt α g dg t) (ht : 0 < t) :
    HasConformableDerivAt α (fun x ↦ f x * g x) (df * g t + f t * dg) t :=
  HasConformableDerivWithinAt.mul hf hg ht
/-- Power rule for `HasConformableDerivAt` at `t > 0`. -/
theorem HasConformableDerivAt.pow (hf : HasConformableDerivAt α f df t) (ht : 0 < t) (n : ℕ) :
    HasConformableDerivAt α (fun x ↦ f x ^ n) ((n : ℝ) * f t ^ (n - 1) * df) t :=
  HasConformableDerivWithinAt.pow hf ht n

private lemma hasConformableDerivWithinAt_of_diff (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (ht : t ∈ s) (hf : ConformableDifferentiableWithinAt α f s t) :
    HasConformableDerivWithinAt α f (conformableDerivWithin α f s t) s t := by
  rcases hf with ⟨_, hd⟩; rwa [hd.conformableDerivWithin hs₀ hs ht]
private lemma hasConformableDerivWithinAt_of_pos_diff (ht : 0 < t) (hs : UniqueDiffWithinAt ℝ s t)
    (hf : ConformableDifferentiableWithinAt α f s t) :
    HasConformableDerivWithinAt α f (conformableDerivWithin α f s t) s t := by
  rcases hf with ⟨_, hd⟩; rwa [hd.conformableDerivWithin_of_pos ht hs]

/-- Additivity of `conformableDerivWithin`. -/
theorem conformableDerivWithin_add (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ConformableDifferentiableWithinAt α f s t)
    (hg : ConformableDifferentiableWithinAt α g s t) : conformableDerivWithin α (f + g) s t =
      conformableDerivWithin α f s t + conformableDerivWithin α g s t :=
  ((hasConformableDerivWithinAt_of_diff hs₀ hs ht hf).add
    (hasConformableDerivWithinAt_of_diff hs₀ hs ht hg)).conformableDerivWithin hs₀ hs ht
/-- Negation rule for `conformableDerivWithin`. -/
theorem conformableDerivWithin_neg (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ConformableDifferentiableWithinAt α f s t) :
    conformableDerivWithin α (-f) s t = -conformableDerivWithin α f s t :=
  (hasConformableDerivWithinAt_of_diff hs₀ hs ht hf).neg.conformableDerivWithin hs₀ hs ht
/-- Scalar multiplication rule for `conformableDerivWithin`. -/
theorem conformableDerivWithin_const_mul (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (c : ℝ) (hf : ConformableDifferentiableWithinAt α f s t) :
    conformableDerivWithin α (fun x ↦ c * f x) s t = c * conformableDerivWithin α f s t :=
  ((hasConformableDerivWithinAt_of_diff hs₀ hs ht hf).const_mul c).conformableDerivWithin
    hs₀ hs ht
/-- Subtraction rule for `conformableDerivWithin`. -/
theorem conformableDerivWithin_sub (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ConformableDifferentiableWithinAt α f s t)
    (hg : ConformableDifferentiableWithinAt α g s t) : conformableDerivWithin α (f - g) s t =
      conformableDerivWithin α f s t - conformableDerivWithin α g s t :=
  ((hasConformableDerivWithinAt_of_diff hs₀ hs ht hf).sub
    (hasConformableDerivWithinAt_of_diff hs₀ hs ht hg)).conformableDerivWithin hs₀ hs ht
/-- Finite sum rule for `conformableDerivWithin`. -/
theorem conformableDerivWithin_sum {ι : Type*} {I : Finset ι} {α : ℝ} {f : ι → ℝ → ℝ}
    {s : Set ℝ} {t : ℝ} (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hf : ∀ i ∈ I, ConformableDifferentiableWithinAt α (f i) s t) :
    conformableDerivWithin α (fun x ↦ ∑ i ∈ I, f i x) s t =
      ∑ i ∈ I, conformableDerivWithin α (f i) s t :=
  (hasConformableDerivWithinAt_sum (hs₀ ht) fun i hi ↦
    hasConformableDerivWithinAt_of_diff hs₀ hs ht (hf i hi)).conformableDerivWithin hs₀ hs ht
/-- Product rule for `conformableDerivWithin` at `t > 0`. -/
theorem conformableDerivWithin_mul (ht : 0 < t) (hs : UniqueDiffWithinAt ℝ s t)
    (hf : ConformableDifferentiableWithinAt α f s t)
    (hg : ConformableDifferentiableWithinAt α g s t) :
    conformableDerivWithin α (fun x ↦ f x * g x) s t =
      conformableDerivWithin α f s t * g t + f t * conformableDerivWithin α g s t :=
  ((hasConformableDerivWithinAt_of_pos_diff ht hs hf).mul
    (hasConformableDerivWithinAt_of_pos_diff ht hs hg) ht).conformableDerivWithin_of_pos ht hs
/-- Power rule for `conformableDerivWithin` at `t > 0`. -/
theorem conformableDerivWithin_pow (ht : 0 < t) (hs : UniqueDiffWithinAt ℝ s t)
    (hf : ConformableDifferentiableWithinAt α f s t) (n : ℕ) :
    conformableDerivWithin α (fun x ↦ f x ^ n) s t =
      (n : ℝ) * f t ^ (n - 1) * conformableDerivWithin α f s t :=
  ((hasConformableDerivWithinAt_of_pos_diff ht hs hf).pow ht n).conformableDerivWithin_of_pos ht hs
/-- Additivity of `conformableDeriv`. -/
theorem conformableDeriv_add (hf : ConformableDifferentiableAt α f t)
    (hg : ConformableDifferentiableAt α g t) : conformableDeriv α (f + g) t =
      conformableDeriv α f t + conformableDeriv α g t :=
  conformableDerivWithin_add Subset.rfl (uniqueDiffOn_Ici 0) hf.choose_spec.nonneg hf hg
/-- Negation rule for `conformableDeriv`. -/
theorem conformableDeriv_neg (hf : ConformableDifferentiableAt α f t) : conformableDeriv α (-f) t =
    -conformableDeriv α f t :=
  conformableDerivWithin_neg Subset.rfl (uniqueDiffOn_Ici 0) hf.choose_spec.nonneg hf
/-- Subtraction rule for `conformableDeriv`. -/
theorem conformableDeriv_sub (hf : ConformableDifferentiableAt α f t)
    (hg : ConformableDifferentiableAt α g t) : conformableDeriv α (f - g) t =
      conformableDeriv α f t - conformableDeriv α g t :=
  conformableDerivWithin_sub Subset.rfl (uniqueDiffOn_Ici 0) hf.choose_spec.nonneg hf hg
/-- Scalar multiplication rule for `conformableDeriv`. -/
theorem conformableDeriv_const_mul (c : ℝ) (hf : ConformableDifferentiableAt α f t) :
    conformableDeriv α (fun x ↦ c * f x) t = c * conformableDeriv α f t :=
  conformableDerivWithin_const_mul Subset.rfl (uniqueDiffOn_Ici 0) hf.choose_spec.nonneg c hf
/-- Finite sum rule for `conformableDeriv`. -/
theorem conformableDeriv_sum {ι : Type*} {I : Finset ι} {α : ℝ} {f : ι → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ i ∈ I, ConformableDifferentiableAt α (f i) t) :
    conformableDeriv α (fun x ↦ ∑ i ∈ I, f i x) t = ∑ i ∈ I, conformableDeriv α (f i) t :=
  conformableDerivWithin_sum Subset.rfl (uniqueDiffOn_Ici 0) ht hf
/-- Product rule for `conformableDeriv` at `t > 0`. -/
theorem conformableDeriv_mul (ht : 0 < t) (hf : ConformableDifferentiableAt α f t)
    (hg : ConformableDifferentiableAt α g t) : conformableDeriv α (fun x ↦ f x * g x) t =
      conformableDeriv α f t * g t + f t * conformableDeriv α g t :=
  conformableDerivWithin_mul ht (uniqueDiffOn_Ici 0 t ht.le) hf hg
/-- Power rule for `conformableDeriv` at `t > 0`. -/
theorem conformableDeriv_pow (ht : 0 < t) (hf : ConformableDifferentiableAt α f t) (n : ℕ) :
    conformableDeriv α (fun x ↦ f x ^ n) t = (n : ℝ) * f t ^ (n - 1) * conformableDeriv α f t :=
  conformableDerivWithin_pow ht (uniqueDiffOn_Ici 0 t ht.le) hf n

end ConformableDeriv

/-! ### Iterated Conformable Derivatives -/

section IteratedConformableDeriv

/-- `n`-th iterated conformable fractional derivative of `f` of order `α` within `s`. -/
@[expose] noncomputable def iteratedConformableDerivWithin (α : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (s : Set ℝ) : ℝ → ℝ := (fun g ↦ conformableDerivWithin α g s)^[n] f
/-- Definitional unfolding of `Real.iteratedConformableDerivWithin`. -/
lemma iteratedConformableDerivWithin_def (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedConformableDerivWithin α n f s = (fun g ↦ conformableDerivWithin α g s)^[n] f := rfl
/-- `n`-th global iterated conformable fractional derivative of `f` of order `α`. -/
@[expose] noncomputable def iteratedConformableDeriv (α : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  iteratedConformableDerivWithin α n f (Ici 0)
/-- Definitional unfolding of `Real.iteratedConformableDeriv`. -/
lemma iteratedConformableDeriv_def (α : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedConformableDeriv α n f = iteratedConformableDerivWithin α n f (Ici 0) := rfl
/-- `f` has conformable differentiability order `n` on `s`. -/
@[expose] def ConformableDiffOrderOn (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ k < n, ConformableDifferentiableOn α (iteratedConformableDerivWithin α k f s) s

/-- Order-`0` iterated conformable derivative within `s`. -/
@[simp, grind =] theorem iteratedConformableDerivWithin_zero (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedConformableDerivWithin α 0 f s = f := rfl
/-- Order-`0` global iterated conformable derivative. -/
@[simp, grind =] theorem iteratedConformableDeriv_zero (α : ℝ) (f : ℝ → ℝ) :
    iteratedConformableDeriv α 0 f = f := rfl
/-- Order-`1` iterated conformable derivative within `s`. -/
@[simp, grind =] theorem iteratedConformableDerivWithin_one (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedConformableDerivWithin α 1 f s = conformableDerivWithin α f s := rfl
/-- Order-`1` global iterated conformable derivative. -/
@[simp, grind =] theorem iteratedConformableDeriv_one (α : ℝ) (f : ℝ → ℝ) :
    iteratedConformableDeriv α 1 f = conformableDeriv α f := rfl
/-- Successor-left recurrence for `iteratedConformableDerivWithin`. -/
@[simp, grind =] theorem iteratedConformableDerivWithin_succ_left (α : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (s : Set ℝ) : iteratedConformableDerivWithin α (n + 1) f s =
      conformableDerivWithin α (iteratedConformableDerivWithin α n f s) s :=
  Function.iterate_succ_apply' (fun g ↦ conformableDerivWithin α g s) n f
/-- Successor-right recurrence for `iteratedConformableDerivWithin`. -/
theorem iteratedConformableDerivWithin_succ_right (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedConformableDerivWithin α (n + 1) f s =
      iteratedConformableDerivWithin α n (conformableDerivWithin α f s) s :=
  Function.iterate_succ_apply (fun g ↦ conformableDerivWithin α g s) n f
/-- Successor-left recurrence for `iteratedConformableDeriv`. -/
@[simp, grind =] theorem iteratedConformableDeriv_succ_left (α : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedConformableDeriv α (n + 1) f = conformableDeriv α (iteratedConformableDeriv α n f) :=
  iteratedConformableDerivWithin_succ_left α n f (Ici 0)
/-- Successor-right recurrence for `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_succ_right (α : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    iteratedConformableDeriv α (n + 1) f = iteratedConformableDeriv α n (conformableDeriv α f) :=
  iteratedConformableDerivWithin_succ_right α n f (Ici 0)

variable {α : ℝ} {n k : ℕ} {f g : ℝ → ℝ} {s : Set ℝ} {a b t : ℝ}

/-- Positive-order `iteratedConformableDerivWithin` vanishes for `t < 0`. -/
@[grind =] theorem iteratedConformableDerivWithin_of_neg (ht : t < 0) :
    iteratedConformableDerivWithin α (k + 1) f s t = 0 := by
  rw [iteratedConformableDerivWithin_succ_left, conformableDerivWithin_of_neg ht]
/-- Positive-order `iteratedConformableDeriv` vanishes for `t < 0`. -/
@[grind =] theorem iteratedConformableDeriv_of_neg (ht : t < 0) :
    iteratedConformableDeriv α (k + 1) f t = 0 := iteratedConformableDerivWithin_of_neg ht
/-- Downward monotonicity of `ConformableDiffOrderOn` in the order `n`. -/
theorem ConformableDiffOrderOn.of_le {m n : ℕ} (hmn : m ≤ n)
    (hf : ConformableDiffOrderOn α n f s) : ConformableDiffOrderOn α m f s :=
  fun k hk ↦ hf k (hk.trans_le hmn)

/-- On `(0, ∞)`, `Real.iteratedConformableDeriv` agrees with `_root_.iteratedConformableDeriv`
for `k ≤ n` whenever `f` has `ConformableDiffOrderOn α n f (Ici 0)`. -/
theorem iteratedConformableDeriv_eqOn_Ioi (hord : ConformableDiffOrderOn α n f (Ici 0))
    (hk : k ≤ n) :
    EqOn (iteratedConformableDeriv α k f) (_root_.iteratedConformableDeriv k α f) (Ioi 0) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro t ht
    rw [iteratedConformableDeriv_succ_left, _root_.iteratedConformableDeriv_succ]
    rw [conformableDeriv_eq_root (f := iteratedConformableDeriv α k f) ht
      ((conformableDifferentiableAt_iff_root ht).mp (hord k hk t ht.le))]
    exact _root_.conformableDeriv_congr_of_eventuallyEq
      ((ih (Nat.le_of_succ_le hk)).eventuallyEq_of_mem (Ioi_mem_nhds ht)) ht

private lemma Icc_subset_Ici_of_nonneg (ha : 0 ≤ a) : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1

private lemma nhdsWithin_Icc_inter_Ioi_zero (hb : 0 < b) :
    𝓝[Icc 0 b ∩ Ioi 0] (0 : ℝ) = 𝓝[Ici 0 ∩ Ioi 0] 0 :=
  nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hb) <| by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Iio, mem_Ici]
    exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, fun h ↦ ⟨⟨⟨h.1.1, h.2.le⟩, h.1.2⟩, h.2⟩⟩

private lemma conformableDerivWithin_eq_of_eventuallyEq {s₁ s₂ : Set ℝ} (ht : 0 < t)
    (hs₁ : s₁ ∈ 𝓝 t) (hs₂ : s₂ ∈ 𝓝 t) (hfg : f =ᶠ[𝓝 t] g) :
    conformableDerivWithin α f s₁ t = conformableDerivWithin α g s₂ t := by
  have hct : Tendsto (fun ε ↦ t + ε * t ^ (1 - α)) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (show ContinuousAt (fun ε ↦ t + ε * t ^ (1 - α)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  simp only [conformableDerivWithin, ht, ↓reduceIte,
    comap_conformable_mem_nhds hs₁, comap_conformable_mem_nhds hs₂, limUnder]
  congr 1; exact Filter.map_congr <| (hct.eventually hfg).mono fun ε hε ↦ by
    simp only [conformableDiffQuot_apply]; rw [hε, hfg.eq_of_nhds]
/-- Localization of `conformableDerivWithin` to `conformableDeriv` on neighborhoods of `t > 0`. -/
theorem conformableDerivWithin_eq_conformableDeriv_of_mem_nhds (ht : 0 < t) (hs : s ∈ 𝓝 t) :
    conformableDerivWithin α f s t = conformableDeriv α f t :=
  conformableDerivWithin_eq_of_eventuallyEq ht hs (Ici_mem_nhds ht) EventuallyEq.rfl
/-- Localization of `conformableDerivWithin` at `0` on `Icc 0 b` (`0 < b`). -/
theorem conformableDerivWithin_Icc_zero_eq_conformableDeriv (hb : 0 < b) :
    conformableDerivWithin α f (Icc 0 b) 0 = conformableDeriv α f 0 := by
  simp only [conformableDeriv_def, conformableDerivWithin_zero_eq,
    nhdsWithin_Icc_inter_Ioi_zero hb, limUnder]; congr 1
  have hIoo : Ioo (0 : ℝ) b ∈ 𝓝[Ici 0 ∩ Ioi 0] (0 : ℝ) :=
    (inter_eq_right.mpr (Ioi_subset_Ici_self (a := (0 : ℝ)))).symm ▸ Ioo_mem_nhdsGT hb
  exact Filter.map_congr <| eventually_of_mem hIoo fun τ hτ ↦
    conformableDerivWithin_eq_conformableDeriv_of_mem_nhds hτ.1 (Icc_mem_nhds hτ.1 hτ.2)
/-- Localization of `iteratedConformableDerivWithin` on `Ioo a b` for `0 ≤ a`. -/
theorem iteratedConformableDerivWithin_Icc_eqOn_Ioo (n : ℕ) (ha : 0 ≤ a) :
    EqOn (iteratedConformableDerivWithin α n f (Icc a b))
      (iteratedConformableDeriv α n f) (Ioo a b) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro t ht; rw [iteratedConformableDerivWithin_succ_left, iteratedConformableDeriv_succ_left]
    exact conformableDerivWithin_eq_of_eventuallyEq (ha.trans_lt ht.1) (Icc_mem_nhds ht.1 ht.2)
      (Ici_mem_nhds (ha.trans_lt ht.1)) (ih.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2))
/-- Localization on `Icc a b` (`0 ≤ a < b`) under `ConformableDiffOrderOn α n f (Ici 0)`. -/
theorem iteratedConformableDerivWithin_Icc_eqOn_Icc (ha : 0 ≤ a) (hab : a < b)
    (hord : ConformableDiffOrderOn α n f (Ici 0)) (hk : k ≤ n) :
    EqOn (iteratedConformableDerivWithin α k f (Icc a b))
      (iteratedConformableDeriv α k f) (Icc a b) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro t ht; rw [iteratedConformableDerivWithin_succ_left, iteratedConformableDeriv_succ_left,
      conformableDeriv_def, iteratedConformableDeriv_def]
    obtain ⟨d, hd⟩ := hord k hk t (ha.trans ht.1)
    have hicc := (hd.mono (Icc_subset_Ici_of_nonneg ha)).congr
      (ih (Nat.le_of_succ_le hk)).symm (Or.inr ht)
    rw [hicc.conformableDerivWithin (Icc_subset_Ici_of_nonneg ha) (uniqueDiffOn_Icc hab) ht,
      hd.conformableDerivWithin Subset.rfl (uniqueDiffOn_Ici 0) (ha.trans ht.1)]
/-- Localization of `ConformableDiffOrderOn` from `Ici 0` to `Icc a b` (`0 ≤ a < b`). -/
theorem ConformableDiffOrderOn.mono_Icc_Ici (ha : 0 ≤ a) (hab : a < b)
    (hord : ConformableDiffOrderOn α n f (Ici 0)) : ConformableDiffOrderOn α n f (Icc a b) :=
  fun k hk t ht ↦ let ⟨d, hd⟩ := hord k hk t (ha.trans ht.1)
  ⟨d, (hd.mono (Icc_subset_Ici_of_nonneg ha)).congr
    (iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hord hk.le).symm (Or.inr ht)⟩
/-- Automatic right-continuity at `0` of `conformableDerivWithin α f s`. -/
theorem ConformableDifferentiableWithinAt.continuousWithinAt_derivWithin_zero
    (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hf : ConformableDifferentiableWithinAt α f s 0) :
    ContinuousWithinAt (conformableDerivWithin α f s) s 0 := by
  rcases hf with ⟨d, hd⟩
  have hnhds : 𝓝[s] (0 : ℝ) = 𝓝[insert 0 (s \ {0})] 0 := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0]
  rw [ContinuousWithinAt, hnhds, nhdsWithin_insert, tendsto_sup, sdiff_zero_eq_inter_Ioi hs₀]
  exact ⟨tendsto_pure_nhds _ _, hd.conformableDerivWithin hs₀ hs h0 ▸
    hasConformableDerivWithinAt_zero_tendsto hd
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hs τ hτ.1)⟩
/-- Automatic right-continuity at `0` for iterated conformable derivatives of order `1 ≤ k ≤ n`. -/
theorem ConformableDiffOrderOn.continuousWithinAt_zero (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (h0 : (0 : ℝ) ∈ s) (hord : ConformableDiffOrderOn α n f s) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ContinuousWithinAt (iteratedConformableDerivWithin α k f s) s 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  rw [iteratedConformableDerivWithin_succ_left]
  exact (hord m hkn 0 h0).continuousWithinAt_derivWithin_zero hs₀ hs h0
/-- Continuity on `s` of `iteratedConformableDerivWithin α k f s` for `k < n`. -/
theorem ConformableDiffOrderOn.continuousOn (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (hord : ConformableDiffOrderOn α n f s) (hk : k < n)
    (h0 : (0 : ℝ) ∈ s → k = 0 → ContinuousWithinAt f s 0) :
    ContinuousOn (iteratedConformableDerivWithin α k f s) s := fun t ht ↦ by
  rcases (hs₀ ht).eq_or_lt with rfl | ht_pos
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using h0 ht rfl
    · exact hord.continuousWithinAt_zero hs₀ hs ht hk_pos hk.le
  · exact (hord k hk t ht).continuousWithinAt ht_pos
/-- Continuity on `Ici 0` of `iteratedConformableDeriv α k f` for `k < n`. -/
theorem ConformableDiffOrderOn.continuousOn_Ici (hord : ConformableDiffOrderOn α n f (Ici 0))
    (hk : k < n) (h0 : k = 0 → ContinuousWithinAt f (Ici 0) 0) :
    ContinuousOn (iteratedConformableDeriv α k f) (Ici 0) :=
  hord.continuousOn Subset.rfl (uniqueDiffOn_Ici 0) hk (fun _ hk0 ↦ h0 hk0)
/-- Continuity on `Icc a b` of `iteratedConformableDerivWithin α k f (Icc a b)` for `k < n`. -/
theorem ConformableDiffOrderOn.continuousOn_Icc (ha : 0 ≤ a) (hab : a < b)
    (hord : ConformableDiffOrderOn α n f (Icc a b)) (hk : k < n)
    (h0 : (0 : ℝ) ∈ Icc a b → k = 0 → ContinuousWithinAt f (Icc a b) 0) :
    ContinuousOn (iteratedConformableDerivWithin α k f (Icc a b)) (Icc a b) :=
  hord.continuousOn (Icc_subset_Ici_of_nonneg ha) (uniqueDiffOn_Icc hab) hk h0

private lemma conformableDerivWithin_linear (c₁ c₂ : ℝ) (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (ht : t ∈ s) (hf : ConformableDifferentiableWithinAt α f s t)
    (hg : ConformableDifferentiableWithinAt α g s t) :
    conformableDerivWithin α (fun x ↦ c₁ * f x + c₂ * g x) s t =
      c₁ * conformableDerivWithin α f s t + c₂ * conformableDerivWithin α g s t :=
  (((hasConformableDerivWithinAt_of_diff hs₀ hs ht hf).const_mul c₁).add
    ((hasConformableDerivWithinAt_of_diff hs₀ hs ht hg).const_mul c₂)).conformableDerivWithin
    hs₀ hs ht
private lemma iteratedConformableDerivWithin_linear_aux (c₁ c₂ : ℝ) (hs₀ : s ⊆ Ici 0)
    (hs : UniqueDiffOn ℝ s) (hf : ConformableDiffOrderOn α n f s)
    (hg : ConformableDiffOrderOn α n g s) (h : ℝ → ℝ)
    (hh : EqOn h (fun x ↦ c₁ * f x + c₂ * g x) s) :
    ∀ k ≤ n, EqOn (iteratedConformableDerivWithin α k h s)
      (fun x ↦ c₁ * iteratedConformableDerivWithin α k f s x +
        c₂ * iteratedConformableDerivWithin α k g s x) s ∧
      (k < n → ConformableDifferentiableOn α (iteratedConformableDerivWithin α k h s) s) := by
  intro k hk; induction k with
  | zero => exact ⟨hh, fun hk0 t ht ↦ ⟨_, (((hf 0 hk0 t ht).choose_spec.const_mul c₁).add
      ((hg 0 hk0 t ht).choose_spec.const_mul c₂)).congr hh.symm (Or.inr ht)⟩⟩
  | succ k ih =>
    have heq : EqOn (iteratedConformableDerivWithin α (k + 1) h s)
        (fun x ↦ c₁ * iteratedConformableDerivWithin α (k + 1) f s x +
          c₂ * iteratedConformableDerivWithin α (k + 1) g s x) s := fun t ht ↦ by
      rw [iteratedConformableDerivWithin_succ_left,
        conformableDerivWithin_congr (ih (Nat.lt_of_succ_le hk).le).1 (Or.inr ht),
        conformableDerivWithin_linear c₁ c₂ hs₀ hs ht (hf k hk t ht) (hg k hk t ht),
        ← iteratedConformableDerivWithin_succ_left, ← iteratedConformableDerivWithin_succ_left]
    exact ⟨heq, fun hk1 t ht ↦ ⟨_, (((hf (k + 1) hk1 t ht).choose_spec.const_mul c₁).add
      ((hg (k + 1) hk1 t ht).choose_spec.const_mul c₂)).congr heq.symm (Or.inr ht)⟩⟩
/-- Sum closure of `ConformableDiffOrderOn`. -/
theorem ConformableDiffOrderOn.add (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (hf : ConformableDiffOrderOn α n f s) (hg : ConformableDiffOrderOn α n g s) :
    ConformableDiffOrderOn α n (f + g) s := fun k hk ↦
  (iteratedConformableDerivWithin_linear_aux 1 1 hs₀ hs hf hg (f + g)
    (fun _ _ ↦ by simp) k hk.le).2 hk
/-- Additivity of `iteratedConformableDerivWithin` on `s`. -/
theorem iteratedConformableDerivWithin_add (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (hf : ConformableDiffOrderOn α n f s) (hg : ConformableDiffOrderOn α n g s) (hk : k ≤ n) :
    EqOn (iteratedConformableDerivWithin α k (f + g) s)
      (iteratedConformableDerivWithin α k f s + iteratedConformableDerivWithin α k g s) s :=
  fun _ ht ↦ by simpa using (iteratedConformableDerivWithin_linear_aux 1 1 hs₀ hs hf hg (f + g)
    (fun _ _ ↦ by simp) k hk).1 ht
/-- Scalar multiplication closure of `ConformableDiffOrderOn`. -/
theorem ConformableDiffOrderOn.const_mul (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (c : ℝ)
    (hf : ConformableDiffOrderOn α n f s) : ConformableDiffOrderOn α n (fun x ↦ c * f x) s :=
  fun k hk ↦ (iteratedConformableDerivWithin_linear_aux c 0 hs₀ hs hf hf (fun x ↦ c * f x)
    (fun _ _ ↦ by simp) k hk.le).2 hk
/-- Scalar multiplication rule for `iteratedConformableDerivWithin` on `s`. -/
theorem iteratedConformableDerivWithin_const_mul (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (c : ℝ)
    (hf : ConformableDiffOrderOn α n f s) (hk : k ≤ n) :
    EqOn (iteratedConformableDerivWithin α k (fun x ↦ c * f x) s)
      (fun x ↦ c * iteratedConformableDerivWithin α k f s x) s := fun _ ht ↦ by
  simpa using (iteratedConformableDerivWithin_linear_aux c 0 hs₀ hs hf hf (fun x ↦ c * f x)
    (fun _ _ ↦ by simp) k hk).1 ht
/-- Subtraction closure of `ConformableDiffOrderOn`. -/
theorem ConformableDiffOrderOn.sub (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (hf : ConformableDiffOrderOn α n f s) (hg : ConformableDiffOrderOn α n g s) :
    ConformableDiffOrderOn α n (f - g) s := fun k hk ↦
  (iteratedConformableDerivWithin_linear_aux 1 (-1) hs₀ hs hf hg (f - g)
    (fun _ _ ↦ by simp [sub_eq_add_neg]) k hk.le).2 hk
/-- Subtraction rule for `iteratedConformableDerivWithin` on `s`. -/
theorem iteratedConformableDerivWithin_sub (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (hf : ConformableDiffOrderOn α n f s) (hg : ConformableDiffOrderOn α n g s) (hk : k ≤ n) :
    EqOn (iteratedConformableDerivWithin α k (f - g) s)
      (iteratedConformableDerivWithin α k f s - iteratedConformableDerivWithin α k g s) s :=
  fun _ ht ↦ by
    simpa [sub_eq_add_neg] using (iteratedConformableDerivWithin_linear_aux 1 (-1) hs₀ hs hf hg
      (f - g) (fun _ _ ↦ by simp [sub_eq_add_neg]) k hk).1 ht
private lemma iteratedConformableDerivWithin_zero_eqOn (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s)
    (m : ℕ) : EqOn (iteratedConformableDerivWithin α m (fun _ ↦ (0 : ℝ)) s) (fun _ ↦ 0) s := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro t ht
    rw [iteratedConformableDerivWithin_succ_left, conformableDerivWithin_congr ih (Or.inr ht)]
    exact (hasConformableDerivWithinAt_const (hs₀ ht) 0).conformableDerivWithin hs₀ hs ht
/-- Finite sum closure of `ConformableDiffOrderOn`. -/
theorem ConformableDiffOrderOn.sum {ι : Type*} {I : Finset ι} {f : ι → ℝ → ℝ} (hs₀ : s ⊆ Ici 0)
    (hs : UniqueDiffOn ℝ s) (hf : ∀ i ∈ I, ConformableDiffOrderOn α n (f i) s) :
    ConformableDiffOrderOn α n (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun k _ t ht ↦ ⟨0,
      (hasConformableDerivWithinAt_const (hs₀ ht) 0).congr
        (iteratedConformableDerivWithin_zero_eqOn hs₀ hs k).symm (Or.inr ht)⟩
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add hs₀ hs
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Finite sum rule for `iteratedConformableDerivWithin` on `s`. -/
theorem iteratedConformableDerivWithin_sum {ι : Type*} {I : Finset ι} {f : ι → ℝ → ℝ}
    (hs₀ : s ⊆ Ici 0) (hs : UniqueDiffOn ℝ s) (hf : ∀ i ∈ I, ConformableDiffOrderOn α n (f i) s)
    (hk : k ≤ n) : EqOn (iteratedConformableDerivWithin α k (fun x ↦ ∑ i ∈ I, f i x) s)
      (fun x ↦ ∑ i ∈ I, iteratedConformableDerivWithin α k (f i) s x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact iteratedConformableDerivWithin_zero_eqOn hs₀ hs k
  | insert a I ha ih =>
    intro t ht; simp only [Finset.sum_insert ha]
    have ha_ord := hf a (Finset.mem_insert_self a I)
    have hI_ord := ConformableDiffOrderOn.sum hs₀ hs fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    change iteratedConformableDerivWithin α k (f a + fun x ↦ ∑ i ∈ I, f i x) s t = _
    rw [iteratedConformableDerivWithin_add hs₀ hs ha_ord hI_ord hk ht, Pi.add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ht]
/-- Additivity of global `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_add (hf : ConformableDiffOrderOn α n f (Ici 0))
    (hg : ConformableDiffOrderOn α n g (Ici 0)) (hk : k ≤ n) (ht : 0 ≤ t) :
    iteratedConformableDeriv α k (f + g) t =
      iteratedConformableDeriv α k f t + iteratedConformableDeriv α k g t :=
  iteratedConformableDerivWithin_add Subset.rfl (uniqueDiffOn_Ici 0) hf hg hk ht
/-- Scalar multiplication rule for global `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_const_mul (c : ℝ) (hf : ConformableDiffOrderOn α n f (Ici 0))
    (hk : k ≤ n) (ht : 0 ≤ t) :
    iteratedConformableDeriv α k (fun x ↦ c * f x) t = c * iteratedConformableDeriv α k f t :=
  iteratedConformableDerivWithin_const_mul Subset.rfl (uniqueDiffOn_Ici 0) c hf hk ht
/-- Subtraction rule for global `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_sub (hf : ConformableDiffOrderOn α n f (Ici 0))
    (hg : ConformableDiffOrderOn α n g (Ici 0)) (hk : k ≤ n) (ht : 0 ≤ t) :
    iteratedConformableDeriv α k (f - g) t =
      iteratedConformableDeriv α k f t - iteratedConformableDeriv α k g t :=
  iteratedConformableDerivWithin_sub Subset.rfl (uniqueDiffOn_Ici 0) hf hg hk ht
/-- Finite sum rule for global `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_sum {ι : Type*} {I : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, ConformableDiffOrderOn α n (f i) (Ici 0)) (hk : k ≤ n) (ht : 0 ≤ t) :
    iteratedConformableDeriv α k (fun x ↦ ∑ i ∈ I, f i x) t =
      ∑ i ∈ I, iteratedConformableDeriv α k (f i) t :=
  iteratedConformableDerivWithin_sum Subset.rfl (uniqueDiffOn_Ici 0) hf hk ht

end IteratedConformableDeriv

/-! ### Time Reparametrization -/

section TimeReparametrization

/-- Conformable time reparametrization `φ_α(t) = t ^ α / α`. -/
@[expose] noncomputable def conformableTime (α t : ℝ) : ℝ := t ^ α / α
/-- Definitional unfolding of `Real.conformableTime`. -/
lemma conformableTime_def (α t : ℝ) : conformableTime α t = t ^ α / α := rfl
/-- Inverse conformable time reparametrization `ψ_α(u) = (α * u) ^ (1 / α)`. -/
@[expose] noncomputable def conformableInvTime (α u : ℝ) : ℝ := (α * u) ^ (1 / α)
/-- Definitional unfolding of `Real.conformableInvTime`. -/
lemma conformableInvTime_def (α u : ℝ) : conformableInvTime α u = (α * u) ^ (1 / α) := rfl

variable {α a b d t u : ℝ} {f g : ℝ → ℝ} {n k : ℕ}

/-- Value of `conformableTime` at `0` for `α ≠ 0`. -/
@[simp, grind =] theorem conformableTime_zero (hα : α ≠ 0) : conformableTime α 0 = 0 := by
  rw [conformableTime_def, zero_rpow hα, zero_div]
/-- Value of `conformableInvTime` at `0` for `α ≠ 0`. -/
@[simp, grind =] theorem conformableInvTime_zero (hα : α ≠ 0) : conformableInvTime α 0 = 0 := by
  rw [conformableInvTime_def, mul_zero, zero_rpow (one_div_ne_zero hα)]
/-- Nonnegativity of `conformableTime` on `Ici 0` for `α > 0`. -/
theorem conformableTime_nonneg (hα : 0 < α) (ht : 0 ≤ t) : 0 ≤ conformableTime α t :=
  div_nonneg (rpow_nonneg ht _) hα.le
/-- Positivity of `conformableTime` on `Ioi 0` for `α > 0`. -/
theorem conformableTime_pos (hα : 0 < α) (ht : 0 < t) : 0 < conformableTime α t :=
  div_pos (rpow_pos_of_pos ht _) hα
/-- Nonnegativity of `conformableInvTime` on `Ici 0` for `α > 0`. -/
theorem conformableInvTime_nonneg (hα : 0 < α) (hu : 0 ≤ u) : 0 ≤ conformableInvTime α u :=
  rpow_nonneg (mul_nonneg hα.le hu) _
/-- Positivity of `conformableInvTime` on `Ioi 0` for `α > 0`. -/
theorem conformableInvTime_pos (hα : 0 < α) (hu : 0 < u) : 0 < conformableInvTime α u :=
  rpow_pos_of_pos (mul_pos hα hu) _
/-- Left-inverse law `conformableInvTime α (conformableTime α t) = t` for `α > 0`, `t ≥ 0`. -/
@[simp, grind =] theorem conformableInvTime_conformableTime (hα : 0 < α) (ht : 0 ≤ t) :
    conformableInvTime α (conformableTime α t) = t := by
  rw [conformableInvTime_def, conformableTime_def, mul_div_cancel₀ _ hα.ne', one_div,
    rpow_rpow_inv ht hα.ne']
/-- Right-inverse law `conformableTime α (conformableInvTime α u) = u` for `α > 0`, `u ≥ 0`. -/
@[simp, grind =] theorem conformableTime_conformableInvTime (hα : 0 < α) (hu : 0 ≤ u) :
    conformableTime α (conformableInvTime α u) = u := by
  rw [conformableTime_def, conformableInvTime_def, one_div,
    rpow_inv_rpow (mul_nonneg hα.le hu) hα.ne', mul_div_cancel_left₀ _ hα.ne']
/-- Strict monotonicity of `conformableTime α` on `Ici 0` for `α > 0`. -/
theorem strictMonoOn_conformableTime (hα : 0 < α) : StrictMonoOn (conformableTime α) (Ici 0) :=
  fun _ ha _ _ hab ↦ div_lt_div_of_pos_right (rpow_lt_rpow ha hab hα) hα
/-- Strict monotonicity of `conformableInvTime α` on `Ici 0` for `α > 0`. -/
theorem strictMonoOn_conformableInvTime (hα : 0 < α) :
    StrictMonoOn (conformableInvTime α) (Ici 0) := fun _ ha _ _ hab ↦
  rpow_lt_rpow (mul_nonneg hα.le ha) (mul_lt_mul_of_pos_left hab hα) (one_div_pos.mpr hα)
/-- Continuity of `conformableTime α` on `ℝ` for `α ≥ 0`. -/
theorem continuous_conformableTime (hα : 0 ≤ α) : Continuous (conformableTime α) :=
  (continuous_rpow_const hα).div_const α
/-- Continuity of `conformableInvTime α` on `ℝ` for `α ≥ 0`. -/
theorem continuous_conformableInvTime (hα : 0 ≤ α) : Continuous (conformableInvTime α) :=
  (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hα)
/-- Continuity on `s` of `conformableTime α` for `α ≥ 0`. -/
theorem continuousOn_conformableTime (hα : 0 ≤ α) {s : Set ℝ} :
    ContinuousOn (conformableTime α) s := (continuous_conformableTime hα).continuousOn
/-- Continuity on `s` of `conformableInvTime α` for `α ≥ 0`. -/
theorem continuousOn_conformableInvTime (hα : 0 ≤ α) {s : Set ℝ} :
    ContinuousOn (conformableInvTime α) s := (continuous_conformableInvTime hα).continuousOn
/-- Classical derivative of `conformableTime α` on `Ioi 0` for `α ≠ 0`. -/
theorem hasDerivAt_conformableTime (hα : α ≠ 0) (ht : 0 < t) :
    HasDerivAt (conformableTime α) (t ^ (α - 1)) t := by
  have h := (hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
  rwa [mul_div_cancel_left₀ _ hα] at h
/-- Classical derivative of `conformableInvTime α` on `Ioi 0` for `α > 0`. -/
theorem hasDerivAt_conformableInvTime (hα : 0 < α) (hu : 0 < u) :
    HasDerivAt (conformableInvTime α) ((conformableInvTime α u) ^ (1 - α)) u := by
  have hr := (hasDerivAt_rpow_const (p := 1 / α) (Or.inl (mul_pos hα hu).ne')).comp u
    (by simpa using (hasDerivAt_id u).const_mul α)
  refine hr.congr_deriv ?_
  rw [conformableInvTime_def, ← rpow_mul (mul_nonneg hα.le hu.le),
    show (1 / α) * (1 - α) = 1 / α - 1 from (by field_simp [hα.ne'])]
  field_simp [hα.ne']
/-- Chain rule pullback along `conformableTime α` at `t > 0`. -/
theorem hasConformableDerivWithinAt_comp_conformableTime {s s' : Set ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hg : HasDerivWithinAt g d s' (conformableTime α t)) (hst : MapsTo (conformableTime α) s s') :
    HasConformableDerivWithinAt α (g ∘ conformableTime α) d s t := by
  rw [hasConformableDerivWithinAt_iff_hasDerivWithinAt ht, mul_comm]
  exact hg.comp t (hasDerivAt_conformableTime hα ht).hasDerivWithinAt hst
/-- Chain rule pullback along `conformableTime α` at `t = 0`. -/
theorem hasConformableDerivWithinAt_comp_conformableTime_zero {g' : ℝ → ℝ} {s s' : Set ℝ}
    (hα : 0 < α) (hst : MapsTo (conformableTime α) s s')
    (hg : ∀ u ∈ s' ∩ Ioi 0, HasDerivWithinAt g (g' u) s' u)
    (hg' : Tendsto g' (𝓝[s' ∩ Ioi 0] 0) (𝓝 d)) :
    HasConformableDerivWithinAt α (g ∘ conformableTime α) d s 0 := by
  refine hasConformableDerivWithinAt_zero_iff.mpr ⟨fun τ ↦ g' (conformableTime α τ),
    eventually_nhdsWithin_of_forall fun τ hτ ↦ ((hasConformableDerivWithinAt_comp_conformableTime
      hα.ne' hτ.2 (hg _ ⟨hst hτ.1, conformableTime_pos hα hτ.2⟩) hst).hasDerivWithinAt hτ.2), ?_⟩
  have hcont : ContinuousWithinAt (conformableTime α) (s ∩ Ioi 0) 0 :=
    (continuous_conformableTime hα.le).continuousWithinAt
  rw [ContinuousWithinAt, conformableTime_zero hα.ne'] at hcont
  exact hg'.comp (tendsto_nhdsWithin_iff.mpr ⟨hcont,
    eventually_nhdsWithin_of_forall fun τ hτ ↦ ⟨hst hτ.1, conformableTime_pos hα hτ.2⟩⟩)
/-- Global chain rule pullback along `conformableTime α` at `t > 0`. -/
theorem hasConformableDerivAt_comp_conformableTime (hα : α ≠ 0) (ht : 0 < t)
    (hg : HasDerivAt g d (conformableTime α t)) :
    HasConformableDerivAt α (g ∘ conformableTime α) d t :=
  hasConformableDerivWithinAt_comp_conformableTime hα ht hg.hasDerivWithinAt (mapsTo_univ _ _)
private lemma hasConformableDerivAt_comp_conformableTime_Ici (hα : 0 < α)
    (hg : ContDiffOn ℝ n g (Ici 0)) (hk : k < n) (ht : 0 ≤ t) :
    HasConformableDerivAt α (fun x ↦ iteratedDerivWithin k g (Ici 0) (conformableTime α x))
      (iteratedDerivWithin (k + 1) g (Ici 0) (conformableTime α t)) t := by
  have hck : ContDiffOn ℝ (k + 1 : ℕ) g (Ici 0) := hg.of_le (by exact_mod_cast Nat.succ_le_of_lt hk)
  have hc1 : ContDiffOn ℝ 1 (iteratedDerivWithin k g (Ici 0)) (Ici 0) := by
    rcases k with _ | k
    · simpa using hck
    · exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        (uniqueDiffOn_Ici 0)).mp hck).2
  have hderiv := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hc1
  have hmaps : MapsTo (conformableTime α) (Ici 0) (Ici 0) := fun _ hx ↦ conformableTime_nonneg hα hx
  change HasConformableDerivWithinAt α
    ((iteratedDerivWithin k g (Ici 0)) ∘ conformableTime α) _ (Ici 0) t
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [conformableTime_zero hα.ne']
    have hcont : ContinuousWithinAt (iteratedDerivWithin (k + 1) g (Ici 0)) (Ici 0) 0 := by
      rw [iteratedDerivWithin_succ]; exact hderiv.2 0 le_rfl
    exact hasConformableDerivWithinAt_comp_conformableTime_zero
      (g := iteratedDerivWithin k g (Ici 0)) (g' := iteratedDerivWithin (k + 1) g (Ici 0)) hα
      hmaps (fun u hu ↦ by rw [iteratedDerivWithin_succ]; exact (hderiv.1 u hu.1).hasDerivWithinAt)
      (hcont.mono_left (nhdsWithin_mono 0 inter_subset_left))
  · exact hasConformableDerivWithinAt_comp_conformableTime hα.ne' ht_pos
      (by rw [iteratedDerivWithin_succ]; exact (hderiv.1 _ (hmaps ht)).hasDerivWithinAt) hmaps
/-- Pullback of `ContDiffOn ℝ n g (Ici 0)` along `conformableTime α` on `[0, ∞)`. -/
theorem iteratedConformableDeriv_comp_conformableTime (hα : 0 < α)
    (hg : ContDiffOn ℝ n g (Ici 0)) : ∀ k ≤ n, ∀ t ≥ 0,
      iteratedConformableDeriv α k (g ∘ conformableTime α) t =
        iteratedDerivWithin k g (Ici 0) (conformableTime α t) := by
  intro k hk; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro t ht; rw [iteratedConformableDeriv_succ_left]
    exact ((hasConformableDerivAt_comp_conformableTime_Ici hα hg hk ht).congr
      (fun x hx ↦ (ih (Nat.le_of_succ_le hk) x hx).symm)).conformableDeriv
/-- Pullback of `ContDiffOn ℝ n g (Ici 0)` has `ConformableDiffOrderOn α n _ (Ici 0)`. -/
theorem conformableDiffOrderOn_comp_conformableTime (hα : 0 < α) (hg : ContDiffOn ℝ n g (Ici 0)) :
    ConformableDiffOrderOn α n (g ∘ conformableTime α) (Ici 0) := fun k hk _ ht ↦
  ⟨_, HasConformableDerivWithinAt.congr (hasConformableDerivAt_comp_conformableTime_Ici hα hg hk ht)
    (fun x hx ↦ (iteratedConformableDeriv_comp_conformableTime hα hg k hk.le x hx).symm)
    (Or.inr ht)⟩
private lemma conformableInvTime_mapsTo_Icc (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MapsTo (conformableInvTime α) (Icc (conformableTime α a) (conformableTime α b)) (Icc a b) :=
  fun _ hu ↦ have hu0 : (0 : ℝ) ≤ _ := (conformableTime_nonneg hα ha).trans hu.1
  ⟨by simpa [conformableInvTime_conformableTime hα ha] using
      (strictMonoOn_conformableInvTime hα).monotoneOn (conformableTime_nonneg hα ha) hu0 hu.1,
   by simpa [conformableInvTime_conformableTime hα hb] using
      (strictMonoOn_conformableInvTime hα).monotoneOn hu0 (conformableTime_nonneg hα hb) hu.2⟩
private lemma conformableInvTime_mapsTo_Ioo (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MapsTo (conformableInvTime α) (Ioo (conformableTime α a) (conformableTime α b)) (Ioo a b) :=
  fun _ hu ↦ have hu0 : (0 : ℝ) ≤ _ := ((conformableTime_nonneg hα ha).trans_lt hu.1).le
  ⟨by simpa [conformableInvTime_conformableTime hα ha] using
      strictMonoOn_conformableInvTime hα (conformableTime_nonneg hα ha) hu0 hu.1,
   by simpa [conformableInvTime_conformableTime hα hb] using
      strictMonoOn_conformableInvTime hα hu0 (conformableTime_nonneg hα hb) hu.2⟩

/-- Forward pushforward of `ContinuousOn` from `Icc a b` along `conformableInvTime α`. -/
theorem continuousOn_comp_conformableInvTime (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (f ∘ conformableInvTime α) (Icc (conformableTime α a) (conformableTime α b)) :=
  hf.comp (continuousOn_conformableInvTime hα.le) (conformableInvTime_mapsTo_Icc hα ha hb)
/-- Forward pushforward of `ContinuousOn` from `Ioo a b` along `conformableInvTime α`. -/
theorem continuousOn_comp_conformableInvTime_Ioo (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ContinuousOn f (Ioo a b)) :
    ContinuousOn (f ∘ conformableInvTime α) (Ioo (conformableTime α a) (conformableTime α b)) :=
  hf.comp (continuousOn_conformableInvTime hα.le) (conformableInvTime_mapsTo_Ioo hα ha hb)
/-- Forward pushforward of `HasConformableDerivAt` at `u > 0` along `conformableInvTime α`. -/
theorem hasDerivAt_comp_conformableInvTime (hα : 0 < α) (hu : 0 < u)
    (hf : HasConformableDerivAt α f d (conformableInvTime α u)) :
    HasDerivAt (f ∘ conformableInvTime α) d u := by
  have ht_pos : 0 < conformableInvTime α u := conformableInvTime_pos hα hu
  simpa [mul_comm _ ((conformableInvTime α u) ^ (1 - α)), rpow_one_sub_mul_sub_one ht_pos α d]
    using (hf.hasDerivAt ht_pos).comp u (hasDerivAt_conformableInvTime hα hu)
/-- Forward pushforward of `HasConformableDerivAt` on `Ioo (a^α/α) (b^α/α)`. -/
theorem hasDerivAt_comp_conformableInvTime_Ioo (hα : 0 < α) (ha : 0 ≤ a)
    (hu : u ∈ Ioo (conformableTime α a) (conformableTime α b))
    (hf : HasConformableDerivAt α f d (conformableInvTime α u)) :
    HasDerivAt (f ∘ conformableInvTime α) d u :=
  hasDerivAt_comp_conformableInvTime hα ((conformableTime_nonneg hα ha).trans_lt hu.1) hf

end TimeReparametrization

/-! ### Conformable Fractional Integral and Calculus -/

section ConformableIntegral

/-- Conformable fractional integral `∫ t in a..b, f t * t ^ (α - 1)`. -/
@[expose] noncomputable def conformableIntegral (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, f t * t ^ (α - 1)
/-- Definitional unfolding of `Real.conformableIntegral`. -/
lemma conformableIntegral_def (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    conformableIntegral α f a b = ∫ t in a..b, f t * t ^ (α - 1) := rfl
/-- Integrability predicate for the conformable fractional integral on `a..b`. -/
@[expose] def AlphaFractionalIntegrable (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable (fun t ↦ f t * t ^ (α - 1)) volume a b
/-- Characterization of `AlphaFractionalIntegrable` via `IntervalIntegrable`. -/
@[simp, grind =] theorem alphaFractionalIntegrable_iff (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    AlphaFractionalIntegrable α f a b ↔
      IntervalIntegrable (fun t ↦ f t * t ^ (α - 1)) volume a b := Iff.rfl

variable {α a b : ℝ} {f g : ℝ → ℝ}

/-- Symmetry of `AlphaFractionalIntegrable` in the endpoints. -/
theorem AlphaFractionalIntegrable.symm (hf : AlphaFractionalIntegrable α f a b) :
    AlphaFractionalIntegrable α f b a := IntervalIntegrable.symm hf
/-- Transitivity of `AlphaFractionalIntegrable` across adjacent intervals. -/
theorem AlphaFractionalIntegrable.trans {c : ℝ} (hab : AlphaFractionalIntegrable α f a b)
    (hbc : AlphaFractionalIntegrable α f b c) : AlphaFractionalIntegrable α f a c :=
  IntervalIntegrable.trans hab hbc
/-- Restriction of `AlphaFractionalIntegrable` to a subinterval `[[c, d]] ⊆ [[a, b]]`. -/
theorem AlphaFractionalIntegrable.mono_set (hf : AlphaFractionalIntegrable α f a b) {c d : ℝ}
    (hcd : [[c, d]] ⊆ [[a, b]]) : AlphaFractionalIntegrable α f c d :=
  IntervalIntegrable.mono_set hf hcd
/-- Negation closure of `AlphaFractionalIntegrable`. -/
theorem AlphaFractionalIntegrable.neg (hf : AlphaFractionalIntegrable α f a b) :
    AlphaFractionalIntegrable α (-f) a b := by
  rw [alphaFractionalIntegrable_iff,
    show (fun t ↦ (-f) t * t ^ (α - 1)) = -(fun t ↦ f t * t ^ (α - 1)) by ext; simp]
  exact IntervalIntegrable.neg hf
/-- Additivity of `AlphaFractionalIntegrable`. -/
theorem AlphaFractionalIntegrable.add (hf : AlphaFractionalIntegrable α f a b)
    (hg : AlphaFractionalIntegrable α g a b) : AlphaFractionalIntegrable α (f + g) a b := by
  rw [alphaFractionalIntegrable_iff] at hf hg ⊢; simpa only [Pi.add_apply, add_mul] using hf.add hg
/-- Subtraction closure of `AlphaFractionalIntegrable`. -/
theorem AlphaFractionalIntegrable.sub (hf : AlphaFractionalIntegrable α f a b)
    (hg : AlphaFractionalIntegrable α g a b) : AlphaFractionalIntegrable α (f - g) a b := by
  rw [alphaFractionalIntegrable_iff] at hf hg ⊢; simpa only [Pi.sub_apply, sub_mul] using hf.sub hg
/-- Scalar multiplication closure of `AlphaFractionalIntegrable`. -/
theorem AlphaFractionalIntegrable.const_mul (c : ℝ) (hf : AlphaFractionalIntegrable α f a b) :
    AlphaFractionalIntegrable α (fun t ↦ c * f t) a b := by
  rw [alphaFractionalIntegrable_iff] at hf ⊢; simpa only [mul_assoc] using hf.const_mul c
/-- Absolute value closure of `AlphaFractionalIntegrable`. -/
theorem AlphaFractionalIntegrable.abs (hf : AlphaFractionalIntegrable α f a b) :
    AlphaFractionalIntegrable α (fun t ↦ |f t|) a b := by
  rw [alphaFractionalIntegrable_iff] at hf ⊢
  have hsgn : Measurable (fun t : ℝ ↦ if 0 ≤ t ^ (α - 1) then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_id.pow_const _))
      measurable_const measurable_const
  refine hf.mono_fun ((hf.aestronglyMeasurable_restrict_uIoc.norm.mul
    hsgn.aestronglyMeasurable).congr <| ae_of_all _ fun t ↦ by
      dsimp; rw [abs_mul]; split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one, mul_neg, neg_neg])
    (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
/-- Endpoint reversal symmetry of `conformableIntegral`. -/
theorem conformableIntegral_symm (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    conformableIntegral α f b a = -conformableIntegral α f a b := intervalIntegral.integral_symm a b
/-- Zero-length interval vanishing of `conformableIntegral`. -/
@[simp, grind =] theorem conformableIntegral_same (α : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    conformableIntegral α f a a = 0 := intervalIntegral.integral_same
/-- Zero-function vanishing of `conformableIntegral`. -/
@[simp, grind =] theorem conformableIntegral_zero (α a b : ℝ) :
    conformableIntegral α 0 a b = 0 := by simp [conformableIntegral_def]
/-- Negation rule for `conformableIntegral`. -/
@[simp, grind =] theorem conformableIntegral_neg (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    conformableIntegral α (-f) a b = -conformableIntegral α f a b := by
  simp only [conformableIntegral_def, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]
/-- Scalar multiplication rule for `conformableIntegral`. -/
@[simp] theorem conformableIntegral_const_mul (α c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    conformableIntegral α (fun t ↦ c * f t) a b = c * conformableIntegral α f a b := by
  simp only [conformableIntegral_def, mul_assoc, intervalIntegral.integral_const_mul]
/-- Interval additivity of `conformableIntegral`. -/
theorem conformableIntegral_add_adjacent {c : ℝ} (hab : AlphaFractionalIntegrable α f a b)
    (hbc : AlphaFractionalIntegrable α f b c) :
    conformableIntegral α f a b + conformableIntegral α f b c = conformableIntegral α f a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc
/-- Linearity (addition) of `conformableIntegral`. -/
theorem conformableIntegral_add (hf : AlphaFractionalIntegrable α f a b)
    (hg : AlphaFractionalIntegrable α g a b) : conformableIntegral α (f + g) a b =
      conformableIntegral α f a b + conformableIntegral α g a b := by
  simpa only [conformableIntegral_def, Pi.add_apply, add_mul] using
    intervalIntegral.integral_add hf hg
/-- Linearity (subtraction) of `conformableIntegral`. -/
theorem conformableIntegral_sub (hf : AlphaFractionalIntegrable α f a b)
    (hg : AlphaFractionalIntegrable α g a b) : conformableIntegral α (f - g) a b =
      conformableIntegral α f a b - conformableIntegral α g a b := by
  simpa only [conformableIntegral_def, Pi.sub_apply, sub_mul] using
    intervalIntegral.integral_sub hf hg
/-- Congruence of `conformableIntegral` along `EqOn f g [[a, b]]`. -/
theorem conformableIntegral_congr (h : EqOn f g [[a, b]]) :
    conformableIntegral α f a b = conformableIntegral α g a b :=
  intervalIntegral.integral_congr fun t ht ↦ by rw [h ht]
/-- Monotonicity of `conformableIntegral` on `Icc a b` for `0 ≤ a ≤ b`. -/
theorem conformableIntegral_mono (hab : a ≤ b) (ha : 0 ≤ a)
    (hf : AlphaFractionalIntegrable α f a b) (hg : AlphaFractionalIntegrable α g a b)
    (hfg : ∀ t ∈ Icc a b, f t ≤ g t) : conformableIntegral α f a b ≤ conformableIntegral α g a b :=
  intervalIntegral.integral_mono_on hab hf hg fun t ht ↦
    mul_le_mul_of_nonneg_right (hfg t ht) (rpow_nonneg (ha.trans ht.1) _)
/-- Nonnegativity of `conformableIntegral` for nonnegative integrands on `0 ≤ a ≤ b`. -/
theorem conformableIntegral_nonneg (hab : a ≤ b) (ha : 0 ≤ a) (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    0 ≤ conformableIntegral α f a b := intervalIntegral.integral_nonneg hab fun t ht ↦
  mul_nonneg (hf t ht) (rpow_nonneg (ha.trans ht.1) _)
/-- Triangle inequality for `conformableIntegral` on `0 ≤ a ≤ b`. -/
theorem abs_conformableIntegral_le (hab : a ≤ b) (ha : 0 ≤ a) :
    |conformableIntegral α f a b| ≤ conformableIntegral α (fun t ↦ |f t|) a b :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans_eq <|
    intervalIntegral.integral_congr fun _ ht ↦ by
      rw [uIcc_of_le hab] at ht; rw [abs_mul, abs_of_nonneg (rpow_nonneg (ha.trans ht.1) _)]
/-- Continuity on `[[a, b]]` implies `AlphaFractionalIntegrable` for `α > 0`. -/
theorem ContinuousOn.alphaFractionalIntegrable (hα : 0 < α) (hf : ContinuousOn f [[a, b]]) :
    AlphaFractionalIntegrable α f a b :=
  (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).continuousOn_mul hf
/-- Monotonicity on `[[a, b]]` implies `AlphaFractionalIntegrable` for `α > 0`. -/
theorem MonotoneOn.alphaFractionalIntegrable (hα : 0 < α) (hf : MonotoneOn f [[a, b]]) :
    AlphaFractionalIntegrable α f a b := by
  have hr := intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) (r := α - 1) (by linarith)
  refine (hr.abs.const_mul (max |f (min a b)| |f (max a b)|)).mono_fun'
    (hf.intervalIntegrable.aestronglyMeasurable_restrict_uIoc.mul
      hr.aestronglyMeasurable_restrict_uIoc) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have hti : t ∈ [[a, b]] := uIoc_subset_uIcc ht; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (hf ⟨le_rfl, min_le_max⟩ hti hti.1)),
     (hf hti ⟨min_le_max, le_rfl⟩ hti.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩)
    (abs_nonneg _)
/-- Antitonicity on `[[a, b]]` implies `AlphaFractionalIntegrable` for `α > 0`. -/
theorem AntitoneOn.alphaFractionalIntegrable (hα : 0 < α) (hf : AntitoneOn f [[a, b]]) :
    AlphaFractionalIntegrable α f a b := by
  rw [alphaFractionalIntegrable_iff,
    show (fun t ↦ f t * t ^ (α - 1)) = -(fun t ↦ (-f) t * t ^ (α - 1)) by ext; simp]
  exact IntervalIntegrable.neg (MonotoneOn.alphaFractionalIntegrable hα hf.neg)
/-- Multiplication by a continuous function preserves `AlphaFractionalIntegrable`. -/
theorem AlphaFractionalIntegrable.mul_continuousOn (hf : AlphaFractionalIntegrable α f a b)
    (hg : ContinuousOn g [[a, b]]) : AlphaFractionalIntegrable α (f * g) a b := by
  rw [alphaFractionalIntegrable_iff] at hf ⊢; simpa only [Pi.mul_apply, mul_right_comm] using
    hf.mul_continuousOn hg
/-- At `α = 1`, `conformableIntegral` equals the ordinary interval integral. -/
@[simp, grind =] theorem conformableIntegral_one_eq_integral (f : ℝ → ℝ) (a b : ℝ) :
    conformableIntegral 1 f a b = ∫ t in a..b, f t := by simp [conformableIntegral_def]

/-! #### Substitution Bridge and Explicit Evaluations -/

private lemma conformableIntegral_comp_eqOn (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    EqOn (fun t ↦ f t * t ^ (α - 1))
      (fun t ↦ ((f ∘ conformableInvTime α) ∘ conformableTime α) t * t ^ (α - 1)) [[a, b]] :=
  fun _ ht ↦ by simp only [Function.comp_apply,
    conformableInvTime_conformableTime hα ((le_min ha hb).trans ht.1)]
/-- Change-of-variables integrability equivalence for `conformableIntegral`. -/
theorem alphaFractionalIntegrable_iff_intervalIntegrable_comp (hα : 0 < α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : AlphaFractionalIntegrable α f a b ↔
      IntervalIntegrable (fun u ↦ f (conformableInvTime α u)) volume
        (conformableTime α a) (conformableTime α b) := by
  rw [alphaFractionalIntegrable_iff,
    intervalIntegrable_congr ((conformableIntegral_comp_eqOn hα ha hb).mono uIoc_subset_uIcc)]
  exact intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (continuous_conformableTime hα.le).continuousOn
    (fun _ ht ↦ hasDerivAt_conformableTime hα.ne' ((le_min ha hb).trans_lt ht.1))
    (fun _ ht ↦ rpow_nonneg ((le_min ha hb).trans_lt ht.1).le _)
/-- Change-of-variables bridge `I_α f(a..b) = ∫ u in φ_α(a)..φ_α(b), f (ψ_α u)`. -/
theorem conformableIntegral_eq_integral_comp (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    conformableIntegral α f a b =
      ∫ u in conformableTime α a..conformableTime α b, f (conformableInvTime α u) := by
  rw [conformableIntegral_def,
    intervalIntegral.integral_congr (conformableIntegral_comp_eqOn hα ha hb)]
  exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (continuous_conformableTime hα.le).continuousOn
    (fun _ ht ↦ hasDerivAt_conformableTime hα.ne' ((le_min ha hb).trans_lt ht.1))
    (fun _ ht ↦ rpow_nonneg ((le_min ha hb).trans_lt ht.1).le _)
/-- Conformable integral of the constant function `1` for `α > 0`. -/
theorem conformableIntegral_const_one (hα : 0 < α) :
    conformableIntegral α (fun _ ↦ 1) a b = (b ^ α - a ^ α) / α := by
  simpa [conformableIntegral_def, sub_add_cancel] using integral_rpow (a := a) (b := b)
    (r := α - 1) (Or.inl (by linarith))
/-- Uniform bound on `|conformableIntegral α f a b|` for `0 ≤ a ≤ b`. -/
theorem abs_conformableIntegral_le_mul {M : ℝ} (hα : 0 < α) (hab : a ≤ b) (ha : 0 ≤ a)
    (hf_int : AlphaFractionalIntegrable α f a b) (hf : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |conformableIntegral α f a b| ≤ M * (b ^ α / α - a ^ α / α) :=
  (abs_conformableIntegral_le hab ha).trans <| (conformableIntegral_mono hab ha hf_int.abs
    (ContinuousOn.alphaFractionalIntegrable hα continuousOn_const) hf).trans_eq <| by
      rw [show (fun _ : ℝ ↦ M) = fun t ↦ M * (1 : ℝ) by ext; ring,
        conformableIntegral_const_mul, conformableIntegral_const_one hα, sub_div]
private lemma conformableIntegral_linear_rpow_pow (n : ℕ) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    conformableIntegral α (fun t ↦ (p * t ^ α + q) ^ n) a b =
      ((p * b ^ α + q) ^ (n + 1) - (p * a ^ α + q) ^ (n + 1)) / (p * α * (n + 1)) := by
  rw [conformableIntegral_eq_integral_comp hα ha hb]
  have heq : EqOn (fun u ↦ (p * (conformableInvTime α u) ^ α + q) ^ n)
      (fun u ↦ (p * α * u + q) ^ n) [[conformableTime α a, conformableTime α b]] := fun u hu ↦ by
    have hu0 := (le_min (conformableTime_nonneg hα ha) (conformableTime_nonneg hα hb)).trans hu.1
    dsimp only; rw [conformableInvTime_def, one_div, rpow_inv_rpow (mul_nonneg hα.le hu0) hα.ne',
      mul_assoc]
  rw [intervalIntegral.integral_congr heq]
  have hmul := intervalIntegral.smul_integral_comp_mul_add (a := conformableTime α a)
    (b := conformableTime α b) (f := fun y : ℝ ↦ y ^ n) (p * α) q
  simp only [smul_eq_mul, fun x ↦ show p * α * conformableTime α x = p * x ^ α by
    rw [conformableTime_def, mul_assoc, mul_div_cancel₀ _ hα.ne'], integral_pow] at hmul
  rw [← mul_div_cancel_left₀ (∫ u in conformableTime α a..conformableTime α b,
    (p * α * u + q) ^ n) (mul_ne_zero hp hα.ne'), hmul, div_div, mul_comm ((n : ℝ) + 1)]
/-- Explicit evaluation of `conformableIntegral α (fun t ↦ (c - t ^ α) ^ n) a b`. -/
theorem conformableIntegral_sub_rpow_pow (c : ℝ) (n : ℕ) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    conformableIntegral α (fun t ↦ (c - t ^ α) ^ n) a b =
      ((c - a ^ α) ^ (n + 1) - (c - b ^ α) ^ (n + 1)) / (α * (n + 1)) := by
  simpa [neg_add_eq_sub, div_neg, neg_div', neg_sub] using
    conformableIntegral_linear_rpow_pow n hα ha hb (p := -1) (by norm_num) c
/-- Explicit evaluation of `conformableIntegral α (fun t ↦ (t ^ α - c) ^ n) a b`. -/
theorem conformableIntegral_rpow_sub_pow (c : ℝ) (n : ℕ) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    conformableIntegral α (fun t ↦ (t ^ α - c) ^ n) a b =
      ((b ^ α - c) ^ (n + 1) - (a ^ α - c) ^ (n + 1)) / (α * (n + 1)) := by
  simpa [← sub_eq_add_neg] using
    conformableIntegral_linear_rpow_pow n hα ha hb (p := 1) one_ne_zero (-c)

/-! #### Conformable FTC, Integration by Parts, and Mean Value Theorem -/

private lemma hasConformableDerivWithinAt_conformableIntegral_Icc {m : ℝ} (hα : 0 < α)
    (hm : 0 ≤ m) (hmb : m < b) (ha : a ∈ Icc m b) (hf : ContinuousOn f (Icc m b)) {t : ℝ}
    (ht : t ∈ Icc m b) :
    HasConformableDerivWithinAt α (conformableIntegral α f a) (f t) (Icc m b) t := by
  let G : ℝ → ℝ := fun u ↦ ∫ v in conformableTime α a..u, f (conformableInvTime α v)
  have hmon := (strictMonoOn_conformableTime hα).monotoneOn
  have hmaps : MapsTo (conformableTime α) (Icc m b)
      (Icc (conformableTime α m) (conformableTime α b)) := fun _ hx ↦
    ⟨hmon hm (hm.trans hx.1) hx.1, hmon (hm.trans hx.1) (hm.trans hmb.le) hx.2⟩
  have hf_comp := continuousOn_comp_conformableInvTime hα hm (hm.trans hmb.le) hf
  have hG_deriv : ∀ u ∈ Icc (conformableTime α m) (conformableTime α b),
      HasDerivWithinAt G (f (conformableInvTime α u))
        (Icc (conformableTime α m) (conformableTime α b)) u := fun u hu ↦
    let _ : Fact (u ∈ Icc (conformableTime α m) (conformableTime α b)) := ⟨hu⟩
    intervalIntegral.integral_hasDerivWithinAt_right
      (hf_comp.mono (uIcc_subset_Icc (hmaps ha) hu)).intervalIntegrable
      (hf_comp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hf_comp u hu)
  refine HasConformableDerivWithinAt.congr (f := G ∘ conformableTime α) ?_
    (fun _ hx ↦ (conformableIntegral_eq_integral_comp hα (hm.trans ha.1) (hm.trans hx.1)).symm)
    (Or.inr ht)
  rcases (hm.trans ht.1).eq_or_lt with ht0 | ht_pos
  · have hM0 : conformableTime α m = 0 := by
      rw [le_antisymm (ht.1.trans ht0.symm.le) hm, conformableTime_zero hα.ne']
    have h0 := hf_comp 0 ⟨hM0.le, hM0 ▸ hmon hm (hm.trans hmb.le) hmb.le⟩
    rw [ContinuousWithinAt, Function.comp_apply, conformableInvTime_zero hα.ne'] at h0; rw [← ht0]
    exact hasConformableDerivWithinAt_comp_conformableTime_zero (g := G)
      (g' := f ∘ conformableInvTime α) hα hmaps (fun u hu ↦ hG_deriv u hu.1)
      (h0.mono_left (nhdsWithin_mono 0 inter_subset_left))
  · exact hasConformableDerivWithinAt_comp_conformableTime hα.ne' ht_pos
      (by simpa [conformableInvTime_conformableTime hα ht_pos.le] using
        hG_deriv (conformableTime α t) (hmaps ht)) hmaps
/-- **Conformable Fundamental Theorem of Calculus (Part 1)** on `[a, b]` (`0 ≤ a < b`). -/
theorem hasConformableDerivWithinAt_conformableIntegral (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasConformableDerivWithinAt α (conformableIntegral α f a) (f t) (Icc a b) t :=
  hasConformableDerivWithinAt_conformableIntegral_Icc hα ha hab ⟨le_rfl, hab.le⟩ hf ht
/-- Conformable derivative form of local FTC-1 on `[a, b]` (`0 ≤ a < b`). -/
theorem conformableDerivWithin_conformableIntegral (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    conformableDerivWithin α (conformableIntegral α f a) (Icc a b) t = f t :=
  (hasConformableDerivWithinAt_conformableIntegral hα ha hab hf ht).conformableDerivWithin
    (Icc_subset_Ici_of_nonneg ha) (uniqueDiffOn_Icc hab) ht
/-- **Conformable Fundamental Theorem of Calculus (Part 1)** on `[0, ∞)`. -/
theorem hasConformableDerivAt_conformableIntegral (hα : 0 < α) (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0)) :
    HasConformableDerivAt α (conformableIntegral α f a) (f t) t := by
  let B : ℝ := max a t + 1; have hB : 0 < B := by linarith [le_trans ha (le_max_left a t)]
  have hIcc := hasConformableDerivWithinAt_conformableIntegral_Icc hα le_rfl hB
    ⟨ha, by linarith [le_max_left a t]⟩ (hf.mono (Icc_subset_Ici_of_nonneg le_rfl))
    ⟨ht, by linarith [le_max_right a t]⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · rcases hasConformableDerivWithinAt_zero_iff.mp hIcc with ⟨D, hD, hDt⟩
    have hnhds := (nhdsWithin_Icc_inter_Ioi_zero hB).symm
    refine hasConformableDerivWithinAt_zero_iff.mpr ⟨D, ?_, hnhds ▸ hDt⟩
    filter_upwards [hnhds ▸ hD, (inter_eq_right.mpr
      (Ioi_subset_Ici_self (a := (0 : ℝ)))).symm ▸ Ioo_mem_nhdsGT hB] with τ hτ hτo
    exact (hτ.hasDerivAt (Icc_mem_nhds hτo.1 hτo.2)).hasDerivWithinAt
  · exact (hasConformableDerivAt_iff_hasDerivAt ht_pos).mpr
      ((hIcc.hasDerivWithinAt ht_pos).hasDerivAt (Icc_mem_nhds ht_pos
        (by linarith [le_max_right a t])))
/-- Conformable derivative form of FTC-1 on `[0, ∞)`. -/
theorem conformableDeriv_conformableIntegral (hα : 0 < α) (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0)) : conformableDeriv α (conformableIntegral α f a) t = f t :=
  (hasConformableDerivAt_conformableIntegral hα ha ht hf).conformableDeriv
private lemma continuousOn_comp_conformableInvTime_uIcc (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ContinuousOn f [[a, b]]) :
    ContinuousOn (f ∘ conformableInvTime α) [[conformableTime α a, conformableTime α b]] := by
  have hm := (strictMonoOn_conformableTime hα).monotoneOn
  rw [uIcc, ← hm.map_min ha hb, ← hm.map_max ha hb]
  exact continuousOn_comp_conformableInvTime hα (le_min ha hb) (le_max_of_le_left ha) hf
private lemma hasDerivAt_comp_conformableInvTime_uIoo {f' : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasConformableDerivAt α f (f' t) t) :
    ∀ u ∈ Ioo (min (conformableTime α a) (conformableTime α b))
        (max (conformableTime α a) (conformableTime α b)),
      HasDerivAt (f ∘ conformableInvTime α) (f' (conformableInvTime α u)) u := by
  have hm := (strictMonoOn_conformableTime hα).monotoneOn
  rw [← hm.map_min ha hb, ← hm.map_max ha hb]
  exact fun u hu ↦ hasDerivAt_comp_conformableInvTime_Ioo hα (le_min ha hb) hu
    (hderiv _ (conformableInvTime_mapsTo_Ioo hα (le_min ha hb) (le_max_of_le_left ha) hu))
/-- **Conformable Fundamental Theorem of Calculus (Part 2)** (`HasConformableDerivAt` form). -/
theorem conformableIntegral_eq_sub_of_hasConformableDerivAt {f' : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcont : ContinuousOn f [[a, b]])
    (hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasConformableDerivAt α f (f' t) t)
    (hint : AlphaFractionalIntegrable α f' a b) : conformableIntegral α f' a b = f b - f a := by
  rw [conformableIntegral_eq_integral_comp hα ha hb]
  simpa [conformableInvTime_conformableTime hα ha, conformableInvTime_conformableTime hα hb] using
    intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (continuousOn_comp_conformableInvTime_uIcc hα ha hb hcont)
      (fun u hu ↦ (hasDerivAt_comp_conformableInvTime_uIoo hα ha hb hderiv u hu).hasDerivWithinAt)
      ((alphaFractionalIntegrable_iff_intervalIntegrable_comp hα ha hb).mp hint)
/-- **Conformable Fundamental Theorem of Calculus (Part 2)** (`conformableDeriv` form). -/
theorem conformableIntegral_conformableDeriv (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcont : ContinuousOn f [[a, b]])
    (hdiff : ∀ t ∈ Ioo (min a b) (max a b), ConformableDifferentiableAt α f t)
    (hint : AlphaFractionalIntegrable α (conformableDeriv α f) a b) :
    conformableIntegral α (conformableDeriv α f) a b = f b - f a :=
  conformableIntegral_eq_sub_of_hasConformableDerivAt hα ha hb hcont
    (fun t ht ↦ let ⟨_, hd⟩ := hdiff t ht; hd.conformableDeriv ▸ hd) hint
/-- **Conformable Integration by Parts** (`HasConformableDerivAt` form). -/
theorem conformableIntegral_mul_eq_sub_of_hasConformableDerivAt {u u' v v' : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu_cont : ContinuousOn u [[a, b]])
    (hv_cont : ContinuousOn v [[a, b]])
    (hu_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasConformableDerivAt α u (u' t) t)
    (hv_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasConformableDerivAt α v (v' t) t)
    (hu' : AlphaFractionalIntegrable α u' a b) (hv' : AlphaFractionalIntegrable α v' a b) :
    conformableIntegral α (fun t ↦ u t * v' t) a b =
      u b * v b - u a * v a - conformableIntegral α (fun t ↦ u' t * v t) a b := by
  simp only [conformableIntegral_eq_integral_comp hα ha hb]
  simpa [conformableInvTime_conformableTime hα ha, conformableInvTime_conformableTime hα hb] using
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (continuousOn_comp_conformableInvTime_uIcc hα ha hb hu_cont)
      (continuousOn_comp_conformableInvTime_uIcc hα ha hb hv_cont)
      (hasDerivAt_comp_conformableInvTime_uIoo hα ha hb hu_deriv)
      (hasDerivAt_comp_conformableInvTime_uIoo hα ha hb hv_deriv)
      ((alphaFractionalIntegrable_iff_intervalIntegrable_comp hα ha hb).mp hu')
      ((alphaFractionalIntegrable_iff_intervalIntegrable_comp hα ha hb).mp hv')
/-- **Conformable Integration by Parts** (`conformableDeriv` form). -/
theorem conformableIntegral_mul_conformableDeriv_eq_sub {u v : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hu_cont : ContinuousOn u [[a, b]]) (hv_cont : ContinuousOn v [[a, b]])
    (hu_diff : ∀ t ∈ Ioo (min a b) (max a b), ConformableDifferentiableAt α u t)
    (hv_diff : ∀ t ∈ Ioo (min a b) (max a b), ConformableDifferentiableAt α v t)
    (hu' : AlphaFractionalIntegrable α (conformableDeriv α u) a b)
    (hv' : AlphaFractionalIntegrable α (conformableDeriv α v) a b) :
    conformableIntegral α (fun t ↦ u t * conformableDeriv α v t) a b =
      u b * v b - u a * v a - conformableIntegral α (fun t ↦ conformableDeriv α u t * v t) a b :=
  conformableIntegral_mul_eq_sub_of_hasConformableDerivAt hα ha hb hu_cont hv_cont
    (fun t ht ↦ let ⟨_, hd⟩ := hu_diff t ht; hd.conformableDeriv ▸ hd)
    (fun t ht ↦ let ⟨_, hd⟩ := hv_diff t ht; hd.conformableDeriv ▸ hd) hu' hv'
/-- **Conformable Mean Value Theorem** (`HasConformableDerivAt` form). -/
theorem exists_hasConformableDerivAt_eq_div {f' : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, HasConformableDerivAt α f (f' t) t) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b ^ α / α - a ^ α / α) := by
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope (f ∘ conformableInvTime α)
    (f' ∘ conformableInvTime α) (strictMonoOn_conformableTime hα ha (ha.trans hab.le) hab)
    (continuousOn_comp_conformableInvTime hα ha (ha.trans hab.le) hcont)
    (fun u hu ↦ hasDerivAt_comp_conformableInvTime_Ioo hα ha hu
      (hdiff _ (conformableInvTime_mapsTo_Ioo hα ha (ha.trans hab.le) hu)))
  refine ⟨conformableInvTime α u, conformableInvTime_mapsTo_Ioo hα ha (ha.trans hab.le) hu, ?_⟩
  simp only [Function.comp_apply, conformableInvTime_conformableTime hα ha,
    conformableInvTime_conformableTime hα (ha.trans hab.le)] at heq
  simpa [conformableTime_def] using heq
/-- **Conformable Mean Value Theorem** (`conformableDeriv` form). -/
theorem exists_conformableDeriv_eq_div (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : ∀ t ∈ Ioo a b, ConformableDifferentiableAt α f t) :
    ∃ c ∈ Ioo a b, conformableDeriv α f c = (f b - f a) / (b ^ α / α - a ^ α / α) :=
  exists_hasConformableDerivAt_eq_div hα ha hab hcont
    fun t ht ↦ let ⟨_, hd⟩ := hdiff t ht; hd.conformableDeriv ▸ hd

end ConformableIntegral

/-! ### Concrete Benchmarks and Witnesses -/

section Benchmarks

/-- Benchmark: `t ↦ t ^ α / α` has conformable derivative `1` for every `t ≥ 0`. -/
theorem hasConformableDerivAt_conformableTime {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    HasConformableDerivAt α (conformableTime α) 1 t := by
  have hm : MapsTo (conformableTime α) (Ici 0) (Ici 0) := fun _ hx ↦ conformableTime_nonneg hα hx
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hasConformableDerivWithinAt_comp_conformableTime_zero (g := id) (g' := fun _ ↦ 1) hα
      hm (fun u _ ↦ (hasDerivAt_id u).hasDerivWithinAt) tendsto_const_nhds
  · exact hasConformableDerivWithinAt_comp_conformableTime (g := id) hα.ne' ht_pos
      (hasDerivAt_id (conformableTime α t)).hasDerivWithinAt hm
/-- Conformable derivative value `conformableDeriv α (conformableTime α) t = 1` for `t ≥ 0`. -/
theorem conformableDeriv_conformableTime {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    conformableDeriv α (conformableTime α) t = 1 :=
  (hasConformableDerivAt_conformableTime hα ht).conformableDeriv
/-- Classical non-differentiability at `0` of `conformableTime α` when `0 < α < 1`. -/
theorem not_differentiableAt_conformableTime_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ DifferentiableAt ℝ (conformableTime α) 0 := fun hd ↦
  not_differentiableAt_rpow_const_zero hα1 hα0.ne' <|
    (show (fun t : ℝ ↦ t ^ α) = fun t ↦ α * conformableTime α t from funext fun t ↦ by
      rw [conformableTime_def, mul_div_cancel₀ _ hα0.ne']) ▸ hd.const_mul α
private lemma hasConformableDerivAt_ite_zero_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    _root_.HasConformableDerivAt α (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 t :=
  (_root_.hasConformableDerivAt_const α (0 : ℝ) t).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht) fun _ (hx : 0 < _) ↦ by simp [hx.ne']) ht
/-- Witness `fun t ↦ if t = 0 then 1 else 0` has conformable derivative `0` on `[0, ∞)`. -/
theorem hasConformableDerivAt_ite_zero (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasConformableDerivAt α (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hasConformableDerivAt_zero_iff_root.mpr ⟨fun _ ↦ 0,
      eventually_of_mem self_mem_nhdsWithin fun _ hτ ↦ hasConformableDerivAt_ite_zero_pos α hτ,
      tendsto_const_nhds⟩
  · exact (hasConformableDerivAt_iff_root ht_pos).mpr (hasConformableDerivAt_ite_zero_pos α ht_pos)
/-- Global conformable derivative of `fun x ↦ if x = 0 then 1 else 0` vanishes identically. -/
theorem conformableDeriv_ite_zero (α : ℝ) :
    conformableDeriv α (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) = 0 := by
  ext t; rcases le_or_gt 0 t with ht | ht
  exacts [(hasConformableDerivAt_ite_zero α ht).conformableDeriv, conformableDeriv_of_neg ht]
/-- Higher-order conformable derivatives of `fun x ↦ if x = 0 then 1 else 0` vanish identically. -/
theorem iteratedConformableDeriv_succ_ite_zero (α : ℝ) (k : ℕ) :
    iteratedConformableDeriv α (k + 1) (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) = 0 := by
  rw [iteratedConformableDeriv_succ_right, conformableDeriv_ite_zero]
  induction k with | zero => rfl | succ k ih =>
    rw [iteratedConformableDeriv_succ_left, ih]; ext t; exact conformableDeriv_zero α t
/-- `fun x ↦ if x = 0 then 1 else 0` has `ConformableDiffOrderOn α n` on `Ici 0` for every `n`. -/
theorem conformableDiffOrderOn_ite_zero (α : ℝ) (n : ℕ) :
    ConformableDiffOrderOn α n (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) (Ici 0) :=
  fun k _ t ht ↦ by
    rcases k with _ | k
    exacts [⟨0, hasConformableDerivAt_ite_zero α ht⟩,
      ⟨0, by rw [← iteratedConformableDeriv_def, iteratedConformableDeriv_succ_ite_zero]
             exact hasConformableDerivAt_const ht 0⟩]
/-- `fun x ↦ if x = 0 then 1 else 0` is not right-continuous at `0` on `Ici 0`. -/
theorem not_continuousWithinAt_ite_zero :
    ¬ ContinuousWithinAt (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) (Ici 0) 0 := fun hc ↦ by
  have heq := tendsto_nhds_unique (hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun _ (hx : 0 < _) ↦ by simp [hx.ne']))
  norm_num at heq
/-- Exponential eigenfunction witness: `t ↦ exp (t ^ α / α)` has `ConformableDiffOrderOn α n`. -/
theorem conformableDiffOrderOn_exp_conformableTime {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ConformableDiffOrderOn α n (fun t ↦ Real.exp (conformableTime α t)) (Ici 0) :=
  conformableDiffOrderOn_comp_conformableTime (g := Real.exp) hα
    (contDiff_exp : ContDiff ℝ n Real.exp).contDiffOn
/-- Exponential eigenfunction identity `T_α^k (exp ∘ φ_α) = exp ∘ φ_α` on `[0, ∞)`. -/
theorem iteratedConformableDeriv_exp_conformableTime {α : ℝ} (hα : 0 < α) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : iteratedConformableDeriv α k (fun s ↦ Real.exp (conformableTime α s)) t =
      Real.exp (conformableTime α t) := by
  have h := iteratedConformableDeriv_comp_conformableTime (g := Real.exp) (n := k) hα
    (contDiff_exp : ContDiff ℝ k Real.exp).contDiffOn k le_rfl t ht
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (contDiff_exp : ContDiff ℝ k Real.exp).contDiffAt (conformableTime_nonneg hα ht)] at h
  simpa [Function.comp_def, iteratedDeriv_eq_iterate] using h

end Benchmarks

end Real
