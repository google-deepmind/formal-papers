/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.ThickSubset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Raikov's Sumset Measure Inequality on the Additive Circle

This module proves **Raikov's theorem** (1939) on the unit additive circle
`UnitAddCircle = ℝ ⧸ ℤ`: for any two nonempty subsets `𝒜, ℬ ⊆ UnitAddCircle` (not assumed
measurable), the outer Haar volume of their pointwise sumset `𝒜 + ℬ` satisfies
`min (volume 𝒜 + innerMeasure volume ℬ) 1 ≤ volume (𝒜 + ℬ)`.

Unlike classical Borel sumset bounds requiring measurability of both summands (and measurability or
analyticity of `𝒜 + ℬ`), this asymmetric inner-outer formulation requires no measurability
assumption on either `𝒜`, `ℬ`, or `𝒜 + ℬ`. By commutativity of addition on `UnitAddCircle`, the
symmetric bound `min (innerMeasure volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ)` holds immediately,
and when `ℬ` (or `𝒜`) is measurable the inner measure reduces to `volume`.

The proof proceeds by outer open regularization of `𝒜 + ℬ`, inner compact approximation of `ℬ`,
topological erosion `V = (Uᶜ - K)ᶜ`, dyadic cell discretization of `V` inside `(0, 1)`, and
averaging of the Cauchy–Davenport inequality along cosets of the `p`-torsion subgroup
`ZMod.toAddCircle : ZMod p →+ UnitAddCircle` as the prime `p` tends to infinity. Concrete arc
sumset formulas and counterexamples establish equality attainment both strictly below and at the
total-mass cap `1`, as well as sharpness of the nonemptiness hypotheses.

## Main definitions

None; all results are stated directly on Mathlib's `UnitAddCircle` equipped with Haar `volume`
and `MeasureTheory.innerMeasure`.

## Main results

- `MeasureTheory.min_add_innerMeasure_le_volume_add`: Raikov's theorem in right inner-measure
  form, `min (volume 𝒜 + innerMeasure volume ℬ) 1 ≤ volume (𝒜 + ℬ)`.
- `MeasureTheory.min_innerMeasure_add_le_volume_add`: symmetric left inner-measure form,
  `min (innerMeasure volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ)`.
- `MeasureTheory.volume_add_eq_one_of_one_le_add_innerMeasure`: full-outer-measure saturation
  criterion `volume (𝒜 + ℬ) = 1` when `1 ≤ volume 𝒜 + innerMeasure volume ℬ`.
- `MeasureTheory.min_volume_add_le_volume_add_of_measurableSet`,
  `MeasureTheory.min_volume_add_le_volume_add_of_measurableSet_left`: specializations when `ℬ`
  (respectively `𝒜`) is measurable.
- `MeasureTheory.min_real_add_innerMeasure_le_volume_real_add`,
  `MeasureTheory.min_real_innerMeasure_add_le_volume_real_add`,
  `MeasureTheory.min_real_add_le_volume_real_add_of_measurableSet`: `ℝ`-valued `volume.real`
  counterparts.
- `MeasureTheory.volume_coe_image_Icc`: exact Haar volume `min (ENNReal.ofReal (b - a)) 1` of the
  projected closed interval `((↑) : ℝ → UnitAddCircle) '' Set.Icc a b` for all `a b : ℝ`.
- `MeasureTheory.volume_add_coe_image_Icc_one_third`,
  `MeasureTheory.volume_add_coe_image_Icc_two_thirds`: sub-critical (`2 / 3 < 1`) and saturating
  (`1`) positive attainment witnesses for Raikov's inequality.
- `MeasureTheory.volume_empty_add_univ_lt_min`: sharpness witness showing that nonemptiness of
  both summands cannot be omitted.

## References

* D. A. Raĭkov, *On the addition of point-sets in the sense of Schnirelmann*, Recueil Mathématique
  (Matematicheskii Sbornik) **5(47)** (1939), 425–440, Zbl 0022.21003.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, Cambridge, 2006,
  doi:10.1017/cbo9780511755149, ISBN 0-521-85386-9.
* P. R. Halmos, *Measure Theory*, Springer-Verlag, New York, 1950,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.
* Yuchen Ding, Huixi Li, Zihan Zhang, *Note on a conjecture of Sárközy on special sequences*,
  arXiv:2509.25025 (2025) (source licensed under CC BY 4.0).

## Tags

Raikov theorem, sumset measure inequality, UnitAddCircle, inner measure, Cauchy-Davenport
-/

public section

open Set Function
open scoped ENNReal Finset Pointwise

namespace MeasureTheory

/-! ### Private auxiliary lemmas for Raikov's theorem -/

section Auxiliaries

private lemma volume_le_one_unitAddCircle (s : Set UnitAddCircle) : volume s ≤ 1 :=
  (measure_mono (subset_univ s)).trans_eq UnitAddCircle.measure_univ

private lemma innerMeasure_volume_ne_top_unitAddCircle (s : Set UnitAddCircle) :
    innerMeasure volume s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((innerMeasure_le volume s).trans (volume_le_one_unitAddCircle s))

private lemma volume_real_univ_unitAddCircle :
    volume.real (Set.univ : Set UnitAddCircle) = 1 := by
  simp [Measure.real]

/-- Compact inner approximation of a subset `ℬ ⊆ UnitAddCircle` wrt `innerMeasure volume`. -/
private lemma exists_isCompact_subset_lt_innerMeasure {ℬ : Set UnitAddCircle} {ε : ℝ}
    (hε : 0 < ε) (hεℬ : ε < (innerMeasure volume ℬ).toReal) :
    ∃ K : Set UnitAddCircle, K ⊆ ℬ ∧ IsCompact K ∧
      (innerMeasure volume ℬ).toReal - ε < volume.real K := by
  have hfin : innerMeasure volume ℬ ≠ ⊤ := innerMeasure_volume_ne_top_unitAddCircle ℬ
  have hb_pos : 0 < (innerMeasure volume ℬ).toReal := lt_trans hε hεℬ
  have hlt₁ : ENNReal.ofReal ((innerMeasure volume ℬ).toReal - ε / 2) < innerMeasure volume ℬ := by
    have hlt_real : (innerMeasure volume ℬ).toReal - ε / 2 < (innerMeasure volume ℬ).toReal := by
      linarith
    have hof := (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hlt_real
    rwa [ENNReal.ofReal_toReal hfin] at hof
  rw [innerMeasure_def] at hlt₁
  simp only [lt_iSup_iff] at hlt₁
  obtain ⟨C, hCm, hCℬ, hCgt⟩ := hlt₁
  have hlt₂ : ENNReal.ofReal ((innerMeasure volume ℬ).toReal - ε) < volume C := by
    refine lt_trans ?_ hCgt
    have hpos_half : 0 < (innerMeasure volume ℬ).toReal - ε / 2 := by linarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_half).mpr (by linarith)
  obtain ⟨K, hKC, hKc, hKgt⟩ := hCm.exists_lt_isCompact hlt₂
  have hKreal : (innerMeasure volume ℬ).toReal - ε < volume.real K := by
    have htr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top volume K)).mpr hKgt
    rwa [ENNReal.toReal_ofReal (by linarith)] at htr
  exact ⟨K, hKC.trans hCℬ, hKc, hKreal⟩

/-- Outer open approximation of `𝒜 + ℬ` and compact erosion `V = (Uᶜ - K)ᶜ`. -/
private lemma exists_open_superset_and_erosion {𝒜 ℬ K : Set UnitAddCircle}
    (hKℬ : K ⊆ ℬ) (hKc : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U V : Set UnitAddCircle, IsOpen U ∧ IsOpen V ∧
      volume.real U < volume.real (𝒜 + ℬ) + ε ∧
      volume.real 𝒜 ≤ volume.real V ∧ V + K ⊆ U := by
  have hlt : volume (𝒜 + ℬ) < volume (𝒜 + ℬ) + ENNReal.ofReal ε :=
    ENNReal.lt_add_right (measure_ne_top volume _) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨U, hABU, hUo, hUvol⟩ := (𝒜 + ℬ).exists_isOpen_lt_of_lt _ hlt
  have hUreal : volume.real U < volume.real (𝒜 + ℬ) + ε := by
    have hfin : volume (𝒜 + ℬ) + ENNReal.ofReal ε ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top volume _, ENNReal.ofReal_ne_top⟩
    have htr := (ENNReal.toReal_lt_toReal (measure_ne_top volume U) hfin).mpr hUvol
    rwa [ENNReal.toReal_add (measure_ne_top volume _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at htr
  let V : Set UnitAddCircle := (Uᶜ - K)ᶜ
  have hUcK_closed : IsClosed (Uᶜ - K) := by
    rw [sub_eq_add_neg]
    exact hUo.isClosed_compl.add_right_of_isCompact hKc.neg
  have hVo : IsOpen V := hUcK_closed.isOpen_compl
  have h𝒜V : 𝒜 ⊆ V := by
    intro a ha haV
    rcases haV with ⟨u, huUc, k, hkK, rfl⟩
    apply huUc
    have huk : u - k + k ∈ 𝒜 + ℬ := add_mem_add ha (hKℬ hkK)
    simpa only [sub_add_cancel] using hABU huk
  have hVKU : V + K ⊆ U := by
    rintro _ ⟨v, hvV, k, hkK, rfl⟩
    by_contra hnotU
    exact hvV ⟨v + k, hnotU, k, hkK, add_sub_cancel_right v k⟩
  have hAVreal : volume.real 𝒜 ≤ volume.real V :=
    measureReal_mono h𝒜V (measure_ne_top volume V)
  exact ⟨U, V, hUo, hVo, hUreal, hAVreal, hVKU⟩

/-- Half-open dyadic interval `[j / 2^M, (j + 1) / 2^M)` inside `[0, 1)`. -/
private noncomputable def dyadicCell (M : ℕ) (j : Fin (2 ^ M)) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 : ℝ) ^ M) (((j : ℝ) + 1) / (2 : ℝ) ^ M)

private lemma dyadicCell_subset_Ico_zero_one (M : ℕ) (j : Fin (2 ^ M)) :
    dyadicCell M j ⊆ Set.Ico (0 : ℝ) 1 := by
  intro y hy
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hj1 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨le_trans (by positivity) hy.1, hy.2.trans_le ?_⟩
  rwa [div_le_one h2M]

private lemma dyadicCell_disjoint (M : ℕ) {j₁ j₂ : Fin (2 ^ M)} (hne : j₁ ≠ j₂) :
    Disjoint (dyadicCell M j₁) (dyadicCell M j₂) := by
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((j₁ : ℝ) + 1) / (2 : ℝ) ^ M ≤ (j₂ : ℝ) / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right hle h2M.le
    linarith [hy₁.2, hy₂.1]
  · have hle : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((j₂ : ℝ) + 1) / (2 : ℝ) ^ M ≤ (j₁ : ℝ) / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right hle h2M.le
    linarith [hy₂.2, hy₁.1]

/-- Dyadic cell approximation of an open set `V ⊆ UnitAddCircle`. -/
private lemma exists_dyadic_subset_open {V : Set UnitAddCircle} (hVo : IsOpen V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (J : Finset (Fin (2 ^ M))),
      (⋃ j ∈ J, ((↑) : ℝ → UnitAddCircle) '' dyadicCell M j) ⊆ V ∧
      volume.real V - ε < (#J : ℝ) / (2 : ℝ) ^ M := by
  classical
  let V_real : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' V ∩ Set.Ioo (0 : ℝ) 1
  have hV_real_open : IsOpen V_real :=
    (hVo.preimage (AddCircle.continuous_mk' 1)).inter isOpen_Ioo
  have hV_vol : volume V = volume V_real := by
    rw [AddCircle.add_projection_respects_measure 1 0 hVo.measurableSet, zero_add]
    exact measure_congr (Filter.EventuallyEqSet.inter .rfl Ioo_ae_eq_Ioc.symm)
  have hV_real_lt_top : volume V_real ≠ ⊤ := hV_vol ▸ measure_ne_top volume V
  have hV_real_eq : volume.real V = volume.real V_real := by
    simp [Measure.real, hV_vol]
  rcases lt_or_ge (volume.real V - ε) 0 with hneg | hnonneg
  · refine ⟨1, ∅, by simp, ?_⟩
    simpa using hneg
  · have hlt : ENNReal.ofReal (volume.real V_real - ε) < volume V_real := by
      have hpos : 0 < volume.real V_real := by linarith
      have hof := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
        (by linarith : volume.real V_real - ε < volume.real V_real)
      rwa [Measure.real, ENNReal.ofReal_toReal hV_real_lt_top] at hof
    obtain ⟨L, hLV, hLc, hLgt⟩ := hV_real_open.exists_lt_isCompact hlt
    have hLreal : volume.real V - ε < volume.real L := by
      have hLfin : volume L ≠ ⊤ := ne_top_of_le_ne_top hV_real_lt_top (measure_mono hLV)
      have htr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hLfin).mpr hLgt
      rwa [ENNReal.toReal_ofReal (by linarith), ← hV_real_eq] at htr
    obtain ⟨δ, hδ, hthick⟩ := hLc.exists_thickening_subset_open hV_real_open hLV
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    let M : ℕ := n + 1
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hmesh : (1 : ℝ) / (2 : ℝ) ^ M < δ := by
      have hle : (1 : ℝ) / (2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ n := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n))
      exact hle.trans_lt hn
    let J : Finset (Fin (2 ^ M)) :=
      Finset.univ.filter fun j ↦ (L ∩ dyadicCell M j).Nonempty
    have hcells_sub : (⋃ j ∈ J, dyadicCell M j) ⊆ V_real := by
      intro y hy
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨j, hjJ, hyj⟩ := hy
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hjJ
      obtain ⟨z, hzL, hzj⟩ := hjJ
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨z, hzL, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hlen : ((j : ℝ) + 1) / (2 : ℝ) ^ M - (j : ℝ) / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M := by
        ring
      constructor <;> linarith [hyj.1, hyj.2, hzj.1, hzj.2, hmesh]
    have himg_sub : (⋃ j ∈ J, ((↑) : ℝ → UnitAddCircle) '' dyadicCell M j) ⊆ V := by
      refine iUnion₂_subset fun j hj ↦ ?_
      rw [image_subset_iff]
      exact (subset_biUnion_of_mem hj).trans (hcells_sub.trans inter_subset_left)
    have hL_sub : L ⊆ ⋃ j ∈ J, dyadicCell M j := by
      intro z hzL
      have hzIoo : z ∈ Set.Ioo (0 : ℝ) 1 := (hLV hzL).2
      have hz_pos : 0 < z := hzIoo.1
      let k : ℕ := ⌊z * (2 : ℝ) ^ M⌋₊
      have hz_nonneg : 0 ≤ z * (2 : ℝ) ^ M := by positivity
      have hk_lt : k < 2 ^ M := by
        rw [Nat.floor_lt hz_nonneg]
        exact_mod_cast (mul_lt_iff_lt_one_left h2M_pos).mpr hzIoo.2
      let j : Fin (2 ^ M) := ⟨k, hk_lt⟩
      have hzj : z ∈ dyadicCell M j := by
        refine ⟨(div_le_iff₀ h2M_pos).mpr (Nat.floor_le hz_nonneg), ?_⟩
        exact (lt_div_iff₀ h2M_pos).mpr (Nat.lt_floor_add_one _)
      refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨z, hzL, hzj⟩⟩) hzj
    have hvol_cells :
        volume (⋃ j ∈ J, dyadicCell M j) ≤ ENNReal.ofReal ((#J : ℝ) / (2 : ℝ) ^ M) := by
      calc
        volume (⋃ j ∈ J, dyadicCell M j)
            ≤ ∑ j ∈ J, volume (dyadicCell M j) := measure_biUnion_finset_le J _
        _ = ∑ _j ∈ J, ENNReal.ofReal (1 / (2 : ℝ) ^ M) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dyadicCell, Real.volume_Ico]
            congr 1; ring
        _ = ENNReal.ofReal ((#J : ℝ) / (2 : ℝ) ^ M) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg #J), mul_one_div]
    have hL_le : volume.real L ≤ (#J : ℝ) / (2 : ℝ) ^ M := by
      have hle := (measure_mono hL_sub).trans hvol_cells
      have htr := (ENNReal.toReal_le_toReal
        (ne_top_of_le_ne_top hV_real_lt_top (measure_mono hLV)) ENNReal.ofReal_ne_top).mpr hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    exact ⟨M, J, himg_sub, hLreal.trans_le hL_le⟩

private lemma eq_of_mem_dyadicCell_of_toAddCircle_eq {M p : ℕ} [NeZero p]
    {j₁ j₂ : Fin (2 ^ M)} {x₀ : ℝ} {k₁ k₂ : ℤ}
    (h1 : x₀ + (k₁ : ℝ) / (p : ℝ) ∈ dyadicCell M j₁)
    (h2 : x₀ + (k₂ : ℝ) / (p : ℝ) ∈ dyadicCell M j₂)
    (heq : (k₁ : ZMod p) = (k₂ : ZMod p)) :
    x₀ + (k₁ : ℝ) / (p : ℝ) = x₀ + (k₂ : ℝ) / (p : ℝ) := by
  have hIco1 : x₀ + (k₁ : ℝ) / (p : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simpa only [zero_add] using dyadicCell_subset_Ico_zero_one M j₁ h1
  have hIco2 : x₀ + (k₂ : ℝ) / (p : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simpa only [zero_add] using dyadicCell_subset_Ico_zero_one M j₂ h2
  have hcoe : ((x₀ + (k₁ : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) =
      ((x₀ + (k₂ : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, AddCircle.coe_add, ← ZMod.toAddCircle_intCast (N := p),
      ← ZMod.toAddCircle_intCast (N := p), heq]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hIco1 hIco2).mp hcoe

/-- Lower bound on the number of `p`-torsion shifts of `x` landing in a dyadic union `W`. -/
private lemma card_torsion_hits_dyadic_ge {M : ℕ} {J : Finset (Fin (2 ^ M))} (hJ : J.Nonempty)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hpM : (2 : ℝ) ^ M < (p : ℝ)) (x : UnitAddCircle) :
    let W : Set UnitAddCircle := ⋃ j ∈ J, ((↑) : ℝ → UnitAddCircle) '' dyadicCell M j
    ∃ S : Finset (ZMod p),
      (∀ z ∈ S, x + ZMod.toAddCircle z ∈ W) ∧
      S.Nonempty ∧ (p : ℝ) * ((#J : ℝ) / (2 : ℝ) ^ M) - (#J : ℝ) ≤ (#S : ℝ) := by
  intro W
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let a : Fin (2 ^ M) → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ M
  let b : Fin (2 ^ M) → ℝ := fun j ↦ ((j : ℝ) + 1) / (2 : ℝ) ^ M
  let I : Fin (2 ^ M) → Finset ℤ := fun j ↦
    Finset.Ico ⌈(p : ℝ) * (a j - x₀)⌉ ⌈(p : ℝ) * (b j - x₀)⌉
  have hmem_cell : ∀ (j : Fin (2 ^ M)) {k : ℤ}, k ∈ I j →
      x₀ + (k : ℝ) / (p : ℝ) ∈ dyadicCell M j := by
    intro j k hk
    simp only [I, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil] at hk
    have h1 : a j - x₀ ≤ (k : ℝ) / (p : ℝ) := (le_div_iff₀' hp_pos).mpr hk.1
    have h2 : (k : ℝ) / (p : ℝ) < b j - x₀ := (div_lt_iff₀' hp_pos).mpr hk.2
    exact ⟨by linarith, by linarith⟩
  have hhit_cell : ∀ (j : Fin (2 ^ M)) {k : ℤ}, k ∈ I j →
      (x₀ : UnitAddCircle) + ZMod.toAddCircle (k : ZMod p) ∈
        ((↑) : ℝ → UnitAddCircle) '' dyadicCell M j := by
    intro j k hk
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add]
    exact ⟨x₀ + (k : ℝ) / (p : ℝ), hmem_cell j hk, rfl⟩
  have hcard_I : ∀ j : Fin (2 ^ M), (I j).Nonempty ∧
      (p : ℝ) / (2 : ℝ) ^ M - 1 < (#(I j) : ℝ) := by
    intro j
    let l : ℤ := ⌈(p : ℝ) * (a j - x₀)⌉
    let u : ℤ := ⌈(p : ℝ) * (b j - x₀)⌉
    have hba : b j - a j = 1 / (2 : ℝ) ^ M := by simp only [a, b]; ring
    have hul_real : (p : ℝ) / (2 : ℝ) ^ M - 1 < (u : ℝ) - (l : ℝ) := by
      have h1 : (p : ℝ) * (b j - x₀) ≤ (u : ℝ) := Int.le_ceil _
      have h2 : (l : ℝ) < (p : ℝ) * (a j - x₀) + 1 := Int.ceil_lt_add_one _
      have h3 : (p : ℝ) * (b j - x₀) - (p : ℝ) * (a j - x₀) = (p : ℝ) / (2 : ℝ) ^ M := by
        calc (p : ℝ) * (b j - x₀) - (p : ℝ) * (a j - x₀)
            = (p : ℝ) * (b j - a j) := by ring
          _ = (p : ℝ) / (2 : ℝ) ^ M := by rw [hba, mul_one_div]
      linarith
    have hpos_real : (0 : ℝ) < (p : ℝ) / (2 : ℝ) ^ M - 1 := by
      have hgt1 : 1 < (p : ℝ) / (2 : ℝ) ^ M := (one_lt_div h2M_pos).mpr hpM
      linarith
    have hlt_lu : l < u := by
      have hsub : (0 : ℝ) < ((u - l : ℤ) : ℝ) := by push_cast; linarith
      have hsubZ : (0 : ℤ) < u - l := by exact_mod_cast hsub
      omega
    refine ⟨Finset.nonempty_Ico.mpr hlt_lu, ?_⟩
    have hcard : #(I j) = (u - l).toNat := Int.card_Ico l u
    rw [hcard]
    have hcast : (((u - l).toNat : ℕ) : ℝ) = (u : ℝ) - (l : ℝ) := by
      have hnonneg : 0 ≤ u - l := by omega
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    linarith
  have hinj_I : ∀ j : Fin (2 ^ M), Set.InjOn (Int.cast : ℤ → ZMod p) (I j) := by
    intro j k₁ hk₁ k₂ hk₂ heq
    have hreal := eq_of_mem_dyadicCell_of_toAddCircle_eq
      (hmem_cell j hk₁) (hmem_cell j hk₂) heq
    have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
      have hdiv : (k₁ : ℝ) / (p : ℝ) = (k₂ : ℝ) / (p : ℝ) := by linarith
      exact (div_left_inj₀ hp_pos.ne').mp hdiv
    exact_mod_cast hk_eq
  let F : Fin (2 ^ M) → Finset (ZMod p) := fun j ↦ (I j).image (Int.cast : ℤ → ZMod p)
  have hdisj_F : (J : Set (Fin (2 ^ M))).PairwiseDisjoint F := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨k₂, hk₂, hk₂eq⟩ := Finset.mem_image.mp hz₂
    have h1 := hmem_cell j₁ hk₁
    have h2 := hmem_cell j₂ hk₂
    have hreal := eq_of_mem_dyadicCell_of_toAddCircle_eq h2 h1 hk₂eq
    exact Set.disjoint_left.mp (dyadicCell_disjoint M hne) h1 (hreal ▸ h2)
  let S : Finset (ZMod p) := J.biUnion F
  have hmem_W : ∀ z ∈ S, (x₀ : UnitAddCircle) + ZMod.toAddCircle z ∈ W := by
    intro z hz
    obtain ⟨j, hjJ, hzj⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hzj
    exact mem_biUnion hjJ (hhit_cell j hkI)
  obtain ⟨j₀, hj₀⟩ := hJ
  have hSne : S.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := (hcard_I j₀).1
    exact ⟨(k₀ : ZMod p), Finset.mem_biUnion.mpr ⟨j₀, hj₀, Finset.mem_image_of_mem _ hk₀⟩⟩
  have hcard_ge : (p : ℝ) * ((#J : ℝ) / (2 : ℝ) ^ M) - (#J : ℝ) ≤ (#S : ℝ) := by
    have h1 : #S = ∑ j ∈ J, #(F j) := Finset.card_biUnion hdisj_F
    have h1_real : (∑ j ∈ J, (#(F j) : ℝ)) = (#S : ℝ) := by exact_mod_cast h1.symm
    calc
      (p : ℝ) * ((#J : ℝ) / (2 : ℝ) ^ M) - (#J : ℝ)
          = ∑ _j ∈ J, ((p : ℝ) / (2 : ℝ) ^ M - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ J, (#(F j) : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Finset.card_image_of_injOn (hinj_I j)]
            exact (hcard_I j).2.le
      _ = (#S : ℝ) := h1_real
  exact ⟨S, hmem_W, hSne, hcard_ge⟩

private lemma card_filter_torsion_eq_sum_indicator {p : ℕ} [NeZero p]
    (E : Set UnitAddCircle) (x : UnitAddCircle)
    [DecidablePred fun z : ZMod p ↦ x + ZMod.toAddCircle z ∈ E] :
    (#(Finset.univ.filter fun z : ZMod p ↦ x + ZMod.toAddCircle z ∈ E) : ℝ) =
      ∑ z : ZMod p, ((· + ZMod.toAddCircle z) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) x := by
  simp only [Finset.card_filter, Nat.cast_sum, indicator, mem_preimage]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp

/-- Averaging the `p`-torsion hit count of a measurable set `E ⊆ UnitAddCircle` yields
`p * volume.real E`. -/
private lemma integrable_and_integral_sum_torsion_indicator {p : ℕ} [NeZero p]
    {E : Set UnitAddCircle} (hEm : MeasurableSet E) :
    let countFn : UnitAddCircle → ℝ := fun x ↦
      ∑ z : ZMod p, ((· + ZMod.toAddCircle z) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) x
    Integrable countFn volume ∧ ∫ x : UnitAddCircle, countFn x = (p : ℝ) * volume.real E := by
  intro countFn
  let g : ZMod p → UnitAddCircle → ℝ := fun z x ↦
    ((· + ZMod.toAddCircle z) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_meas : ∀ z : ZMod p, MeasurableSet ((· + ZMod.toAddCircle z) ⁻¹' E) :=
    fun z ↦ hEm.preimage (measurable_add_const (ZMod.toAddCircle z))
  have hg_int : ∀ z : ZMod p, Integrable (g z) volume := by
    intro z
    rw [integrable_indicator_iff (hg_meas z)]
    exact integrableOn_const (hs := measure_ne_top volume _)
  have hsum_int : Integrable countFn volume :=
    integrable_finsetSum Finset.univ fun z _ ↦ hg_int z
  refine ⟨hsum_int, ?_⟩
  rw [integral_finsetSum Finset.univ fun z _ ↦ hg_int z]
  have hterm : ∀ z : ZMod p, ∫ x : UnitAddCircle, g z x = volume.real E := by
    intro z
    rw [integral_indicator_const (1 : ℝ) (hg_meas z), smul_eq_mul, mul_one,
      Measure.real, Measure.real, measure_preimage_add_right]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Pigeonhole selection of a coset `y₀ + ZMod.toAddCircle (ZMod p)` meeting `K` in at least
`p * volume.real K` points. -/
private lemma exists_torsion_coset_hits_ge {p : ℕ} [NeZero p] {K : Set UnitAddCircle}
    (hKm : MeasurableSet K) (hKpos : 0 < volume.real K) :
    ∃ (y₀ : UnitAddCircle) (T : Finset (ZMod p)),
      (∀ z ∈ T, y₀ + ZMod.toAddCircle z ∈ K) ∧
      T.Nonempty ∧ (p : ℝ) * volume.real K ≤ (#T : ℝ) := by
  classical
  let countNat : UnitAddCircle → ℕ := fun y ↦
    #(Finset.univ.filter fun z : ZMod p ↦ y + ZMod.toAddCircle z ∈ K)
  let countFn : UnitAddCircle → ℝ := fun y ↦
    ∑ z : ZMod p, ((· + ZMod.toAddCircle z) ⁻¹' K).indicator (fun _ ↦ (1 : ℝ)) y
  obtain ⟨hInt, hAvg⟩ := integrable_and_integral_sum_torsion_indicator (p := p) hKm
  have hEx : ∃ y₀ : UnitAddCircle, (p : ℝ) * volume.real K ≤ (countNat y₀ : ℝ) := by
    by_contra! hlt
    let m : ℤ := ⌈(p : ℝ) * volume.real K⌉
    have hle_m1 : ∀ y : UnitAddCircle, countFn y ≤ (m : ℝ) - 1 := by
      intro y
      have hy : ((countNat y : ℤ) : ℝ) < (p : ℝ) * volume.real K := by exact_mod_cast hlt y
      have hyZ : (countNat y : ℤ) < m := Int.lt_ceil.mpr hy
      have hyZ_le : (countNat y : ℤ) ≤ m - 1 := by omega
      have hyR : (countNat y : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hyZ_le
      dsimp only [countFn]
      rwa [← card_filter_torsion_eq_sum_indicator (p := p) K y]
    have hint_le : ∫ y : UnitAddCircle, countFn y ≤ ∫ _y : UnitAddCircle, ((m : ℝ) - 1) :=
      integral_mono hInt (integrable_const _) hle_m1
    rw [hAvg, integral_const, smul_eq_mul, volume_real_univ_unitAddCircle, one_mul] at hint_le
    linarith [Int.ceil_lt_add_one ((p : ℝ) * volume.real K)]
  obtain ⟨y₀, hy₀⟩ := hEx
  let T : Finset (ZMod p) := Finset.univ.filter fun z : ZMod p ↦ y₀ + ZMod.toAddCircle z ∈ K
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hpos_card : (0 : ℝ) < (#T : ℝ) := lt_of_lt_of_le (by positivity) hy₀
  have hpos_nat : 0 < #T := by exact_mod_cast hpos_card
  exact ⟨y₀, T, fun z hz ↦ (Finset.mem_filter.mp hz).2, Finset.card_pos.mp hpos_nat, hy₀⟩

/-- Prime-order Cauchy–Davenport averaging bound: if a dyadic union `W` and compact `K` satisfy
`W + K ⊆ U` for an open set `U`, then `min (#J / 2 ^ M + volume.real K) 1 ≤ volume.real U`. -/
private lemma min_dyadic_add_compact_le_open {M : ℕ} {J : Finset (Fin (2 ^ M))}
    (hJ_ne : J.Nonempty) {K U : Set UnitAddCircle} (hKm : MeasurableSet K)
    (hK_pos : 0 < volume.real K) (hUo : IsOpen U)
    (hWKU : (⋃ j ∈ J, ((↑) : ℝ → UnitAddCircle) '' dyadicCell M j) + K ⊆ U) :
    min ((#J : ℝ) / (2 : ℝ) ^ M + volume.real K) 1 ≤ volume.real U := by
  classical
  let A' : ℝ := (#J : ℝ) / (2 : ℝ) ^ M + volume.real K
  let C : ℝ := (#J : ℝ) + 1
  by_contra! hlt_U
  let η : ℝ := min A' 1 - volume.real U
  have hη_pos : 0 < η := sub_pos.mpr hlt_U
  -- Step 1: Choose a prime `p > max (2 ^ M) (C / η)` and a dense `p`-torsion coset in `K`.
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((2 : ℝ) ^ M) (C / η))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hNp : (N : ℝ) < (p : ℝ) := by
    have : N < p := Nat.lt_of_succ_le hpN
    exact_mod_cast this
  have hpM : (2 : ℝ) ^ M < (p : ℝ) := (le_max_left _ _).trans_lt (hN.trans hNp)
  have hCp_lt : C / (p : ℝ) < η := by
    have hdiv : C / η < (p : ℝ) := (le_max_right _ _).trans_lt (hN.trans hNp)
    have hmul : C < (p : ℝ) * η := (div_lt_iff₀ hη_pos).mp hdiv
    exact (div_lt_iff₀ hp_pos).mpr (by linarith)
  obtain ⟨y₀, T₀, hT₀_mem, hT₀_ne, hT₀_ge⟩ :=
    exists_torsion_coset_hits_ge (p := p) hKm hK_pos
  -- Step 2: Apply Cauchy–Davenport fiberwise on `Sₓ + T₀ ⊆ Rₓ` for the shifted open set `U'`.
  let U' : Set UnitAddCircle := (· + y₀) ⁻¹' U
  have hU'm : MeasurableSet U' := hUo.measurableSet.preimage (measurable_add_const y₀)
  have hU'vol : volume.real U' = volume.real U := by
    simp [U', Measure.real, measure_preimage_add_right]
  let countU' : UnitAddCircle → ℝ := fun x ↦
    ∑ z : ZMod p, ((· + ZMod.toAddCircle z) ⁻¹' U').indicator (fun _ ↦ (1 : ℝ)) x
  obtain ⟨hR_int, hR_avg⟩ := integrable_and_integral_sum_torsion_indicator (p := p) hU'm
  have hptwise : ∀ x : UnitAddCircle, (p : ℝ) * min A' 1 - C ≤ countU' x := by
    intro x
    obtain ⟨Sx, hSx_mem, hSx_ne, hSx_ge⟩ := card_torsion_hits_dyadic_ge hJ_ne hp hpM x
    let Rx : Finset (ZMod p) := Finset.univ.filter fun z : ZMod p ↦ x + ZMod.toAddCircle z ∈ U'
    have hRx_eq : (#Rx : ℝ) = countU' x :=
      card_filter_torsion_eq_sum_indicator (p := p) U' x
    have hsum_sub : Sx + T₀ ⊆ Rx := by
      intro z hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hz
      have hsumU : (x + ZMod.toAddCircle z₁) + (y₀ + ZMod.toAddCircle z₂) ∈ U :=
        hWKU (add_mem_add (hSx_mem z₁ hz₁) (hT₀_mem z₂ hz₂))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (x + ZMod.toAddCircle (z₁ + z₂)) + y₀ ∈ U
      have heq : (x + ZMod.toAddCircle (z₁ + z₂)) + y₀ =
          (x + ZMod.toAddCircle z₁) + (y₀ + ZMod.toAddCircle z₂) := by
        rw [map_add]; abel
      exact heq ▸ hsumU
    have hcd : min p (#Sx + #T₀ - 1) ≤ #Rx :=
      (ZMod.cauchy_davenport hp hSx_ne hT₀_ne).trans (Finset.card_le_card hsum_sub)
    have h1_le : 1 ≤ #Sx + #T₀ := by
      have := Finset.card_pos.mpr hSx_ne
      omega
    have hcd_real : min (p : ℝ) ((#Sx : ℝ) + (#T₀ : ℝ) - 1) ≤ countU' x := by
      have hcast : ((min p (#Sx + #T₀ - 1) : ℕ) : ℝ) ≤ (#Rx : ℝ) := by exact_mod_cast hcd
      rw [Nat.cast_min, Nat.cast_sub h1_le, Nat.cast_add, Nat.cast_one, hRx_eq] at hcast
      exact hcast
    refine le_trans (le_min ?_ ?_) hcd_real
    · have hle1 : min A' 1 ≤ 1 := min_le_right _ _
      nlinarith
    · have hleA : min A' 1 ≤ A' := min_le_left _ _
      have hmul : (p : ℝ) * min A' 1 ≤ (p : ℝ) * A' :=
        mul_le_mul_of_nonneg_left hleA hp_pos.le
      linarith
  -- Step 3: Integrate the fiberwise lower bound over `UnitAddCircle` and divide by `p`.
  have hint_le : ∫ _x : UnitAddCircle, ((p : ℝ) * min A' 1 - C) ≤
      ∫ x : UnitAddCircle, countU' x :=
    integral_mono (integrable_const _) hR_int hptwise
  rw [integral_const, smul_eq_mul, volume_real_univ_unitAddCircle, one_mul,
    hR_avg, hU'vol] at hint_le
  have hdiv_le : min A' 1 - C / (p : ℝ) ≤ volume.real U := by
    have : ((p : ℝ) * min A' 1 - C) / (p : ℝ) ≤ ((p : ℝ) * volume.real U) / (p : ℝ) :=
      div_le_div_of_nonneg_right hint_le hp_pos.le
    rwa [sub_div, mul_div_cancel_left₀ _ hp_pos.ne',
      mul_div_cancel_left₀ _ hp_pos.ne'] at this
  linarith

/-- Core positive-measure ε-step via prime-order Cauchy–Davenport averaging. -/
private lemma min_sub_two_eps_le_volume_real_add_eps {𝒜 ℬ : Set UnitAddCircle} {ε : ℝ}
    (hε : 0 < ε) (hε𝒜 : ε < volume.real 𝒜)
    (hεℬ : ε < (innerMeasure volume ℬ).toReal) :
    min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal - 2 * ε) 1 ≤
      volume.real (𝒜 + ℬ) + ε := by
  obtain ⟨K, hKℬ, hKc, hKreal⟩ := exists_isCompact_subset_lt_innerMeasure hε hεℬ
  obtain ⟨U, V, hUo, hVo, hUreal, h𝒜V, hVKU⟩ :=
    exists_open_superset_and_erosion (𝒜 := 𝒜) hKℬ hKc hε
  obtain ⟨M, J, hWV, hJreal⟩ := exists_dyadic_subset_open hVo hε
  have hJ_pos : 0 < (#J : ℝ) / (2 : ℝ) ^ M := by linarith
  have hJ_ne : J.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    simp [h0] at hJ_pos
  have hWKU : (⋃ j ∈ J, ((↑) : ℝ → UnitAddCircle) '' dyadicCell M j) + K ⊆ U :=
    (add_subset_add_right hWV).trans hVKU
  have hmin_le_U := min_dyadic_add_compact_le_open hJ_ne hKc.isClosed.measurableSet
    (by linarith) hUo hWKU
  have hA'_gt : volume.real 𝒜 + (innerMeasure volume ℬ).toReal - 2 * ε ≤
      (#J : ℝ) / (2 : ℝ) ^ M + volume.real K := by linarith
  have hmin_mono : min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal - 2 * ε) 1 ≤
      min ((#J : ℝ) / (2 : ℝ) ^ M + volume.real K) 1 :=
    min_le_min_right 1 hA'_gt
  linarith

end Auxiliaries

/-! ### 1. Raikov's Theorem on `UnitAddCircle` -/

/-- **Raikov's Theorem** (right inner-measure form on `UnitAddCircle`): for any nonempty subsets
`𝒜` and `ℬ` of `UnitAddCircle`, the outer Haar volume of their sumset `𝒜 + ℬ` is at least
`min (volume 𝒜 + innerMeasure volume ℬ) 1`. -/
theorem min_add_innerMeasure_le_volume_add {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    min (volume 𝒜 + innerMeasure volume ℬ) 1 ≤ volume (𝒜 + ℬ) := by
  rcases eq_or_ne (innerMeasure volume ℬ) 0 with hℬ₀ | hℬ_ne
  · obtain ⟨b, hb⟩ := hℬ
    rw [hℬ₀, add_zero]
    refine (min_le_left _ _).trans ?_
    rw [← measure_vadd volume b 𝒜]
    refine measure_mono ?_
    rintro _ ⟨a, ha, rfl⟩
    simpa only [vadd_eq_add, add_comm b a] using add_mem_add ha hb
  rcases eq_or_ne (volume 𝒜) 0 with h𝒜₀ | h𝒜_ne
  · obtain ⟨a, ha⟩ := h𝒜
    rw [h𝒜₀, zero_add]
    refine (min_le_left _ _).trans ?_
    rw [innerMeasure_def]
    refine iSup₂_le fun C _ ↦ iSup_le fun hCℬ ↦ ?_
    rw [← measure_vadd volume a C]
    refine measure_mono ?_
    rintro _ ⟨c, hc, rfl⟩
    exact add_mem_add ha (hCℬ hc)
  have h𝒜_fin : volume 𝒜 ≠ ⊤ := measure_ne_top volume 𝒜
  have hℬ_fin : innerMeasure volume ℬ ≠ ⊤ := innerMeasure_volume_ne_top_unitAddCircle ℬ
  have hAB_fin : volume (𝒜 + ℬ) ≠ ⊤ := measure_ne_top volume (𝒜 + ℬ)
  have h𝒜_pos : 0 < volume.real 𝒜 :=
    ENNReal.toReal_pos h𝒜_ne h𝒜_fin
  have hℬ_pos : 0 < (innerMeasure volume ℬ).toReal :=
    ENNReal.toReal_pos hℬ_ne hℬ_fin
  have hreal_ineq :
      min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1 ≤ volume.real (𝒜 + ℬ) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := min (η / 4) (min (volume.real 𝒜 / 2) ((innerMeasure volume ℬ).toReal / 2))
    have hε : 0 < ε := by positivity
    have hε𝒜 : ε < volume.real 𝒜 := by
      have : ε ≤ volume.real 𝒜 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hεℬ : ε < (innerMeasure volume ℬ).toReal := by
      have : ε ≤ (innerMeasure volume ℬ).toReal / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hεη : 3 * ε < η := by
      have : ε ≤ η / 4 := min_le_left _ _
      linarith
    have hstep := min_sub_two_eps_le_volume_real_add_eps hε hε𝒜 hεℬ
    have hshift : min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1 - 2 * ε ≤
        min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal - 2 * ε) 1 := by
      refine le_min ?_ ?_
      · linarith [min_le_left (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1]
      · linarith [min_le_right (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1]
    linarith
  have hofReal := ENNReal.ofReal_le_ofReal hreal_ineq
  have h𝒜_nn : 0 ≤ (volume 𝒜).toReal := ENNReal.toReal_nonneg
  have hℬ_nn : 0 ≤ (innerMeasure volume ℬ).toReal := ENNReal.toReal_nonneg
  rw [Measure.real, Measure.real, ENNReal.ofReal_toReal hAB_fin, ENNReal.ofReal_min,
    ENNReal.ofReal_one, ENNReal.ofReal_add h𝒜_nn hℬ_nn,
    ENNReal.ofReal_toReal h𝒜_fin, ENNReal.ofReal_toReal hℬ_fin] at hofReal
  exact hofReal

/-- **Raikov's Theorem** (left inner-measure form on `UnitAddCircle`): for any nonempty subsets
`𝒜` and `ℬ` of `UnitAddCircle`, the outer Haar volume of their sumset `𝒜 + ℬ` is at least
`min (innerMeasure volume 𝒜 + volume ℬ) 1`. -/
theorem min_innerMeasure_add_le_volume_add {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    min (innerMeasure volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ) := by
  rw [add_comm (innerMeasure volume 𝒜), add_comm 𝒜 ℬ]
  exact min_add_innerMeasure_le_volume_add hℬ h𝒜

/-- Full-outer-measure saturation corollary of Raikov's theorem: if `𝒜` and `ℬ` are nonempty
subsets of `UnitAddCircle` satisfying `1 ≤ volume 𝒜 + innerMeasure volume ℬ`, then
`volume (𝒜 + ℬ) = 1`. -/
theorem volume_add_eq_one_of_one_le_add_innerMeasure {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (h : 1 ≤ volume 𝒜 + innerMeasure volume ℬ) :
    volume (𝒜 + ℬ) = 1 := by
  refine le_antisymm (volume_le_one_unitAddCircle (𝒜 + ℬ)) ?_
  simpa only [min_eq_right h] using min_add_innerMeasure_le_volume_add h𝒜 hℬ

/-! ### 2. Measurable-Summand and Real-Valued Forms -/

/-- **Raikov's Theorem** for a measurable right summand on `UnitAddCircle`: if `𝒜` and `ℬ` are
nonempty subsets of `UnitAddCircle` and `ℬ` is measurable, then
`min (volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ)`. -/
theorem min_volume_add_le_volume_add_of_measurableSet {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hℬm : MeasurableSet ℬ) :
    min (volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ) := by
  simpa only [innerMeasure_eq_of_measurableSet volume hℬm] using
    min_add_innerMeasure_le_volume_add h𝒜 hℬ

/-- **Raikov's Theorem** for a measurable left summand on `UnitAddCircle`: if `𝒜` and `ℬ` are
nonempty subsets of `UnitAddCircle` and `𝒜` is measurable, then
`min (volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ)`. -/
theorem min_volume_add_le_volume_add_of_measurableSet_left {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (h𝒜m : MeasurableSet 𝒜) :
    min (volume 𝒜 + volume ℬ) 1 ≤ volume (𝒜 + ℬ) := by
  simpa only [innerMeasure_eq_of_measurableSet volume h𝒜m] using
    min_innerMeasure_add_le_volume_add h𝒜 hℬ

/-- Real-valued **Raikov's Theorem** (right inner-measure form on `UnitAddCircle`): for any
nonempty subsets `𝒜` and `ℬ` of `UnitAddCircle`,
`min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1 ≤ volume.real (𝒜 + ℬ)`. -/
theorem min_real_add_innerMeasure_le_volume_real_add {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1 ≤ volume.real (𝒜 + ℬ) := by
  have h𝒜_fin : volume 𝒜 ≠ ⊤ := measure_ne_top volume 𝒜
  have hℬ_fin : innerMeasure volume ℬ ≠ ⊤ := innerMeasure_volume_ne_top_unitAddCircle ℬ
  have hmin_fin : min (volume 𝒜 + innerMeasure volume ℬ) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have htr := (ENNReal.toReal_le_toReal hmin_fin (measure_ne_top volume (𝒜 + ℬ))).mpr
    (min_add_innerMeasure_le_volume_add h𝒜 hℬ)
  refine le_trans ?_ htr
  rcases le_total (volume 𝒜 + innerMeasure volume ℬ) 1 with hle | hge
  · rw [min_eq_left hle, ENNReal.toReal_add h𝒜_fin hℬ_fin]
    exact min_le_left _ _
  · rw [min_eq_right hge, ENNReal.toReal_one]
    exact min_le_right _ _

/-- Real-valued **Raikov's Theorem** (left inner-measure form on `UnitAddCircle`): for any
nonempty subsets `𝒜` and `ℬ` of `UnitAddCircle`,
`min ((innerMeasure volume 𝒜).toReal + volume.real ℬ) 1 ≤ volume.real (𝒜 + ℬ)`. -/
theorem min_real_innerMeasure_add_le_volume_real_add {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    min ((innerMeasure volume 𝒜).toReal + volume.real ℬ) 1 ≤ volume.real (𝒜 + ℬ) := by
  rw [add_comm (innerMeasure volume 𝒜).toReal, add_comm 𝒜 ℬ]
  exact min_real_add_innerMeasure_le_volume_real_add hℬ h𝒜

/-- Real-valued **Raikov's Theorem** for a measurable right summand on `UnitAddCircle`: if `𝒜`
and `ℬ` are nonempty subsets of `UnitAddCircle` and `ℬ` is measurable, then
`min (volume.real 𝒜 + volume.real ℬ) 1 ≤ volume.real (𝒜 + ℬ)`. -/
theorem min_real_add_le_volume_real_add_of_measurableSet {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hℬm : MeasurableSet ℬ) :
    min (volume.real 𝒜 + volume.real ℬ) 1 ≤ volume.real (𝒜 + ℬ) := by
  simpa only [innerMeasure_eq_of_measurableSet volume hℬm, Measure.real] using
    min_real_add_innerMeasure_le_volume_real_add h𝒜 hℬ

/-! ### 3. Arc Volume Formula, Attainment Witnesses, and Hypothesis Sharpness -/

/-- Exact Haar volume of a projected closed real interval `((↑) : ℝ → UnitAddCircle) '' Icc a b`:
for any `a b : ℝ`, its volume on `UnitAddCircle` equals `min (ENNReal.ofReal (b - a)) 1`
(which vanishes when `b ≤ a`). -/
theorem volume_coe_image_Icc (a b : ℝ) :
    volume (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) = min (ENNReal.ofReal (b - a)) 1 := by
  rcases lt_or_ge (b - a) 1 with hlt | hge
  · have hle1 : ENNReal.ofReal (b - a) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hlt.le
    rw [min_eq_left hle1]
    let S : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b
    have hSm : MeasurableSet S :=
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
    let t : ℝ := a - (1 - (b - a)) / 2
    rw [AddCircle.add_projection_respects_measure 1 t hSm]
    have hsub : Set.Icc a b ⊆ Set.Ioc t (t + 1) := by
      intro x hx
      refine ⟨?_, ?_⟩ <;> simp only [t] <;> linarith [hx.1, hx.2]
    have hinter : QuotientAddGroup.mk ⁻¹' S ∩ Set.Ioc t (t + 1) = Set.Icc a b := by
      ext x
      refine ⟨fun ⟨hxS, hxI⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hx, rfl⟩, hsub hx⟩⟩
      rcases hxS with ⟨y, hy, hyx⟩
      have heq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub hy) hxI).mp hyx
      exact heq ▸ hy
    rw [hinter, Real.volume_Icc]
  · have hge1 : 1 ≤ ENNReal.ofReal (b - a) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hge
    rw [min_eq_right hge1]
    have huniv : ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b = Set.univ := by
      have hsub : Set.Icc a (a + 1) ⊆ Set.Icc a b := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
      refine eq_univ_of_subset (image_mono hsub) ?_
      exact AddCircle.coe_image_Icc_eq (1 : ℝ) a
    rw [huniv, UnitAddCircle.measure_univ]

private lemma image_coe_unitAddCircle_add (s t : Set ℝ) :
    (((↑) : ℝ → UnitAddCircle) '' s) + (((↑) : ℝ → UnitAddCircle) '' t) =
      ((↑) : ℝ → UnitAddCircle) '' (s + t) := by
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, AddCircle.coe_add 1 x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, (AddCircle.coe_add 1 x y).symm⟩

private lemma coe_image_Icc_zero_properties {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let 𝒜 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) q
    𝒜.Nonempty ∧ volume 𝒜 = ENNReal.ofReal q ∧ innerMeasure volume 𝒜 = ENNReal.ofReal q := by
  intro 𝒜
  have h𝒜_ne : 𝒜.Nonempty := ⟨0, 0, Set.left_mem_Icc.mpr hq0, rfl⟩
  have h𝒜m : MeasurableSet 𝒜 :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  have hvol : volume 𝒜 = ENNReal.ofReal q := by
    rw [volume_coe_image_Icc, sub_zero, min_eq_left]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1
  exact ⟨h𝒜_ne, hvol, (innerMeasure_eq_of_measurableSet volume h𝒜m).trans hvol⟩

/-- Sub-critical equality attainment witness for Raikov's theorem: the projected closed arc
`𝒜 = ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (1 / 3)` is nonempty, satisfies
`volume 𝒜 = 1 / 3` and `innerMeasure volume 𝒜 = 1 / 3`, and attains equality
`volume (𝒜 + 𝒜) = min (volume 𝒜 + innerMeasure volume 𝒜) 1 = 2 / 3 < 1`. -/
theorem volume_add_coe_image_Icc_one_third :
    let 𝒜 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (1 / 3)
    𝒜.Nonempty ∧ volume 𝒜 = 1 / 3 ∧ innerMeasure volume 𝒜 = 1 / 3 ∧
      volume (𝒜 + 𝒜) = min (volume 𝒜 + innerMeasure volume 𝒜) 1 ∧
      volume (𝒜 + 𝒜) = 2 / 3 := by
  intro 𝒜
  obtain ⟨h𝒜_ne, hvol𝒜, hinner𝒜⟩ :=
    coe_image_Icc_zero_properties (q := 1 / 3) (by norm_num) (by norm_num)
  have h13 : ENNReal.ofReal (1 / 3 : ℝ) = 1 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h23 : ENNReal.ofReal (2 / 3 : ℝ) = 2 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hsum_eq : 𝒜 + 𝒜 = ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (2 / 3) := by
    rw [image_coe_unitAddCircle_add, Set.Icc_add_Icc (by norm_num) (by norm_num)]
    norm_num
  have hvol_sum : volume (𝒜 + 𝒜) = ENNReal.ofReal (2 / 3) := by
    rw [hsum_eq]
    exact (coe_image_Icc_zero_properties (q := 2 / 3) (by norm_num) (by norm_num)).2.1
  refine ⟨h𝒜_ne, hvol𝒜.trans h13, hinner𝒜.trans h13, ?_, hvol_sum.trans h23⟩
  rw [hvol_sum, hvol𝒜, hinner𝒜, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 1
  norm_num

/-- Saturating equality attainment witness for Raikov's theorem: the projected closed arc
`𝒜 = ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (2 / 3)` satisfies `volume 𝒜 = 2 / 3 < 1`,
`innerMeasure volume 𝒜 = 2 / 3 < 1`, and
`volume (𝒜 + 𝒜) = min (volume 𝒜 + innerMeasure volume 𝒜) 1 = 1`. -/
theorem volume_add_coe_image_Icc_two_thirds :
    let 𝒜 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (2 / 3)
    𝒜.Nonempty ∧ volume 𝒜 = 2 / 3 ∧ innerMeasure volume 𝒜 = 2 / 3 ∧
      volume (𝒜 + 𝒜) = min (volume 𝒜 + innerMeasure volume 𝒜) 1 ∧
      volume (𝒜 + 𝒜) = 1 := by
  intro 𝒜
  obtain ⟨h𝒜_ne, hvol𝒜, hinner𝒜⟩ :=
    coe_image_Icc_zero_properties (q := 2 / 3) (by norm_num) (by norm_num)
  have h23 : ENNReal.ofReal (2 / 3 : ℝ) = 2 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hsum_eq : 𝒜 + 𝒜 = ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (4 / 3) := by
    rw [image_coe_unitAddCircle_add, Set.Icc_add_Icc (by norm_num) (by norm_num)]
    norm_num
  have hvol_sum : volume (𝒜 + 𝒜) = 1 := by
    rw [hsum_eq, volume_coe_image_Icc, sub_zero, min_eq_right]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨h𝒜_ne, hvol𝒜.trans h23, hinner𝒜.trans h23, ?_, hvol_sum⟩
  rw [hvol_sum, hvol𝒜, hinner𝒜, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 1
  norm_num

/-- Sharpness witness for the nonemptiness hypotheses of Raikov's theorem: taking `𝒜 = ∅` and
`ℬ = Set.univ` on `UnitAddCircle` gives `volume (𝒜 + ℬ) = 0`, whereas
`min (volume 𝒜 + innerMeasure volume ℬ) 1 = 1`. -/
theorem volume_empty_add_univ_lt_min :
    volume ((∅ : Set UnitAddCircle) + (Set.univ : Set UnitAddCircle)) = 0 ∧
      min (volume (∅ : Set UnitAddCircle) +
        innerMeasure volume (Set.univ : Set UnitAddCircle)) 1 = 1 ∧
      volume ((∅ : Set UnitAddCircle) + (Set.univ : Set UnitAddCircle)) <
        min (volume (∅ : Set UnitAddCircle) +
          innerMeasure volume (Set.univ : Set UnitAddCircle)) 1 := by
  have h1 : volume ((∅ : Set UnitAddCircle) + (Set.univ : Set UnitAddCircle)) = 0 := by simp
  have h2 : min (volume (∅ : Set UnitAddCircle) +
      innerMeasure volume (Set.univ : Set UnitAddCircle)) 1 = 1 := by
    rw [measure_empty, zero_add, innerMeasure_eq_of_measurableSet volume MeasurableSet.univ,
      UnitAddCircle.measure_univ, min_self]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact zero_lt_one

end MeasureTheory
