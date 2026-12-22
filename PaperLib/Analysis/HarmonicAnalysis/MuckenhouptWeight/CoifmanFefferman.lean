module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.CalderonZygmund.KrylovSafonov
import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction

/-!
# Coifman–Fefferman Characterizations of Muckenhoupt $A_\infty$ Weights

On finite-dimensional real normed spaces equipped with an additive Haar measure, this module proves
the converse Coifman–Fefferman subset-comparison theorem and the resulting full characterizations of
Muckenhoupt $A_\infty(\mu)$ weights:

1. **Converse subset-comparison theorem** (`MeasureTheory.isMuckenhouptInfty_of_subset_bound`):
   an a.e. measurable, a.e. positive and finite weight `w` whose density measure `μ.withDensity w`
   is finite on balls and satisfies a uniform ball subset comparison
   `(μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤ C * (μ S / μ (ball x r)) ^ δ` belongs to
   $A_\infty(\mu)$. The proof establishes ball doubling of `μ.withDensity w` from annulus subset
   comparison, transports to dyadic cubes on `Fin d → ℝ` via a linear isomorphism and Haar
   uniqueness, applies the Krylov–Safonov dyadic covering lemma
   (`TauCeti.volume_le_pow_mul_volume_dyadicCube`) together with Lebesgue differentiation along
   dyadic cubes (`TauCeti.ae_tendsto_setLAverage_dyadicCube`) to obtain a uniform dyadic $A_p$
   bound, and covers arbitrary balls by dyadic cubes.
2. **Full Coifman–Fefferman equivalences**:
   - `MeasureTheory.isMuckenhouptInfty_iff_subset_bound`: $w \in A_\infty(\mu)$ if and only if
     `w` is a.e. measurable, a.e. positive and finite, locally integrable on balls, and satisfies a
     uniform ball subset-comparison bound.
   - `MeasureTheory.isMuckenhouptInfty_iff_exists_isReverseHolder`: $w \in A_\infty(\mu)$ if and
     only if there exists `s > 1` with `IsReverseHolder μ s w` and `μ.withDensity w` finite on
     balls.

## Main declarations

* `MeasureTheory.isMuckenhouptInfty_of_subset_bound`: converse Coifman–Fefferman theorem.
* `MeasureTheory.isMuckenhouptInfty_iff_subset_bound`: Coifman–Fefferman subset-comparison
  characterization of $A_\infty(\mu)$.
* `MeasureTheory.isMuckenhouptInfty_iff_exists_isReverseHolder`: reverse Hölder characterization
  of $A_\infty(\mu)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section CoifmanFefferman

/-! ### 1. Measure Decomposition and Dyadic Krylov–Safonov Bound -/

private lemma measure_add_measure_sdiff {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {s t : Set α} (hst : s ⊆ t) (hs : MeasurableSet s) :
    ν s + ν (t \ s) = ν t := by
  simpa [inter_eq_right.mpr hst] using measure_inter_add_sdiff t hs

private lemma exists_lt_pow_real {a : ℝ} (ha : 1 < a) (b : ℝ) : ∃ n : ℕ, b < a ^ n := by
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) (b + 1)).exists
  exact ⟨n, by linarith⟩

private lemma mul_rpow_inv_threshold_le {K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) :
    (K : ℝ≥0∞) * ENNReal.ofReal (((4 * ((K : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹) ^ δ ≤ 4⁻¹ := by
  let β : ℝ := ((4 * ((K : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have h1 : (4 * ((K : ℝ) + 1)) ^ (1 / δ) ≤ β⁻¹ := by dsimp [β]; rw [inv_inv]; linarith
  have hbase : 4 * ((K : ℝ) + 1) ≤ (β ^ δ)⁻¹ := by
    calc 4 * ((K : ℝ) + 1) = ((4 * ((K : ℝ) + 1)) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (β⁻¹) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
      _ = (β ^ δ)⁻¹ := Real.inv_rpow hβ_pos.le δ
  rw [le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hβ_pos δ)] at hbase
  have hreal : (K : ℝ) * β ^ δ ≤ 4⁻¹ :=
    (mul_le_mul_of_nonneg_left hbase (NNReal.coe_nonneg K)).trans <| by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_pos hβ_pos] at h
  exact h.trans_eq (by rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])

private lemma setLIntegral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable f) (hf_pos : ∀ᵐ y ∂μ, 0 < f y ∧ f y < ∞)
    {s : Set α} (hs : 0 < μ s) : 0 < ∫⁻ y in s, f y ∂μ := by
  rw [lintegral_pos_iff_support hf]
  have hae : (Function.support f : Set α) =ᵐ[μ.restrict s] univ := by
    filter_upwards [ae_restrict_of_ae hf_pos] with y hy
    simp [Function.mem_support, hy.1.ne']
  rw [measure_congr hae, Measure.restrict_apply_univ]
  exact hs

private lemma mem_dyadicCube_coord {ι : Type*} {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ TauCeti.dyadicCube k m) (i : ι) :
    (m i : ℝ) * (2 : ℝ) ^ k ≤ x i ∧ x i < ((m i : ℝ) + 1) * (2 : ℝ) ^ k := by
  rw [TauCeti.dyadicCube_eq_pi] at hx
  exact hx i (mem_univ i)

private lemma measure_dyadicCube_decay_of_subset_bound {ι : Type*} [Fintype ι]
    {u₀ : (ι → ℝ) → ℝ≥0∞} (hu₀_meas : Measurable u₀)
    (hu₀_pos : ∀ᵐ y ∂(volume : Measure (ι → ℝ)), 0 < u₀ y ∧ u₀ y < ∞)
    {K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) {Q₀ : Set (ι → ℝ)}
    (hfin : ∫⁻ y in Q₀, u₀ y ∂volume < ∞)
    (hsub : ∀ (k : ℤ) (m : ι → ℤ), TauCeti.dyadicCube k m ⊆ Q₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
        (volume.withDensity u₀) S ≤
          (K : ℝ≥0∞) * (volume S / volume (TauCeti.dyadicCube k m)) ^ δ *
            (volume.withDensity u₀) (TauCeti.dyadicCube k m))
    {k : ℤ} {m : ι → ℤ} (hQ : TauCeti.dyadicCube k m ⊆ Q₀)
    {S : Set (ι → ℝ)} (hSm : MeasurableSet S) (hSQ : S ⊆ TauCeti.dyadicCube k m)
    (hνS : (volume.withDensity u₀) S ≤ 2⁻¹ * (volume.withDensity u₀) (TauCeti.dyadicCube k m)) :
    volume S ≤ ENNReal.ofReal (1 - ((4 * ((K : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹) *
      volume (TauCeti.dyadicCube k m) := by
  let Q := TauCeti.dyadicCube k m
  let β : ℝ := ((4 * ((K : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹
  let θ : ℝ := 1 - β
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_lt : β < 1 := inv_lt_one_of_one_lt₀
    (by linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * (K + 1)) (1 / δ)])
  have hθ_pos : 0 < θ := sub_pos.mpr hβ_lt
  have hQm : MeasurableSet Q := TauCeti.measurableSet_dyadicCube k m
  have hQ_pos : 0 < volume Q := TauCeti.volume_dyadicCube_pos k m
  have hνQ_pos : 0 < (volume.withDensity u₀) Q := by
    rw [withDensity_apply _ hQm]
    exact setLIntegral_pos_of_ae_pos hu₀_meas hu₀_pos hQ_pos
  have hνQ_top : (volume.withDensity u₀) Q ≠ ∞ := by
    rw [withDensity_apply _ hQm]
    exact ((lintegral_mono_set hQ).trans_lt hfin).ne
  by_contra hlt
  push Not at hlt
  have hcompl_le : volume (Q \ S) ≤ ENNReal.ofReal β * volume Q := by
    have hsum : volume S + volume (Q \ S) = volume Q := measure_add_measure_sdiff volume hSQ hSm
    have h1 : ENNReal.ofReal θ + ENNReal.ofReal β = 1 := by
      rw [← ENNReal.ofReal_add hθ_pos.le hβ_pos.le]
      dsimp [θ]; rw [sub_add_cancel, ENNReal.ofReal_one]
    have hsum2 : ENNReal.ofReal θ * volume Q + ENNReal.ofReal β * volume Q = volume Q := by
      rw [← add_mul, h1, one_mul]
    by_contra hgt
    push Not at hgt
    have hlt_sum : volume Q < volume Q := calc
      volume Q = ENNReal.ofReal θ * volume Q + ENNReal.ofReal β * volume Q := hsum2.symm
      _ < volume S + volume (Q \ S) := ENNReal.add_lt_add hlt hgt
      _ = volume Q := hsum
    exact lt_irrefl _ hlt_sum
  have hdiv : volume (Q \ S) / volume Q ≤ ENNReal.ofReal β :=
    ENNReal.div_le_of_le_mul hcompl_le
  have hν_compl : (volume.withDensity u₀) (Q \ S) ≤ 4⁻¹ * (volume.withDensity u₀) Q := by
    calc (volume.withDensity u₀) (Q \ S)
      _ ≤ (K : ℝ≥0∞) * (volume (Q \ S) / volume Q) ^ δ * (volume.withDensity u₀) Q :=
          hsub k m hQ (hQm.diff hSm) sdiff_subset
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal β ^ δ * (volume.withDensity u₀) Q :=
          mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hdiv hδ.le) _) _
      _ ≤ 4⁻¹ * (volume.withDensity u₀) Q := mul_le_mul_left (mul_rpow_inv_threshold_le hδ) _
  have hν_sum : (volume.withDensity u₀) S + (volume.withDensity u₀) (Q \ S) =
      (volume.withDensity u₀) Q := measure_add_measure_sdiff (volume.withDensity u₀) hSQ hSm
  have hle : (volume.withDensity u₀) Q ≤ ((2 : ℝ≥0∞)⁻¹ + 4⁻¹) * (volume.withDensity u₀) Q := by
    calc (volume.withDensity u₀) Q
      _ = (volume.withDensity u₀) S + (volume.withDensity u₀) (Q \ S) := hν_sum.symm
      _ ≤ 2⁻¹ * (volume.withDensity u₀) Q + 4⁻¹ * (volume.withDensity u₀) Q :=
          add_le_add hνS hν_compl
      _ = ((2 : ℝ≥0∞)⁻¹ + 4⁻¹) * (volume.withDensity u₀) Q := (add_mul _ _ _).symm
  have h34 : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ < 1 := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_one]
    norm_num
  exact absurd ((ENNReal.mul_le_mul_iff_left hνQ_pos.ne' hνQ_top).mp
    (by simpa only [one_mul] using hle)) (not_le.mpr h34)

private lemma setLAverage_dyadicCube_rpow_neg_le_of_decay {ι : Type*} [Fintype ι]
    {u₀ : (ι → ℝ) → ℝ≥0∞} (hu₀_meas : Measurable u₀)
    (hu₀_pos : ∀ᵐ y ∂(volume : Measure (ι → ℝ)), 0 < u₀ y ∧ u₀ y < ∞)
    {q₀ : ℤ × (ι → ℤ)} {M θ : ℝ} (hM_gt : 1 < M) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hfin : ∫⁻ y in TauCeti.dyadicCube q₀.1 q₀.2, u₀ y ∂volume < ∞)
    (hsub_ae : ∀ j : ℕ,
      volume {y ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
          u₀ y < ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) *
            ⨍⁻ z in TauCeti.dyadicCube q₀.1 q₀.2, u₀ z ∂volume} ≤
        ENNReal.ofReal θ ^ (j + 1) * volume (TauCeti.dyadicCube q₀.1 q₀.2)) :
    let ε : ℝ := -(Real.logb M θ) / 2
    (⨍⁻ y in TauCeti.dyadicCube q₀.1 q₀.2, u₀ y ∂volume) *
        (⨍⁻ y in TauCeti.dyadicCube q₀.1 q₀.2, u₀ y ^ (-ε) ∂volume) ^ (1 / ε) ≤
      ENNReal.ofReal ((M ^ ε + 1 / (1 - θ ^ ((2 : ℝ)⁻¹))) ^ (1 / ε)) := by
  intro ε
  let Q₀ := TauCeti.dyadicCube q₀.1 q₀.2
  have hQ₀m : MeasurableSet Q₀ := TauCeti.measurableSet_dyadicCube q₀.1 q₀.2
  have hQ₀_pos : 0 < volume Q₀ := TauCeti.volume_dyadicCube_pos q₀.1 q₀.2
  have hQ₀_top : volume Q₀ ≠ ∞ := TauCeti.volume_dyadicCube_ne_top q₀.1 q₀.2
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt
  have hlog : Real.logb M θ < 0 := Real.logb_neg hM_gt hθ_pos hθ_lt
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let A₀ : ℝ≥0∞ := ⨍⁻ y in Q₀, u₀ y ∂volume
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    rw [setLAverage_eq, ENNReal.div_pos_iff]
    exact ⟨(setLIntegral_pos_of_ae_pos hu₀_meas hu₀_pos hQ₀_pos).ne', hQ₀_top⟩
  have hA₀_top : A₀ ≠ ∞ := by
    dsimp [A₀]; rw [setLAverage_eq]
    exact (ENNReal.div_lt_top hfin.ne hQ₀_pos.ne').ne
  let E : ℕ → Set (ι → ℝ) := fun j ↦ {y ∈ Q₀ | u₀ y < ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀}
  have hEm : ∀ j, MeasurableSet (E j) := fun j ↦
    hQ₀m.inter (measurableSet_lt hu₀_meas measurable_const)
  have hMε_eq : M ^ ε = θ ^ (-(2 : ℝ)⁻¹) := by
    have h1 : M ^ Real.logb M θ = θ := Real.rpow_logb hM_pos hM_gt.ne' hθ_pos
    calc M ^ ε = (M ^ Real.logb M θ) ^ (-(2 : ℝ)⁻¹) := by
          rw [← Real.rpow_mul hM_pos.le]; congr 1; dsimp [ε]; ring
      _ = θ ^ (-(2 : ℝ)⁻¹) := by rw [h1]
  have hpt : ∀ᵐ y ∂volume.restrict Q₀,
      (A₀ / u₀ y) ^ ε ≤
        ENNReal.ofReal (M ^ ε) +
          ∑' j : ℕ, (E j).indicator (fun _ ↦ ENNReal.ofReal (M ^ (ε * ((j : ℝ) + 2)))) y := by
    filter_upwards [ae_restrict_mem hQ₀m, ae_restrict_of_ae hu₀_pos] with y hyQ ⟨hy0, hyt⟩
    by_cases h0 : ENNReal.ofReal (M ^ (-((0 : ℝ) + 1))) * A₀ ≤ u₀ y
    · refine le_trans ?_ le_self_add
      have hdiv : A₀ / u₀ y ≤ ENNReal.ofReal M := by
        refine ENNReal.div_le_of_le_mul ?_
        calc A₀ = ENNReal.ofReal M * (ENNReal.ofReal (M ^ (-((0 : ℝ) + 1))) * A₀) := by
              rw [zero_add, Real.rpow_neg_one, ← mul_assoc,
                ← ENNReal.ofReal_mul hM_pos.le, mul_inv_cancel₀ hM_pos.ne',
                ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal M * u₀ y := mul_le_mul_right h0 _
      exact (ENNReal.rpow_le_rpow hdiv hε_pos.le).trans_eq
        (ENNReal.ofReal_rpow_of_pos hM_pos)
    · push Not at h0
      have hratio_pos : 0 < (A₀ / u₀ y).toReal :=
        ENNReal.toReal_pos (ENNReal.div_pos hA₀_pos.ne' hyt.ne).ne'
          (ENNReal.div_ne_top hA₀_top hy0.ne')
      have hratio_gt : M < (A₀ / u₀ y).toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hratio_pos,
          ENNReal.ofReal_toReal (ENNReal.div_ne_top hA₀_top hy0.ne'),
          ENNReal.lt_div_iff_mul_lt (.inl hy0.ne') (.inl hyt.ne)]
        calc ENNReal.ofReal M * u₀ y
          _ < ENNReal.ofReal M * (ENNReal.ofReal (M ^ (-((0 : ℝ) + 1))) * A₀) :=
              ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hM_pos).ne'
                ENNReal.ofReal_ne_top h0
          _ = A₀ := by
              rw [zero_add, Real.rpow_neg_one, ← mul_assoc,
                ← ENNReal.ofReal_mul hM_pos.le, mul_inv_cancel₀ hM_pos.ne',
                ENNReal.ofReal_one, one_mul]
      let k : ℕ := ⌈Real.logb M (A₀ / u₀ y).toReal⌉₊ - 2
      have hlog_gt1 : 1 < Real.logb M (A₀ / u₀ y).toReal := by
        rw [Real.lt_logb_iff_rpow_lt hM_gt hratio_pos, Real.rpow_one]; exact hratio_gt
      have hceil_ge2 : 2 ≤ ⌈Real.logb M (A₀ / u₀ y).toReal⌉₊ := by
        have h1 : 1 < ⌈Real.logb M (A₀ / u₀ y).toReal⌉₊ :=
          Nat.lt_ceil.mpr (by exact_mod_cast hlog_gt1)
        omega
      have hk2 : ((k : ℝ) + 2) = ⌈Real.logb M (A₀ / u₀ y).toReal⌉₊ := by
        exact_mod_cast Nat.sub_add_cancel hceil_ge2
      have hk1_lt : (k : ℝ) + 1 < Real.logb M (A₀ / u₀ y).toReal := by
        have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb M (A₀ / u₀ y).toReal)
        linarith
      have hle_k2 : Real.logb M (A₀ / u₀ y).toReal ≤ (k : ℝ) + 2 := by
        rw [hk2]; exact Nat.le_ceil _
      have hyEk : y ∈ E k := by
        refine ⟨hyQ, ?_⟩
        have hlt_pow : M ^ ((k : ℝ) + 1) < (A₀ / u₀ y).toReal :=
          (Real.lt_logb_iff_rpow_lt hM_gt hratio_pos).mp hk1_lt
        have hlt_enn : ENNReal.ofReal (M ^ ((k : ℝ) + 1)) < A₀ / u₀ y := by
          rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top hA₀_top hy0.ne')]
          exact (ENNReal.ofReal_lt_ofReal_iff hratio_pos).mpr hlt_pow
        rw [ENNReal.lt_div_iff_mul_lt (.inl hy0.ne') (.inl hyt.ne)] at hlt_enn
        calc u₀ y = ENNReal.ofReal (M ^ (-((k : ℝ) + 1))) *
              (ENNReal.ofReal (M ^ ((k : ℝ) + 1)) * u₀ y) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le _),
                ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one,
                one_mul]
          _ < ENNReal.ofReal (M ^ (-((k : ℝ) + 1))) * A₀ :=
              ENNReal.mul_lt_mul_right
                (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM_pos _)).ne'
                ENNReal.ofReal_ne_top hlt_enn
      have hle_pow : (A₀ / u₀ y) ^ ε ≤ ENNReal.ofReal (M ^ (ε * ((k : ℝ) + 2))) := by
        have hreal : (A₀ / u₀ y).toReal ≤ M ^ ((k : ℝ) + 2) :=
          (Real.logb_le_iff_le_rpow hM_gt hratio_pos).mp hle_k2
        have henn : A₀ / u₀ y ≤ ENNReal.ofReal (M ^ ((k : ℝ) + 2)) := by
          rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top hA₀_top hy0.ne')]
          exact ENNReal.ofReal_le_ofReal hreal
        calc (A₀ / u₀ y) ^ ε ≤ ENNReal.ofReal (M ^ ((k : ℝ) + 2)) ^ ε :=
              ENNReal.rpow_le_rpow henn hε_pos.le
          _ = ENNReal.ofReal ((M ^ ((k : ℝ) + 2)) ^ ε) :=
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hM_pos _)
          _ = ENNReal.ofReal (M ^ (ε * ((k : ℝ) + 2))) := by
              rw [← Real.rpow_mul hM_pos.le, mul_comm]
      refine le_trans ?_ le_add_self
      refine hle_pow.trans (le_trans ?_ (le_tsum
        (fun j : ℕ ↦ (E j).indicator (fun _ ↦ ENNReal.ofReal (M ^ (ε * ((j : ℝ) + 2)))) y) k))
      rw [indicator_of_mem hyEk]
  have hterm : ∀ j : ℕ, ENNReal.ofReal (M ^ (ε * ((j : ℝ) + 2))) * ENNReal.ofReal θ ^ (j + 1) =
      ENNReal.ofReal (θ ^ ((2 : ℝ)⁻¹)) ^ j := fun j ↦ by
    have hreal : M ^ (ε * ((j : ℝ) + 2)) * θ ^ (j + 1) = (θ ^ ((2 : ℝ)⁻¹)) ^ j := by
      calc M ^ (ε * ((j : ℝ) + 2)) * θ ^ (j + 1)
        _ = (M ^ ε) ^ ((j : ℝ) + 2) * θ ^ ((j : ℝ) + 1) := by
            rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast θ, Nat.cast_add, Nat.cast_one]
        _ = θ ^ (-(((j : ℝ) + 2) / 2)) * θ ^ ((j : ℝ) + 1) := by
            rw [hMε_eq, ← Real.rpow_mul hθ_pos.le]; congr 2; ring
        _ = θ ^ ((j : ℝ) / 2) := by
            rw [← Real.rpow_add hθ_pos]; congr 1; ring
        _ = (θ ^ ((2 : ℝ)⁻¹)) ^ j := by
            rw [← Real.rpow_natCast (θ ^ ((2 : ℝ)⁻¹)), ← Real.rpow_mul hθ_pos.le]
            congr 1; ring
    rw [← ENNReal.ofReal_pow hθ_pos.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le _),
      hreal, ENNReal.ofReal_pow (Real.rpow_nonneg hθ_pos.le _)]
  have hθ_half_lt : θ ^ ((2 : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one hθ_pos.le hθ_lt (by norm_num)
  have hgeom : ∑' j : ℕ, ENNReal.ofReal (θ ^ ((2 : ℝ)⁻¹)) ^ j =
      ENNReal.ofReal (1 / (1 - θ ^ ((2 : ℝ)⁻¹))) := by
    rw [ENNReal.tsum_geometric, one_div, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hθ_half_lt),
      ENNReal.ofReal_sub 1 (Real.rpow_nonneg hθ_pos.le _), ENNReal.ofReal_one]
  have hint_bound : ⨍⁻ y in Q₀, (A₀ / u₀ y) ^ ε ∂volume ≤
      ENNReal.ofReal (M ^ ε + 1 / (1 - θ ^ ((2 : ℝ)⁻¹))) := by
    have hli : ∫⁻ y in Q₀, (A₀ / u₀ y) ^ ε ∂volume ≤
        ENNReal.ofReal (M ^ ε + 1 / (1 - θ ^ ((2 : ℝ)⁻¹))) * volume Q₀ := by
      calc ∫⁻ y in Q₀, (A₀ / u₀ y) ^ ε ∂volume
        _ ≤ ∫⁻ y in Q₀, (ENNReal.ofReal (M ^ ε) +
              ∑' j : ℕ, (E j).indicator (fun _ ↦ ENNReal.ofReal (M ^ (ε * ((j : ℝ) + 2)))) y)
              ∂volume := lintegral_mono_ae hpt
        _ = ENNReal.ofReal (M ^ ε) * volume Q₀ +
              ∑' j : ℕ, ENNReal.ofReal (M ^ (ε * ((j : ℝ) + 2))) * volume (E j) := by
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_tsum fun j ↦ (measurable_const.indicator (hEm j)).aemeasurable]
            congr 1; refine tsum_congr fun j ↦ ?_
            have hEj_sub : E j ⊆ Q₀ := fun _ hy ↦ hy.1
            rw [lintegral_indicator (hEm j), Measure.restrict_restrict (hEm j),
              inter_eq_left.mpr hEj_sub, setLIntegral_const]
        _ ≤ ENNReal.ofReal (M ^ ε) * volume Q₀ +
              ∑' j : ℕ, ENNReal.ofReal (M ^ (ε * ((j : ℝ) + 2))) *
                (ENNReal.ofReal θ ^ (j + 1) * volume Q₀) := by
            gcongr with j; exact hsub_ae j
        _ = (ENNReal.ofReal (M ^ ε) +
              ∑' j : ℕ, ENNReal.ofReal (θ ^ ((2 : ℝ)⁻¹)) ^ j) * volume Q₀ := by
            simp_rw [← mul_assoc, hterm, ENNReal.tsum_mul_right, ← add_mul]
        _ = ENNReal.ofReal (M ^ ε + 1 / (1 - θ ^ ((2 : ℝ)⁻¹))) * volume Q₀ := by
            rw [hgeom, ENNReal.ofReal_add (Real.rpow_nonneg hM_pos.le _)
              (div_nonneg zero_le_one (sub_pos.mpr hθ_half_lt).le)]
    rw [setLAverage_eq]
    exact ENNReal.div_le_of_le_mul hli
  have hpull : A₀ * (⨍⁻ y in Q₀, u₀ y ^ (-ε) ∂volume) ^ (1 / ε) =
      (⨍⁻ y in Q₀, (A₀ / u₀ y) ^ ε ∂volume) ^ (1 / ε) := by
    have hdiv_eq : (fun y ↦ (A₀ / u₀ y) ^ ε) = fun y ↦ A₀ ^ ε * u₀ y ^ (-ε) := by
      ext y; rw [ENNReal.div_eq_inv_mul, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hε_pos.le,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    rw [hdiv_eq,
      TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg hε_pos.le hA₀_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hε_pos.ne', ENNReal.rpow_one]
  change A₀ * (⨍⁻ y in Q₀, u₀ y ^ (-ε) ∂volume) ^ (1 / ε) ≤ _
  rw [hpull]
  exact (ENNReal.rpow_le_rpow hint_bound (by positivity)).trans_eq
    (ENNReal.ofReal_rpow_of_pos (by
      have h1 : 0 < 1 - θ ^ ((2 : ℝ)⁻¹) := sub_pos.mpr hθ_half_lt
      positivity))

private lemma setLAverage_dyadicCube_rpow_neg_le_of_subset_bound {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → ℝ≥0∞} (hu_meas : AEMeasurable u volume)
    (hu_pos : ∀ᵐ y ∂(volume : Measure (ι → ℝ)), 0 < u y ∧ u y < ∞)
    {K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) {D : ℝ≥0} {q₀ : ℤ × (ι → ℤ)}
    (hfin : ∫⁻ y in TauCeti.dyadicCube q₀.1 q₀.2, u y ∂volume < ∞)
    (hdoub : ∀ (k : ℤ) (m m' : ι → ℤ), TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      TauCeti.dyadicCube (k + 1) m' ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
        ⨍⁻ y in TauCeti.dyadicCube (k + 1) m', u y ∂volume ≤
          (D : ℝ≥0∞) * ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂volume)
    (hsub : ∀ (k : ℤ) (m : ι → ℤ), TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
        (volume.withDensity u) S ≤
          (K : ℝ≥0∞) * (volume S / volume (TauCeti.dyadicCube k m)) ^ δ *
            (volume.withDensity u) (TauCeti.dyadicCube k m)) :
    let θ : ℝ := 1 - ((4 * ((K : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹
    let M : ℝ := 2 * ((D : ℝ) + 1)
    let ε : ℝ := -(Real.logb M θ) / 2
    (⨍⁻ y in TauCeti.dyadicCube q₀.1 q₀.2, u y ∂volume) *
        (⨍⁻ y in TauCeti.dyadicCube q₀.1 q₀.2, u y ^ (-ε) ∂volume) ^ (1 / ε) ≤
      ENNReal.ofReal ((M ^ ε + 1 / (1 - θ ^ ((2 : ℝ)⁻¹))) ^ (1 / ε)) := by
  intro θ M ε
  let u₀ : (ι → ℝ) → ℝ≥0∞ := hu_meas.mk u
  have hu₀_meas : Measurable u₀ := hu_meas.measurable_mk
  have hu_ae : u =ᵐ[volume] u₀ := hu_meas.ae_eq_mk
  have hwd_eq : volume.withDensity u = volume.withDensity u₀ := withDensity_congr_ae hu_ae
  let Q₀ := TauCeti.dyadicCube q₀.1 q₀.2
  have hQ₀m : MeasurableSet Q₀ := TauCeti.measurableSet_dyadicCube q₀.1 q₀.2
  have hQ₀_pos : 0 < volume Q₀ := TauCeti.volume_dyadicCube_pos q₀.1 q₀.2
  have hQ₀_top : volume Q₀ ≠ ∞ := TauCeti.volume_dyadicCube_ne_top q₀.1 q₀.2
  have hu₀_pos : ∀ᵐ y ∂(volume : Measure (ι → ℝ)), 0 < u₀ y ∧ u₀ y < ∞ := by
    filter_upwards [hu_pos, hu_ae] with y hy hyu; rwa [← hyu]
  have hfin₀ : ∫⁻ y in Q₀, u₀ y ∂volume < ∞ := by
    rwa [← lintegral_congr_ae (ae_restrict_of_ae hu_ae)]
  have hsub₀ : ∀ (k : ℤ) (m : ι → ℤ), TauCeti.dyadicCube k m ⊆ Q₀ →
      ∀ {S : Set (ι → ℝ)}, MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
        (volume.withDensity u₀) S ≤
          (K : ℝ≥0∞) * (volume S / volume (TauCeti.dyadicCube k m)) ^ δ *
            (volume.withDensity u₀) (TauCeti.dyadicCube k m) := by
    intro k m hQ S hSm hSQ; rw [← hwd_eq]; exact hsub k m hQ hSm hSQ
  let β : ℝ := ((4 * ((K : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_lt : β < 1 := inv_lt_one_of_one_lt₀
    (by linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * (K + 1)) (1 / δ)])
  have hθ_pos : 0 < θ := sub_pos.mpr hβ_lt
  have hθ_lt : θ < 1 := sub_lt_self 1 hβ_pos
  have hM_gt : 1 < M := by dsimp [M]; linarith [NNReal.coe_nonneg D]
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt
  let A₀ : ℝ≥0∞ := ⨍⁻ y in Q₀, u₀ y ∂volume
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    rw [setLAverage_eq, ENNReal.div_pos_iff]
    exact ⟨(setLIntegral_pos_of_ae_pos hu₀_meas hu₀_pos hQ₀_pos).ne', hQ₀_top⟩
  have hA₀_top : A₀ ≠ ∞ := by
    dsimp [A₀]; rw [setLAverage_eq]
    exact (ENNReal.div_lt_top hfin₀.ne hQ₀_pos.ne').ne
  let T_fam : ℕ → Set (ℤ × (ι → ℤ)) := fun j ↦
    {p | p.1 ≤ q₀.1 ∧ TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ ∧
      ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, u₀ y ∂volume ≤
        ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀}
  let U : ℕ → Set (ι → ℝ) := fun j ↦ ⋃ p ∈ T_fam j, TauCeti.dyadicCube p.1 p.2
  have hUm : ∀ j, MeasurableSet (U j) := fun j ↦
    MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦ TauCeti.measurableSet_dyadicCube p.1 p.2
  have hU_sub : ∀ j, U j ⊆ Q₀ := fun _ ↦ iUnion₂_subset fun _ hp ↦ hp.2.1
  have hU_anti : Antitone U := fun i j hij ↦ biUnion_subset_biUnion_left fun p ⟨hp1, hp2, hp3⟩ ↦
    ⟨hp1, hp2, hp3.trans <| mul_le_mul_left (ENNReal.ofReal_le_ofReal <|
      Real.rpow_le_rpow_of_exponent_le hM_gt.le (by
        have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
        linarith)) _⟩
  have hU_cube : ∀ (j : ℕ) (k : ℤ) (m : ι → ℤ), k ≤ q₀.1 → TauCeti.dyadicCube k m ⊆ Q₀ →
      2 * ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀ ≤
        ⨍⁻ y in TauCeti.dyadicCube k m, u₀ y ∂volume →
      (∀ p ∈ T_fam j, ¬ TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube p.1 p.2) →
      volume (U j ∩ TauCeti.dyadicCube k m) ≤
        ENNReal.ofReal θ * volume (TauCeti.dyadicCube k m) := by
    intro j k m _ hQ havg hnosup
    let Q := TauCeti.dyadicCube k m
    have hQm : MeasurableSet Q := TauCeti.measurableSet_dyadicCube k m
    have hQ_top : volume Q ≠ ∞ := TauCeti.volume_dyadicCube_ne_top k m
    let S_sub : Set (ℤ × (ι → ℤ)) := {p ∈ T_fam j | TauCeti.dyadicCube p.1 p.2 ⊆ Q}
    obtain ⟨S_max, hS_sub, hdisj, hcov⟩ :=
      TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := S_sub) (N := q₀.1)
        (fun p hp ↦ hp.1.1)
    have hUQ_eq : U j ∩ Q = ⋃ p ∈ S_max, TauCeti.dyadicCube p.1 p.2 := by
      refine Subset.antisymm ?_ (iUnion₂_subset fun p hp ↦
        subset_inter (subset_biUnion_of_mem (u := fun q ↦ TauCeti.dyadicCube q.1 q.2)
          (hS_sub hp).1) (hS_sub hp).2)
      rintro y ⟨hyU, hyQ⟩
      obtain ⟨p, hpT, hyp⟩ := mem_iUnion₂.mp hyU
      have hne : (TauCeti.dyadicCube p.1 p.2 ∩ Q).Nonempty := ⟨y, hyp, hyQ⟩
      rcases le_or_gt p.1 k with hpk | hkp
      · have hpQ : TauCeti.dyadicCube p.1 p.2 ⊆ Q :=
          (TauCeti.dyadicCube_subset_or_disjoint hpk p.2 m).resolve_right
            (not_disjoint_iff_nonempty_inter.2 hne)
        obtain ⟨p', hp', hpp'⟩ := hcov p ⟨hpT, hpQ⟩
        exact mem_biUnion hp' (hpp' hyp)
      · exact False.elim <| hnosup p hpT <|
          (TauCeti.dyadicCube_subset_or_disjoint hkp.le m p.2).resolve_right
            (not_disjoint_iff_nonempty_inter.2 (inter_comm _ _ ▸ hne))
    refine measure_dyadicCube_decay_of_subset_bound hu₀_meas hu₀_pos hδ hfin₀ hsub₀ hQ
      ((hUm j).inter hQm) inter_subset_right ?_
    rw [hUQ_eq, measure_biUnion (Set.to_countable S_max) hdisj
      (fun p _ ↦ TauCeti.measurableSet_dyadicCube p.1 p.2)]
    let s_j := ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀
    have hp_le : ∀ p : S_max, (volume.withDensity u₀) (TauCeti.dyadicCube p.val.1 p.val.2) ≤
        s_j * volume (TauCeti.dyadicCube p.val.1 p.val.2) := fun p ↦ by
      rw [withDensity_apply _ (TauCeti.measurableSet_dyadicCube _ _),
        ← measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _), mul_comm]
      exact mul_le_mul_left (hS_sub p.property).1.2.2 _
    have h2s_le : 2 * s_j ≤ ⨍⁻ y in Q, u₀ y ∂volume := by
      dsimp [s_j, Q]; rwa [← mul_assoc]
    calc ∑' p : S_max, (volume.withDensity u₀) (TauCeti.dyadicCube p.val.1 p.val.2)
      _ ≤ ∑' p : S_max, s_j * volume (TauCeti.dyadicCube p.val.1 p.val.2) := tsum_le_tsum hp_le
      _ = s_j * volume (U j ∩ Q) := by
          rw [ENNReal.tsum_mul_left, hUQ_eq, measure_biUnion (Set.to_countable S_max) hdisj
            (fun p _ ↦ TauCeti.measurableSet_dyadicCube p.1 p.2)]
      _ ≤ s_j * volume Q := mul_le_mul_right (measure_mono inter_subset_right) _
      _ = 2⁻¹ * (volume Q * (2 * s_j)) := by
          calc s_j * volume Q = (2⁻¹ * 2) * s_j * volume Q := by
                rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
            _ = 2⁻¹ * (volume Q * (2 * s_j)) := by ring
      _ ≤ 2⁻¹ * (volume Q * ⨍⁻ y in Q, u₀ y ∂volume) :=
          mul_le_mul_right (mul_le_mul_right h2s_le _) _
      _ = 2⁻¹ * (volume.withDensity u₀) Q := by
          rw [measure_mul_setLAverage _ hQ_top, withDensity_apply _ hQm]
  have h2M0 : 2 * ENNReal.ofReal (M ^ (-(((0 : ℕ) : ℝ) + 1))) * A₀ ≤ A₀ := by
    rw [Nat.cast_zero, zero_add, Real.rpow_neg_one]
    have h1 : 2 * M⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hM_pos]; dsimp [M]; linarith [NNReal.coe_nonneg D]
    have h2 : 2 * ENNReal.ofReal (M⁻¹) ≤ 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_one.mpr h1
    exact (mul_le_mul_left h2 A₀).trans_eq (one_mul A₀)
  have hnosup0 : ∀ p ∈ T_fam 0, ¬ Q₀ ⊆ TauCeti.dyadicCube p.1 p.2 := by
    intro p hp hsub0
    have heqQ : TauCeti.dyadicCube p.1 p.2 = Q₀ := Subset.antisymm hp.2.1 hsub0
    have hs_lt : ENNReal.ofReal (M ^ (-(((0 : ℕ) : ℝ) + 1))) * A₀ < A₀ := by
      have hlt1 : ENNReal.ofReal (M ^ (-(((0 : ℕ) : ℝ) + 1))) < 1 := by
        rw [ENNReal.ofReal_lt_one, Nat.cast_zero, zero_add, Real.rpow_neg_one]
        exact inv_lt_one_of_one_lt₀ hM_gt
      simpa using ENNReal.mul_lt_mul_left hA₀_pos.ne' hA₀_top hlt1
    have hp_bound : ⨍⁻ y in Q₀, u₀ y ∂volume ≤
        ENNReal.ofReal (M ^ (-(((0 : ℕ) : ℝ) + 1))) * A₀ := by
      simpa [heqQ] using hp.2.2
    exact (hs_lt.trans_le hp_bound).false
  have hU0 : volume (U 0) ≤ ENNReal.ofReal θ * volume Q₀ := by
    have h := hU_cube 0 q₀.1 q₀.2 le_rfl subset_rfl h2M0 hnosup0
    dsimp only [Q₀] at hU_sub ⊢
    rwa [inter_eq_left.mpr (hU_sub 0)] at h
  have hB : ∀ (j : ℕ) (k : ℤ) (m m' : ι → ℤ), k < q₀.1 → TauCeti.dyadicCube k m ⊆ Q₀ →
      TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
      ENNReal.ofReal θ * volume (TauCeti.dyadicCube k m) <
        volume (U (j + 1) ∩ TauCeti.dyadicCube k m) →
      TauCeti.dyadicCube (k + 1) m' ⊆ U j := by
    intro j k m m' hk hQ hQP hlt
    have hk1 : k + 1 ≤ q₀.1 := by omega
    have hPQ₀ : TauCeti.dyadicCube (k + 1) m' ⊆ Q₀ :=
      (TauCeti.dyadicCube_subset_or_disjoint hk1 m' q₀.2).resolve_right
        (not_disjoint_iff_nonempty_inter.2
          ((TauCeti.dyadicCube_nonempty k m).mono (subset_inter hQP hQ)))
    have hP_of_avg : ⨍⁻ y in TauCeti.dyadicCube k m, u₀ y ∂volume ≤
        2 * ENNReal.ofReal (M ^ (-(((j + 1 : ℕ) : ℝ) + 1))) * A₀ →
        TauCeti.dyadicCube (k + 1) m' ⊆ U j := fun havg_le ↦ by
      have hDM : (D : ℝ≥0∞) * (2 * ENNReal.ofReal (M ^ (-(((j + 1 : ℕ) : ℝ) + 1)))) ≤
          ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) := by
        have hreal : (D : ℝ) * (2 * M ^ (-(((j + 1 : ℕ) : ℝ) + 1))) ≤ M ^ (-((j : ℝ) + 1)) := by
          have h2D : 2 * (D : ℝ) ≤ M := by dsimp [M]; linarith
          calc (D : ℝ) * (2 * M ^ (-(((j + 1 : ℕ) : ℝ) + 1)))
            _ = (2 * (D : ℝ)) * (M⁻¹ * M ^ (-((j : ℝ) + 1))) := by
                rw [show -(((j + 1 : ℕ) : ℝ) + 1) = -1 + (-((j : ℝ) + 1)) by push_cast; ring,
                  Real.rpow_add hM_pos, Real.rpow_neg_one]; ring
            _ ≤ M * (M⁻¹ * M ^ (-((j : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right h2D (by positivity)
            _ = M ^ (-((j : ℝ) + 1)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
        have h := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg D), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h
        exact h
      refine subset_biUnion_of_mem (u := fun q ↦ TauCeti.dyadicCube q.1 q.2)
        (s := T_fam j) (x := (k + 1, m')) ⟨hk1, hPQ₀, ?_⟩
      calc ⨍⁻ y in TauCeti.dyadicCube (k + 1) m', u₀ y ∂volume
        _ = ⨍⁻ y in TauCeti.dyadicCube (k + 1) m', u y ∂volume :=
            (laverage_congr (ae_restrict_of_ae hu_ae)).symm
        _ ≤ (D : ℝ≥0∞) * ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂volume := hdoub k m m' hQ hPQ₀ hQP
        _ = (D : ℝ≥0∞) * ⨍⁻ y in TauCeti.dyadicCube k m, u₀ y ∂volume := by
            rw [laverage_congr (ae_restrict_of_ae hu_ae)]
        _ ≤ (D : ℝ≥0∞) * (2 * ENNReal.ofReal (M ^ (-(((j + 1 : ℕ) : ℝ) + 1))) * A₀) :=
            mul_le_mul_right havg_le _
        _ = ((D : ℝ≥0∞) * (2 * ENNReal.ofReal (M ^ (-(((j + 1 : ℕ) : ℝ) + 1))))) * A₀ := by ring
        _ ≤ ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀ := mul_le_mul_left hDM _
    by_cases hsup : ∃ p ∈ T_fam (j + 1), TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube p.1 p.2
    · obtain ⟨p, hpT, hQp⟩ := hsup
      rcases le_or_gt p.1 k with hpk | hkp
      · have hpQ : TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k m :=
          (TauCeti.dyadicCube_subset_or_disjoint hpk p.2 m).resolve_right
            (not_disjoint_iff_nonempty_inter.2
              ((TauCeti.dyadicCube_nonempty k m).mono (subset_inter hQp subset_rfl)))
        have heqQ : TauCeti.dyadicCube p.1 p.2 = TauCeti.dyadicCube k m := Subset.antisymm hpQ hQp
        have hp_bound : ⨍⁻ y in TauCeti.dyadicCube k m, u₀ y ∂volume ≤
            ENNReal.ofReal (M ^ (-(((j + 1 : ℕ) : ℝ) + 1))) * A₀ := by
          simpa [heqQ] using hpT.2.2
        exact hP_of_avg <| hp_bound.trans <| by
          rw [mul_assoc]; exact le_mul_of_one_le_left zero_le one_le_two
      · have hPp : TauCeti.dyadicCube (k + 1) m' ⊆ TauCeti.dyadicCube p.1 p.2 :=
          (TauCeti.dyadicCube_subset_or_disjoint (by omega : k + 1 ≤ p.1) m' p.2).resolve_right
            (not_disjoint_iff_nonempty_inter.2
              ((TauCeti.dyadicCube_nonempty k m).mono (subset_inter hQP hQp)))
        exact hPp.trans ((subset_biUnion_of_mem (u := fun q ↦ TauCeti.dyadicCube q.1 q.2) hpT).trans
          (hU_anti (Nat.le_succ j)))
    · push Not at hsup
      have havg_lt : ⨍⁻ y in TauCeti.dyadicCube k m, u₀ y ∂volume <
          2 * ENNReal.ofReal (M ^ (-(((j + 1 : ℕ) : ℝ) + 1))) * A₀ := by
        by_contra hge
        exact (hlt.trans_le (hU_cube (j + 1) k m hk.le hQ (not_lt.mp hge) hsup)).false
      exact hP_of_avg havg_lt.le
  have hdecay : ∀ j : ℕ, volume (U j) ≤ ENNReal.ofReal θ ^ (j + 1) * volume Q₀ :=
    TauCeti.volume_le_pow_mul_volume_dyadicCube (fun j ↦ (hUm j).nullMeasurableSet) hU_anti
      (ENNReal.ofReal_lt_one.mpr hθ_lt) (hU_sub 0) hU0 hB
  have hdiff := TauCeti.ae_tendsto_setLAverage_dyadicCube (g := Q₀.indicator u₀)
    (Integrable.locallyIntegrable ⟨(hu₀_meas.indicator hQ₀m).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, eNorm_eq_self, lintegral_indicator hQ₀m] using hfin₀⟩)
  have hsub_ae : ∀ j : ℕ,
      volume {y ∈ Q₀ | u₀ y < ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀} ≤
        ENNReal.ofReal θ ^ (j + 1) * volume Q₀ := fun j ↦ by
    refine le_trans (measure_mono_ae ?_) (hdecay j)
    filter_upwards [hdiff] with y hy ⟨hyQ, hyu⟩
    have hy_ind : Q₀.indicator u₀ y = u₀ y := indicator_of_mem hyQ u₀
    rw [hy_ind] at hy
    have hev : ∀ᶠ k in atBot,
        ⨍⁻ z in TauCeti.dyadicCube k (TauCeti.dyadicIndex k y), Q₀.indicator u₀ z ∂volume <
          ENNReal.ofReal (M ^ (-((j : ℝ) + 1))) * A₀ :=
      (tendsto_order.mp hy).2 _ hyu
    obtain ⟨k, hk_prop⟩ := eventually_atBot.mp (hev.and (eventually_le_atBot q₀.1))
    have hk_le := hk_prop k le_rfl
    have hQk_sub : TauCeti.dyadicCube k (TauCeti.dyadicIndex k y) ⊆ Q₀ :=
      (TauCeti.dyadicCube_subset_or_disjoint hk_le.2 (TauCeti.dyadicIndex k y) q₀.2).resolve_right
        (not_disjoint_iff_nonempty_inter.2 ⟨y, TauCeti.mem_dyadicCube_dyadicIndex k y, hyQ⟩)
    have havg_eq : ⨍⁻ z in TauCeti.dyadicCube k (TauCeti.dyadicIndex k y),
          Q₀.indicator u₀ z ∂volume =
        ⨍⁻ z in TauCeti.dyadicCube k (TauCeti.dyadicIndex k y), u₀ z ∂volume := by
      refine laverage_congr <| (ae_restrict_mem (TauCeti.measurableSet_dyadicCube _ _)).mono
        fun z hz ↦ indicator_of_mem (hQk_sub hz) u₀
    have hmem : (k, TauCeti.dyadicIndex k y) ∈ T_fam j :=
      ⟨hk_le.2, hQk_sub, (havg_eq ▸ hk_le.1).le⟩
    exact mem_biUnion hmem (TauCeti.mem_dyadicCube_dyadicIndex k y)
  have hcongr₁ : ⨍⁻ y in Q₀, u y ∂volume = ⨍⁻ y in Q₀, u₀ y ∂volume :=
    laverage_congr (ae_restrict_of_ae hu_ae)
  have hcongr₂ : ⨍⁻ y in Q₀, u y ^ (-ε) ∂volume = ⨍⁻ y in Q₀, u₀ y ^ (-ε) ∂volume :=
    laverage_congr ((ae_restrict_of_ae hu_ae).mono fun y hy ↦ by dsimp; rw [hy])
  change (⨍⁻ y in Q₀, u y ∂volume) * (⨍⁻ y in Q₀, u y ^ (-ε) ∂volume) ^ (1 / ε) ≤ _
  rw [hcongr₁, hcongr₂]
  exact setLAverage_dyadicCube_rpow_neg_le_of_decay hu₀_meas hu₀_pos hM_gt hθ_pos hθ_lt hfin₀
    hsub_ae

/-! ### 2. Ball Doubling from Subset Comparison and Converse Coifman–Fefferman -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma ball_withDensity_doubling_of_subset_bound {w : E → ℝ≥0∞}
    (hν_fin : ∀ (x : E) {r : ℝ}, 0 < r → (μ.withDensity w) (ball x r) < ∞)
    {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, MeasurableSet S → S ⊆ ball x r →
      (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
        (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ δ) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ (x : E) {r : ℝ}, 0 < r →
      (μ.withDensity w) (ball x (2 * r)) ≤ (D : ℝ≥0∞) * (μ.withDensity w) (ball x r) := by
  let η : ℝ := ((4 * ((C : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt : η < 1 := inv_lt_one_of_one_lt₀
    (by linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * (C + 1)) (1 / δ)])
  let d : ℕ := finrank ℝ E
  let α : ℝ := (1 - η) ^ (-(((d : ℝ) + 1)⁻¹))
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have h1η_lt1 : 1 - η < 1 := sub_lt_self 1 hη_pos
  have hα_gt1 : 1 < α := by
    dsimp [α]
    rw [Real.rpow_neg h1η_pos.le, one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos h1η_pos _,
      Real.rpow_lt_one h1η_pos.le h1η_lt1 (by positivity)⟩
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have hα_step : ∀ (x : E) {r : ℝ}, 0 < r →
      (μ.withDensity w) (ball x (α * r)) ≤ 2 * (μ.withDensity w) (ball x r) := by
    intro x r hr
    let B₁ := ball x r
    let B₂ := ball x (α * r)
    have hαr : 0 < α * r := mul_pos hα_pos hr
    have hB₁_sub : B₁ ⊆ B₂ := ball_subset_ball (by nlinarith)
    have hB₂_top : μ B₂ ≠ ∞ := measure_ball_lt_top.ne
    have hvol : μ B₂ = ENNReal.ofReal (α ^ d) * μ B₁ := by
      dsimp [B₁, B₂]
      rw [Measure.addHaar_ball_mul_of_pos μ x hα_pos r, Measure.addHaar_ball_center μ x]
    have hαd_le : α ^ d ≤ (1 - η)⁻¹ := by
      have h1 : α ^ (d + 1) = (1 - η)⁻¹ := by
        dsimp [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1η_pos.le, Nat.cast_add, Nat.cast_one,
          neg_mul, inv_mul_cancel₀ (by positivity), Real.rpow_neg_one]
      have h2 : α ^ d ≤ α ^ (d + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hα_pos.le d) hα_gt1.le
      exact h2.trans_eq h1
    have hμ_diff : μ (B₂ \ B₁) / μ B₂ ≤ ENNReal.ofReal η := by
      have h1_le : ENNReal.ofReal (1 - η) * μ B₂ ≤ μ B₁ := by
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul h1η_pos.le]
        have hprod : (1 - η) * α ^ d ≤ 1 :=
          (mul_le_mul_of_nonneg_left hαd_le h1η_pos.le).trans_eq (mul_inv_cancel₀ h1η_pos.ne')
        exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hprod) _).trans_eq (one_mul _)
      have hdiff_le : μ (B₂ \ B₁) ≤ ENNReal.ofReal η * μ B₂ := by
        have hsum : μ B₁ + μ (B₂ \ B₁) = μ B₂ :=
          measure_add_measure_sdiff μ hB₁_sub measurableSet_ball
        have hsplit : ENNReal.ofReal (1 - η) * μ B₂ + ENNReal.ofReal η * μ B₂ = μ B₂ := by
          rw [← add_mul, ← ENNReal.ofReal_add h1η_pos.le hη_pos.le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
        by_contra hgt
        push Not at hgt
        have hlt : μ B₂ < μ B₂ := calc
          μ B₂ = ENNReal.ofReal (1 - η) * μ B₂ + ENNReal.ofReal η * μ B₂ := hsplit.symm
          _ < μ B₁ + μ (B₂ \ B₁) := ENNReal.add_lt_add_of_le_of_lt
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₂_top) h1_le hgt
          _ = μ B₂ := hsum
        exact lt_irrefl _ hlt
      exact ENNReal.div_le_of_le_mul hdiff_le
    have hν_top : (μ.withDensity w) B₂ ≠ ∞ := (hν_fin x hαr).ne
    have hν_diff : (μ.withDensity w) (B₂ \ B₁) ≤ 4⁻¹ * (μ.withDensity w) B₂ := by
      have hsb := hsub x hαr (S := B₂ \ B₁)
        (measurableSet_ball.diff measurableSet_ball) sdiff_subset
      have hdiv_le : (μ.withDensity w) (B₂ \ B₁) / (μ.withDensity w) B₂ ≤ 4⁻¹ := by
        calc (μ.withDensity w) (B₂ \ B₁) / (μ.withDensity w) B₂
          _ ≤ (C : ℝ≥0∞) * (μ (B₂ \ B₁) / μ B₂) ^ δ := hsb
          _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal η ^ δ :=
              mul_le_mul_right (ENNReal.rpow_le_rpow hμ_diff hδ.le) _
          _ ≤ 4⁻¹ := mul_rpow_inv_threshold_le hδ
      by_cases h0 : (μ.withDensity w) B₂ = 0
      · have hle0 : (μ.withDensity w) (B₂ \ B₁) ≤ (μ.withDensity w) B₂ := measure_mono sdiff_subset
        rw [h0] at hle0 ⊢; simpa using hle0
      · exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inl hν_top)).mp hdiv_le
    have hν_sum : (μ.withDensity w) B₁ + (μ.withDensity w) (B₂ \ B₁) = (μ.withDensity w) B₂ :=
      measure_add_measure_sdiff (μ.withDensity w) hB₁_sub measurableSet_ball
    have h34_le : ENNReal.ofReal (3 / 4) * (μ.withDensity w) B₂ ≤ (μ.withDensity w) B₁ := by
      have h4_eq : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      have hsplit : ENNReal.ofReal (3 / 4) * (μ.withDensity w) B₂ + 4⁻¹ * (μ.withDensity w) B₂ =
          (μ.withDensity w) B₂ := by
        rw [← add_mul, h4_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      by_contra hlt
      push Not at hlt
      have hdiff_ne : (μ.withDensity w) (B₂ \ B₁) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hν_top)).ne
      have hlt2 : (μ.withDensity w) B₂ < (μ.withDensity w) B₂ := calc
        (μ.withDensity w) B₂ = (μ.withDensity w) B₁ + (μ.withDensity w) (B₂ \ B₁) := hν_sum.symm
        _ < ENNReal.ofReal (3 / 4) * (μ.withDensity w) B₂ + 4⁻¹ * (μ.withDensity w) B₂ :=
            ENNReal.add_lt_add_of_lt_of_le hdiff_ne hlt hν_diff
        _ = (μ.withDensity w) B₂ := hsplit
      exact lt_irrefl _ hlt2
    have h2_le_34 : (2⁻¹ : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 4) := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc (μ.withDensity w) B₂
      _ = 2 * ((2⁻¹ : ℝ≥0∞) * (μ.withDensity w) B₂) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (ENNReal.ofReal (3 / 4) * (μ.withDensity w) B₂) :=
          mul_le_mul_right (mul_le_mul_left h2_le_34 _) _
      _ ≤ 2 * (μ.withDensity w) B₁ := mul_le_mul_right h34_le _
  obtain ⟨n, hn⟩ := exists_lt_pow_real hα_gt1 2
  have hiter : ∀ k : ℕ, ∀ (x : E) {r : ℝ}, 0 < r →
      (μ.withDensity w) (ball x (α ^ k * r)) ≤ (2 : ℝ≥0∞) ^ k * (μ.withDensity w) (ball x r) := by
    intro k
    induction k with
    | zero => intro x r _; simp
    | succ k ih =>
      intro x r hr
      rw [pow_succ, mul_assoc, pow_succ, mul_comm ((2 : ℝ≥0∞) ^ k), mul_assoc]
      calc (μ.withDensity w) (ball x (α ^ k * (α * r)))
        _ ≤ (2 : ℝ≥0∞) ^ k * (μ.withDensity w) (ball x (α * r)) := ih x (mul_pos hα_pos hr)
        _ ≤ (2 : ℝ≥0∞) ^ k * (2 * (μ.withDensity w) (ball x r)) :=
            mul_le_mul_right (hα_step x hr) _
        _ = 2 * ((2 : ℝ≥0∞) ^ k * (μ.withDensity w) (ball x r)) := by ring
  refine ⟨(2 : ℝ≥0) ^ n, by positivity, fun x r hr ↦ ?_⟩
  have hsub2 : ball x (2 * r) ⊆ ball x (α ^ n * r) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hn.le hr.le)
  calc (μ.withDensity w) (ball x (2 * r))
    _ ≤ (μ.withDensity w) (ball x (α ^ n * r)) := measure_mono hsub2
    _ ≤ (2 : ℝ≥0∞) ^ n * (μ.withDensity w) (ball x r) := hiter n x hr
    _ = (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) * (μ.withDensity w) (ball x r) := by push_cast; rfl

private lemma exists_dyadicCenter_balls {d : ℕ} (k : ℤ) (m : Fin d → ℤ) :
    ∃ a : Fin d → ℝ,
      ball a ((2 : ℝ) ^ k / 2) ⊆ TauCeti.dyadicCube k m ∧
      TauCeti.dyadicCube k m ⊆ ball a ((2 : ℝ) ^ k) := by
  let a : Fin d → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
  refine ⟨a, TauCeti.ball_subset_dyadicCube k m, fun y hy ↦ ?_⟩
  rw [mem_ball, dist_pi_lt_iff (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  intro i
  have hi := mem_dyadicCube_coord hy i
  rw [Real.dist_eq, abs_lt]
  dsimp [a]
  constructor <;> linarith

/-- **Converse Coifman–Fefferman subset-comparison theorem**: if `w : E → ℝ≥0∞` is a.e.
measurable, a.e. positive and finite, locally integrable on balls (`(μ.withDensity w) (ball x r) <
∞`), and satisfies a uniform subset-comparison inequality
`(μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤ C * (μ S / μ (ball x r)) ^ δ` for some
`C : ℝ≥0` and `δ > 0`, then `w ∈ A_∞(μ)`. -/
theorem isMuckenhouptInfty_of_subset_bound {w : E → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    (hν_fin : ∀ (x : E) {r : ℝ}, 0 < r → (μ.withDensity w) (ball x r) < ∞)
    {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, MeasurableSet S → S ⊆ ball x r →
      (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
        (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ δ) :
    IsMuckenhouptInfty μ w := by
  let d : ℕ := finrank ℝ E
  by_cases hd0 : d = 0
  · have hsub_E : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hne : (μ (ball (0 : E) 1)) ≠ 0 := (measure_ball_pos μ (0 : E) one_pos).ne'
    have h0_pos : 0 < w 0 ∧ w 0 < ∞ := by
      by_contra hnot
      have heq_univ : {x : E | ¬ (0 < w x ∧ w x < ∞)} = univ :=
        eq_univ_of_forall fun x ↦ by rwa [hsub_E.elim x 0]
      have huniv : μ univ = 0 := heq_univ ▸ ae_iff.mp hw_pos
      exact hne (measure_mono_null (subset_univ _) huniv)
    rw [show w = fun _ ↦ w 0 from funext fun x ↦ congrArg w (hsub_E.elim x 0)]
    exact isMuckenhouptInfty_const μ h0_pos.1 h0_pos.2
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  obtain ⟨D₀, _, hdoub_ball⟩ := ball_withDensity_doubling_of_subset_bound hν_fin hδ hsub
  have hdoub_pow : ∀ m : ℕ, ∀ (x : E) {r : ℝ}, 0 < r →
      (μ.withDensity w) (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * (μ.withDensity w) (ball x r) := by
    intro m; induction m with
    | zero => intro x r _; simp
    | succ m ih =>
      intro x r hr
      rw [pow_succ, mul_assoc, pow_succ, mul_comm ((D₀ : ℝ≥0∞) ^ m), mul_assoc]
      exact (ih x (by positivity)).trans ((mul_le_mul_right (hdoub_ball x hr) _).trans_eq (by ring))
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have he_meas : Measurable e := e.continuous.measurable
  have hes_meas : Measurable e.symm := e.symm.continuous.measurable
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c_h : ℝ≥0 := Measure.addHaarScalarFactor (μ.map e) (volume : Measure (Fin d → ℝ))
  have hc_h_pos : 0 < c_h := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hc0 : (c_h : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_h_pos.ne'
  have hct : (c_h : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hmap_eq : μ.map e = (c_h : ℝ≥0∞) • (volume : Measure (Fin d → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul (μ.map e) (volume : Measure (Fin d → ℝ))
  let L₁ : ℝ := ‖(e : E →L[ℝ] (Fin d → ℝ))‖ + 1
  let L₂ : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ + 1
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; positivity
  have hL₂_pos : 0 < L₂ := by dsimp [L₂]; positivity
  have he_lip : ∀ x y : E, dist (e x) (e y) ≤ L₁ * dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm (e : E →L[ℝ] (Fin d → ℝ)) (x - y)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L₁]; linarith) (norm_nonneg _))
  have hes_lip : ∀ a b : Fin d → ℝ, dist (e.symm a) (e.symm b) ≤ L₂ * dist a b := fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm (e.symm : (Fin d → ℝ) →L[ℝ] E) (a - b)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L₂]; linarith) (norm_nonneg _))
  have hball_to_cube : ∀ (a : Fin d → ℝ) {ρ : ℝ}, 0 < ρ →
      ball (e.symm a) (ρ / L₁) ⊆ e.symm '' ball a ρ := fun a ρ _ x hx ↦
    ⟨e x, mem_ball.mpr <| by
      calc dist (e x) a = dist (e x) (e (e.symm a)) := by rw [e.apply_symm_apply]
        _ ≤ L₁ * dist x (e.symm a) := he_lip x (e.symm a)
        _ < L₁ * (ρ / L₁) := mul_lt_mul_of_pos_left (mem_ball.mp hx) hL₁_pos
        _ = ρ := mul_div_cancel₀ ρ hL₁_pos.ne', e.symm_apply_apply x⟩
  have hcube_to_ball : ∀ (a : Fin d → ℝ) {ρ : ℝ}, 0 < ρ →
      e.symm '' ball a ρ ⊆ ball (e.symm a) (L₂ * ρ) := fun a ρ _ x ⟨y, hy, hyx⟩ ↦ by
    rw [mem_ball, ← hyx]
    exact (hes_lip y a).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hy) hL₂_pos)
  have hcube_balls := fun (k : ℤ) (m : Fin d → ℤ) ↦ exists_dyadicCenter_balls k m
  have himage_symm_eq : ∀ S : Set (Fin d → ℝ), e.symm '' S = e ⁻¹' S := fun S ↦ by
    ext x; simp [e.symm_apply_eq]
  have himage_eq : ∀ T : Set E, e '' T = e.symm ⁻¹' T := fun T ↦ by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hmap_preimage : ∀ {S : Set (Fin d → ℝ)}, MeasurableSet S →
      μ (e.symm '' S) = (c_h : ℝ≥0∞) * volume S := fun {S} hSm ↦ by
    rw [himage_symm_eq S, ← Measure.map_apply he_meas hSm, hmap_eq, smul_apply, smul_eq_mul]
  let w₀ : E → ℝ≥0∞ := hw_meas.mk w
  have hw₀_meas : Measurable w₀ := hw_meas.measurable_mk
  have hw_ae : w =ᵐ[μ] w₀ := hw_meas.ae_eq_mk
  have hwd_w : μ.withDensity w = μ.withDensity w₀ := withDensity_congr_ae hw_ae
  let u : (Fin d → ℝ) → ℝ≥0∞ := w₀ ∘ e.symm
  have hu_meas : Measurable u := hw₀_meas.comp hes_meas
  have hnull_symm : QuasiMeasurePreserving e.symm (volume : Measure (Fin d → ℝ)) μ := by
    refine ⟨hes_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
    rw [Measure.map_apply hes_meas hs]
    have h1 : (μ.map e) (e.symm ⁻¹' s) = 0 := by
      rw [Measure.map_apply he_meas (hs.preimage hes_meas)]
      have heq : e ⁻¹' (e.symm ⁻¹' s) = s := by ext x; simp
      rwa [heq]
    rw [hmap_eq, smul_apply, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left hc0
  have hu_pos : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), 0 < u y ∧ u y < ∞ := by
    have hw₀_pos : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ∞ := by
      filter_upwards [hw_pos, hw_ae] with x hx hxeq; rwa [← hxeq]
    exact hnull_symm.ae hw₀_pos
  have hwd_transfer : ∀ {S : Set (Fin d → ℝ)}, MeasurableSet S →
      (μ.withDensity w) (e.symm '' S) = (c_h : ℝ≥0∞) * (volume.withDensity u) S := fun {S} hSm ↦ by
    rw [hwd_w, himage_symm_eq S, withDensity_apply _ (hSm.preimage he_meas),
      withDensity_apply _ hSm]
    have h1 : ∫⁻ y in S, u y ∂(μ.map e) = ∫⁻ x in e ⁻¹' S, w₀ x ∂μ := by
      rw [setLIntegral_map hSm hu_meas he_meas]
      congr 1; ext x; simp [u]
    rw [← h1, hmap_eq, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  obtain ⟨m_doub, hm_doub⟩ := exists_lt_pow_real one_lt_two (2 * L₁ * L₂)
  obtain ⟨m_par, hm_par⟩ := exists_lt_pow_real one_lt_two (8 * L₁ * L₂)
  let K_sub : ℝ≥0 := C * (Real.toNNReal ((2 * L₁ * L₂) ^ d)) ^ δ * D₀ ^ m_doub + 1
  let D_dyad : ℝ≥0 := D₀ ^ m_par + 1
  have hsub_dyad : ∀ (k : ℤ) (m : Fin d → ℤ) {S : Set (Fin d → ℝ)},
      MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
        (volume.withDensity u) S ≤
          (K_sub : ℝ≥0∞) * (volume S / volume (TauCeti.dyadicCube k m)) ^ δ *
            (volume.withDensity u) (TauCeti.dyadicCube k m) := by
    intro k m S hSm hSQ
    let Q := TauCeti.dyadicCube k m
    have hQm : MeasurableSet Q := TauCeti.measurableSet_dyadicCube k m
    obtain ⟨a, ha_in, ha_out⟩ := hcube_balls k m
    let ρ : ℝ := (2 : ℝ) ^ k
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    let r₁ : ℝ := ρ / (2 * L₁)
    let r₂ : ℝ := L₂ * ρ
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₂_pos : 0 < r₂ := by positivity
    have hB₁_sub_in : ball (e.symm a) r₁ ⊆ e.symm '' ball a (ρ / 2) := by
      have h := hball_to_cube a (half_pos hρ_pos)
      rwa [show (ρ / 2) / L₁ = r₁ by dsimp [r₁]; rw [div_div]] at h
    have hB₁_sub_Q : ball (e.symm a) r₁ ⊆ e.symm '' Q := hB₁_sub_in.trans (image_mono ha_in)
    have hQ_sub_B₂ : e.symm '' Q ⊆ ball (e.symm a) r₂ :=
      (image_mono ha_out).trans (hcube_to_ball a hρ_pos)
    have hS_sub_B₂ : e.symm '' S ⊆ ball (e.symm a) r₂ := (image_mono hSQ).trans hQ_sub_B₂
    have hSm' : MeasurableSet (e.symm '' S) := by
      rw [himage_symm_eq S]; exact hSm.preimage he_meas
    have hνB₂_le : (μ.withDensity w) (ball (e.symm a) r₂) ≤
        (D₀ : ℝ≥0∞) ^ m_doub * (μ.withDensity w) (e.symm '' Q) := by
      have hr₂_le : r₂ ≤ (2 : ℝ) ^ m_doub * r₁ := by
        dsimp [r₁, r₂]
        have : L₂ * ρ = (2 * L₁ * L₂) * (ρ / (2 * L₁)) := by field_simp [hL₁_pos.ne']
        rw [this]
        exact mul_le_mul_of_nonneg_right hm_doub.le (by positivity)
      calc (μ.withDensity w) (ball (e.symm a) r₂)
        _ ≤ (μ.withDensity w) (ball (e.symm a) ((2 : ℝ) ^ m_doub * r₁)) :=
            measure_mono (ball_subset_ball hr₂_le)
        _ ≤ (D₀ : ℝ≥0∞) ^ m_doub * (μ.withDensity w) (ball (e.symm a) r₁) :=
            hdoub_pow m_doub (e.symm a) hr₁_pos
        _ ≤ (D₀ : ℝ≥0∞) ^ m_doub * (μ.withDensity w) (e.symm '' Q) :=
            mul_le_mul_right (measure_mono hB₁_sub_Q) _
    have hμB₂_ratio : μ (e.symm '' Q) ≤
        ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * μ (ball (e.symm a) r₁) := by
      have hr₂_eq : r₂ = (2 * L₁ * L₂) * r₁ := by dsimp [r₁, r₂]; field_simp [hL₁_pos.ne']
      calc μ (e.symm '' Q) ≤ μ (ball (e.symm a) r₂) := measure_mono hQ_sub_B₂
        _ = ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * μ (ball (e.symm a) r₁) := by
            rw [hr₂_eq, Measure.addHaar_ball_mul_of_pos μ (e.symm a) (by positivity) r₁,
              Measure.addHaar_ball_center μ (e.symm a)]
    have hμ_ratio : μ (e.symm '' S) / μ (ball (e.symm a) r₂) ≤
        ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * (volume S / volume Q) := by
      have hB₁_le_B₂ : μ (ball (e.symm a) r₁) ≤ μ (ball (e.symm a) r₂) :=
        measure_mono (ball_subset_ball (by
          dsimp [r₁, r₂]
          have : L₂ * ρ = (2 * L₁ * L₂) * (ρ / (2 * L₁)) := by field_simp [hL₁_pos.ne']
          rw [this]
          have h2L : 1 ≤ 2 * L₁ * L₂ := by
            have hL1 : 1 ≤ L₁ := by dsimp [L₁]; linarith [norm_nonneg (e : E →L[ℝ] (Fin d → ℝ))]
            have hL2 : 1 ≤ L₂ := by
              dsimp [L₂]; linarith [norm_nonneg (e.symm : (Fin d → ℝ) →L[ℝ] E)]
            nlinarith
          exact le_mul_of_one_le_left (by positivity) h2L))
      have hQ_le_B₂' : μ (e.symm '' Q) ≤
          ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * μ (ball (e.symm a) r₂) :=
        hμB₂_ratio.trans (mul_le_mul_right hB₁_le_B₂ _)
      have hvol_eq : volume S / volume Q = μ (e.symm '' S) / μ (e.symm '' Q) := by
        rw [hmap_preimage hSm, hmap_preimage hQm, ENNReal.mul_div_mul_left _ _ hc0 hct]
      rw [hvol_eq, ← mul_div_assoc]
      refine ENNReal.div_le_of_le_mul ?_
      rw [ENNReal.mul_comm_div, ← mul_div_assoc,
        ENNReal.le_div_iff_mul_le (.inl (by
          rw [hmap_preimage hQm]
          exact (ENNReal.mul_pos hc0 (TauCeti.volume_dyadicCube_pos k m).ne').ne'))
          (.inl (by
            rw [hmap_preimage hQm]
            exact ENNReal.mul_ne_top hct (TauCeti.volume_dyadicCube_ne_top k m)))]
      calc μ (e.symm '' S) * μ (e.symm '' Q)
        _ ≤ μ (e.symm '' S) * (ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * μ (ball (e.symm a) r₂)) :=
            mul_le_mul_right hQ_le_B₂' _
        _ = ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * μ (e.symm '' S) * μ (ball (e.symm a) r₂) := by ring
    have hsb := hsub (e.symm a) hr₂_pos hSm' hS_sub_B₂
    have hνB₂_fin : (μ.withDensity w) (ball (e.symm a) r₂) ≠ ∞ := (hν_fin (e.symm a) hr₂_pos).ne
    have hνS_le : (μ.withDensity w) (e.symm '' S) ≤
        (C : ℝ≥0∞) * (μ (e.symm '' S) / μ (ball (e.symm a) r₂)) ^ δ *
          (μ.withDensity w) (ball (e.symm a) r₂) := by
      by_cases h0 : (μ.withDensity w) (ball (e.symm a) r₂) = 0
      · have hle0 : (μ.withDensity w) (e.symm '' S) ≤ (μ.withDensity w) (ball (e.symm a) r₂) :=
          measure_mono hS_sub_B₂
        rw [h0] at hle0 ⊢; simpa using hle0
      · exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inl hνB₂_fin)).mp hsb
    have hK_bound : (C : ℝ≥0∞) * ENNReal.ofReal ((2 * L₁ * L₂) ^ d) ^ δ * (D₀ : ℝ≥0∞) ^ m_doub ≤
        (K_sub : ℝ≥0∞) := by
      rw [← ENNReal.ofNNReal_toNNReal (x := (2 * L₁ * L₂) ^ d),
        ← ENNReal.coe_rpow_of_nonneg _ hδ.le, ← ENNReal.coe_mul, ← ENNReal.coe_pow,
        ← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.mpr le_self_add
    have hmain : (c_h : ℝ≥0∞) * (volume.withDensity u) S ≤
        (c_h : ℝ≥0∞) * ((K_sub : ℝ≥0∞) * (volume S / volume Q) ^ δ *
          (volume.withDensity u) Q) := by
      rw [← hwd_transfer hSm]
      calc (μ.withDensity w) (e.symm '' S)
        _ ≤ (C : ℝ≥0∞) * (μ (e.symm '' S) / μ (ball (e.symm a) r₂)) ^ δ *
              (μ.withDensity w) (ball (e.symm a) r₂) := hνS_le
        _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal ((2 * L₁ * L₂) ^ d) * (volume S / volume Q)) ^ δ *
              ((D₀ : ℝ≥0∞) ^ m_doub * (μ.withDensity w) (e.symm '' Q)) := by
            gcongr
        _ = ((C : ℝ≥0∞) * ENNReal.ofReal ((2 * L₁ * L₂) ^ d) ^ δ * (D₀ : ℝ≥0∞) ^ m_doub) *
              (volume S / volume Q) ^ δ * (μ.withDensity w) (e.symm '' Q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hδ.le]; ring
        _ ≤ (K_sub : ℝ≥0∞) * (volume S / volume Q) ^ δ * (μ.withDensity w) (e.symm '' Q) :=
            mul_le_mul_left (mul_le_mul_left hK_bound _) _
        _ = (c_h : ℝ≥0∞) * ((K_sub : ℝ≥0∞) * (volume S / volume Q) ^ δ *
              (volume.withDensity u) Q) := by
            rw [hwd_transfer hQm]; ring
    exact (ENNReal.mul_le_mul_iff_right hc0 hct).mp hmain
  have hdoub_dyad : ∀ (k : ℤ) (m m' : Fin d → ℤ),
      TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
        ⨍⁻ y in TauCeti.dyadicCube (k + 1) m', u y ∂volume ≤
          (D_dyad : ℝ≥0∞) * ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂volume := by
    intro k m m' hQP
    let Q := TauCeti.dyadicCube k m
    let P := TauCeti.dyadicCube (k + 1) m'
    have hQm : MeasurableSet Q := TauCeti.measurableSet_dyadicCube k m
    have hPm : MeasurableSet P := TauCeti.measurableSet_dyadicCube (k + 1) m'
    obtain ⟨a, ha_in, _⟩ := hcube_balls k m
    obtain ⟨b, _, hb_out⟩ := hcube_balls (k + 1) m'
    let ρ : ℝ := (2 : ℝ) ^ k
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have ha_mem_P : a ∈ P := hQP (ha_in (mem_ball_self (half_pos hρ_pos)))
    have hba : dist a b < 2 * ρ := by
      have h := mem_ball.mp (hb_out ha_mem_P)
      rwa [zpow_add_one₀ two_ne_zero, mul_comm _ (2 : ℝ)] at h
    have hP_sub_a : P ⊆ ball a (4 * ρ) := fun y hy ↦ by
      have hyb : dist y b < 2 * ρ := by
        have h := mem_ball.mp (hb_out hy)
        rwa [zpow_add_one₀ two_ne_zero, mul_comm _ (2 : ℝ)] at h
      rw [mem_ball]
      calc dist y a ≤ dist y b + dist b a := dist_triangle y b a
        _ = dist y b + dist a b := by rw [dist_comm b a]
        _ < 2 * ρ + 2 * ρ := add_lt_add hyb hba
        _ = 4 * ρ := by ring
    let r₁ : ℝ := ρ / (2 * L₁)
    let r₂ : ℝ := 4 * L₂ * ρ
    have hr₁_pos : 0 < r₁ := by positivity
    have hB₁_sub_in : ball (e.symm a) r₁ ⊆ e.symm '' ball a (ρ / 2) := by
      have h := hball_to_cube a (half_pos hρ_pos)
      rwa [show (ρ / 2) / L₁ = r₁ by dsimp [r₁]; rw [div_div]] at h
    have hB₁_sub_Q : ball (e.symm a) r₁ ⊆ e.symm '' Q := hB₁_sub_in.trans (image_mono ha_in)
    have hP_sub_out : e.symm '' ball a (4 * ρ) ⊆ ball (e.symm a) r₂ := by
      have h := hcube_to_ball a (by positivity : 0 < 4 * ρ)
      rwa [show L₂ * (4 * ρ) = r₂ by dsimp [r₂]; ring] at h
    have hP_sub_B₂ : e.symm '' P ⊆ ball (e.symm a) r₂ := (image_mono hP_sub_a).trans hP_sub_out
    have hνP_u : (volume.withDensity u) P ≤ (D₀ : ℝ≥0∞) ^ m_par * (volume.withDensity u) Q := by
      have hr₂_le : r₂ ≤ (2 : ℝ) ^ m_par * r₁ := by
        dsimp [r₁, r₂]
        have : 4 * L₂ * ρ = (8 * L₁ * L₂) * (ρ / (2 * L₁)) := by
          field_simp [hL₁_pos.ne']; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hm_par.le (by positivity)
      have hνP_le : (c_h : ℝ≥0∞) * (volume.withDensity u) P ≤
          (c_h : ℝ≥0∞) * ((D₀ : ℝ≥0∞) ^ m_par * (volume.withDensity u) Q) := by
        rw [← hwd_transfer hPm]
        calc (μ.withDensity w) (e.symm '' P)
          _ ≤ (μ.withDensity w) (ball (e.symm a) r₂) := measure_mono hP_sub_B₂
          _ ≤ (μ.withDensity w) (ball (e.symm a) ((2 : ℝ) ^ m_par * r₁)) :=
              measure_mono (ball_subset_ball hr₂_le)
          _ ≤ (D₀ : ℝ≥0∞) ^ m_par * (μ.withDensity w) (ball (e.symm a) r₁) :=
              hdoub_pow m_par (e.symm a) hr₁_pos
          _ ≤ (D₀ : ℝ≥0∞) ^ m_par * (μ.withDensity w) (e.symm '' Q) :=
              mul_le_mul_right (measure_mono hB₁_sub_Q) _
          _ = (c_h : ℝ≥0∞) * ((D₀ : ℝ≥0∞) ^ m_par * (volume.withDensity u) Q) := by
              rw [hwd_transfer hQm]; ring
      exact (ENNReal.mul_le_mul_iff_right hc0 hct).mp hνP_le
    rw [setLAverage_eq, setLAverage_eq, ← withDensity_apply _ hPm, ← withDensity_apply _ hQm]
    have hvol_le : volume Q ≤ volume P := measure_mono hQP
    calc (volume.withDensity u) P / volume P
      _ ≤ ((D₀ : ℝ≥0∞) ^ m_par * (volume.withDensity u) Q) / volume Q :=
          ENNReal.div_le_div hνP_u hvol_le
      _ = (D₀ : ℝ≥0∞) ^ m_par * ((volume.withDensity u) Q / volume Q) :=
          mul_div_assoc _ _ _
      _ ≤ (D_dyad : ℝ≥0∞) * ((volume.withDensity u) Q / volume Q) := by
          gcongr; rw [← ENNReal.coe_pow]; exact ENNReal.coe_le_coe.mpr le_self_add
  let θ : ℝ := 1 - ((4 * ((K_sub : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹
  let M : ℝ := 2 * ((D_dyad : ℝ) + 1)
  let ε : ℝ := -(Real.logb M θ) / 2
  have hβ_pos : 0 < ((4 * ((K_sub : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹ := by positivity
  have hβ_lt : ((4 * ((K_sub : ℝ) + 1)) ^ (1 / δ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (by linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * (K_sub + 1)) (1 / δ)])
  have hθ_pos : 0 < θ := sub_pos.mpr hβ_lt
  have hθ_lt : θ < 1 := sub_lt_self 1 hβ_pos
  have hM_gt : 1 < M := by dsimp [M]; linarith [NNReal.coe_nonneg D_dyad]
  have hlog : Real.logb M θ < 0 := Real.logb_neg hM_gt hθ_pos hθ_lt
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let p : ℝ := 1 + 1 / ε
  have hp : 1 < p := by dsimp [p]; linarith [div_pos one_pos hε_pos]
  have hp1 : p - 1 = 1 / ε := by dsimp [p]; ring
  have hinv_p1 : 1 / (p - 1) = ε := by rw [hp1, one_div_one_div]
  let C_dyad : ℝ≥0∞ := ENNReal.ofReal ((M ^ ε + 1 / (1 - θ ^ ((2 : ℝ)⁻¹))) ^ (1 / ε))
  have hC_dyad_top : C_dyad ≠ ∞ := ENNReal.ofReal_ne_top
  have hdyad_Ap : ∀ (k : ℤ) (m : Fin d → ℤ),
      (⨍⁻ y in TauCeti.dyadicCube k m, u y ∂volume) *
          (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) ≤ C_dyad := by
    intro k m
    have hfinQ : ∫⁻ y in TauCeti.dyadicCube k m, u y ∂volume < ∞ := by
      obtain ⟨a, _, ha_out⟩ := hcube_balls k m
      have hQm := TauCeti.measurableSet_dyadicCube k m
      rw [← withDensity_apply _ hQm]
      have hle : (c_h : ℝ≥0∞) * (volume.withDensity u) (TauCeti.dyadicCube k m) < ∞ := by
        rw [← hwd_transfer hQm]
        exact (measure_mono ((image_mono ha_out).trans
          (hcube_to_ball a (by positivity)))).trans_lt (hν_fin (e.symm a) (by positivity))
      exact lt_top_iff_ne_top.mpr fun htop ↦
        hle.ne (by rw [htop, ENNReal.mul_top hc0])
    exact setLAverage_dyadicCube_rpow_neg_le_of_subset_bound hu_meas.aemeasurable hu_pos hδ
      (q₀ := (k, m)) hfinQ (fun k' m₁ m₂ _ _ hsub' ↦ hdoub_dyad k' m₁ m₂ hsub')
      (fun k' m' _ _ hSm hSQ ↦ hsub_dyad k' m' hSm hSQ)
  obtain ⟨m_cov, hm_cov⟩ := exists_lt_pow_real one_lt_two (4 * L₁ * L₂ + 2)
  refine isMuckenhouptInfty_iff.mpr ⟨p, hp, isMuckenhouptWeight_iff.mpr ⟨hw_meas, hw_pos, ?_⟩⟩
  let K_Ap : ℝ≥0∞ := (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 + 1 / ε) *
    ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 + 1 / ε) * C_dyad
  refine lt_of_le_of_lt ((muckenhouptConst_le_iff (K := K_Ap)).mpr fun x r hr ↦ ?_) ?_
  · let k : ℤ := ⌊Real.logb 2 (L₁ * r)⌋ + 1
    have h2k_gt : L₁ * r < (2 : ℝ) ^ k := by
      have hk_gt : Real.logb 2 (L₁ * r) < k := by
        dsimp [k]; push_cast; exact Int.lt_floor_add_one _
      have h1 : (2 : ℝ) ^ Real.logb 2 (L₁ * r) < (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hk_gt
      rwa [Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_intCast] at h1
    have h2k_le : (2 : ℝ) ^ k ≤ 2 * L₁ * r := by
      have hk_le : (k : ℝ) ≤ Real.logb 2 (L₁ * r) + 1 := by
        dsimp [k]; push_cast; linarith [Int.floor_le (Real.logb 2 (L₁ * r))]
      have h1 : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (L₁ * r) + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
      rw [Real.rpow_intCast, Real.rpow_add two_pos,
        Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_one] at h1
      linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let m₀ : Fin d → ℤ := TauCeti.dyadicIndex k (e x)
    let I : Finset (Fin d → ℤ) := Fintype.piFinset fun i ↦ ({m₀ i - 1, m₀ i, m₀ i + 1} : Finset ℤ)
    have hI_card : (I.card : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ d) := by
      have hc : I.card ≤ 3 ^ d := by
        calc I.card = ∏ i : Fin d, ({m₀ i - 1, m₀ i, m₀ i + 1} : Finset ℤ).card :=
              Fintype.card_piFinset _
          _ ≤ ∏ _i : Fin d, 3 := Finset.prod_le_prod fun i _ ↦
              (Finset.card_insert_le _ _).trans <|
                Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
          _ = 3 ^ d := by simp
      calc (I.card : ℝ≥0∞) ≤ ((3 ^ d : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hc
        _ = ENNReal.ofReal ((3 : ℝ) ^ d) := by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; push_cast; rfl
    have hB_cov : e '' ball x r ⊆ ⋃ m ∈ I, TauCeti.dyadicCube k m := by
      rintro y ⟨z, hz, rfl⟩
      let mz : Fin d → ℤ := TauCeti.dyadicIndex k (e z)
      refine mem_biUnion (x := mz) ?_ (TauCeti.mem_dyadicCube_dyadicIndex k (e z))
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hdist_i : |e z i - e x i| < (2 : ℝ) ^ k := by
        have hdz : dist (e z) (e x) < (2 : ℝ) ^ k :=
          (he_lip z x).trans_lt ((mul_lt_mul_of_pos_left (mem_ball.mp hz) hL₁_pos).trans h2k_gt)
        have := (dist_pi_lt_iff h2k_pos).mp hdz i
        rwa [Real.dist_eq] at this
      have hmz := mem_dyadicCube_coord (TauCeti.mem_dyadicCube_dyadicIndex k (e z)) i
      have hm0 := mem_dyadicCube_coord (TauCeti.mem_dyadicCube_dyadicIndex k (e x)) i
      have hlt_hi : (mz i : ℝ) < (m₀ i : ℝ) + 2 := by
        have h1 : (mz i : ℝ) * (2 : ℝ) ^ k < ((m₀ i : ℝ) + 2) * (2 : ℝ) ^ k := by
          linarith [(abs_lt.mp hdist_i).2]
        exact lt_of_mul_lt_mul_right h1 h2k_pos.le
      have hgt_lo : (m₀ i : ℝ) - 2 < (mz i : ℝ) := by
        have h1 : ((m₀ i : ℝ) - 2) * (2 : ℝ) ^ k < (mz i : ℝ) * (2 : ℝ) ^ k := by
          linarith [(abs_lt.mp hdist_i).1]
        exact lt_of_mul_lt_mul_right h1 h2k_pos.le
      have hhi : mz i ≤ m₀ i + 1 := by
        have : mz i < m₀ i + 2 := by exact_mod_cast hlt_hi
        omega
      have hlo : m₀ i - 1 ≤ mz i := by
        have : m₀ i - 2 < mz i := by exact_mod_cast hgt_lo
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have heBm : MeasurableSet (e '' ball x r) := by
      rw [himage_eq]; exact measurableSet_ball.preimage hes_meas
    have hvol_eB : volume (e '' ball x r) = μ (ball x r) / (c_h : ℝ≥0∞) := by
      have hmap := hmap_preimage heBm
      have himg : e.symm '' (e '' ball x r) = ball x r := by
        rw [← Set.image_comp]; simp [Set.image_id']
      rw [himg] at hmap
      rw [hmap, mul_comm, ENNReal.mul_div_cancel_right hc0 hct]
    have hvol_ball_ge : ∀ m : Fin d → ℤ,
        volume (TauCeti.dyadicCube k m) ≤
          ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * (μ (ball x r) / (c_h : ℝ≥0∞)) := fun m ↦ by
      have hvol_Q : volume (TauCeti.dyadicCube k m) = ENNReal.ofReal ((2 : ℝ) ^ k) ^ d := by
        rw [TauCeti.volume_dyadicCube, Fintype.card_fin, ENNReal.ofReal_pow h2k_pos.le]
      have hball_e : ball (e x) (r / L₂) ⊆ e '' ball x r := fun y hy ↦ by
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [mem_ball] at hy ⊢
        calc dist (e.symm y) x = dist (e.symm y) (e.symm (e x)) := by rw [e.symm_apply_apply]
          _ ≤ L₂ * dist y (e x) := hes_lip y (e x)
          _ < L₂ * (r / L₂) := mul_lt_mul_of_pos_left hy hL₂_pos
          _ = r := mul_div_cancel₀ r hL₂_pos.ne'
      have hvol_ball_e : volume (ball (e x) (r / L₂)) = ENNReal.ofReal (2 * (r / L₂)) ^ d := by
        rw [Real.volume_pi_ball _ (div_pos hr hL₂_pos), Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]
      have hratio_r : (2 : ℝ) ^ k ≤ (4 * L₁ * L₂) * (2 * (r / L₂)) := by
        have : (4 * L₁ * L₂) * (2 * (r / L₂)) = 8 * L₁ * r := by field_simp [hL₂_pos.ne']; ring
        linarith
      calc volume (TauCeti.dyadicCube k m)
        _ = ENNReal.ofReal ((2 : ℝ) ^ k) ^ d := hvol_Q
        _ ≤ ENNReal.ofReal ((4 * L₁ * L₂) * (2 * (r / L₂))) ^ d :=
            pow_le_pow_left (ENNReal.ofReal_le_ofReal hratio_r) d
        _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * ENNReal.ofReal (2 * (r / L₂)) ^ d := by
            rw [ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * volume (ball (e x) (r / L₂)) := by
            rw [hvol_ball_e]
        _ ≤ ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * volume (e '' ball x r) :=
            mul_le_mul_right (measure_mono hball_e) _
        _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * (μ (ball x r) / (c_h : ℝ≥0∞)) := by
            rw [hvol_eB]
    have hneg_sum : ⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ ≤
        ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
          ∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume := by
      rw [hinv_p1]
      have hcongr_w : ∫⁻ y in ball x r, w y ^ (-ε) ∂μ = ∫⁻ y in ball x r, w₀ y ^ (-ε) ∂μ :=
        lintegral_congr_ae ((ae_restrict_of_ae hw_ae).mono fun y hy ↦ by dsimp; rw [hy])
      have hpush : ∫⁻ y in ball x r, w₀ y ^ (-ε) ∂μ =
          (c_h : ℝ≥0∞) * ∫⁻ z in e '' ball x r, u z ^ (-ε) ∂volume := by
        have h1 : ∫⁻ z in e '' ball x r, u z ^ (-ε) ∂(μ.map e) =
            ∫⁻ y in ball x r, w₀ y ^ (-ε) ∂μ := by
          rw [setLIntegral_map heBm (hu_meas.pow_const (-ε)) he_meas]
          have hpre2 : e ⁻¹' (e '' ball x r) = ball x r := e.injective.preimage_image _
          rw [hpre2]; congr 1; ext y; simp [u]
        rw [← h1, hmap_eq, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      have hli_le : ∫⁻ z in e '' ball x r, u z ^ (-ε) ∂volume ≤
          ∑ m ∈ I, ∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume := by
        calc ∫⁻ z in e '' ball x r, u z ^ (-ε) ∂volume
          _ ≤ ∫⁻ z in ⋃ m ∈ I, TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume :=
              lintegral_mono_set hB_cov
          _ = ∑ m ∈ I, ∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume :=
              lintegral_biUnion_finset
                (fun m₁ _ m₂ _ hne ↦ TauCeti.disjoint_dyadicCube.mpr hne)
                (fun m _ ↦ TauCeti.measurableSet_dyadicCube k m) _
      rw [setLAverage_eq, hcongr_w, hpush]
      have hdiv_eq : ((c_h : ℝ≥0∞) * ∫⁻ z in e '' ball x r, u z ^ (-ε) ∂volume) / μ (ball x r) =
          (∫⁻ z in e '' ball x r, u z ^ (-ε) ∂volume) / (μ (ball x r) / (c_h : ℝ≥0∞)) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.inv_div (.inl hct) (.inl hc0), ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm]
      rw [hdiv_eq]
      calc (∫⁻ z in e '' ball x r, u z ^ (-ε) ∂volume) / (μ (ball x r) / (c_h : ℝ≥0∞))
        _ ≤ (∑ m ∈ I, ∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume) /
              (μ (ball x r) / (c_h : ℝ≥0∞)) := ENNReal.div_le_div_right hli_le _
        _ = ∑ m ∈ I, (∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume) /
              (μ (ball x r) / (c_h : ℝ≥0∞)) := ENNReal.sum_div _
        _ ≤ ∑ m ∈ I, ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ⨍⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [setLAverage_eq, ← mul_div_assoc]
            have hvol_le' := hvol_ball_ge m
            rw [ENNReal.div_le_iff_le_mul (.inl (by
              exact (ENNReal.div_pos (measure_ball_pos μ x hr).ne' hct).ne'))
              (.inl (ENNReal.div_ne_top measure_ball_lt_top.ne hc0))]
            rw [ENNReal.mul_comm_div, ← mul_div_assoc,
              ENNReal.le_div_iff_mul_le (.inl (TauCeti.volume_dyadicCube_pos k m).ne')
                (.inl (TauCeti.volume_dyadicCube_ne_top k m))]
            calc (∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume) *
                  volume (TauCeti.dyadicCube k m)
              _ ≤ (∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume) *
                    (ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * (μ (ball x r) / (c_h : ℝ≥0∞))) :=
                  mul_le_mul_right hvol_le' _
              _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
                    (∫⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume) *
                    (μ (ball x r) / (c_h : ℝ≥0∞)) := by ring
        _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ∑ m ∈ I, ⨍⁻ z in TauCeti.dyadicCube k m, u z ^ (-ε) ∂volume := by
            rw [Finset.mul_sum]
    have havg_ball_le_cube : ∀ m ∈ I,
        ⨍⁻ y in ball x r, w y ∂μ ≤
          (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
            ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂volume := by
      intro m hm
      have hQm := TauCeti.measurableSet_dyadicCube k m
      obtain ⟨a, ha_in, _⟩ := hcube_balls k m
      have ha_mem : a ∈ TauCeti.dyadicCube k m := ha_in (mem_ball_self (half_pos h2k_pos))
      have ha_ex : dist a (e x) < 2 * (2 : ℝ) ^ k := by
        rw [dist_pi_lt_iff (by positivity)]
        intro i
        have hmi := (Fintype.mem_piFinset.mp hm) i
        have hma := mem_dyadicCube_coord ha_mem i
        have hm0 := mem_dyadicCube_coord (TauCeti.mem_dyadicCube_dyadicIndex k (e x)) i
        have hdiff : |(m i : ℝ) - (m₀ i : ℝ)| ≤ 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmi
          rcases hmi with h | h | h <;> rw [h] <;> push_cast <;> norm_num
        rw [Real.dist_eq, abs_lt]
        have hlo : -1 ≤ (m i : ℝ) - (m₀ i : ℝ) := (abs_le.mp hdiff).1
        have hhi : (m i : ℝ) - (m₀ i : ℝ) ≤ 1 := (abs_le.mp hdiff).2
        constructor <;> nlinarith
      let r₁ : ℝ := (2 : ℝ) ^ k / (2 * L₁)
      have hr₁_pos : 0 < r₁ := by positivity
      have hB₁_sub_in : ball (e.symm a) r₁ ⊆ e.symm '' ball a ((2 : ℝ) ^ k / 2) := by
        have h := hball_to_cube a (half_pos h2k_pos)
        rwa [show ((2 : ℝ) ^ k / 2) / L₁ = r₁ by dsimp [r₁]; rw [div_div]] at h
      have hB₁_sub_Q : ball (e.symm a) r₁ ⊆ e.symm '' TauCeti.dyadicCube k m :=
        hB₁_sub_in.trans (image_mono ha_in)
      have hB_sub_big : ball x r ⊆ ball (e.symm a) ((2 : ℝ) ^ m_cov * r₁) := by
        intro z hz
        rw [mem_ball] at hz ⊢
        have hdist_ax : dist x (e.symm a) < 2 * L₂ * (2 : ℝ) ^ k := by
          calc dist x (e.symm a) = dist (e.symm (e x)) (e.symm a) := by rw [e.symm_apply_apply]
            _ ≤ L₂ * dist (e x) a := hes_lip (e x) a
            _ = L₂ * dist a (e x) := by rw [dist_comm]
            _ < L₂ * (2 * (2 : ℝ) ^ k) := mul_lt_mul_of_pos_left ha_ex hL₂_pos
            _ = 2 * L₂ * (2 : ℝ) ^ k := by ring
        calc dist z (e.symm a) ≤ dist z x + dist x (e.symm a) := dist_triangle z x (e.symm a)
          _ < r + 2 * L₂ * (2 : ℝ) ^ k := add_lt_add hz hdist_ax
          _ ≤ (4 * L₁ * L₂ + 2) * r₁ := by
              dsimp [r₁]
              have h1 : (4 * L₁ * L₂ + 2) * ((2 : ℝ) ^ k / (2 * L₁)) =
                  2 * L₂ * (2 : ℝ) ^ k + (2 : ℝ) ^ k / L₁ := by
                field_simp [hL₁_pos.ne']; ring
              have h2 : r ≤ (2 : ℝ) ^ k / L₁ := by
                rw [le_div_iff₀ hL₁_pos, mul_comm]; exact h2k_gt.le
              linarith
          _ ≤ (2 : ℝ) ^ m_cov * r₁ := mul_le_mul_of_nonneg_right hm_cov.le hr₁_pos.le
      have hνB_le : (μ.withDensity w) (ball x r) ≤
          (D₀ : ℝ≥0∞) ^ m_cov *
            ((c_h : ℝ≥0∞) * (volume.withDensity u) (TauCeti.dyadicCube k m)) := by
        rw [← hwd_transfer hQm]
        calc (μ.withDensity w) (ball x r)
          _ ≤ (μ.withDensity w) (ball (e.symm a) ((2 : ℝ) ^ m_cov * r₁)) := measure_mono hB_sub_big
          _ ≤ (D₀ : ℝ≥0∞) ^ m_cov * (μ.withDensity w) (ball (e.symm a) r₁) :=
              hdoub_pow m_cov (e.symm a) hr₁_pos
          _ ≤ (D₀ : ℝ≥0∞) ^ m_cov * (μ.withDensity w) (e.symm '' TauCeti.dyadicCube k m) :=
              mul_le_mul_right (measure_mono hB₁_sub_Q) _
      rw [setLAverage_eq, setLAverage_eq, ← withDensity_apply _ measurableSet_ball,
        ← withDensity_apply _ hQm]
      have hvol_le' := hvol_ball_ge m
      have hB_div_pos : μ (ball x r) / (c_h : ℝ≥0∞) ≠ 0 :=
        (ENNReal.div_pos (measure_ball_pos μ x hr).ne' hct).ne'
      calc (μ.withDensity w) (ball x r) / μ (ball x r)
        _ ≤ ((D₀ : ℝ≥0∞) ^ m_cov *
              ((c_h : ℝ≥0∞) * (volume.withDensity u) (TauCeti.dyadicCube k m))) / μ (ball x r) :=
            ENNReal.div_le_div_right hνB_le _
        _ = (D₀ : ℝ≥0∞) ^ m_cov *
              ((volume.withDensity u) (TauCeti.dyadicCube k m) /
                (μ (ball x r) / (c_h : ℝ≥0∞))) := by
            rw [mul_div_assoc]
            congr 1
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.inv_div (.inl hct) (.inl hc0), ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm]
        _ ≤ (D₀ : ℝ≥0∞) ^ m_cov *
              (ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
                ((volume.withDensity u) (TauCeti.dyadicCube k m) /
                  volume (TauCeti.dyadicCube k m))) := by
            refine mul_le_mul_right ?_ _
            rw [← mul_div_assoc,
              ENNReal.div_le_iff_le_mul (.inl hB_div_pos)
                (.inl (ENNReal.div_ne_top measure_ball_lt_top.ne hc0)),
              ENNReal.mul_comm_div, ← mul_div_assoc,
              ENNReal.le_div_iff_mul_le (.inl (TauCeti.volume_dyadicCube_pos k m).ne')
                (.inl (TauCeti.volume_dyadicCube_ne_top k m))]
            calc (volume.withDensity u) (TauCeti.dyadicCube k m) *
                  volume (TauCeti.dyadicCube k m)
              _ ≤ (volume.withDensity u) (TauCeti.dyadicCube k m) *
                    (ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * (μ (ball x r) / (c_h : ℝ≥0∞))) :=
                  mul_le_mul_right hvol_le' _
              _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
                    (volume.withDensity u) (TauCeti.dyadicCube k m) *
                    (μ (ball x r) / (c_h : ℝ≥0∞)) := by ring
        _ = (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ((volume.withDensity u) (TauCeti.dyadicCube k m) /
                volume (TauCeti.dyadicCube k m)) := by ring
    have hsum_rpow : (∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) ≤
        ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε) *
          ∑ m ∈ I, (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) := by
      have hmax : ∀ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume ≤
          I.sup fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume := fun m hm ↦
        Finset.le_sup (f := fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume) hm
      have hle_card : ∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume ≤
          (I.card : ℝ≥0∞) *
            I.sup fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume := by
        calc ∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume
          _ ≤ ∑ _m ∈ I, I.sup fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume :=
              Finset.sum_le_sum hmax
          _ = (I.card : ℝ≥0∞) *
                I.sup fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hI_nonempty : I.Nonempty := ⟨m₀, by
        rw [Fintype.mem_piFinset]; intro i; simp⟩
      obtain ⟨m_star, hm_star, hm_eq⟩ := Finset.exists_mem_eq_sup I hI_nonempty
        (fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume)
      calc (∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε)
        _ ≤ ((I.card : ℝ≥0∞) *
              I.sup fun m' ↦ ⨍⁻ y in TauCeti.dyadicCube k m', u y ^ (-ε) ∂volume) ^ (1 / ε) :=
            ENNReal.rpow_le_rpow hle_card (by positivity)
        _ = (I.card : ℝ≥0∞) ^ (1 / ε) *
              (⨍⁻ y in TauCeti.dyadicCube k m_star, u y ^ (-ε) ∂volume) ^ (1 / ε) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hm_eq]
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε) *
              ∑ m ∈ I, (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) :=
            mul_le_mul (ENNReal.rpow_le_rpow hI_card (by positivity))
              (Finset.single_le_sum (f := fun m ↦
                (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε))
                (fun _ _ ↦ zero_le) hm_star) zero_le zero_le
    have hprod_sum : (⨍⁻ y in ball x r, w y ∂μ) *
        ∑ m ∈ I, (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) ≤
        (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
          ENNReal.ofReal ((3 : ℝ) ^ d) * C_dyad := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ I, (⨍⁻ y in ball x r, w y ∂μ) *
              (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε)
        _ ≤ ∑ m ∈ I, ((D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂volume) *
              (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) :=
            Finset.sum_le_sum fun m hm ↦ mul_le_mul_left (havg_ball_le_cube m hm) _
        _ ≤ ∑ _m ∈ I, (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * C_dyad := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [mul_assoc]
            exact mul_le_mul_right (hdyad_Ap k m) _
        _ = (I.card : ℝ≥0∞) *
              ((D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * C_dyad) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) *
              ((D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * C_dyad) :=
            mul_le_mul_left hI_card _
        _ = (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ENNReal.ofReal ((3 : ℝ) ^ d) * C_dyad := by ring
    have h4pow : ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
        ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 / ε) =
        ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 + 1 / ε) := by
      rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        ENNReal.rpow_one]
    have h3pow : ENNReal.ofReal ((3 : ℝ) ^ d) * ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε) =
        ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 + 1 / ε) := by
      rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        ENNReal.rpow_one]
    have h_exp : (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) =
        (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / ε) := by
      congr 1
    rw [h_exp]
    calc (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / ε)
      _ ≤ (⨍⁻ y in ball x r, w y ∂μ) *
            (ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hneg_sum (by positivity)) _
      _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 / ε) *
            ((⨍⁻ y in ball x r, w y ∂μ) *
              (∑ m ∈ I, ⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
      _ ≤ ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 / ε) *
            ((⨍⁻ y in ball x r, w y ∂μ) *
              (ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε) *
                ∑ m ∈ I, (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε))) :=
          mul_le_mul_right (mul_le_mul_right hsum_rpow _) _
      _ = ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 / ε) * ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε) *
            ((⨍⁻ y in ball x r, w y ∂μ) *
              ∑ m ∈ I, (⨍⁻ y in TauCeti.dyadicCube k m, u y ^ (-ε) ∂volume) ^ (1 / ε)) := by ring
      _ ≤ ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 / ε) * ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε) *
            ((D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) *
              ENNReal.ofReal ((3 : ℝ) ^ d) * C_dyad) := mul_le_mul_right hprod_sum _
      _ = (D₀ : ℝ≥0∞) ^ m_cov *
            (ENNReal.ofReal ((4 * L₁ * L₂) ^ d) * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 / ε)) *
            (ENNReal.ofReal ((3 : ℝ) ^ d) * ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / ε)) * C_dyad := by
          ring
      _ = (D₀ : ℝ≥0∞) ^ m_cov * ENNReal.ofReal ((4 * L₁ * L₂) ^ d) ^ (1 + 1 / ε) *
            ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 + 1 / ε) * C_dyad := by rw [h4pow, h3pow]
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      hC_dyad_top.lt_top

/-- **Coifman–Fefferman subset-comparison characterization of $A_\infty(\mu)$**: on a
finite-dimensional real normed space with an additive Haar measure `μ`, a weight `w : E → ℝ≥0∞`
belongs to `IsMuckenhouptInfty μ w` if and only if it is a.e. measurable, a.e. positive and finite,
locally integrable on balls (`(μ.withDensity w) (ball x r) < ∞`), and satisfies a uniform ball
subset-comparison inequality. -/
theorem isMuckenhouptInfty_iff_subset_bound {w : E → ℝ≥0∞} :
    IsMuckenhouptInfty μ w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      (∀ (x : E) {r : ℝ}, 0 < r → (μ.withDensity w) (ball x r) < ∞) ∧
      ∃ (C : ℝ≥0) (δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E},
        MeasurableSet S → S ⊆ ball x r →
          (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
            (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ δ := by
  constructor
  · intro hw
    obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp hw
    have hAp' := isMuckenhouptWeight_iff.mp hAp
    refine ⟨hAp'.1, hAp'.2.1, fun x _ hr ↦
      hAp.withDensity_ball_lt_top hp hr measure_ball_lt_top, hw.exists_subset_bound⟩
  · rintro ⟨hw_meas, hw_pos, hν_fin, C, δ, _, hδ, hsub⟩
    exact isMuckenhouptInfty_of_subset_bound hw_meas hw_pos hν_fin hδ hsub

/-- **Reverse Hölder characterization of $A_\infty(\mu)$**: on a finite-dimensional real normed
space with an additive Haar measure `μ`, a weight `w : E → ℝ≥0∞` belongs to
`IsMuckenhouptInfty μ w` if and only if `μ.withDensity w` is finite on balls and `w` satisfies a
reverse Hölder inequality `IsReverseHolder μ s w` for some exponent `s > 1`. -/
theorem isMuckenhouptInfty_iff_exists_isReverseHolder {w : E → ℝ≥0∞} :
    IsMuckenhouptInfty μ w ↔
      (∀ (x : E) {r : ℝ}, 0 < r → (μ.withDensity w) (ball x r) < ∞) ∧
      ∃ s : ℝ, 1 < s ∧ IsReverseHolder μ s w := by
  constructor
  · intro hw
    obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp hw
    exact ⟨fun x _ hr ↦ hAp.withDensity_ball_lt_top hp hr measure_ball_lt_top,
      hw.exists_isReverseHolder⟩
  · rintro ⟨hν_fin, s, hs, hRH⟩
    obtain ⟨hw_meas, hw_pos, C, hC⟩ := isReverseHolder_iff.mp hRH
    have hs_pos : 0 < s := zero_lt_one.trans hs
    refine isMuckenhouptInfty_of_subset_bound hw_meas hw_pos hν_fin (C := C)
      (δ := 1 - 1 / s) (sub_pos.mpr ((div_lt_one hs_pos).mpr hs)) fun x r hr S hSm hSB ↦ ?_
    exact hC.withDensity_div_le hs hw_meas hr (measure_ball_pos μ x hr)
      (measure_ball_lt_top (μ := μ)).ne hSm hSB

end CoifmanFefferman

end MeasureTheory

end
