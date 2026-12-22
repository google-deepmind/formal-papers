module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.LinearFormExponent

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Slab-Volume Estimates and Almost-Everywhere Linear-Form Diophantine Exponents

This module establishes Lebesgue slab-volume estimates on unit cubes $[0, 1]^\iota$, proves that
resonant integer hyperplanes have Lebesgue measure zero so that almost every
$\theta \in \mathbb{R}^\iota$ satisfies no nontrivial integer linear relation with $1$, and deduces
the almost-everywhere homogeneous linear-form Diophantine exponent law $w(\theta) = |\iota|$:

- Coordinate-slicing slab-volume bounds on $[0, 1]^\iota$ and resonant hyperplane nullity
  (`TauCeti.ae_eq_zero_of_int_linearForm_eq_zero`).
- Shell counting and Borel–Cantelli volume estimates for homogeneous linear-form approximations,
  yielding the **almost-everywhere linear-form exponent law** $w(\theta) = |\iota|$
  (`TauCeti.ae_linearFormExponent_eq_card`).

## Main declarations

- `TauCeti.ae_eq_zero_of_int_linearForm_eq_zero`: for Lebesgue almost every
  $\theta \in \mathbb{R}^\iota$, $1$ and $(\theta_i)_{i \in \iota}$ satisfy no nontrivial integer
  linear relation.
- `TauCeti.ae_linearFormExponent_eq_card`: for Lebesgue almost every
  $\theta \in \mathbb{R}^\iota$, the homogeneous linear-form Diophantine exponent equals $|\iota|$.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal

namespace TauCeti

/-! ### Slab-Volume Estimates and Almost-Everywhere Linear-Form Exponents -/

section LinearForm

variable {ι : Type*} [Fintype ι]

private lemma univ_eq_iUnion_unitCube_translates (ι : Type*) :
    (univ : Set (ι → ℝ)) = ⋃ z : ι → ℤ, (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹' Icc 0 1 := by
  ext θ
  simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
  exact ⟨fun i ↦ -⌊θ i⌋,
    fun i ↦ by simp only [Pi.zero_apply, Int.cast_neg]; linarith [Int.floor_le (θ i)],
    fun i ↦ by simp only [Pi.one_apply, Int.cast_neg]; linarith [Int.lt_floor_add_one (θ i)]⟩

private lemma subset_iUnion_preimage_inter_unitCube {ι : Type*} {S : Set (ι → ℝ)}
    (hper : ∀ (θ : ι → ℝ) (z : ι → ℤ), (fun i ↦ θ i + (z i : ℝ)) ∈ S ↔ θ ∈ S) :
    S ⊆ ⋃ z : ι → ℤ, (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹' (S ∩ Icc 0 1) := fun θ hθ ↦ by
  obtain ⟨z, hz⟩ := mem_iUnion.1 (univ_eq_iUnion_unitCube_translates ι ▸ mem_univ θ)
  exact mem_iUnion.2 ⟨z, (hper θ z).2 hθ, hz⟩

private lemma volume_eq_zero_of_inter_unitCube {S : Set (ι → ℝ)}
    (hper : ∀ (θ : ι → ℝ) (z : ι → ℤ), (fun i ↦ θ i + (z i : ℝ)) ∈ S ↔ θ ∈ S)
    (hcube : volume (S ∩ Icc 0 1) = 0) : volume S = 0 := by
  refine measure_mono_null (subset_iUnion_preimage_inter_unitCube hper)
    (measure_iUnion_null_iff.2 fun z ↦ ?_)
  change volume ((· + fun i ↦ (z i : ℝ)) ⁻¹' (S ∩ Icc 0 1)) = 0
  rwa [measure_preimage_add_right]

private lemma card_int_Icc_symm_eq (X : ℕ) :
    ((Finset.Icc (-(X : ℤ)) (X : ℤ)).card : ℝ) = 2 * (X : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hz : 0 ≤ (X : ℤ) + 1 - -(X : ℤ) := by linarith [Nat.cast_nonneg (α := ℤ) X]
  have hto : ((((X : ℤ) + 1 - -(X : ℤ)).toNat : ℕ) : ℤ) = 2 * (X : ℤ) + 1 := by
    rw [Int.toNat_of_nonneg hz]; ring
  exact_mod_cast hto

private lemma measurable_round_real : Measurable (fun u : ℝ ↦ (round u : ℝ)) := by
  have hround : (fun u : ℝ ↦ (round u : ℝ)) = fun u : ℝ ↦ ((⌊u + 1 / 2⌋ : ℤ) : ℝ) := by
    ext u; rw [round_eq]
  rw [hround]
  exact measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.add_const (1 / 2)))

private lemma volume_real_affine_slab_le (b a r : ℝ) (ha : a ≠ 0) :
    volume {t : ℝ | |b + a * t| ≤ r} ≤ ENNReal.ofReal (2 * r / |a|) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hsub : {t : ℝ | |b + a * t| ≤ r} ⊆ Icc ((-b + r) / a) ((-b - r) / a) := fun t ht ↦ by
      rw [mem_ofPred_eq, abs_le] at ht
      exact ⟨(div_le_iff_of_neg hneg).2 (by linarith), (le_div_iff_of_neg hneg).2 (by linarith)⟩
    calc volume {t : ℝ | |b + a * t| ≤ r}
        ≤ volume (Icc ((-b + r) / a) ((-b - r) / a)) := measure_mono hsub
      _ = ENNReal.ofReal (((-b - r) / a) - ((-b + r) / a)) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * r / |a|) := by
          congr 1; rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring
  · have hsub : {t : ℝ | |b + a * t| ≤ r} ⊆ Icc ((-b - r) / a) ((-b + r) / a) := fun t ht ↦ by
      rw [mem_ofPred_eq, abs_le] at ht
      exact ⟨(div_le_iff₀ hpos).2 (by linarith), (le_div_iff₀ hpos).2 (by linarith)⟩
    calc volume {t : ℝ | |b + a * t| ≤ r}
        ≤ volume (Icc ((-b - r) / a) ((-b + r) / a)) := measure_mono hsub
      _ = ENNReal.ofReal (((-b + r) / a) - ((-b - r) / a)) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * r / |a|) := by
          congr 1; rw [abs_of_pos hpos]; field_simp [hpos.ne']; ring

/-- General coordinate-slicing principle on $[0, 1]^{m+1}$: if a measurable predicate $g$ of the
linear form $\sum_j y_j \theta_j$ has one-dimensional slice measure at most $M$ along coordinate
$k$ uniformly over the remaining coordinates in $[0, 1]^m$, then the $(m+1)$-dimensional volume in
$[0, 1]^{m+1}$ is at most $M$. -/
private lemma volume_fin_linear_slice_le {m : ℕ} (k : Fin (m + 1)) (y : Fin (m + 1) → ℝ)
    {g : ℝ → Prop} (hg : MeasurableSet {u : ℝ | g u}) (M : ℝ≥0∞)
    (hslice : ∀ b : ℝ, volume {t : ℝ | t ∈ Icc 0 1 ∧ g (b + y k * t)} ≤ M) :
    volume {θ : Fin (m + 1) → ℝ | θ ∈ Icc 0 1 ∧ g (∑ j, y j * θ j)} ≤ M := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  let b : (Fin m → ℝ) → ℝ := fun z ↦ ∑ j : Fin m, y (k.succAbove j) * z j
  have hb : Measurable b := by fun_prop
  let lin : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ b p.2 + y k * p.1
  have hlin : Measurable lin := (hb.comp measurable_snd).add (measurable_const.mul measurable_fst)
  let S : Set (ℝ × (Fin m → ℝ)) :=
    (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Icc (0 : Fin m → ℝ) 1) ∩
      (lin ⁻¹' {u : ℝ | g u})
  have hS : MeasurableSet S :=
    (((isClosed_Icc (a := (0 : ℝ)) (b := 1)).measurableSet.preimage measurable_fst).inter
      ((isClosed_Icc (a := (0 : Fin m → ℝ)) (b := 1)).measurableSet.preimage
        measurable_snd)).inter (hg.preimage hlin)
  have hsub : {θ : Fin (m + 1) → ℝ | θ ∈ Icc 0 1 ∧ g (∑ j, y j * θ j)} ⊆ e ⁻¹' S := by
    rintro θ ⟨hθ1, hθ2⟩
    refine ⟨⟨⟨hθ1.1 k, hθ1.2 k⟩, ⟨fun j ↦ hθ1.1 (k.succAbove j), fun j ↦ hθ1.2 (k.succAbove j)⟩⟩,
      ?_⟩
    have hsum : ∑ j : Fin (m + 1), y j * θ j = b (k.removeNth θ) + y k * θ k := by
      rw [k.sum_univ_succAbove]; simp [b, Fin.removeNth, add_comm]
    simpa [e, S, lin, MeasurableEquiv.piFinSuccAbove_apply, hsum] using hθ2
  calc volume {θ : Fin (m + 1) → ℝ | θ ∈ Icc 0 1 ∧ g (∑ j, y j * θ j)}
      ≤ volume (e ⁻¹' S) := measure_mono hsub
    _ = (volume.prod volume) S := hmp.measure_preimage hS.nullMeasurableSet
    _ = ∫⁻ z : Fin m → ℝ, volume ((fun t : ℝ ↦ (t, z)) ⁻¹' S) ∂volume :=
      Measure.prod_apply_symm hS
    _ ≤ ∫⁻ _z in Icc (0 : Fin m → ℝ) 1, M ∂volume := by
      rw [← lintegral_indicator (isClosed_Icc (a := (0 : Fin m → ℝ)) (b := 1)).measurableSet]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ Icc (0 : Fin m → ℝ) 1
      · rw [indicator_of_mem hz]
        have hsub2 : (fun t : ℝ ↦ (t, z)) ⁻¹' S ⊆ {t : ℝ | t ∈ Icc 0 1 ∧ g (b z + y k * t)} :=
          fun _ ht ↦ ⟨ht.1.1, ht.2⟩
        exact (measure_mono hsub2).trans (hslice (b z))
      · rw [indicator_of_notMem hz]
        have hempty : (fun t : ℝ ↦ (t, z)) ⁻¹' S = ∅ :=
          eq_empty_iff_forall_notMem.2 fun _ ht ↦ hz ht.1.2
        rw [hempty, measure_empty]
    _ = M := by rw [setLIntegral_const, Real.volume_Icc_pi]; simp

/-- Reindexing transfer from `Fin (m + 1)` to an arbitrary finite type `ι` for unit-cube linear
form sets. -/
private lemma volume_pi_linear_slice_le (i₀ : ι) (y : ι → ℝ) {g : ℝ → Prop}
    (hg : MeasurableSet {u : ℝ | g u}) (M : ℝ≥0∞)
    (hslice : ∀ b : ℝ, volume {t : ℝ | t ∈ Icc 0 1 ∧ g (b + y i₀ * t)} ≤ M) :
    volume {θ : ι → ℝ | θ ∈ Icc 0 1 ∧ g (∑ i, y i * θ i)} ≤ M := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (m + 1) ≃ ι := (finCongr hm).symm.trans (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e
  let lin : (ι → ℝ) → ℝ := fun θ ↦ ∑ i, y i * θ i
  have hlin : Measurable lin := by fun_prop
  let S := Icc (0 : ι → ℝ) 1 ∩ (lin ⁻¹' {u : ℝ | g u})
  have hS : MeasurableSet S := isClosed_Icc.measurableSet.inter (hg.preimage hlin)
  have hS_eq : {θ : ι → ℝ | θ ∈ Icc 0 1 ∧ g (∑ i, y i * θ i)} = S := rfl
  rw [hS_eq, ← hmp.measure_preimage hS.nullMeasurableSet]
  have hsub : MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e ⁻¹' S ⊆
      {φ : Fin (m + 1) → ℝ | φ ∈ Icc 0 1 ∧ g (∑ j, (y ∘ e) j * φ j)} := by
    rintro φ ⟨hφ1, hφ2⟩
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · simpa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using hφ1.1 (e j)
    · simpa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using hφ1.2 (e j)
    · have hsum : ∑ j : Fin (m + 1), y (e j) * φ j =
          ∑ i : ι, y i * (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e φ) i := by
        rw [← e.sum_comp (fun i ↦ y i * (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e φ) i)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      simpa [lin, Function.comp_apply, hsum] using hφ2
  refine (measure_mono hsub).trans (volume_fin_linear_slice_le (e.symm i₀) (y ∘ e) hg M fun b ↦ ?_)
  simpa using hslice b

private lemma volume_pi_slab_le (i₀ : ι) (x₀ r : ℝ) (y : ι → ℝ) (hyi : y i₀ ≠ 0) :
    volume {θ : ι → ℝ | θ ∈ Icc 0 1 ∧ |x₀ + ∑ i, y i * θ i| ≤ r} ≤
      ENNReal.ofReal (2 * r / |y i₀|) := by
  have hg : MeasurableSet {u : ℝ | |x₀ + u| ≤ r} :=
    (isClosed_Iic (a := r)).measurableSet.preimage
      (continuous_abs.measurable.comp (measurable_const.add measurable_id))
  refine volume_pi_linear_slice_le i₀ y hg _ fun b ↦ ?_
  refine (measure_mono fun t ht ↦ ?_).trans (volume_real_affine_slab_le (x₀ + b) (y i₀) r hyi)
  rw [mem_ofPred_eq, add_assoc]
  exact ht.2

private lemma volume_pi_round_slab_le (i₀ : ι) (y : ι → ℝ) (hyi : y i₀ ≠ 0) (r : ℝ) :
    volume {θ : ι → ℝ | θ ∈ Icc 0 1 ∧
        |(∑ i, y i * θ i) - round (∑ i, y i * θ i)| ≤ r} ≤
      ENNReal.ofReal ((4 + 6 / |y i₀|) * r) := by
  rcases lt_or_ge r 0 with hr_neg | hr
  · have hempty : {θ : ι → ℝ | θ ∈ Icc 0 1 ∧
        |(∑ i, y i * θ i) - round (∑ i, y i * θ i)| ≤ r} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ hθ ↦ (abs_nonneg _).not_gt (hθ.2.trans_lt hr_neg)
    rw [hempty, measure_empty]
    exact zero_le
  have hg : MeasurableSet {u : ℝ | |u - round u| ≤ r} :=
    (isClosed_Iic (a := r)).measurableSet.preimage
      (continuous_abs.measurable.comp (measurable_id.sub measurable_round_real))
  refine volume_pi_linear_slice_le i₀ y hg _ fun b ↦ ?_
  let lo : ℤ := ⌊b - |y i₀| - 1 / 2⌋
  let hi : ℤ := ⌊b + |y i₀| + 1 / 2⌋
  have hcov : {t : ℝ | t ∈ Icc 0 1 ∧ |(b + y i₀ * t) - round (b + y i₀ * t)| ≤ r} ⊆
      ⋃ l ∈ Finset.Icc lo hi, {t : ℝ | |(b - (l : ℝ)) + y i₀ * t| ≤ r} := by
    rintro t ⟨ht01, htr⟩
    let l : ℤ := round (b + y i₀ * t)
    have hhalf : |(b + y i₀ * t) - (l : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hykt : |y i₀ * t| ≤ |y i₀| := by
      rw [abs_mul, abs_of_nonneg ht01.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht01.2
    have hl_low : b - |y i₀| - 1 / 2 ≤ (l : ℝ) :=
      by linarith [(abs_le.1 hhalf).2, (abs_le.1 hykt).1]
    have hl_high : (l : ℝ) ≤ b + |y i₀| + 1 / 2 :=
      by linarith [(abs_le.1 hhalf).1, (abs_le.1 hykt).2]
    have hlo_le : lo ≤ l := by
      have hfl : ⌊b - |y i₀| - 1 / 2⌋ ≤ ⌊(l : ℝ)⌋ := Int.floor_mono hl_low
      rwa [Int.floor_intCast] at hfl
    refine mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨Finset.mem_Icc.2 ⟨hlo_le, Int.le_floor.2 hl_high⟩, ?_⟩⟩
    rw [mem_ofPred_eq]
    convert htr using 2; ring
  have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * |y i₀| + 3 := by
    rw [Int.card_Icc]
    have hle_lh : lo ≤ hi := Int.floor_mono (by linarith [abs_nonneg (y i₀)])
    have hnn : 0 ≤ hi + 1 - lo := by omega
    have hto : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      have hzZ : (((hi + 1 - lo).toNat : ℕ) : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
      exact_mod_cast hzZ
    rw [hto]
    have hhi_le : (hi : ℝ) ≤ b + |y i₀| + 1 / 2 := Int.floor_le _
    have hlo_gt : b - |y i₀| - 1 / 2 - 1 < (lo : ℝ) :=
      by linarith [Int.lt_floor_add_one (b - |y i₀| - 1 / 2)]
    linarith
  have habs_pos : 0 < |y i₀| := abs_pos.2 hyi
  calc volume {t : ℝ | t ∈ Icc 0 1 ∧ |(b + y i₀ * t) - round (b + y i₀ * t)| ≤ r}
      ≤ volume (⋃ l ∈ Finset.Icc lo hi, {t : ℝ | |(b - (l : ℝ)) + y i₀ * t| ≤ r}) :=
        measure_mono hcov
    _ ≤ ∑ l ∈ Finset.Icc lo hi, volume {t : ℝ | |(b - (l : ℝ)) + y i₀ * t| ≤ r} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ Finset.Icc lo hi, ENNReal.ofReal (2 * r / |y i₀|) :=
        Finset.sum_le_sum fun l _ ↦ volume_real_affine_slab_le (b - l) (y i₀) r hyi
    _ = ((Finset.Icc lo hi).card : ℝ≥0∞) * ENNReal.ofReal (2 * r / |y i₀|) := by simp
    _ ≤ ENNReal.ofReal ((4 + 6 / |y i₀|) * r) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((Finset.Icc lo hi).card : ℝ) * (2 * r / |y i₀|)
            ≤ (2 * |y i₀| + 3) * (2 * r / |y i₀|) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (4 + 6 / |y i₀|) * r := by field_simp [habs_pos.ne']; ring

private lemma volume_resonant_hyperplane_eq_zero (x : ℤ × (ι → ℤ)) (hx : x ≠ 0) :
    volume {θ : ι → ℝ | (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0} = 0 := by
  by_cases hx2 : x.2 = 0
  · have hx1 : x.1 ≠ 0 := fun h1 ↦ hx (Prod.ext h1 hx2)
    have hempty : {θ : ι → ℝ | (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0} = ∅ := by
      ext θ; simp [hx2, hx1]
    simp [hempty]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx2
    have hi₀R : (x.2 i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hi₀
    have hcover : {θ : ι → ℝ | (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0} ⊆ ⋃ z : ι → ℤ,
        (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹'
          {φ : ι → ℝ | φ ∈ Icc 0 1 ∧
            |((x.1 : ℝ) - ∑ i, (x.2 i : ℝ) * (z i : ℝ)) + ∑ i, (x.2 i : ℝ) * φ i| ≤ 0} := by
      intro θ hθ
      have huniv : θ ∈ (univ : Set (ι → ℝ)) := mem_univ θ
      rw [univ_eq_iUnion_unitCube_translates ι, mem_iUnion] at huniv
      obtain ⟨z, hz⟩ := huniv
      refine mem_iUnion.2 ⟨z, hz, ?_⟩
      have hlin : ((x.1 : ℝ) - ∑ i, (x.2 i : ℝ) * (z i : ℝ)) +
          ∑ i, (x.2 i : ℝ) * (θ i + (z i : ℝ)) = (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i := by
        simp only [mul_add, Finset.sum_add_distrib]; ring
      rw [mem_ofPred_eq] at hθ
      simp [hlin, hθ]
    refine measure_mono_null hcover ?_
    rw [measure_iUnion_null_iff]
    intro z
    have hadd : (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) = (· + fun i ↦ (z i : ℝ)) := rfl
    rw [hadd, measure_preimage_add_right, ← nonpos_iff_eq_zero]
    simpa using volume_pi_slab_le i₀ ((x.1 : ℝ) - ∑ i, (x.2 i : ℝ) * (z i : ℝ)) 0
      (fun i ↦ (x.2 i : ℝ)) hi₀R

/-- **Resonant hyperplane nullity**: for Lebesgue almost every $\theta \in \mathbb{R}^\iota$, $1$
and $(\theta_i)_{i \in \iota}$ satisfy no nontrivial integer linear relation. -/
theorem ae_eq_zero_of_int_linearForm_eq_zero :
    ∀ᵐ θ : ι → ℝ, ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0 := by
  have hnull : volume (⋃ x : {x : ℤ × (ι → ℤ) // x ≠ 0},
      {θ : ι → ℝ | (x.val.1 : ℝ) + ∑ i, (x.val.2 i : ℝ) * θ i = 0}) = 0 := by
    rw [measure_iUnion_null_iff]
    exact fun x ↦ volume_resonant_hyperplane_eq_zero x.val x.property
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ ↦ ?_) hnull
  rw [mem_ofPred_eq, not_forall] at hθ
  obtain ⟨x, hx⟩ := hθ
  push Not at hx
  exact mem_iUnion.2 ⟨⟨x, hx.2⟩, hx.1⟩

private lemma finite_linearForm_norm_snd_le (θ : ι → ℝ) (X₀ : ℕ) :
    {x : ℤ × (ι → ℤ) | |(x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i| ≤ 1 ∧ ‖x.2‖ ≤ (X₀ : ℝ)}.Finite := by
  classical
  let R : ℕ := Nat.ceil (max (1 + (X₀ : ℝ) * ∑ i, |θ i|) X₀)
  let fbox : Finset (ℤ × (ι → ℤ)) :=
    (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(R : ℤ)) (R : ℤ))
  refine fbox.finite_toSet.subset fun x ⟨hL, hN⟩ ↦ ?_
  have hnorm : ‖x‖ ≤ (R : ℝ) := (norm_le_max_of_abs_add_sum_mul_le hL hN).trans (Nat.le_ceil _)
  have hx1 : |x.1| ≤ (R : ℤ) := by
    have : |(x.1 : ℝ)| ≤ (R : ℝ) := by simpa [Int.norm_eq_abs] using (norm_fst_le x).trans hnorm
    exact_mod_cast this
  have hx2 : ∀ i, |x.2 i| ≤ (R : ℤ) := fun i ↦ by
    have : |(x.2 i : ℝ)| ≤ (R : ℝ) := by
      simpa [Int.norm_eq_abs] using ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans hnorm
    exact_mod_cast this
  simp only [fbox, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
  exact ⟨abs_le.1 hx1, fun i ↦ abs_le.1 (hx2 i)⟩

private lemma card_shell_le [DecidableEq ι] (X : ℕ) (hX : 1 ≤ (X : ℝ)) :
    (((Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(X : ℤ)) (X : ℤ)).filter
      fun y : ι → ℤ ↦ ∃ i, (y i).natAbs = X).card : ℝ) ≤
      (2 * (Fintype.card ι : ℝ) * (3 : ℝ) ^ (Fintype.card ι - 1)) *
        (X : ℝ) ^ (Fintype.card ι - 1) := by
  let n := Fintype.card ι
  let shell := (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(X : ℤ)) (X : ℤ)).filter
    fun y : ι → ℤ ↦ ∃ i, (y i).natAbs = X
  let face : ι → Finset (ι → ℤ) := fun i₀ ↦
    Fintype.piFinset fun j : ι ↦
      if j = i₀ then ({-(X : ℤ), (X : ℤ)} : Finset ℤ) else Finset.Icc (-(X : ℤ)) (X : ℤ)
  have hsub : shell ⊆ Finset.univ.biUnion face := by
    intro y hy
    simp only [shell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hy
    obtain ⟨hy_box, i₀, hi₀⟩ := hy
    refine Finset.mem_biUnion.2 ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.2 fun j ↦ ?_⟩
    split_ifs with hji
    · subst hji
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (y j) with h | h <;> omega
    · exact Finset.mem_Icc.2 (hy_box j)
  have hface_card : ∀ i₀ : ι, ((face i₀).card : ℝ) ≤ 2 * (3 * (X : ℝ)) ^ (n - 1) := fun i₀ ↦ by
    dsimp only [face]
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.prod_ite, Finset.filter_eq', Finset.mem_univ,
      ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one, Nat.cast_mul, Nat.cast_pow]
    have hcard_pair : ((({-(X : ℤ), (X : ℤ)} : Finset ℤ).card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Finset.card_insert_le (-(X : ℤ)) {(X : ℤ)}
    have hcard_rem : (Finset.univ.filter (fun x : ι ↦ ¬x = i₀)).card = n - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    rw [hcard_rem]
    have hcard_icc : ((Finset.Icc (-(X : ℤ)) (X : ℤ)).card : ℝ) ≤ 3 * (X : ℝ) := by
      rw [card_int_Icc_symm_eq]; linarith [hX]
    exact mul_le_mul hcard_pair (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_icc (n - 1))
      (by positivity) zero_le_two
  have hcard_nat : shell.card ≤ ∑ i₀ : ι, (face i₀).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (shell.card : ℝ)
      ≤ ∑ i₀ : ι, ((face i₀).card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ _i₀ : ι, 2 * (3 * (X : ℝ)) ^ (n - 1) := Finset.sum_le_sum fun i₀ _ ↦ hface_card i₀
    _ = (2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)) * (X : ℝ) ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]; ring

private lemma volume_unitCube_linearForm_infinite_eq_zero [Nonempty ι] {w : ℝ}
    (hw : (Fintype.card ι : ℝ) < w) :
    volume ({θ : ι → ℝ | (linearFormApproximations θ w).Infinite} ∩ Icc 0 1) = 0 := by
  classical
  let n : ℕ := Fintype.card ι
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hw_pos : 0 < w := (Nat.cast_pos.2 Fintype.card_pos).trans hw
  let shellFinset : ℕ → Finset (ι → ℤ) := fun X ↦
    (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(X : ℤ)) (X : ℤ)).filter
      fun y : ι → ℤ ↦ ∃ i, (y i).natAbs = X
  let slab : ℕ → (ι → ℤ) → Set (ι → ℝ) := fun X y ↦
    if X = 0 then ∅ else
      {θ : ι → ℝ | θ ∈ Icc 0 1 ∧
        |(∑ i, (y i : ℝ) * θ i) - round (∑ i, (y i : ℝ) * θ i)| ≤ (X : ℝ) ^ (-w)}
  let E : ℕ → Set (ι → ℝ) := fun X ↦ ⋃ y ∈ shellFinset X, slab X y
  have hsub : {θ : ι → ℝ | (linearFormApproximations θ w).Infinite} ∩ Icc 0 1 ⊆
      limsup E atTop := by
    rintro θ ⟨hinf, hθ01⟩
    rw [mem_ofPred_eq] at hinf
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro X₀
    obtain ⟨x, hx_mem, hx_not⟩ := (hinf.sdiff (finite_linearForm_norm_snd_le θ X₀)).nonempty
    rw [mem_linearFormApproximations] at hx_mem
    have hnorm_ge_one : 1 ≤ ‖x‖ := by
      by_contra! hlt
      have hx0 : x = 0 := Prod.ext
        (Int.abs_lt_one_iff.1 (by
          have : ‖x.1‖ < 1 := (norm_fst_le x).trans_lt hlt
          rw [Int.norm_eq_abs] at this; exact_mod_cast this))
        (funext fun i ↦ Int.abs_lt_one_iff.1 (by
          have : ‖x.2 i‖ < 1 := ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans_lt hlt
          rw [Int.norm_eq_abs] at this; exact_mod_cast this))
      simp [hx0] at hx_mem
    have hL1 : |(x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i| ≤ 1 :=
      hx_mem.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hnorm_ge_one (by linarith))
    have hnorm2_gt : (X₀ : ℝ) < ‖x.2‖ := not_le.1 fun hle ↦ hx_not ⟨hL1, hle⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (x.2 i).natAbs)
      Finset.univ_nonempty
    let X : ℕ := (x.2 i₀).natAbs
    have hX_eq_norm : (X : ℝ) = ‖x.2‖ := le_antisymm
      (by simpa [X, Int.norm_eq_abs, Int.cast_abs] using norm_le_pi_norm x.2 i₀)
      ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg X)).2 fun i ↦ by
        rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hi₀_max i (Finset.mem_univ i))
    have hX_gt : X₀ < X := by exact_mod_cast hX_eq_norm ▸ hnorm2_gt
    have hX_pos : 0 < X := Nat.zero_le X₀ |>.trans_lt hX_gt
    refine ⟨X, hX_gt.le, mem_iUnion.2 ⟨x.2, mem_iUnion.2 ⟨?_, ?_⟩⟩⟩
    · simp only [shellFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i ↦ ?_, i₀, rfl⟩
      have hleZ : |x.2 i| ≤ (X : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hi₀_max i (Finset.mem_univ i)
      exact abs_le.1 hleZ
    · simp only [slab, hX_pos.ne', ↓reduceIte, mem_ofPred_eq]
      refine ⟨hθ01, ?_⟩
      have hround : |(∑ i, (x.2 i : ℝ) * θ i) - round (∑ i, (x.2 i : ℝ) * θ i)| ≤
          |(x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i| := by
        convert round_le (∑ i, (x.2 i : ℝ) * θ i) (-x.1) using 2
        push_cast; ring
      exact hround.trans (hx_mem.2.trans (Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.2 hX_pos) (hX_eq_norm ▸ norm_snd_le x) (by linarith)))
  refine measure_mono_null hsub (measure_limsup_atTop_eq_zero ?_)
  let C : ℝ := 20 * (n : ℝ) * (3 : ℝ) ^ (n - 1)
  have hC_nonneg : 0 ≤ C := by positivity
  have hE_le : ∀ X : ℕ, volume (E X) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((X : ℝ) ^ ((n : ℝ) - 1 - w)) := by
    intro X
    rcases eq_or_ne X 0 with rfl | hX0
    · simp [E, slab]
    have hX_pos : 0 < X := Nat.pos_of_ne_zero hX0
    have hX_real : (1 : ℝ) ≤ X := by exact_mod_cast hX_pos
    have hX_pos_real : (0 : ℝ) < X := by exact_mod_cast hX_pos
    have hslab : ∀ y ∈ shellFinset X, volume (slab X y) ≤ ENNReal.ofReal (10 * (X : ℝ) ^ (-w)) := by
      intro y hy
      dsimp only [slab]
      rw [ite_eq_right hX0]
      simp only [shellFinset, Finset.mem_filter] at hy
      obtain ⟨_, i₀, hi₀⟩ := hy
      have habs : |(y i₀ : ℝ)| = (X : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, hi₀, Int.cast_natCast]
      have hne : (y i₀ : ℝ) ≠ 0 := by rw [← abs_ne_zero, habs]; positivity
      refine (volume_pi_round_slab_le i₀ (fun i ↦ (y i : ℝ)) hne ((X : ℝ) ^ (-w))).trans ?_
      rw [habs]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hdiv_le : 6 / (X : ℝ) ≤ 6 := div_le_self (by norm_num) hX_real
      linarith
    calc volume (E X)
        ≤ ∑ y ∈ shellFinset X, volume (slab X y) := measure_biUnion_finset_le (shellFinset X) _
      _ ≤ ∑ _y ∈ shellFinset X, ENNReal.ofReal (10 * (X : ℝ) ^ (-w)) := Finset.sum_le_sum hslab
      _ = ((shellFinset X).card : ℝ≥0∞) * ENNReal.ofReal (10 * (X : ℝ) ^ (-w)) := by simp
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((X : ℝ) ^ ((n : ℝ) - 1 - w)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul hC_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard := card_shell_le (ι := ι) X hX_real
          calc ((shellFinset X).card : ℝ) * (10 * (X : ℝ) ^ (-w))
              ≤ ((2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)) * (X : ℝ) ^ (n - 1)) *
                  (10 * (X : ℝ) ^ (-w)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C * ((X : ℝ) ^ (n - 1) * (X : ℝ) ^ (-w)) := by dsimp only [C]; ring
            _ = C * (X : ℝ) ^ ((n : ℝ) - 1 - w) := by
                congr 1
                rw [← Real.rpow_natCast (X : ℝ) (n - 1), ← Real.rpow_add hX_pos_real]
                congr 1
                rw [Nat.cast_sub hn_pos, Nat.cast_one]
                ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hsum : Summable (fun X : ℕ ↦ (X : ℝ) ^ ((n : ℝ) - 1 - w)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hnn : ∀ X : ℕ, 0 ≤ (X : ℝ) ^ ((n : ℝ) - 1 - w) :=
    fun X ↦ Real.rpow_nonneg (Nat.cast_nonneg X) _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_ne_top

private lemma linearFormExponent_add_intCast (θ : ι → ℝ) (z : ι → ℤ) :
    linearFormExponent (fun i ↦ θ i + (z i : ℝ)) = linearFormExponent θ := by
  have hle : ∀ (φ : ι → ℝ) (y : ι → ℤ),
      linearFormExponent φ ≤ linearFormExponent (fun i ↦ φ i + (y i : ℝ)) := fun φ y ↦ by
    let f : ℤ × (ι → ℤ) → ℤ × (ι → ℤ) := fun x ↦ (x.1 - ∑ i, x.2 i * y i, x.2)
    let A : ℝ := 1 + ∑ i, |(y i : ℝ)|
    refine linearFormExponent_le_of_map f one_ne_zero (A := A) (fun x ↦ ?_) (fun x ↦ ?_)
    · simp only [f, one_mul, Int.cast_sub, Int.cast_sum, Int.cast_mul, mul_add,
        Finset.sum_add_distrib]
      ring
    · rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Int.norm_eq_abs, Int.cast_sub, Int.cast_sum]
        have hsum : |∑ i, ((x.2 i * y i : ℤ) : ℝ)| ≤ (∑ i, |(y i : ℝ)|) * ‖x‖ := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [Int.cast_mul, abs_mul, mul_comm |(x.2 i : ℝ)|, ← Int.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x.2 i).trans (norm_snd_le x))
            (abs_nonneg _)
        have hx1 : |(x.1 : ℝ)| ≤ ‖x‖ := by simpa [Int.norm_eq_abs] using norm_fst_le x
        calc |(x.1 : ℝ) - ∑ i, ((x.2 i * y i : ℤ) : ℝ)|
            ≤ |(x.1 : ℝ)| + |∑ i, ((x.2 i * y i : ℤ) : ℝ)| := abs_sub _ _
          _ ≤ ‖x‖ + (∑ i, |(y i : ℝ)|) * ‖x‖ := add_le_add hx1 hsum
          _ = A * ‖x‖ := by dsimp only [A]; ring
      · have hA1 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hA1)
  refine le_antisymm ?_ (hle θ z)
  convert hle (fun i ↦ θ i + (z i : ℝ)) (-z) using 2 with i
  simp

private lemma volume_gt_card_linearFormExponent_eq_zero [Nonempty ι] :
    volume {θ : ι → ℝ | (Fintype.card ι : ℝ≥0∞) < linearFormExponent θ} = 0 := by
  let n := Fintype.card ι
  refine volume_eq_zero_of_inter_unitCube
    (fun _ _ ↦ by simp only [mem_ofPred_eq, linearFormExponent_add_intCast]) ?_
  have hsub : {θ : ι → ℝ | (n : ℝ≥0∞) < linearFormExponent θ} ∩ Icc 0 1 ⊆
      ⋃ k : ℕ, {θ : ι → ℝ |
        (linearFormApproximations θ ((n : ℝ) + 1 / ((k : ℝ) + 1))).Infinite} ∩ Icc 0 1 := by
    rintro θ ⟨hθ, hcube⟩
    rw [mem_ofPred_eq] at hθ
    obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hθ
    have hc_gt : (n : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc_gt)
    have hw_lt_c : (n : ℝ) + 1 / ((k : ℝ) + 1) < (c : ℝ) := by linarith
    have hw_lt_exp : ENNReal.ofReal ((n : ℝ) + 1 / ((k : ℝ) + 1)) < linearFormExponent θ :=
      calc ENNReal.ofReal ((n : ℝ) + 1 / ((k : ℝ) + 1))
          < ENNReal.ofReal (c : ℝ) :=
            (ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg n).trans_lt hc_gt)).2 hw_lt_c
        _ = (c : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ < linearFormExponent θ := hc2
    exact mem_iUnion.2 ⟨k, infinite_linearFormApproximations_of_lt hw_lt_exp, hcube⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro k
  refine volume_unitCube_linearForm_infinite_eq_zero ?_
  have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- For Lebesgue almost every $\theta \in \mathbb{R}^\iota$, the homogeneous linear-form
Diophantine exponent equals $|\iota|$. -/
theorem ae_linearFormExponent_eq_card :
    ∀ᵐ θ : ι → ℝ, linearFormExponent θ = Fintype.card ι := by
  cases isEmpty_or_nonempty ι
  · exact Eventually.of_forall fun θ ↦ by simp
  · have hle : ∀ᵐ θ : ι → ℝ, linearFormExponent θ ≤ Fintype.card ι := by
      rw [ae_iff]
      convert volume_gt_card_linearFormExponent_eq_zero (ι := ι) using 2
      ext θ; simp only [mem_ofPred_eq, not_le]
    filter_upwards [hle, ae_eq_zero_of_int_linearForm_eq_zero (ι := ι)] with θ hθ_le hθ_ind
    exact le_antisymm hθ_le (card_le_linearFormExponent hθ_ind)

end LinearForm

end TauCeti
