module

public import PaperLib.Statistics.Estimation.Elicitability.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Khintchine Unimodality and Monotone Secant Density Decomposition

Formalizes Khintchine's cumulative-distribution definition of unimodality for finite Borel measures
on `ℝ` (`MeasureTheory.IsUnimodalAbout`, `ProbabilityTheory.IsKhintchineUnimodal`), basic
structural properties, the bridge from `PaperLib.Statistics.IsUnimodal` on Lebesgue densities, and
Khintchine's monotone one-sided secant density representation:

1. **Khintchine unimodality (`MeasureTheory.IsUnimodalAbout`,
   `ProbabilityTheory.IsKhintchineUnimodal`)**: a Borel measure `ν` on `ℝ` is unimodal about mode
   `c : ℝ` iff its cumulative distribution function `x ↦ ν.real (Set.Iic x)` is convex on
   `Set.Iio c` and concave on `Set.Ioi c`.
2. **Atomlessness off the mode, affine/reflection invariance, and density bridge**: a finite
   unimodal measure has zero mass on singletons `{x}` with `x ≠ c`; unimodality is preserved under
   positive affine maps `x ↦ a * x + b` (`0 < a`) and reflection `x ↦ -x` on probability spaces;
   and any probability measure with a Lebesgue density `f` unimodal in the sense of
   `PaperLib.Statistics.IsUnimodal f` is Khintchine unimodal
   (`ProbabilityTheory.isKhintchineUnimodal_of_isUnimodal_density`).
3. **Khintchine monotone density decomposition
   (`ProbabilityTheory.IsUnimodalAbout.exists_density`)**: using the one-sided secant infimum on
   `(-∞, c)` and reflected secant infimum on `(c, +∞)`, any unimodal probability measure `Q` about
   `c` decomposes as `Q {c} • Measure.dirac c + volume.withDensity (ENNReal.ofReal ∘ f_L) +
   volume.withDensity (ENNReal.ofReal ∘ f_R)` with `f_L ≥ 0` nondecreasing on `Set.Iio c` and
   `f_R ≥ 0` nonincreasing on `Set.Ioi c`.
4. **Non-vacuity witness (`ProbabilityTheory.isKhintchineUnimodal_uniformIcc`)**: the uniform
   probability measure on `[0, 1]` is Khintchine unimodal.

## Main declarations

- `MeasureTheory.IsUnimodalAbout`, `ProbabilityTheory.IsKhintchineUnimodal`,
  `ProbabilityTheory.isKhintchineUnimodal_of_isUnimodal_density`.
- `ProbabilityTheory.IsUnimodalAbout.measure_singleton_eq_zero`,
  `ProbabilityTheory.IsUnimodalAbout.map_affine_pos`,
  `ProbabilityTheory.IsUnimodalAbout.map_neg`,
  `ProbabilityTheory.IsUnimodalAbout.exists_density`.
- `ProbabilityTheory.isKhintchineUnimodal_uniformIcc`.

## References

* Lotte Weedage, Nelly Litvak, Clara Stegehuis, *Locating highly connected clusters in large
  networks with HyperLogLog counters*, arXiv:2101.04610 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- A Borel measure `ν` on `ℝ` is **Khintchine unimodal about mode `c`** if its cumulative
distribution function `x ↦ ν.real (Set.Iic x)` is convex on `(-∞, c)` and concave on `(c, +∞)`. -/
def IsUnimodalAbout (ν : Measure ℝ) (c : ℝ) : Prop :=
  ConvexOn ℝ (Set.Iio c) (fun x ↦ ν.real (Set.Iic x)) ∧
    ConcaveOn ℝ (Set.Ioi c) (fun x ↦ ν.real (Set.Iic x))

/-- Definitional expansion of `MeasureTheory.IsUnimodalAbout`. -/
lemma isUnimodalAbout_def (ν : Measure ℝ) (c : ℝ) :
    IsUnimodalAbout ν c =
      (ConvexOn ℝ (Set.Iio c) (fun x ↦ ν.real (Set.Iic x)) ∧
        ConcaveOn ℝ (Set.Ioi c) (fun x ↦ ν.real (Set.Iic x))) := rfl

/-- Logical characterization of `MeasureTheory.IsUnimodalAbout`. -/
@[simp, grind =]
lemma isUnimodalAbout_iff {ν : Measure ℝ} {c : ℝ} :
    IsUnimodalAbout ν c ↔
      ConvexOn ℝ (Set.Iio c) (fun x ↦ ν.real (Set.Iic x)) ∧
        ConcaveOn ℝ (Set.Ioi c) (fun x ↦ ν.real (Set.Iic x)) := Iff.rfl

end MeasureTheory

namespace ProbabilityTheory

/-- A Borel measure `ν` on `ℝ` is **Khintchine unimodal** if there exists a mode `c : ℝ` such that
`ν.IsUnimodalAbout c`. -/
def IsKhintchineUnimodal (ν : Measure ℝ) : Prop :=
  ∃ c : ℝ, MeasureTheory.IsUnimodalAbout ν c

/-- Definitional expansion of `ProbabilityTheory.IsKhintchineUnimodal`. -/
lemma isKhintchineUnimodal_def (ν : Measure ℝ) :
    IsKhintchineUnimodal ν = ∃ c : ℝ, MeasureTheory.IsUnimodalAbout ν c := rfl

/-- Logical characterization of `ProbabilityTheory.IsKhintchineUnimodal`. -/
@[simp, grind =]
lemma isKhintchineUnimodal_iff {ν : Measure ℝ} :
    IsKhintchineUnimodal ν ↔ ∃ c : ℝ, MeasureTheory.IsUnimodalAbout ν c := Iff.rfl

/-! ### Part 1: Atomlessness off the mode, affine/reflection closure, and density bridge -/

section UnimodalProperties

private lemma continuousOn_Iio_of_isUnimodalAbout {ν : Measure ℝ} {c : ℝ}
    (hν : MeasureTheory.IsUnimodalAbout ν c) :
    ContinuousOn (fun x ↦ ν.real (Set.Iic x)) (Set.Iio c) := by
  simpa [interior_Iio] using hν.1.continuousOn_interior

private lemma continuousOn_Ioi_of_isUnimodalAbout {ν : Measure ℝ} {c : ℝ}
    (hν : MeasureTheory.IsUnimodalAbout ν c) :
    ContinuousOn (fun x ↦ ν.real (Set.Iic x)) (Set.Ioi c) := by
  simpa [interior_Ioi] using hν.2.continuousOn_interior

private lemma iUnion_Iic_sub_one_div_succ (x : ℝ) :
    (⋃ n : ℕ, Set.Iic (x - 1 / ((n : ℝ) + 1))) = Set.Iio x := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
  constructor
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro hzx
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - z))
    refine ⟨n, ?_⟩
    have hxz : 0 < x - z := sub_pos.mpr hzx
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv : 1 / ((n : ℝ) + 1) < x - z := by
      rw [div_lt_iff₀ hn1]
      have h1 : 1 < (n : ℝ) * (x - z) := (div_lt_iff₀ hxz).mp hn
      nlinarith
    linarith

/-- A finite unimodal measure on `ℝ` has no atoms away from its mode `c`. -/
lemma IsUnimodalAbout.measure_singleton_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν] {c x : ℝ}
    (hν : MeasureTheory.IsUnimodalAbout ν c) (hx : x ≠ c) : ν {x} = 0 := by
  have hcont : ContinuousAt (fun y ↦ ν.real (Set.Iic y)) x := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (continuousOn_Iio_of_isUnimodalAbout hν).continuousAt (Iio_mem_nhds hlt)
    · exact (continuousOn_Ioi_of_isUnimodalAbout hν).continuousAt (Ioi_mem_nhds hgt)
  let u : ℕ → ℝ := fun n ↦ x - 1 / ((n : ℝ) + 1)
  have hu_mono : Monotone fun n ↦ Set.Iic (u n) := by
    intro m n hmn
    apply Set.Iic_subset_Iic.mpr
    dsimp only [u]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm hle
    linarith
  have hu_tendsto : Tendsto u atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using tendsto_const_nhds.sub h0
  have hlt_tendsto : Tendsto (fun n ↦ ν (Set.Iic (u n))) atTop (𝓝 (ν (Set.Iio x))) := by
    rw [← iUnion_Iic_sub_one_div_succ x]
    exact tendsto_measure_iUnion_atTop hu_mono
  have hreal_tendsto :
      Tendsto (fun n ↦ ν.real (Set.Iic (u n))) atTop (𝓝 (ν.real (Set.Iic x))) :=
    hcont.tendsto.comp hu_tendsto
  have h_enn : Tendsto (fun n ↦ ν (Set.Iic (u n))) atTop (𝓝 (ν (Set.Iic x))) := by
    have h1 := ENNReal.tendsto_ofReal hreal_tendsto
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] at h1
    exact h1
  have heq : ν (Set.Iio x) = ν (Set.Iic x) := tendsto_nhds_unique hlt_tendsto h_enn
  have hdisj : Disjoint (Set.Iio x) {x} := Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2
  have hunion : Set.Iio x ∪ {x} = Set.Iic x := Set.Iio_union_right
  have hsplit : ν (Set.Iio x) + ν {x} = ν (Set.Iic x) := by
    rw [← measure_union hdisj (measurableSet_singleton x), hunion]
  have hfin : ν (Set.Iio x) ≠ ⊤ := measure_ne_top ν _
  rw [heq] at hsplit
  exact (ENNReal.add_right_inj (heq ▸ hfin)).mp (hsplit.trans (add_zero _).symm)

/-- Unimodality is preserved under positive affine scaling `x ↦ a * x + b` (`0 < a`). -/
lemma IsUnimodalAbout.map_affine_pos {ν : Measure ℝ} {c a b : ℝ}
    (hν : MeasureTheory.IsUnimodalAbout ν c) (ha : 0 < a) :
    MeasureTheory.IsUnimodalAbout (ν.map fun x ↦ a * x + b) (a * c + b) := by
  have hm : Measurable (fun x : ℝ ↦ a * x + b) := by fun_prop
  have hpre : ∀ y : ℝ, (fun x : ℝ ↦ a * x + b) ⁻¹' Set.Iic y = Set.Iic ((y - b) / a) := by
    intro y; ext x; simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h ↦ (le_div_iff₀ ha).mpr (by linarith), fun h ↦ by
      have := (le_div_iff₀ ha).mp h; linarith⟩
  have hEq : (fun y ↦ (ν.map fun x ↦ a * x + b).real (Set.Iic y)) =
      fun y ↦ ν.real (Set.Iic ((y - b) / a)) := by
    ext y
    rw [map_measureReal_apply hm measurableSet_Iic, hpre]
  rw [MeasureTheory.isUnimodalAbout_iff, hEq]
  refine ⟨⟨convex_Iio _, ?_⟩, ⟨convex_Ioi _, ?_⟩⟩
  · intro x hx y hy u v hu hv huv
    dsimp only
    have hx' : (x - b) / a ∈ Set.Iio c := (div_lt_iff₀ ha).mpr (by linarith [hx.out])
    have hy' : (y - b) / a ∈ Set.Iio c := (div_lt_iff₀ ha).mpr (by linarith [hy.out])
    have hlin : ((u • x + v • y) - b) / a = u • ((x - b) / a) + v • ((y - b) / a) := by
      simp only [smul_eq_mul]
      have h1 : u * b + v * b = b := by linear_combination b * huv
      field_simp; linarith
    rw [hlin]
    exact hν.1.2 hx' hy' hu hv huv
  · intro x hx y hy u v hu hv huv
    dsimp only
    have hx' : (x - b) / a ∈ Set.Ioi c := (lt_div_iff₀ ha).mpr (by linarith [hx.out])
    have hy' : (y - b) / a ∈ Set.Ioi c := (lt_div_iff₀ ha).mpr (by linarith [hy.out])
    have hlin : ((u • x + v • y) - b) / a = u • ((x - b) / a) + v • ((y - b) / a) := by
      simp only [smul_eq_mul]
      have h1 : u * b + v * b = b := by linear_combination b * huv
      field_simp; linarith
    rw [hlin]
    exact hν.2.2 hx' hy' hu hv huv

/-- Unimodality of a probability measure is preserved under reflection `x ↦ -x` (sending mode `c`
to `-c`). -/
lemma IsUnimodalAbout.map_neg {P : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hP : MeasureTheory.IsUnimodalAbout P c) :
    MeasureTheory.IsUnimodalAbout (P.map fun x : ℝ ↦ -x) (-c) := by
  have hm : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  have hval : ∀ y : ℝ, y ≠ -c → (P.map fun x : ℝ ↦ -x).real (Set.Iic y) =
      1 - P.real (Set.Iic (-y)) := by
    intro y hy
    rw [map_measureReal_apply hm measurableSet_Iic]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic y = Set.Ici (-y) := by
      ext x; simp
    have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [hpre, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, huniv]
    have hatom : P {-y} = 0 :=
      IsUnimodalAbout.measure_singleton_eq_zero hP (fun h ↦ hy (neg_eq_iff_eq_neg.mp h))
    have hdisj : Disjoint (Set.Iio (-y)) {-y} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2
    have hIic : P.real (Set.Iic (-y)) = P.real (Set.Iio (-y)) := by
      rw [← Set.Iio_union_right, measureReal_union hdisj (measurableSet_singleton _)]
      simp [measureReal_def, hatom]
    rw [hIic]
  rw [MeasureTheory.isUnimodalAbout_iff]
  refine ⟨⟨convex_Iio _, ?_⟩, ⟨convex_Ioi _, ?_⟩⟩
  · intro x hx y hy u v hu hv huv
    dsimp only
    have hxy_lt : u • x + v • y < -c := (convex_Iio (-c)) hx hy hu hv huv
    rw [hval x hx.out.ne, hval y hy.out.ne, hval (u • x + v • y) hxy_lt.ne]
    have hx' : -x ∈ Set.Ioi c := by simp; linarith [hx.out]
    have hy' : -y ∈ Set.Ioi c := by simp; linarith [hy.out]
    have hconc := hP.2.2 hx' hy' hu hv huv
    have hneg : -(u • x + v • y) = u • (-x) + v • (-y) := by
      simp only [smul_eq_mul]; ring
    rw [hneg]
    simp only [smul_eq_mul] at hconc ⊢
    linear_combination hconc - huv
  · intro x hx y hy u v hu hv huv
    dsimp only
    have hxy_gt : -c < u • x + v • y := (convex_Ioi (-c)) hx hy hu hv huv
    rw [hval x hx.out.ne', hval y hy.out.ne', hval (u • x + v • y) hxy_gt.ne']
    have hx' : -x ∈ Set.Iio c := by simp; linarith [hx.out]
    have hy' : -y ∈ Set.Iio c := by simp; linarith [hy.out]
    have hconv := hP.1.2 hx' hy' hu hv huv
    have hneg : -(u • x + v • y) = u • (-x) + v • (-y) := by
      simp only [smul_eq_mul]; ring
    rw [hneg]
    simp only [smul_eq_mul] at hconv ⊢
    linear_combination hconv + huv

/-- Bridge from `PaperLib.Statistics.IsUnimodal`: if a probability measure `ν` on `ℝ` has a
Lebesgue density `f : ℝ → ℝ` that is unimodal in the sense of `PaperLib.Statistics.IsUnimodal f`,
then `ν` is Khintchine unimodal (`ProbabilityTheory.IsKhintchineUnimodal ν`). -/
theorem isKhintchineUnimodal_of_isUnimodal_density {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_unimodal : PaperLib.Statistics.IsUnimodal f)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    IsKhintchineUnimodal ν := by
  obtain ⟨m, hm_mono, hm_anti⟩ := PaperLib.Statistics.isUnimodal_iff.mp hf_unimodal
  have hIic : ∀ t : ℝ, ν.real (Set.Iic t) = ∫ u in Set.Iic t, f u := by
    intro t
    rw [hf_eq, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ hf_nonneg u)
        hf_meas.aestronglyMeasurable]
  have hint_Iic : ∀ y : ℝ, IntegrableOn f (Set.Iic y) volume := by
    intro y
    have h1 : ν (Set.Iic y) < ⊤ := measure_lt_top ν _
    rw [hf_eq, withDensity_apply _ measurableSet_Iic] at h1
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hf_nonneg _)] using h1
  have hsplit : ∀ {p q : ℝ}, p ≤ q →
      (∫ u in Set.Iic q, f u) - ∫ u in Set.Iic p, f u = ∫ u in p..q, f u := by
    intro p q hpq
    have hdisj : Disjoint (Set.Iic p) (Set.Ioc p q) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
    have hunion : (∫ u in Set.Iic q, f u) =
        (∫ u in Set.Iic p, f u) + ∫ u in Set.Ioc p q, f u := by
      rw [← Set.Iic_union_Ioc_eq_Iic hpq,
        setIntegral_union hdisj measurableSet_Ioc (hint_Iic p)
          ((hint_Iic q).mono_set Ioc_subset_Iic_self)]
    rw [intervalIntegral.integral_of_le hpq]
    linarith
  have hleft_le : ∀ {x y a b : ℝ}, x ∈ Set.Iio m → y ∈ Set.Iio m →
      0 ≤ a → 0 ≤ b → a + b = 1 → x ≤ y →
      ν.real (Set.Iic (a • x + b • y)) ≤ a • ν.real (Set.Iic x) + b • ν.real (Set.Iic y) := by
    intro x y a b hx hy ha hb hab hxy
    have hz_mem : a • x + b • y ∈ Set.Iio m := convex_Iio m hx hy ha hb hab
    have hxz : x ≤ a • x + b • y := by
      simp only [smul_eq_mul]
      have ha1 : a = 1 - b := by linarith
      have hid : (1 - b) * x + b * y = x + b * (y - x) := by ring
      rw [ha1, hid]
      linarith [mul_nonneg hb (sub_nonneg.mpr hxy)]
    have hzy : a • x + b • y ≤ y := by
      simp only [smul_eq_mul]
      have hb1 : b = 1 - a := by linarith
      have hid : a * x + (1 - a) * y = y - a * (y - x) := by ring
      rw [hb1, hid]
      linarith [mul_nonneg ha (sub_nonneg.mpr hxy)]
    set z := a • x + b • y
    rw [hIic x, hIic y, hIic z]
    have hint_xz : IntervalIntegrable f volume x z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxz).mpr
        ((hint_Iic z).mono_set Ioc_subset_Iic_self)
    have hint_zy : IntervalIntegrable f volume z y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hzy).mpr
        ((hint_Iic y).mono_set Ioc_subset_Iic_self)
    have hub_xz : ∫ u in x..z, f u ≤ (z - x) * f z := by
      calc ∫ u in x..z, f u
          ≤ ∫ _u in x..z, f z := intervalIntegral.integral_mono_on hxz
            hint_xz intervalIntegrable_const
            (fun u hu ↦ hm_mono (Iio_subset_Iic_self (hu.2.trans_lt hz_mem))
              (Iio_subset_Iic_self hz_mem) hu.2)
        _ = (z - x) * f z := by simp [smul_eq_mul]
    have hlb_zy : (y - z) * f z ≤ ∫ u in z..y, f u := by
      calc (y - z) * f z
          = ∫ _u in z..y, f z := by simp [smul_eq_mul]
        _ ≤ ∫ u in z..y, f u := intervalIntegral.integral_mono_on hzy
            intervalIntegrable_const hint_zy
            (fun u hu ↦ hm_mono (Iio_subset_Iic_self hz_mem)
              (Iio_subset_Iic_self (hu.2.trans_lt hy)) hu.1)
    have hcomb : (y - z) * ((∫ u in Set.Iic z, f u) - ∫ u in Set.Iic x, f u) ≤
        (z - x) * ((∫ u in Set.Iic y, f u) - ∫ u in Set.Iic z, f u) := by
      rw [hsplit hxz, hsplit hzy]
      calc (y - z) * ∫ u in x..z, f u
          ≤ (y - z) * ((z - x) * f z) := mul_le_mul_of_nonneg_left hub_xz (sub_nonneg.mpr hzy)
        _ = (z - x) * ((y - z) * f z) := by ring
        _ ≤ (z - x) * ∫ u in z..y, f u := mul_le_mul_of_nonneg_left hlb_zy (sub_nonneg.mpr hxz)
    simp only [smul_eq_mul, z] at hcomb ⊢
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · have hx_comb : a * x + b * x = x := by
        calc a * x + b * x = (a + b) * x := by ring
          _ = x := by rw [hab, one_mul]
      rw [hx_comb]
      exact le_of_eq (by
        calc ∫ u in Set.Iic x, f u
            = (a + b) * ∫ u in Set.Iic x, f u := by rw [hab, one_mul]
          _ = a * (∫ u in Set.Iic x, f u) + b * (∫ u in Set.Iic x, f u) := by ring)
    · have hzx : a * x + b * y - x = b * (y - x) := by linear_combination x * hab
      have hyz : y - (a * x + b * y) = a * (y - x) := by linear_combination -y * hab
      rw [hzx, hyz] at hcomb
      have _hyx_pos : 0 < y - x := sub_pos.mpr hlt
      have hcomb2 : a * ((∫ u in Set.Iic (a * x + b * y), f u) - ∫ u in Set.Iic x, f u) ≤
          b * ((∫ u in Set.Iic y, f u) - ∫ u in Set.Iic (a * x + b * y), f u) := by
        nlinarith
      have habF : (a + b) * (∫ u in Set.Iic (a * x + b * y), f u) =
          ∫ u in Set.Iic (a * x + b * y), f u := by rw [hab, one_mul]
      linarith
  have hright_ge : ∀ {x y a b : ℝ}, x ∈ Set.Ioi m → y ∈ Set.Ioi m →
      0 ≤ a → 0 ≤ b → a + b = 1 → x ≤ y →
      a • ν.real (Set.Iic x) + b • ν.real (Set.Iic y) ≤ ν.real (Set.Iic (a • x + b • y)) := by
    intro x y a b hx hy ha hb hab hxy
    have hz_mem : a • x + b • y ∈ Set.Ioi m := convex_Ioi m hx hy ha hb hab
    have hxz : x ≤ a • x + b • y := by
      simp only [smul_eq_mul]
      have ha1 : a = 1 - b := by linarith
      have hid : (1 - b) * x + b * y = x + b * (y - x) := by ring
      rw [ha1, hid]
      linarith [mul_nonneg hb (sub_nonneg.mpr hxy)]
    have hzy : a • x + b • y ≤ y := by
      simp only [smul_eq_mul]
      have hb1 : b = 1 - a := by linarith
      have hid : a * x + (1 - a) * y = y - a * (y - x) := by ring
      rw [hb1, hid]
      linarith [mul_nonneg ha (sub_nonneg.mpr hxy)]
    set z := a • x + b • y
    rw [hIic x, hIic y, hIic z]
    have hint_xz : IntervalIntegrable f volume x z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxz).mpr
        ((hint_Iic z).mono_set Ioc_subset_Iic_self)
    have hint_zy : IntervalIntegrable f volume z y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hzy).mpr
        ((hint_Iic y).mono_set Ioc_subset_Iic_self)
    have hlb_xz : (z - x) * f z ≤ ∫ u in x..z, f u := by
      calc (z - x) * f z
          = ∫ _u in x..z, f z := by simp [smul_eq_mul]
        _ ≤ ∫ u in x..z, f u := intervalIntegral.integral_mono_on hxz
            intervalIntegrable_const hint_xz
            (fun u hu ↦ hm_anti (Ioi_subset_Ici_self (hx.out.trans_le hu.1))
              (Ioi_subset_Ici_self hz_mem) hu.2)
    have hub_zy : ∫ u in z..y, f u ≤ (y - z) * f z := by
      calc ∫ u in z..y, f u
          ≤ ∫ _u in z..y, f z := intervalIntegral.integral_mono_on hzy
            hint_zy intervalIntegrable_const
            (fun u hu ↦ hm_anti (Ioi_subset_Ici_self hz_mem)
              (Ioi_subset_Ici_self (hz_mem.out.trans_le hu.1)) hu.1)
        _ = (y - z) * f z := by simp [smul_eq_mul]
    have hcomb : (z - x) * ((∫ u in Set.Iic y, f u) - ∫ u in Set.Iic z, f u) ≤
        (y - z) * ((∫ u in Set.Iic z, f u) - ∫ u in Set.Iic x, f u) := by
      rw [hsplit hxz, hsplit hzy]
      calc (z - x) * ∫ u in z..y, f u
          ≤ (z - x) * ((y - z) * f z) := mul_le_mul_of_nonneg_left hub_zy (sub_nonneg.mpr hxz)
        _ = (y - z) * ((z - x) * f z) := by ring
        _ ≤ (y - z) * ∫ u in x..z, f u := mul_le_mul_of_nonneg_left hlb_xz (sub_nonneg.mpr hzy)
    simp only [smul_eq_mul, z] at hcomb ⊢
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · have hx_comb : a * x + b * x = x := by
        calc a * x + b * x = (a + b) * x := by ring
          _ = x := by rw [hab, one_mul]
      rw [hx_comb]
      exact le_of_eq (by
        calc a * (∫ u in Set.Iic x, f u) + b * (∫ u in Set.Iic x, f u)
            = (a + b) * ∫ u in Set.Iic x, f u := by ring
          _ = ∫ u in Set.Iic x, f u := by rw [hab, one_mul])
    · have hzx : a * x + b * y - x = b * (y - x) := by linear_combination x * hab
      have hyz : y - (a * x + b * y) = a * (y - x) := by linear_combination -y * hab
      rw [hzx, hyz] at hcomb
      have _hyx_pos : 0 < y - x := sub_pos.mpr hlt
      have hcomb2 : b * ((∫ u in Set.Iic y, f u) - ∫ u in Set.Iic (a * x + b * y), f u) ≤
          a * ((∫ u in Set.Iic (a * x + b * y), f u) - ∫ u in Set.Iic x, f u) := by
        nlinarith
      have habF : (a + b) * (∫ u in Set.Iic (a * x + b * y), f u) =
          ∫ u in Set.Iic (a * x + b * y), f u := by rw [hab, one_mul]
      linarith
  refine ⟨m, ⟨convex_Iio m, ?_⟩, ⟨convex_Ioi m, ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    rcases le_total x y with hxy | hyx
    · exact hleft_le hx hy ha hb hab hxy
    · rw [add_comm (a • x) (b • y), add_comm (a • _) (b • _)]
      exact hleft_le hy hx hb ha (add_comm a b ▸ hab) hyx
  · intro x hx y hy a b ha hb hab
    rcases le_total x y with hxy | hyx
    · exact hright_ge hx hy ha hb hab hxy
    · rw [add_comm (a • x) (b • y), add_comm (a • _) (b • _)]
      exact hright_ge hy hx hb ha (add_comm a b ▸ hab) hyx

end UnimodalProperties

/-! ### Part 2: Monotone one-sided secant density representation -/

section KhintchineRepresentation

private noncomputable def leftSecantInf (F : ℝ → ℝ) (c x : ℝ) : ℝ :=
  sInf ((fun y ↦ (F y - F x) / (y - x)) '' Set.Ioo x c)

private lemma leftSecantInf_nonneg {F : ℝ → ℝ} (hF_mono : Monotone F) (c x : ℝ) :
    0 ≤ leftSecantInf F c x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y, hy, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (hF_mono hy.1.le)) (sub_pos.mpr hy.1).le

private lemma leftSecantInf_le_slope {F : ℝ → ℝ} (hF_mono : Monotone F) {c : ℝ}
    (hF_conv : ConvexOn ℝ (Set.Iio c) F) {a b : ℝ} (hab : a < b) (hbc : b < c) :
    leftSecantInf F c a ≤ (F b - F a) / (b - a) := by
  have hac : a < c := hab.trans hbc
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hab
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨y, ⟨hy.1, hy.2.trans hbc⟩, rfl⟩) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hF_mono hz.1.le)) (sub_pos.mpr hz.1).le
  · have hsec := hF_conv.secant_mono hac (hy.2.trans hbc) hbc hy.1.ne' hab.ne' hy.2.le
    simpa [slope_def_field] using hsec

private lemma slope_le_leftSecantInf {F : ℝ → ℝ} {c : ℝ}
    (hF_conv : ConvexOn ℝ (Set.Iio c) F) {a b : ℝ} (hab : a < b) (hbc : b < c) :
    (F b - F a) / (b - a) ≤ leftSecantInf F c b := by
  have hac : a < c := hab.trans hbc
  refine le_csInf ((nonempty_Ioo.mpr hbc).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hzb : 0 < z - b := sub_pos.mpr hz.1
  have hza : 0 < z - a := sub_pos.mpr (hab.trans hz.1)
  have hu : 0 ≤ (z - b) / (z - a) := div_nonneg hzb.le hza.le
  have hv : 0 ≤ (b - a) / (z - a) := div_nonneg hba.le hza.le
  have huv : (z - b) / (z - a) + (b - a) / (z - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hza.ne']
  have hb_comb : ((z - b) / (z - a)) • a + ((b - a) / (z - a)) • z = b := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have hconv := hF_conv.2 hac hz.2 hu hv huv
  rw [hb_comb] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul : (z - a) * F b ≤ (z - b) * F a + (b - a) * F z := by
    have h1 := mul_le_mul_of_nonneg_left hconv hza.le
    have h2 : (z - a) * ((z - b) / (z - a) * F a + (b - a) / (z - a) * F z) =
        (z - b) * F a + (b - a) * F z := by
      field_simp
    linarith
  rw [div_le_div_iff₀ hba hzb]
  nlinarith

private lemma leftSecantInf_mono {F : ℝ → ℝ} (hF_mono : Monotone F) {c : ℝ}
    (hF_conv : ConvexOn ℝ (Set.Iio c) F) : MonotoneOn (leftSecantInf F c) (Set.Iio c) := by
  intro a _ b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (leftSecantInf_le_slope hF_mono hF_conv hlt hb).trans
      (slope_le_leftSecantInf hF_conv hlt hb)

private lemma intervalIntegral_leftSecantInf {F : ℝ → ℝ} (hF_mono : Monotone F) {c : ℝ}
    (hF_conv : ConvexOn ℝ (Set.Iio c) F) {a b : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∫ x in a..b, leftSecantInf F c x = F b - F a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hmono : MonotoneOn (leftSecantInf F c) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (leftSecantInf_mono hF_mono hF_conv).mono fun z hz ↦ hz.2.trans_lt hbc
  have hint : IntervalIntegrable (leftSecantInf F c) volume a b := hmono.intervalIntegrable
  have hbound : ∀ n : ℕ, 0 < n →
      |(∫ x in a..b, leftSecantInf F c x) - (F b - F a)| ≤
        (leftSecantInf F c b - leftSecantInf F c a) * (b - a) / n := by
    intro n hn
    set h : ℝ := (b - a) / n
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hn)
    let x : ℕ → ℝ := fun k ↦ a + k * h
    have hx0 : x 0 = a := by simp [x]
    have hxn : x n = b := by
      simp only [x, h]
      field_simp; ring
    have hx_mono : ∀ j k : ℕ, j ≤ k → x j ≤ x k := fun j k hjk ↦ by
      dsimp only [x]
      have h1 : (j : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hh_pos.le
      linarith
    have hx_lt : ∀ k : ℕ, k < n → x k < x (k + 1) := fun k _ ↦ by
      dsimp only [x]; push_cast; linarith
    have hx_lt_c : ∀ k : ℕ, k ≤ n → x k < c := fun k hk ↦
      (hx_mono k n hk).trans_lt (hxn ▸ hbc)
    have hint_k : ∀ k : ℕ, k < n →
        IntervalIntegrable (leftSecantInf F c) volume (x k) (x (k + 1)) := fun k hk ↦
      hint.mono_set (by
        rw [Set.uIcc_of_le (hx_lt k hk).le, Set.uIcc_of_le hab]
        exact Icc_subset_Icc (hx0.symm.le.trans (hx_mono 0 k (Nat.zero_le k)))
          ((hx_mono (k + 1) n hk).trans hxn.le))
    have hsum_int : (∑ k ∈ Finset.range n, ∫ t in x k..x (k + 1), leftSecantInf F c t) =
        ∫ t in a..b, leftSecantInf F c t := by
      simpa [hx0, hxn] using intervalIntegral.sum_integral_adjacent_intervals hint_k
    have hsum_F : (∑ k ∈ Finset.range n, (F (x (k + 1)) - F (x k))) = F b - F a := by
      simpa [hx0, hxn] using Finset.sum_range_sub (fun k ↦ F (x k)) n
    have h_step : ∀ k ∈ Finset.range n,
        leftSecantInf F c (x k) * h ≤ ∫ t in x k..x (k + 1), leftSecantInf F c t ∧
        ∫ t in x k..x (k + 1), leftSecantInf F c t ≤ leftSecantInf F c (x (k + 1)) * h ∧
        leftSecantInf F c (x k) * h ≤ F (x (k + 1)) - F (x k) ∧
        F (x (k + 1)) - F (x k) ≤ leftSecantInf F c (x (k + 1)) * h := by
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      have hxk_lt : x k < x (k + 1) := hx_lt k hk'
      have hxk1_c : x (k + 1) < c := hx_lt_c (k + 1) hk'
      have hsub : x (k + 1) - x k = h := by
        dsimp only [x]; push_cast; ring
      have hlo_int :
          leftSecantInf F c (x k) * h ≤ ∫ t in x k..x (k + 1), leftSecantInf F c t := by
        calc leftSecantInf F c (x k) * h
            = ∫ _t in x k..x (k + 1), leftSecantInf F c (x k) := by
              simp [hsub, smul_eq_mul, mul_comm]
          _ ≤ ∫ t in x k..x (k + 1), leftSecantInf F c t :=
              intervalIntegral.integral_mono_on hxk_lt.le intervalIntegrable_const (hint_k k hk')
                fun t ht ↦ leftSecantInf_mono hF_mono hF_conv
                  (hxk_lt.trans hxk1_c) (ht.2.trans_lt hxk1_c) ht.1
      have hhi_int :
          ∫ t in x k..x (k + 1), leftSecantInf F c t ≤ leftSecantInf F c (x (k + 1)) * h := by
        calc ∫ t in x k..x (k + 1), leftSecantInf F c t
            ≤ ∫ _t in x k..x (k + 1), leftSecantInf F c (x (k + 1)) :=
              intervalIntegral.integral_mono_on hxk_lt.le (hint_k k hk') intervalIntegrable_const
                fun t ht ↦ leftSecantInf_mono hF_mono hF_conv (ht.2.trans_lt hxk1_c) hxk1_c ht.2
          _ = leftSecantInf F c (x (k + 1)) * h := by simp [hsub, smul_eq_mul, mul_comm]
      have hlo_F : leftSecantInf F c (x k) * h ≤ F (x (k + 1)) - F (x k) := by
        have h1 := leftSecantInf_le_slope hF_mono hF_conv hxk_lt hxk1_c
        rw [hsub] at h1
        exact (le_div_iff₀ hh_pos).mp h1
      have hhi_F : F (x (k + 1)) - F (x k) ≤ leftSecantInf F c (x (k + 1)) * h := by
        have h1 := slope_le_leftSecantInf hF_conv hxk_lt hxk1_c
        rw [hsub] at h1
        exact (div_le_iff₀ hh_pos).mp h1
      exact ⟨hlo_int, hhi_int, hlo_F, hhi_F⟩
    have hL_le_int : (∑ k ∈ Finset.range n, leftSecantInf F c (x k) * h) ≤
        ∫ t in a..b, leftSecantInf F c t :=
      hsum_int ▸ Finset.sum_le_sum fun k hk ↦ (h_step k hk).1
    have hint_le_U : (∫ t in a..b, leftSecantInf F c t) ≤
        ∑ k ∈ Finset.range n, leftSecantInf F c (x (k + 1)) * h :=
      hsum_int ▸ Finset.sum_le_sum fun k hk ↦ (h_step k hk).2.1
    have hL_le_F : (∑ k ∈ Finset.range n, leftSecantInf F c (x k) * h) ≤ F b - F a :=
      hsum_F ▸ Finset.sum_le_sum fun k hk ↦ (h_step k hk).2.2.1
    have hF_le_U : F b - F a ≤ ∑ k ∈ Finset.range n, leftSecantInf F c (x (k + 1)) * h :=
      hsum_F ▸ Finset.sum_le_sum fun k hk ↦ (h_step k hk).2.2.2
    have hU_sub_L : (∑ k ∈ Finset.range n, leftSecantInf F c (x (k + 1)) * h) -
        (∑ k ∈ Finset.range n, leftSecantInf F c (x k) * h) =
        (leftSecantInf F c b - leftSecantInf F c a) * (b - a) / n := by
      rw [← Finset.sum_sub_distrib]
      have htel : (∑ k ∈ Finset.range n,
          (leftSecantInf F c (x (k + 1)) * h - leftSecantInf F c (x k) * h)) =
          leftSecantInf F c (x n) * h - leftSecantInf F c (x 0) * h :=
        Finset.sum_range_sub (fun k ↦ leftSecantInf F c (x k) * h) n
      rw [htel, hx0, hxn]
      simp only [h]; ring
    rw [abs_le]
    constructor <;> linarith
  have htend_zero : Tendsto
      (fun n : ℕ ↦ (leftSecantInf F c b - leftSecantInf F c a) * (b - a) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have habs_zero : |(∫ x in a..b, leftSecantInf F c x) - (F b - F a)| ≤ 0 :=
    ge_of_tendsto htend_zero ((eventually_gt_atTop 0).mono fun n hn ↦ hbound n hn)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs_zero (abs_nonneg _)))

/-- **Khintchine monotone-density representation**: if `Q` is a probability measure on `ℝ` that is
Khintchine unimodal about `c`, then `Q` decomposes as
`Q {c} • Measure.dirac c + volume.withDensity (ENNReal.ofReal ∘ f_L) +
volume.withDensity (ENNReal.ofReal ∘ f_R)` where `f_L, f_R ≥ 0` are measurable densities
supported on `Set.Iio c` (`MonotoneOn`) and `Set.Ioi c` (`AntitoneOn`), respectively. -/
theorem IsUnimodalAbout.exists_density {Q : Measure ℝ} [IsProbabilityMeasure Q] {c : ℝ}
    (hQ : MeasureTheory.IsUnimodalAbout Q c) :
    ∃ f_L f_R : ℝ → ℝ,
      Measurable f_L ∧ Measurable f_R ∧
      (∀ x, 0 ≤ f_L x) ∧ (∀ x, 0 ≤ f_R x) ∧
      (∀ x, c ≤ x → f_L x = 0) ∧ (∀ x, x ≤ c → f_R x = 0) ∧
      MonotoneOn f_L (Set.Iio c) ∧ AntitoneOn f_R (Set.Ioi c) ∧
      Q = Q {c} • Measure.dirac c +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x)) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x)) := by
  let F : ℝ → ℝ := fun x ↦ Q.real (Set.Iic x)
  have hF_mono : Monotone F := fun x y hxy ↦
    measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top Q _)
  let Q_neg : Measure ℝ := Q.map (fun x : ℝ ↦ -x)
  have : IsProbabilityMeasure Q_neg :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQ_neg : MeasureTheory.IsUnimodalAbout Q_neg (-c) := IsUnimodalAbout.map_neg hQ
  let F_neg : ℝ → ℝ := fun x ↦ Q_neg.real (Set.Iic x)
  have hF_neg_mono : Monotone F_neg := fun x y hxy ↦
    measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top Q_neg _)
  let f_L : ℝ → ℝ := fun x ↦ if x < c then leftSecantInf F c x else 0
  let f_R : ℝ → ℝ := fun x ↦ if c < x then leftSecantInf F_neg (-c) (-x) else 0
  have hfL_mono : MonotoneOn f_L (Set.Iio c) := by
    intro x hx y hy hxy
    simp only [f_L, hx.out, hy.out, ↓reduceIte]
    exact leftSecantInf_mono hF_mono hQ.1 hx hy hxy
  have hfR_anti : AntitoneOn f_R (Set.Ioi c) := by
    intro x hx y hy hxy
    have hx' : -x < -c := neg_lt_neg hx.out
    have hy' : -y < -c := neg_lt_neg hy.out
    simp only [f_R, hx.out, hy.out, ↓reduceIte]
    exact leftSecantInf_mono hF_neg_mono hQ_neg.1 hy' hx' (neg_le_neg hxy)
  have hfL_nonneg : ∀ x, 0 ≤ f_L x := fun x ↦ by
    dsimp only [f_L]; split_ifs
    · exact leftSecantInf_nonneg hF_mono c x
    · exact le_rfl
  have hfR_nonneg : ∀ x, 0 ≤ f_R x := fun x ↦ by
    dsimp only [f_R]; split_ifs
    · exact leftSecantInf_nonneg hF_neg_mono (-c) (-x)
    · exact le_rfl
  have hmeas_Iio : ∀ (d : ℝ) (g : ℝ → ℝ),
      MonotoneOn g (Set.Iio d) → (∀ x, 0 ≤ g x) → (∀ x, d ≤ x → g x = 0) → Measurable g := by
    intro d g hg_mono hg_nn hg_zero
    refine measurable_of_Ioi fun r ↦ ?_
    change MeasurableSet {x | r < g x}
    by_cases hr : r < 0
    · have huniv : {x | r < g x} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ hr.trans_le (hg_nn x)
      rw [huniv]; exact MeasurableSet.univ
    · have _hr0 : 0 ≤ r := le_of_not_gt hr
      set S : Set ℝ := {x | r < g x}
      have hS_sub : S ⊆ Set.Iio d := by
        intro x hx
        by_contra hle
        have h0 := hg_zero x (le_of_not_gt hle)
        have hlt : r < g x := hx
        linarith
      have hS_up : ∀ x ∈ S, ∀ y, x ≤ y → y < d → y ∈ S := by
        intro x hx y hxy hyd
        exact lt_of_lt_of_le hx (hg_mono (hS_sub hx) hyd hxy)
      rcases Set.eq_empty_or_nonempty S with hS_empty | hS_ne
      · rw [hS_empty]; exact MeasurableSet.empty
      · by_cases hbdd : BddBelow S
        · set a : ℝ := sInf S
          have hIoo_sub : Set.Ioo a d ⊆ S := by
            intro y ⟨hay, hyd⟩
            obtain ⟨x, hxS, hxy⟩ := exists_lt_of_csInf_lt hS_ne hay
            exact hS_up x hxS y hxy.le hyd
          have hS_sub_Ico : S ⊆ Set.Ico a d := fun x hxS ↦ ⟨csInf_le hbdd hxS, hS_sub hxS⟩
          by_cases haS : a ∈ S
          · have hEq : S = Set.Ico a d :=
              Set.Subset.antisymm hS_sub_Ico fun y ⟨hay, hyd⟩ ↦ hS_up a haS y hay hyd
            rw [hEq]; exact measurableSet_Ico
          · have hEq : S = Set.Ioo a d := Set.Subset.antisymm
              (fun y hyS ↦ ⟨lt_of_le_of_ne (hS_sub_Ico hyS).1 (fun h ↦ haS (h ▸ hyS)),
                (hS_sub_Ico hyS).2⟩) hIoo_sub
            rw [hEq]; exact measurableSet_Ioo
        · have hEq : S = Set.Iio d := Set.Subset.antisymm hS_sub fun y hyd ↦ by
            have hnot : ¬ ∀ x ∈ S, y ≤ x := fun h ↦ hbdd ⟨y, h⟩
            push Not at hnot
            obtain ⟨x, hxS, hxy⟩ := hnot
            exact hS_up x hxS y hxy.le hyd
          rw [hEq]; exact measurableSet_Iio
  have hfL_meas : Measurable f_L :=
    hmeas_Iio c f_L hfL_mono hfL_nonneg fun x hx ↦ by simp [f_L, not_lt.mpr hx]
  have hfR_meas : Measurable f_R := by
    let g_R : ℝ → ℝ := fun u ↦ if u < -c then leftSecantInf F_neg (-c) u else 0
    have hgR_mono : MonotoneOn g_R (Set.Iio (-c)) := by
      intro x hx y hy hxy
      simp only [g_R, hx.out, hy.out, ↓reduceIte]
      exact leftSecantInf_mono hF_neg_mono hQ_neg.1 hx hy hxy
    have hgR_nn : ∀ u, 0 ≤ g_R u := fun u ↦ by
      dsimp only [g_R]; split_ifs
      · exact leftSecantInf_nonneg hF_neg_mono (-c) u
      · exact le_rfl
    have hgR_zero : ∀ u, -c ≤ u → g_R u = 0 := fun u hu ↦ by simp [g_R, not_lt.mpr hu]
    have heq : f_R = g_R ∘ (fun x : ℝ ↦ -x) := by
      ext x
      simp only [f_R, g_R, Function.comp_apply, neg_lt_neg_iff]
    rw [heq]
    exact (hmeas_Iio (-c) g_R hgR_mono hgR_nn hgR_zero).comp measurable_neg
  let μ_L := volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x))
  let μ_R := volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x))
  have hIoc_sub : ∀ {p q : ℝ}, p ≤ q → Q.real (Set.Ioc p q) = F q - F p := by
    intro p q hpq
    have hdisj : Disjoint (Set.Iic p) (Set.Ioc p q) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
    have hunion : Q.real (Set.Iic q) = Q.real (Set.Iic p) + Q.real (Set.Ioc p q) := by
      rw [← Set.Iic_union_Ioc_eq_Iic hpq, measureReal_union hdisj measurableSet_Ioc]
    dsimp only [F]; linarith
  have hIoc_L : ∀ {a b : ℝ}, a ≤ b → b < c → μ_L (Set.Ioc a b) = Q (Set.Ioc a b) := by
    intro a b hab hbc
    have hint_L : IntegrableOn f_L (Set.Ioc a b) volume := by
      have hmono_u : MonotoneOn f_L (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact hfL_mono.mono fun z hz ↦ hz.2.trans_lt hbc
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hmono_u.intervalIntegrable
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ fun x ↦ hfL_nonneg x),
      ← intervalIntegral.integral_of_le hab]
    have hcongr : ∫ x in a..b, f_L x = ∫ x in a..b, leftSecantInf F c x := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le hab] at hx
      simp [f_L, hx.2.trans_lt hbc]
    rw [hcongr, intervalIntegral_leftSecantInf hF_mono hQ.1 hab hbc,
      ← hIoc_sub hab, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top Q _)]
  have hIoc_R : ∀ {a b : ℝ}, c < a → a ≤ b → μ_R (Set.Ioc a b) = Q (Set.Ioc a b) := by
    intro a b hca hab
    have hint_R : IntegrableOn f_R (Set.Ioc a b) volume := by
      have hanti_u : AntitoneOn f_R (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact hfR_anti.mono fun z hz ↦ hca.trans_le hz.1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hanti_u.intervalIntegrable
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_R (ae_of_all _ fun x ↦ hfR_nonneg x),
      ← intervalIntegral.integral_of_le hab]
    have hcongr : ∫ x in a..b, f_R x = ∫ x in a..b, leftSecantInf F_neg (-c) (-x) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le hab] at hx
      simp [f_R, hca.trans hx.1]
    rw [hcongr, intervalIntegral.integral_comp_neg (fun u ↦ leftSecantInf F_neg (-c) u),
      intervalIntegral_leftSecantInf hF_neg_mono hQ_neg.1 (neg_le_neg hab) (neg_lt_neg hca)]
    have hval : ∀ y : ℝ, c < y → F_neg (-y) = 1 - F y := by
      intro y hcy
      dsimp only [F_neg, Q_neg, F]
      rw [map_measureReal_apply measurable_neg measurableSet_Iic]
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-y) = Set.Ici y := by ext x; simp
      have hatom : Q {y} = 0 := IsUnimodalAbout.measure_singleton_eq_zero hQ hcy.ne'
      have huniv : Q.real Set.univ = 1 := by simp [measureReal_def]
      rw [hpre, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, huniv]
      have hdisj : Disjoint (Set.Iio y) {y} := Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2
      have hIic : Q.real (Set.Iic y) = Q.real (Set.Iio y) := by
        rw [← Set.Iio_union_right, measureReal_union hdisj (measurableSet_singleton _)]
        simp [measureReal_def, hatom]
      rw [hIic]
    rw [hval a hca, hval b (hca.trans_le hab)]
    have hsub : 1 - F a - (1 - F b) = F b - F a := by ring
    rw [hsub, ← hIoc_sub hab, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top Q _)]
  have hIic_lt : ∀ x < c, μ_L (Set.Iic x) = Q (Set.Iic x) := by
    intro x hxc
    have hunion : (⋃ n : ℕ, Set.Ioc (x - (n : ℝ)) x) = Set.Iic x := by
      ext z; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Iic]
      refine ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (x - z)
      exact ⟨n, by linarith, hz⟩
    have hmono_seq : Monotone fun n : ℕ ↦ Set.Ioc (x - (n : ℝ)) x := fun _ _ hmn ↦
      Set.Ioc_subset_Ioc_left (by gcongr)
    have h1 := tendsto_measure_iUnion_atTop (μ := μ_L) hmono_seq
    have h2 := tendsto_measure_iUnion_atTop (μ := Q) hmono_seq
    rw [hunion] at h1 h2
    have h1' := h1.congr fun n ↦ hIoc_L (by linarith [Nat.cast_nonneg (α := ℝ) n]) hxc
    exact tendsto_nhds_unique h1' h2
  have hIio_c : μ_L (Set.Iio c) = Q (Set.Iio c) := by
    have hmono_seq : Monotone fun n : ℕ ↦ Set.Iic (c - 1 / ((n : ℝ) + 1)) := by
      intro m n hmn
      apply Set.Iic_subset_Iic.mpr
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
      linarith [one_div_le_one_div_of_le hm hle]
    have h1 := tendsto_measure_iUnion_atTop (μ := μ_L) hmono_seq
    have h2 := tendsto_measure_iUnion_atTop (μ := Q) hmono_seq
    rw [iUnion_Iic_sub_one_div_succ c] at h1 h2
    have h1' := h1.congr fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hIic_lt _ (by linarith)
    exact tendsto_nhds_unique h1' h2
  have hIoc_gt : ∀ x > c, μ_R (Set.Ioc c x) = Q (Set.Ioc c x) := by
    intro x hcx
    let u : ℕ → ℝ := fun n ↦ c + (x - c) / ((n : ℝ) + 2)
    have hu_gt : ∀ n : ℕ, c < u n := fun n ↦ by
      dsimp only [u]
      have : 0 < (x - c) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hcx) (by positivity)
      linarith
    have hu_le : ∀ n : ℕ, u n ≤ x := fun n ↦ by
      dsimp only [u]
      have h1 : (x - c) / ((n : ℝ) + 2) ≤ x - c :=
        div_le_self (sub_nonneg.mpr hcx.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hunion : (⋃ n : ℕ, Set.Ioc (u n) x) = Set.Ioc c x := by
      ext z; simp only [Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(hu_gt n).trans h1, h2⟩, fun ⟨hcz, hzx⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((x - c) / (z - c))
      refine ⟨n, ?_, hzx⟩
      dsimp only [u]
      have hzc : 0 < z - c := sub_pos.mpr hcz
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv : (x - c) / ((n : ℝ) + 2) < z - c := by
        rw [div_lt_iff₀ hn2]
        have h1 : x - c < (n : ℝ) * (z - c) := (div_lt_iff₀ hzc).mp hn
        nlinarith
      linarith
    have hsub_u : Monotone fun n : ℕ ↦ Set.Ioc (u n) x := fun m n hmn ↦
      Set.Ioc_subset_Ioc_left (by
        dsimp only [u]
        have h1 : (x - c) / ((n : ℝ) + 2) ≤ (x - c) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hcx.le) (by positivity) (by gcongr)
        linarith)
    have h1 := tendsto_measure_iUnion_atTop (μ := μ_R) hsub_u
    have h2 := tendsto_measure_iUnion_atTop (μ := Q) hsub_u
    rw [hunion] at h1 h2
    have h1' := h1.congr fun n ↦ hIoc_R (hu_gt n) (hu_le n)
    exact tendsto_nhds_unique h1' h2
  refine ⟨f_L, f_R, hfL_meas, hfR_meas, hfL_nonneg, hfR_nonneg,
    fun x hx ↦ by simp [f_L, not_lt.mpr hx],
    fun x hx ↦ by simp [f_R, not_lt.mpr hx],
    hfL_mono, hfR_anti, ?_⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hμL_zero : ∀ S : Set ℝ, MeasurableSet S → Disjoint S (Set.Iio c) → μ_L S = 0 := by
    intro S hS hdisj
    rw [withDensity_apply' _ S, setLIntegral_eq_zero_iff' hS (hfL_meas.ennreal_ofReal.aemeasurable)]
    refine ae_of_all _ fun z hz ↦ ?_
    have hz_not : ¬ z < c := fun hlt ↦ Set.disjoint_left.mp hdisj hz hlt
    simp [f_L, hz_not]
  have hμR_zero : ∀ S : Set ℝ, MeasurableSet S → Disjoint S (Set.Ioi c) → μ_R S = 0 := by
    intro S hS hdisj
    rw [withDensity_apply' _ S, setLIntegral_eq_zero_iff' hS (hfR_meas.ennreal_ofReal.aemeasurable)]
    refine ae_of_all _ fun z hz ↦ ?_
    have hz_not : ¬ c < z := fun hlt ↦ Set.disjoint_left.mp hdisj hz hlt
    simp [f_R, hz_not]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rcases lt_trichotomy x c with hxc | hxc_eq | hcx
  · have hc_not : c ∉ Set.Iic x := not_le.mpr hxc
    have hdisj_R : Disjoint (Set.Iic x) (Set.Ioi c) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt.mpr (hz1.trans hxc.le) hz2
    rw [Measure.dirac_apply' c measurableSet_Iic, Set.indicator_of_notMem hc_not,
      mul_zero, zero_add, hμR_zero _ measurableSet_Iic hdisj_R, add_zero, hIic_lt x hxc]
  · subst hxc_eq
    have hsplit : Set.Iic x = Set.Iio x ∪ {x} := Set.Iio_union_right.symm
    have hdisj_x : Disjoint (Set.Iio x) {x} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2
    have hdisj_R : Disjoint (Set.Iic x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt.mpr hz1 hz2
    have hμL_x : μ_L {x} = 0 :=
      hμL_zero {x} (measurableSet_singleton x)
        (Set.disjoint_left.mpr fun _ hz1 hz2 ↦ (lt_irrefl x) (hz1 ▸ hz2))
    rw [Measure.dirac_apply' x measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl),
      Pi.one_apply, mul_one, hμR_zero _ measurableSet_Iic hdisj_R, add_zero,
      hsplit, measure_union hdisj_x (measurableSet_singleton x),
      measure_union hdisj_x (measurableSet_singleton x), hIio_c, hμL_x, add_zero, add_comm]
  · have hsplit : Set.Iic x = Set.Iic c ∪ Set.Ioc c x := (Set.Iic_union_Ioc_eq_Iic hcx.le).symm
    have hdisj : Disjoint (Set.Iic c) (Set.Ioc c x) :=
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt.mpr hz1 hz2.1
    have hsplit_c : Set.Iic c = Set.Iio c ∪ {c} := Set.Iio_union_right.symm
    have hdisj_c : Disjoint (Set.Iio c) {c} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2
    have hμL_c : μ_L {c} = 0 :=
      hμL_zero {c} (measurableSet_singleton c)
        (Set.disjoint_left.mpr fun _ hz1 hz2 ↦ (lt_irrefl c) (hz1 ▸ hz2))
    have hμL_Ioc : μ_L (Set.Ioc c x) = 0 :=
      hμL_zero _ measurableSet_Ioc
        (Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt.mpr hz1.1.le hz2)
    have hμR_Iic : μ_R (Set.Iic c) = 0 :=
      hμR_zero _ measurableSet_Iic
        (Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt.mpr hz1 hz2)
    have hQ_split : Q (Set.Iic x) = Q (Set.Iic c) + Q (Set.Ioc c x) := by
      rw [hsplit, measure_union hdisj measurableSet_Ioc]
    have hμL_split : (volume.withDensity fun z ↦ ENNReal.ofReal (f_L z)) (Set.Iic x) =
        (volume.withDensity fun z ↦ ENNReal.ofReal (f_L z)) (Set.Iic c) +
          (volume.withDensity fun z ↦ ENNReal.ofReal (f_L z)) (Set.Ioc c x) := by
      rw [hsplit, measure_union hdisj measurableSet_Ioc]
    have hμR_split : (volume.withDensity fun z ↦ ENNReal.ofReal (f_R z)) (Set.Iic x) =
        (volume.withDensity fun z ↦ ENNReal.ofReal (f_R z)) (Set.Iic c) +
          (volume.withDensity fun z ↦ ENNReal.ofReal (f_R z)) (Set.Ioc c x) := by
      rw [hsplit, measure_union hdisj measurableSet_Ioc]
    rw [hQ_split, hμL_split, hμR_split, Measure.dirac_apply' c measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr hcx.le), Pi.one_apply, mul_one, hμR_Iic,
      hsplit_c, measure_union hdisj_c (measurableSet_singleton c),
      measure_union hdisj_c (measurableSet_singleton c), hIio_c, hμL_c, add_zero,
      hμL_Ioc, hIoc_gt x hcx]
    simp only [zero_add, add_left_comm, add_comm]

/-- **Non-vacuity witness**: the uniform probability measure on `[0, 1]` is Khintchine unimodal. -/
theorem isKhintchineUnimodal_uniformIcc :
    IsKhintchineUnimodal (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) 1
  have hf_uni : PaperLib.Statistics.IsUnimodal f := by
    refine PaperLib.Statistics.isUnimodal_iff.mpr ⟨0, ?_, ?_⟩
    · intro x _hx y hy hxy
      rcases eq_or_lt_of_le hy.out with rfl | hy_lt
      · have h0 : f 0 = 1 := Set.indicator_of_mem (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) _
        rw [h0]
        by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, hmem]
      · have hx_lt : x < 0 := hxy.trans_lt hy_lt
        simp [f, not_le.mpr hx_lt, not_le.mpr hy_lt]
    · intro x hx y _hy hxy
      rcases le_or_gt x 1 with hx_le | hx_gt
      · have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.out, hx_le⟩
        dsimp only [f]
        rw [Set.indicator_of_mem hx_mem]
        by_cases hmem : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hmem]
      · have hy_gt : 1 < y := hx_gt.trans_le hxy
        simp [f, not_le.mpr hx_gt, not_le.mpr hy_gt]
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_eq : volume.restrict (Set.Icc (0 : ℝ) 1) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    ext S hS
    rw [withDensity_apply _ hS, Measure.restrict_apply hS]
    have hcongr : ∫⁻ x in S, ENNReal.ofReal (f x) =
        ∫⁻ x in S, Set.indicator (Set.Icc (0 : ℝ) 1) 1 x :=
      setLIntegral_congr_fun hS fun x _ ↦ by
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, hx]
    rw [hcongr, lintegral_indicator_one measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
      Set.inter_comm]
  exact isKhintchineUnimodal_of_isUnimodal_density hf_uni hf_meas hf_nonneg hf_eq

end KhintchineRepresentation

end ProbabilityTheory
