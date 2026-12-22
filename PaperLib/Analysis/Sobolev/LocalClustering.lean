module

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.DeGiorgi
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Local Clustering Property for First-Order Sobolev Functions

This module proves the DiBenedetto--Gianazza--Vespri local clustering lemma for `W^{1,1}` Sobolev
functions on open cubes and Euclidean balls in $\mathbb{R}^n$ (`n ≥ 1`): if `u ≥ k` occupies at
least an `α`-fraction of the volume and `∫_{u < k} |∇u|` satisfies a scale-critical `L¹` bound,
then for any `ξ, ν ∈ (0, 1)` there exists an interior subcube (or subball) of controlled radius on
which `u ≥ ξ k` occupies at least a `(1 - ν)`-fraction of the volume.

The proof on cubes partitions `openCube c r` into `m ^ n` pairwise disjoint open subcubes covering
full Lebesgue measure, selects a dense subcube carrying at most the average sublevel gradient
mass, and applies De Giorgi's isoperimetric inequality
(`TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_convex`) at levels `ξ * k < k`. The ball
version covers `ball y (r / 2)` by a finite grid of open subcubes inside `ball y r` and reduces to
the cube theorem.

## Main declarations

* `MeasureTheory.localClustering_openCube`: local clustering on `openCube c r` with gradient bound
  on `{u < k}`.
* `MeasureTheory.localClustering_openCube_of_gradient_le`: variant assuming the full-cube `L¹`
  gradient bound.
* `MeasureTheory.localClustering_ball`: ball-to-ball local clustering via finite subcube covering.
* `MeasureTheory.localClustering_openCube_const_witness`: non-vacuity sanity witness on
  `openCube 0 1`.

## References

* Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva, *A note on the weak Harnack
  inequality for unbounded minimizers of elliptic functionals with generalized Orlicz growth*,
  arXiv:2304.04499 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section SubcubePartition

private def subcubeCenter {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (m : ℕ)
    (i : Fin n → Fin m) : Fin n → ℝ :=
  fun j ↦ c j - r + (2 * (i j : ℝ) + 1) * (r / m)

private def subcube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (m : ℕ)
    (i : Fin n → Fin m) : Opens (EuclideanSpace ℝ (Fin n)) :=
  openCube (subcubeCenter c r m i) (r / m)

private lemma subcube_le {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    (i : Fin n → Fin m) : subcube c r m i ≤ openCube c r := by
  intro x hx
  dsimp only [subcube] at hx
  rw [← SetLike.mem_coe] at hx ⊢
  have hrm : 0 < r / m := div_pos hr (Nat.cast_pos.2 hm)
  rw [mem_openCube_iff_forall hrm] at hx
  rw [mem_openCube_iff_forall hr]
  intro j
  have hxj := hx j
  have hi_nonneg : (0 : ℝ) ≤ (i j : ℕ) := Nat.cast_nonneg _
  have hi_le : ((i j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (i j).isLt
  have hlo : r / m ≤ (2 * (i j : ℝ) + 1) * (r / m) := by nlinarith
  have hhi : (2 * (i j : ℝ) + 1) * (r / m) ≤ (2 * (m : ℝ) - 1) * (r / m) := by
    gcongr; linarith
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have heq : (2 * (m : ℝ) - 1) * (r / m) = 2 * r - r / m := by field_simp [hm_ne]
  rw [abs_sub_lt_iff] at hxj ⊢
  dsimp only [subcubeCenter] at hxj
  constructor <;> linarith

private lemma pairwiseDisjoint_subcube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint fun i : Fin n → Fin m ↦
      (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  dsimp only [subcube] at hx₁ hx₂
  have hrm : 0 < r / m := div_pos hr (Nat.cast_pos.2 hm)
  rw [mem_openCube_iff_forall hrm] at hx₁ hx₂
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hdiff_ge : (1 : ℝ) ≤ |(i₁ j : ℝ) - (i₂ j : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · have : ((i₁ j : ℕ) : ℝ) + 1 ≤ (i₂ j : ℕ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((i₂ j : ℕ) : ℝ) + 1 ≤ (i₁ j : ℕ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hc_ge : 2 * (r / m) ≤ |subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j| := by
    have heq : subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j =
        2 * ((i₁ j : ℝ) - (i₂ j : ℝ)) * (r / m) := by dsimp only [subcubeCenter]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hrm]
    calc 2 * (r / m) = 2 * 1 * (r / m) := by ring
      _ ≤ 2 * |(i₁ j : ℝ) - (i₂ j : ℝ)| * (r / m) := by gcongr
  have hlt : |subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j| < 2 * (r / m) := by
    rw [show subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j =
      (x.ofLp j - subcubeCenter c r m i₂ j) - (x.ofLp j - subcubeCenter c r m i₁ j) by ring]
    exact (abs_sub _ _).trans_lt (by linarith [hx₁ j, hx₂ j])
  linarith

private lemma ae_eq_iUnion_subcube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : 0 < m) :
    (⋃ i : Fin n → Fin m, (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      (openCube c r : Set (EuclideanSpace ℝ (Fin n))) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin n → Fin m, (subcube c r m i : Set _)
  let Q : Set (EuclideanSpace ℝ (Fin n)) := (openCube c r : Set _)
  have hUQ : U ⊆ Q := iUnion_subset fun i ↦ subcube_le c hr hm i
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun i ↦ (subcube c r m i).isOpen.measurableSet
  have hrm : 0 < r / m := div_pos hr (Nat.cast_pos.2 hm)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hvolU : volume U = volume Q := by
    rw [measure_iUnion (pairwiseDisjoint_subcube c hr hm)
      fun i ↦ (subcube c r m i).isOpen.measurableSet, tsum_fintype]
    have hterm : ∀ i : Fin n → Fin m,
        volume (subcube c r m i : Set (EuclideanSpace ℝ (Fin n))) =
          ENNReal.ofReal ((2 * (r / m)) ^ n) := fun i ↦
      volume_openCube (subcubeCenter c r m i) hrm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ← ENNReal.ofReal_mul (by positivity), volume_openCube c hr, ← mul_pow]
    congr 2; field_simp [hm_ne]
  have hU_top : volume U ≠ ⊤ := by rw [hvolU, volume_openCube c hr]; exact ENNReal.ofReal_ne_top
  rw [ae_eq_set]
  exact ⟨by rw [sdiff_eq_empty.2 hUQ, measure_empty],
    by rw [measure_sdiff hUQ hU_meas.nullMeasurableSet hU_top, hvolU, tsub_self]⟩

private lemma measureReal_restrict_openCube_eq_sum {n : ℕ} (c : Fin n → ℝ) {r : ℝ}
    (hr : 0 < r) {m : ℕ} (hm : 0 < m) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) :
    (volume.restrict (openCube c r : Set (EuclideanSpace ℝ (Fin n)))).real S =
      ∑ i : Fin n → Fin m,
        (volume.restrict (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))).real S := by
  rw [Measure.restrict_congr_set (ae_eq_iUnion_subcube c hr hm).symm, measureReal_def,
    Measure.restrict_apply hS, inter_iUnion]
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin n → Fin m ↦
      S ∩ (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) :=
    (pairwiseDisjoint_subcube c hr hm).mono
      fun _ _ h ↦ h.mono inter_subset_right inter_subset_right
  have hmeas : ∀ i : Fin n → Fin m,
      MeasurableSet (S ∩ (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) := fun i ↦
    hS.inter (subcube c r m i).isOpen.measurableSet
  rw [measure_iUnion hdisj hmeas, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [measureReal_def, Measure.restrict_apply hS]
  · intro i _
    exact (measure_mono inter_subset_right |>.trans_lt (isBounded_openCube _ _).measure_lt_top).ne

private lemma setIntegral_openCube_inter_eq_sum {n : ℕ} (c : Fin n → ℝ) {r : ℝ}
    (hr : 0 < r) {m : ℕ} (hm : 0 < m) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f (openCube c r : Set (EuclideanSpace ℝ (Fin n))) volume) :
    ∫ x in (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ∩ T, f x ∂volume =
      ∑ i : Fin n → Fin m,
        ∫ x in (subcube c r m i : Set (EuclideanSpace ℝ (Fin n))) ∩ T, f x ∂volume := by
  let Q : Set (EuclideanSpace ℝ (Fin n)) := (openCube c r : Set _)
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin n → Fin m, (subcube c r m i : Set _)
  have hQT : Q ∩ T =ᵐ[volume] U ∩ T := by
    have h1 := ae_eq_set.1 (ae_eq_iUnion_subcube c hr hm)
    refine ae_eq_set.2 ⟨measure_mono_null ?_ h1.2, measure_mono_null ?_ h1.1⟩
    · exact fun _ hx ↦ ⟨hx.1.1, fun hU ↦ hx.2 ⟨hU, hx.1.2⟩⟩
    · exact fun _ hx ↦ ⟨hx.1.1, fun hQ ↦ hx.2 ⟨hQ, hx.1.2⟩⟩
  rw [setIntegral_congr_set hQT, iUnion_inter]
  have hdisj :
      ((Finset.univ : Finset (Fin n → Fin m)) : Set (Fin n → Fin m)).Pairwise
        (Function.onFun Disjoint fun i ↦
          (subcube c r m i : Set (EuclideanSpace ℝ (Fin n))) ∩ T) := fun i _ j _ hij ↦
    (pairwiseDisjoint_subcube c hr hm hij).mono inter_subset_left inter_subset_left
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n → Fin m)),
      MeasurableSet ((subcube c r m i : Set (EuclideanSpace ℝ (Fin n))) ∩ T) := fun i _ ↦
    (subcube c r m i).isOpen.measurableSet.inter hT
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n → Fin m)),
      IntegrableOn f ((subcube c r m i : Set (EuclideanSpace ℝ (Fin n))) ∩ T) volume :=
    fun i _ ↦ hf.mono_set (inter_subset_left.trans (subcube_le c hr hm i))
  simpa only [Finset.mem_univ, iUnion_true] using
    integral_biUnion_finset Finset.univ hmeas hdisj hint

end SubcubePartition

section DeGiorgiCube

private lemma deGiorgi_openCube_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (c : Fin n → ℝ) {s : ℝ} (hs : 0 < s)
    (hsub : openCube c s ≤ Ω) (u : W1p volume Ω 1) {k ξ : ℝ} (hk : 0 < k)
    (hξ : ξ ∈ Set.Ioo 0 1) :
    (1 - ξ) * k *
        (volume.restrict (openCube c s : Set (EuclideanSpace ℝ (Fin n)))).real
          {x | k ≤ W1p.value u x} *
        (volume.restrict (openCube c s : Set (EuclideanSpace ℝ (Fin n)))).real
          {x | W1p.value u x ≤ ξ * k} ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (Real.sqrt n) ^ (n + 1) *
        (2 * s) ^ (n + 1) *
        ∫ x in (openCube c s : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | W1p.value u x < k},
          ‖W1p.gradient u x‖ ∂volume := by
  let Q : Opens (EuclideanSpace ℝ (Fin n)) := openCube c s
  let nu : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Q : Set _)
  let v : W1p volume Q 1 := W1p.restrictL hsub u
  have hv : ⇑(W1p.value v) =ᵐ[nu] W1p.value u := W1p.value_restrictL_ae hsub u
  have hgv : ⇑(W1p.gradient v) =ᵐ[nu] W1p.gradient u := W1p.gradient_restrictL_ae hsub u
  have hiso := W1p.sub_mul_measureReal_mul_measureReal_le_of_convex
    (convex_openCube c s) (isBounded_openCube c s) v (mul_lt_of_lt_one_left hk hξ.2)
  have hA : nu.real {x | k ≤ W1p.value v x} = nu.real {x | k ≤ W1p.value u x} :=
    measureReal_congr (by filter_upwards [hv] with x hx; simp [hx])
  have hB : nu.real {x | W1p.value v x ≤ ξ * k} = nu.real {x | W1p.value u x ≤ ξ * k} :=
    measureReal_congr (by filter_upwards [hv] with x hx; simp [hx])
  have hS_ae : {x | ξ * k < W1p.value v x ∧ W1p.value v x < k} =ᵐ[nu]
      {x | ξ * k < W1p.value u x ∧ W1p.value u x < k} := by
    filter_upwards [hv] with x hx; simp [hx]
  have hI_eq : ∫ x in {x | ξ * k < W1p.value v x ∧ W1p.value v x < k},
        ‖W1p.gradient v x‖ ∂nu =
      ∫ x in {x | ξ * k < W1p.value u x ∧ W1p.value u x < k},
        ‖W1p.gradient u x‖ ∂nu := by
    rw [setIntegral_congr_set hS_ae]
    exact integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hgv] with x hx; rw [hx]))
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hlt_meas : MeasurableSet {x | W1p.value u x < k} :=
    measurableSet_lt hm_u measurable_const
  have hint_grad : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖) {x | W1p.value u x < k} nu :=
    ((memLp_one_iff_integrable.1 (Lp.memLp (W1p.gradient u))).norm.mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.2 hsub) le_rfl)).integrableOn
  have hI_le : ∫ x in {x | ξ * k < W1p.value u x ∧ W1p.value u x < k},
        ‖W1p.gradient u x‖ ∂nu ≤
      ∫ x in (Q : Set _) ∩ {x | W1p.value u x < k}, ‖W1p.gradient u x‖ ∂volume := by
    have hsub_set : {x | ξ * k < W1p.value u x ∧ W1p.value u x < k} ⊆ {x | W1p.value u x < k} :=
      fun _ hx ↦ hx.2
    refine (setIntegral_mono_set hint_grad (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hsub_set.eventuallySubset).trans_eq ?_
    dsimp only [nu]; rw [Measure.restrict_restrict hlt_meas, inter_comm]
  rw [hA, hB, hI_eq, finrank_euclideanSpace_fin, show k - ξ * k = (1 - ξ) * k by ring] at hiso
  have hdiam : diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (n + 1) ≤
      (Real.sqrt n) ^ (n + 1) * (2 * s) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ diam_nonneg ((diam_openCube_le c hs.le).trans_eq (by ring)) _
  have hI_nonneg : 0 ≤ ∫ x in {x | ξ * k < W1p.value u x ∧ W1p.value u x < k},
      ‖W1p.gradient u x‖ ∂nu := integral_nonneg fun _ ↦ norm_nonneg _
  refine hiso.trans ?_
  calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (n + 1) *
        ∫ x in {x | ξ * k < W1p.value u x ∧ W1p.value u x < k}, ‖W1p.gradient u x‖ ∂nu
      ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ((Real.sqrt n) ^ (n + 1) * (2 * s) ^ (n + 1)) *
          ∫ x in (Q : Set _) ∩ {x | W1p.value u x < k}, ‖W1p.gradient u x‖ ∂volume := by
        gcongr
    _ = _ := by ring

private lemma measureReal_restrict_lt_add_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_fin : volume S < ∞)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (t : ℝ) :
    (volume.restrict S).real {x | f x < t} + (volume.restrict S).real {x | t ≤ f x} =
      volume.real S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS_fin.ne
  have hge : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const hf
  have hdisj : Disjoint {x | f x < t} {x | t ≤ f x} :=
    Set.disjoint_left.2 fun _ hx1 hx2 ↦ by simp only [mem_ofPred_eq] at hx1 hx2; linarith
  have hunion : {x | f x < t} ∪ {x | t ≤ f x} = Set.univ := by ext x; simp [lt_or_ge]
  rw [← measureReal_union hdisj hge, hunion, measureReal_def, Measure.restrict_apply_univ,
    ← measureReal_def]

end DeGiorgiCube

/-- **DiBenedetto--Gianazza--Vespri local clustering lemma on open cubes.**
If `u ∈ W^{1,1}(Q(c, r))` satisfies `∫_{Q(c, r) ∩ {u < k}} |∇u| ≤ K k (2r)^{n-1}` and
`|{u ≥ k} ∩ Q(c, r)| ≥ α |Q(c, r)|`, then for any `ξ, ν ∈ (0, 1)` there exists an interior open
subcube `Q(x̄, r̄) ⊆ Q(c, r)` of radius `r̄ = δ α² ((1 - ξ) ν / max K 1) r` on which
`|{u ≥ ξ k} ∩ Q(x̄, r̄)| ≥ (1 - ν) |Q(x̄, r̄)|`. -/
theorem localClustering_openCube {n : ℕ} [NeZero n] :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (c : Fin n → ℝ) {r : ℝ}, 0 < r →
        ∀ (u : W1p volume (openCube c r) 1) {k α K ξ ν : ℝ},
          0 < k → α ∈ Set.Ioo 0 1 → 0 < K → ξ ∈ Set.Ioo 0 1 → ν ∈ Set.Ioo 0 1 →
          (∫ x in (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | W1p.value u x < k},
            ‖W1p.gradient u x‖ ∂volume ≤ K * k * (2 * r) ^ (n - 1)) →
          α * volume.real (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ≤
            (volume.restrict (openCube c r : Set (EuclideanSpace ℝ (Fin n)))).real
              {x | k ≤ W1p.value u x} →
          let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
          ∃ xBar ∈ (openCube c r : Set (EuclideanSpace ℝ (Fin n))),
            (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ⊆
              (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ∧
            (1 - ν) * volume.real (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ≤
              (volume.restrict (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n)))).real
                {x | ξ * k ≤ W1p.value u x} := by
  let A : ℝ :=
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (Real.sqrt n) ^ (n + 1)
  have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := 1 / (2 ^ (n + 4) * (A + 1))
  have hδ_pos : 0 < δ := by positivity
  have hpow16 : (16 : ℝ) ≤ 2 ^ (n + 4) :=
    (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 4 n)
  have hδ_lt : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by positivity)]; nlinarith
  refine ⟨δ, hδ_pos, hδ_lt, fun c r hr u k α K ξ ν hk hα hK hξ hν hgrad hmeas ↦ ?_⟩
  dsimp only
  let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
  have hmaxK : 1 ≤ max K 1 := le_max_right K 1
  have hK_le_max : K ≤ max K 1 := le_max_left K 1
  have h1ξ : 0 < 1 - ξ := sub_pos.2 hξ.2
  have hrBar_pos : 0 < rBar := by positivity [hα.1, hν.1]
  have hfrac_lt : δ * α ^ 2 * ((1 - ξ) * ν / max K 1) < 1 / 2 := by
    have hα1 : α ^ 2 ≤ 1 := pow_le_one₀ hα.1.le hα.2.le
    have hfac : (1 - ξ) * ν / max K 1 ≤ 1 :=
      (div_le_one (by positivity)).2 <|
        (mul_le_mul (by linarith [hξ.1]) hν.2.le hν.1.le zero_le_one).trans (by linarith)
    have hδ16 : δ ≤ 1 / 16 := by
      dsimp only [δ]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have hfac0 : 0 ≤ (1 - ξ) * ν / max K 1 :=
      div_nonneg (mul_nonneg h1ξ.le hν.1.le) (by positivity)
    exact (mul_le_mul (mul_le_mul hδ16 hα1 (by positivity) (by norm_num)) hfac hfac0
      (by norm_num)).trans_lt (by norm_num)
  have h2_lt : 2 < r / rBar := by
    rw [lt_div_iff₀ hrBar_pos]; dsimp only [rBar]
    nlinarith [mul_lt_mul_of_pos_right hfrac_lt hr]
  let m : ℕ := Nat.floor (r / rBar)
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    linarith [h2_lt.trans (Nat.lt_floor_add_one (r / rBar))]
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hdiv_lt_2m : r / rBar < 2 * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    exact (Nat.lt_floor_add_one (r / rBar)).trans_le (by linarith)
  have hrBar_le_s : rBar ≤ r / m := by
    rw [le_div_iff₀ hm_real_pos, mul_comm]
    exact (le_div_iff₀ hrBar_pos).1 (Nat.floor_le (div_pos hr hrBar_pos).le)
  have hs_pos : 0 < r / m := div_pos hr hm_real_pos
  let hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  let S_ge : Set (EuclideanSpace ℝ (Fin n)) := {x | k ≤ W1p.value u x}
  let S_lt : Set (EuclideanSpace ℝ (Fin n)) := {x | W1p.value u x < k}
  have hS_ge : MeasurableSet S_ge := measurableSet_le measurable_const hm_u
  have hS_lt : MeasurableSet S_lt := measurableSet_lt hm_u measurable_const
  let Q : Set (EuclideanSpace ℝ (Fin n)) := (openCube c r : Set _)
  let Qi : (Fin n → Fin m) → Opens (EuclideanSpace ℝ (Fin n)) := subcube c r m
  let QiS : (Fin n → Fin m) → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ (Qi i : Set _)
  have hvolQ : volume.real Q = (2 * r) ^ n := by
    rw [measureReal_def, volume_openCube c hr, ENNReal.toReal_ofReal (by positivity)]
  have hvolQi : ∀ i, volume.real (QiS i) = (2 * (r / m)) ^ n := fun i ↦ by
    dsimp only [QiS, Qi, subcube]
    rw [measureReal_def, volume_openCube (subcubeCenter c r m i) hs_pos,
      ENNReal.toReal_ofReal (by positivity)]
  have hvolQi_eq : ∀ i, volume.real (QiS i) = volume.real Q / (m : ℝ) ^ n := fun i ↦ by
    rw [hvolQi i, hvolQ, show 2 * (r / m) = (2 * r) / m by ring, div_pow]
  let G : Finset (Fin n → Fin m) := Finset.univ.filter fun i ↦
    (α / 2) * volume.real (QiS i) ≤ (volume.restrict (QiS i)).real S_ge
  have hsum_meas : (volume.restrict Q).real S_ge =
      ∑ i : Fin n → Fin m, (volume.restrict (QiS i)).real S_ge :=
    measureReal_restrict_openCube_eq_sum c hr hm_pos hS_ge
  have hGc_le : ∑ i ∈ Gᶜ, (volume.restrict (QiS i)).real S_ge ≤ (α / 2) * volume.real Q := by
    calc ∑ i ∈ Gᶜ, (volume.restrict (QiS i)).real S_ge
        ≤ ∑ i ∈ Gᶜ, (α / 2) * volume.real (QiS i) := Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_compl, Finset.mem_filter] at hi; push Not at hi
          exact (hi (Finset.mem_univ i)).le
      _ ≤ ∑ i : Fin n → Fin m, (α / 2) * volume.real (QiS i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ by positivity [hα.1])
      _ = (α / 2) * volume.real Q := by
          rw [← Finset.mul_sum]; simp_rw [hvolQi_eq, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          congr 1; field_simp [hm_real_pos.ne']
  have hG_sum_ge : (α / 2) * volume.real Q ≤ ∑ i ∈ G, (volume.restrict (QiS i)).real S_ge := by
    have h1 := Finset.sum_add_sum_compl G (fun i ↦ (volume.restrict (QiS i)).real S_ge)
    rw [← hsum_meas] at h1; linarith
  have hG_sum_le : ∑ i ∈ G, (volume.restrict (QiS i)).real S_ge ≤
      (G.card : ℝ) * (volume.real Q / (m : ℝ) ^ n) := by
    calc ∑ i ∈ G, (volume.restrict (QiS i)).real S_ge
        ≤ ∑ i ∈ G, volume.real (QiS i) := Finset.sum_le_sum fun i _ ↦ by
          rw [measureReal_def, measureReal_def, Measure.restrict_apply hS_ge]
          exact ENNReal.toReal_mono (isBounded_openCube _ _).measure_lt_top.ne
            (measure_mono inter_subset_right)
      _ = (G.card : ℝ) * (volume.real Q / (m : ℝ) ^ n) := by
          simp_rw [hvolQi_eq, Finset.sum_const, nsmul_eq_mul]
  have hG_card : (α / 2) * (m : ℝ) ^ n ≤ (G.card : ℝ) := by
    have hvolQ_pos : 0 < volume.real Q := by rw [hvolQ]; positivity
    have h1 := hG_sum_ge.trans hG_sum_le
    rw [← mul_div_assoc, mul_comm (G.card : ℝ) (volume.real Q), mul_div_assoc] at h1
    exact (le_div_iff₀ (pow_pos hm_real_pos n)).1
      (by nlinarith [div_pos hvolQ_pos (pow_pos hm_real_pos n)])
  have hG_card_pos : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity [hα.1]) hG_card
  have hint_u : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖) Q volume :=
    (memLp_one_iff_integrable.1 (Lp.memLp (W1p.gradient u))).norm
  have hsum_grad : ∑ i ∈ G, ∫ x in QiS i ∩ S_lt, ‖W1p.gradient u x‖ ∂volume ≤
      K * k * (2 * r) ^ (n - 1) := by
    calc ∑ i ∈ G, ∫ x in QiS i ∩ S_lt, ‖W1p.gradient u x‖ ∂volume
        ≤ ∑ i : Fin n → Fin m, ∫ x in QiS i ∩ S_lt, ‖W1p.gradient u x‖ ∂volume :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      _ = ∫ x in Q ∩ S_lt, ‖W1p.gradient u x‖ ∂volume :=
          (setIntegral_openCube_inter_eq_sum c hr hm_pos hS_lt hint_u).symm
      _ ≤ K * k * (2 * r) ^ (n - 1) := hgrad
  obtain ⟨i₀, hi₀_mem, hi₀_grad⟩ : ∃ i₀ ∈ G,
      ∫ x in QiS i₀ ∩ S_lt, ‖W1p.gradient u x‖ ∂volume ≤
        K * k * (2 * r) ^ (n - 1) / (G.card : ℝ) := by
    have hconst : ∑ _i ∈ G, K * k * (2 * r) ^ (n - 1) / (G.card : ℝ) =
        K * k * (2 * r) ^ (n - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hG_card_pos.ne']
    exact Finset.exists_le_of_sum_le (Finset.card_pos.1 (by exact_mod_cast hG_card_pos))
      (hsum_grad.trans_eq hconst.symm)
  have hi₀_grad' : ∫ x in QiS i₀ ∩ S_lt, ‖W1p.gradient u x‖ ∂volume ≤
      K * k * (2 * r) ^ (n - 1) / ((α / 2) * (m : ℝ) ^ n) :=
    hi₀_grad.trans (div_le_div_of_nonneg_left (by positivity) (by positivity [hα.1]) hG_card)
  have hi₀_dense : (α / 2) * volume.real (QiS i₀) ≤ (volume.restrict (QiS i₀)).real S_ge :=
    (Finset.mem_filter.1 hi₀_mem).2
  have hQi₀_sub : Qi i₀ ≤ openCube c r := subcube_le c hr hm_pos i₀
  have hDG := deGiorgi_openCube_subset (subcubeCenter c r m i₀) hs_pos hQi₀_sub u hk hξ
  have hDG' : (1 - ξ) * k * ((α / 2) * volume.real (QiS i₀)) *
        (volume.restrict (QiS i₀)).real {x | W1p.value u x ≤ ξ * k} ≤
      A * (2 * (r / m)) ^ (n + 1) * (K * k * (2 * r) ^ (n - 1) / ((α / 2) * (m : ℝ) ^ n)) := by
    have hDG0 : (1 - ξ) * k * (volume.restrict (QiS i₀)).real S_ge *
          (volume.restrict (QiS i₀)).real {x | W1p.value u x ≤ ξ * k} ≤
        A * (2 * (r / m)) ^ (n + 1) * ∫ x in QiS i₀ ∩ S_lt, ‖W1p.gradient u x‖ ∂volume := hDG
    calc _ ≤ (1 - ξ) * k * (volume.restrict (QiS i₀)).real S_ge *
          (volume.restrict (QiS i₀)).real {x | W1p.value u x ≤ ξ * k} := by gcongr
      _ ≤ _ := hDG0.trans (by gcongr)
  have hV_le_Qi : (volume.restrict (QiS i₀)).real {x | W1p.value u x ≤ ξ * k} ≤
      (4 * A * K / (α ^ 2 * (1 - ξ) * (m : ℝ))) * volume.real (QiS i₀) := by
    have hL_pos : 0 < (1 - ξ) * k * ((α / 2) * volume.real (QiS i₀)) := by
      rw [hvolQi i₀]; positivity [hα.1]
    refine ((le_div_iff₀' hL_pos).2 hDG').trans_eq ?_
    have hn1 : 1 ≤ n := NeZero.pos n
    have hpow_2r : (2 * r) ^ (n + 1) * (2 * r) ^ (n - 1) = (2 * r) ^ n * (2 * r) ^ n := by
      rw [← pow_add, show n + 1 + (n - 1) = n + n by omega, pow_add]
    rw [hvolQi i₀, show 2 * (r / m) = (2 * r) / m by ring, div_pow, div_pow, pow_succ (m : ℝ) n]
    have hne : (2 * r) ^ n ≠ 0 := (pow_pos (by positivity) n).ne'
    have hm_n_ne : (m : ℝ) ^ n ≠ 0 := (pow_pos hm_real_pos n).ne'
    calc A * ((2 * r) ^ (n + 1) / ((m : ℝ) ^ n * m)) *
          (K * k * (2 * r) ^ (n - 1) / ((α / 2) * (m : ℝ) ^ n)) /
          ((1 - ξ) * k * ((α / 2) * ((2 * r) ^ n / (m : ℝ) ^ n)))
        = (4 * A * K * ((2 * r) ^ (n + 1) * (2 * r) ^ (n - 1))) /
            ((1 - ξ) * α ^ 2 * (2 * r) ^ n * (m : ℝ) ^ n * (m : ℝ)) := by
          field_simp [hne, hα.1.ne', h1ξ.ne', hk.ne', hm_n_ne, hm_real_pos.ne']; ring
      _ = (4 * A * K / (α ^ 2 * (1 - ξ) * (m : ℝ))) * ((2 * r) ^ n / (m : ℝ) ^ n) := by
          rw [hpow_2r]
          field_simp [hne, hα.1.ne', h1ξ.ne', hm_n_ne, hm_real_pos.ne']
  let xBar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (subcubeCenter c r m i₀)
  let QBar : Opens (EuclideanSpace ℝ (Fin n)) := openCube xBar.ofLp rBar
  let QBarS : Set (EuclideanSpace ℝ (Fin n)) := (QBar : Set _)
  have hxBar_ofLp : xBar.ofLp = subcubeCenter c r m i₀ := WithLp.ofLp_toLp 2 _
  have hQBar_sub_Qi : QBarS ⊆ QiS i₀ := fun x hx ↦ by
    dsimp only [QBarS, QBar, QiS, Qi, subcube] at hx ⊢
    rw [mem_openCube_iff_forall hrBar_pos] at hx; rw [mem_openCube_iff_forall hs_pos]
    intro j; simpa only [hxBar_ofLp] using (hx j).trans_le hrBar_le_s
  have hxBar_mem_Q : xBar ∈ Q := hQi₀_sub <| by
    dsimp only [Qi, subcube]; rw [← SetLike.mem_coe, mem_openCube_iff_forall hs_pos]
    intro j; simpa only [hxBar_ofLp, sub_self, abs_zero] using hs_pos
  have hvolQi_le_QBar : volume.real (QiS i₀) ≤ 2 ^ n * volume.real QBarS := by
    have hvolQBar : volume.real QBarS = (2 * rBar) ^ n := by
      rw [measureReal_def, volume_openCube xBar.ofLp hrBar_pos,
        ENNReal.toReal_ofReal (by positivity)]
    rw [hvolQi i₀, hvolQBar, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have : r / m < 2 * rBar := by
      rw [div_lt_iff₀ hm_real_pos, mul_assoc, mul_comm rBar (m : ℝ), ← mul_assoc]
      exact (div_lt_iff₀ hrBar_pos).1 hdiv_lt_2m
    linarith
  have hinv_m : (m : ℝ)⁻¹ ≤ 2 * δ * α ^ 2 * ((1 - ξ) * ν / max K 1) := by
    have h1 : (m : ℝ)⁻¹ < (2 * rBar) / r := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hm_real_pos hr]
      linarith [(div_lt_iff₀ hrBar_pos).1 hdiv_lt_2m]
    refine h1.le.trans_eq ?_; dsimp only [rBar]; field_simp [hr.ne']
  have hcoeff_le : 4 * A * K / (α ^ 2 * (1 - ξ) * (m : ℝ)) ≤ 8 * A * δ * ν := by
    have hK_ratio : K / max K 1 ≤ 1 := (div_le_one (by positivity)).2 hK_le_max
    calc 4 * A * K / (α ^ 2 * (1 - ξ) * (m : ℝ))
        = (4 * A * K / (α ^ 2 * (1 - ξ))) * (m : ℝ)⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
      _ ≤ (4 * A * K / (α ^ 2 * (1 - ξ))) * (2 * δ * α ^ 2 * ((1 - ξ) * ν / max K 1)) := by
          gcongr
      _ = 8 * A * (K / max K 1) * δ * ν := by field_simp [hα.1.ne', h1ξ.ne']; ring
      _ ≤ 8 * A * 1 * δ * ν := by gcongr; exact hν.1.le
      _ = 8 * A * δ * ν := by ring
  have hQBar_lt : (volume.restrict QBarS).real {x | W1p.value u x < ξ * k} ≤
      ν * volume.real QBarS := by
    have h1 : (volume.restrict QBarS).real {x | W1p.value u x < ξ * k} ≤
        (volume.restrict (QiS i₀)).real {x | W1p.value u x ≤ ξ * k} := by
      have : IsFiniteMeasure (volume.restrict (QiS i₀)) :=
        isFiniteMeasure_restrict.2 (isBounded_openCube _ _).measure_lt_top.ne
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (((Measure.restrict_mono hQBar_sub_Qi le_rfl) {x | W1p.value u x < ξ * k}).trans
          (measure_mono fun _ hx ↦ by simp only [mem_ofPred_eq] at hx ⊢; exact hx.le))
    have h8 : 8 * A * δ * 2 ^ n ≤ 1 := by
      dsimp only [δ]
      have h2p : (2 : ℝ) ^ (n + 4) = 16 * 2 ^ n := by rw [pow_add]; norm_num; ring
      rw [h2p, ← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_le_one (by positivity)]
      calc 8 * A * 2 ^ n ≤ 16 * (A + 1) * 2 ^ n :=
            mul_le_mul_of_nonneg_right (by linarith only [hA_pos]) (by positivity)
        _ = 16 * 2 ^ n * (A + 1) := by ring
    calc (volume.restrict QBarS).real {x | W1p.value u x < ξ * k}
        ≤ (volume.restrict (QiS i₀)).real {x | W1p.value u x ≤ ξ * k} := h1
      _ ≤ (4 * A * K / (α ^ 2 * (1 - ξ) * (m : ℝ))) * volume.real (QiS i₀) := hV_le_Qi
      _ ≤ (8 * A * δ * ν) * (2 ^ n * volume.real QBarS) :=
          mul_le_mul hcoeff_le hvolQi_le_QBar measureReal_nonneg (by positivity [hν.1])
      _ = (8 * A * δ * 2 ^ n) * (ν * volume.real QBarS) := by ring
      _ ≤ 1 * (ν * volume.real QBarS) :=
          mul_le_mul_of_nonneg_right h8 (mul_nonneg hν.1.le measureReal_nonneg)
      _ = ν * volume.real QBarS := one_mul _
  refine ⟨xBar, hxBar_mem_Q, hQBar_sub_Qi.trans hQi₀_sub, ?_⟩
  linarith [measureReal_restrict_lt_add_le
    (isBounded_openCube xBar.ofLp rBar).measure_lt_top hm_u (ξ * k)]

/-- **Local clustering on open cubes assuming a full-cube `L¹` gradient bound.** -/
theorem localClustering_openCube_of_gradient_le {n : ℕ} [NeZero n] :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (c : Fin n → ℝ) {r : ℝ}, 0 < r →
        ∀ (u : W1p volume (openCube c r) 1) {k α K ξ ν : ℝ},
          0 < k → α ∈ Set.Ioo 0 1 → 0 < K → ξ ∈ Set.Ioo 0 1 → ν ∈ Set.Ioo 0 1 →
          (∫ x in (openCube c r : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient u x‖ ∂volume ≤ K * k * (2 * r) ^ (n - 1)) →
          α * volume.real (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ≤
            (volume.restrict (openCube c r : Set (EuclideanSpace ℝ (Fin n)))).real
              {x | k ≤ W1p.value u x} →
          let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
          ∃ xBar ∈ (openCube c r : Set (EuclideanSpace ℝ (Fin n))),
            (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ⊆
              (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ∧
            (1 - ν) * volume.real (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ≤
              (volume.restrict (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n)))).real
                {x | ξ * k ≤ W1p.value u x} := by
  obtain ⟨δ, hδ0, hδ1, hcube⟩ := localClustering_openCube (n := n)
  refine ⟨δ, hδ0, hδ1, fun c r hr u k α K ξ ν hk hα hK hξ hν hgrad hmeas ↦ ?_⟩
  have hint : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖)
      (openCube c r : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (memLp_one_iff_integrable.1 (Lp.memLp (W1p.gradient u))).norm
  exact hcube c hr u hk hα hK hξ hν
    ((setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      inter_subset_left.eventuallySubset).trans hgrad) hmeas

/-- **DiBenedetto--Gianazza--Vespri local clustering lemma on Euclidean balls.**
If `u ∈ W^{1,1}(Ω)` with `ball y r ⊆ Ω` satisfies `∫_{ball y r ∩ {u < k}} |∇u| ≤ K k r^{n-1}`
and `|{u ≥ k} ∩ ball y (r / 2)| ≥ α |ball y (r / 2)|`, then for any `ξ, ν ∈ (0, 1)` there exists
an interior subball `ball x̄ r̄ ⊆ ball y r` of radius `r̄ = δ α² ((1 - ξ) ν / max K 1) r` on which
`|{u ≥ ξ k} ∩ ball x̄ r̄| ≥ (1 - ν) |ball x̄ r̄|`. -/
theorem localClustering_ball {n : ℕ} [NeZero n] :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))} (y : EuclideanSpace ℝ (Fin n)) {r : ℝ},
        0 < r → Metric.ball y r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ (u : W1p volume Ω 1) {k α K ξ ν : ℝ},
          0 < k → α ∈ Set.Ioo 0 1 → 0 < K → ξ ∈ Set.Ioo 0 1 → ν ∈ Set.Ioo 0 1 →
          (∫ x in Metric.ball y r ∩ {x | W1p.value u x < k},
            ‖W1p.gradient u x‖ ∂volume ≤ K * k * r ^ (n - 1)) →
          α * volume.real (Metric.ball y (r / 2)) ≤
            (volume.restrict (Metric.ball y (r / 2))).real {x | k ≤ W1p.value u x} →
          let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
          ∃ xBar ∈ Metric.ball y r,
            Metric.ball xBar rBar ⊆ Metric.ball y r ∧
            (1 - ν) * volume.real (Metric.ball xBar rBar) ≤
              (volume.restrict (Metric.ball xBar rBar)).real {x | ξ * k ≤ W1p.value u x} := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hcube⟩ := localClustering_openCube (n := n)
  let N : ℕ := Nat.ceil (4 * Real.sqrt n) + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have h4sqrt_lt_N : 4 * Real.sqrt n < N := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (4 * Real.sqrt n)]
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let c_n : ℝ := ω / 2 ^ n
  have hc_pos : 0 < c_n := by positivity
  have hc_le : c_n ≤ 1 := (div_le_one (by positivity)).2 (real_volume_ball_unit_le_two_pow n)
  let δ : ℝ := δ₀ * c_n ^ 3 / (2 * (N : ℝ) ^ n)
  have hδ_pos : 0 < δ := by positivity
  have hN_pow_ge : (1 : ℝ) ≤ (N : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hδ_lt : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hc_pos.le hc_le) hδ₀_pos.le]
  refine ⟨δ, hδ_pos, hδ_lt, fun {Ω} y r hr hball u k α K ξ ν hk hα hK hξ hν hgrad hmeas ↦ ?_⟩
  dsimp only
  let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
  let r2 : ℝ := r / 2; have hr2_pos : 0 < r2 := half_pos hr
  let s : ℝ := r2 / N; have hs_pos : 0 < s := div_pos hr2_pos hN_real_pos
  have h2s_eq : 2 * s = r / N := by dsimp only [s, r2]; ring
  let B_half : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball y r2
  have hB_half_sub : B_half ⊆ (openCube y.ofLp r2 : Set _) := ball_subset_openCube_ofLp y r2
  let hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hS_ge : MeasurableSet {x | k ≤ W1p.value u x} := measurableSet_le measurable_const hm_u
  let S_lt : Set (EuclideanSpace ℝ (Fin n)) := {x | W1p.value u x < k}
  have hS_lt : MeasurableSet S_lt := measurableSet_lt hm_u measurable_const
  let Qi : (Fin n → Fin N) → Opens (EuclideanSpace ℝ (Fin n)) := subcube y.ofLp r2 N
  let QiS : (Fin n → Fin N) → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ (Qi i : Set _)
  have hvolB_half : volume.real B_half = ω * r2 ^ n := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume y hr2_pos, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]; rfl
  have hmeas_split : (volume.restrict B_half).real {x | k ≤ W1p.value u x} =
      ∑ i : Fin n → Fin N,
        (volume.restrict (QiS i)).real (B_half ∩ {x | k ≤ W1p.value u x}) := by
    have heq : (volume.restrict B_half).real {x | k ≤ W1p.value u x} =
        (volume.restrict (openCube y.ofLp r2 : Set _)).real
          (B_half ∩ {x | k ≤ W1p.value u x}) := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply hS_ge,
        Measure.restrict_apply (measurableSet_ball.inter hS_ge)]
      congr 2; ext x
      exact ⟨fun hx ↦ ⟨⟨hx.2, hx.1⟩, hB_half_sub hx.2⟩, fun hx ↦ ⟨hx.1.2, hx.1.1⟩⟩
    rw [heq]
    exact measureReal_restrict_openCube_eq_sum y.ofLp hr2_pos hN_pos
      (measurableSet_ball.inter hS_ge)
  have hsum_ge : ∑ _i : Fin n → Fin N, (α * volume.real B_half) / (N : ℝ) ^ n ≤
      ∑ i : Fin n → Fin N, (volume.restrict (QiS i)).real (B_half ∩ {x | k ≤ W1p.value u x}) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ (pow_pos hN_real_pos n).ne']
    exact hmeas.trans_eq hmeas_split
  have : Nonempty (Fin n → Fin N) := ⟨fun _ ↦ ⟨0, hN_pos⟩⟩
  obtain ⟨i₀, _, hi₀_ge⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_ge
  have hB_pos : 0 < volume.real B_half := by rw [hvolB_half]; positivity
  have hi₀_ne : (QiS i₀ ∩ B_half).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinter : (B_half ∩ {x | k ≤ W1p.value u x}) ∩ QiS i₀ = ∅ := by
      ext x; exact ⟨fun hx ↦ (Set.eq_empty_iff_forall_notMem.1 hemp x) ⟨hx.2, hx.1.1⟩,
        fun hx ↦ hx.elim⟩
    have h0 : (volume.restrict (QiS i₀)).real (B_half ∩ {x | k ≤ W1p.value u x}) = 0 := by
      rw [measureReal_def, Measure.restrict_apply (measurableSet_ball.inter hS_ge), hinter,
        measure_empty, ENNReal.toReal_zero]
    have : 0 < α * volume.real B_half / (N : ℝ) ^ n := by positivity [hα.1]
    linarith
  obtain ⟨z, hz_Qi, hz_B⟩ := hi₀_ne
  have hQi_sub_ball : QiS i₀ ⊆ Metric.ball y r := fun x hx ↦ by
    have h2sqrt_s : 2 * Real.sqrt n * s < r / 4 := by
      dsimp only [s, r2]
      calc 2 * Real.sqrt n * (r / 2 / N) = Real.sqrt n * r / N := by ring
        _ < Real.sqrt n * r / (4 * Real.sqrt n) := by gcongr
        _ = r / 4 := by field_simp [(Real.sqrt_pos.2 hn_pos).ne']
    rw [Metric.mem_ball]
    have hz_lt : dist z y < r / 2 := Metric.mem_ball.1 hz_B
    linarith [dist_triangle x z y, (dist_lt_of_mem_openCube hx hz_Qi).trans h2sqrt_s]
  let v : W1p volume (Qi i₀) 1 := W1p.restrictL (hQi_sub_ball.trans hball) u
  have hv_ae : ⇑(W1p.value v) =ᵐ[volume.restrict (QiS i₀)] W1p.value u :=
    W1p.value_restrictL_ae (hQi_sub_ball.trans hball) u
  have hgv_ae : ⇑(W1p.gradient v) =ᵐ[volume.restrict (QiS i₀)] W1p.gradient u :=
    W1p.gradient_restrictL_ae (hQi_sub_ball.trans hball) u
  let α' : ℝ := c_n * α; let K' : ℝ := (N : ℝ) ^ (n - 1) * max K 1; let ν' : ℝ := c_n * ν
  have hα' : α' ∈ Set.Ioo 0 1 := ⟨by positivity [hα.1],
    (mul_le_mul_of_nonneg_right hc_le hα.1.le).trans_lt (by linarith [hα.2])⟩
  have hν' : ν' ∈ Set.Ioo 0 1 := ⟨by positivity [hν.1],
    (mul_le_mul_of_nonneg_right hc_le hν.1.le).trans_lt (by linarith [hν.2])⟩
  have hmaxK' : max K' 1 = K' := max_eq_left
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)))
      (le_max_right K 1))
  have hv_grad_eq : ∫ x in QiS i₀ ∩ {x | W1p.value v x < k}, ‖W1p.gradient v x‖ ∂volume =
      ∫ x in QiS i₀ ∩ S_lt, ‖W1p.gradient u x‖ ∂volume := by
    have hm_v : Measurable (W1p.value v : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value v)).measurable
    have hlt_ae : {x | W1p.value v x < k} =ᵐ[volume.restrict (QiS i₀)] S_lt := by
      filter_upwards [hv_ae] with x hx; simp [S_lt, hx]
    rw [inter_comm _ {x | W1p.value v x < k},
      ← Measure.restrict_restrict (measurableSet_lt hm_v measurable_const),
      inter_comm _ S_lt, ← Measure.restrict_restrict hS_lt, setIntegral_congr_set hlt_ae]
    exact integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hgv_ae] with x hx; rw [hx]))
  have hv_grad_le : ∫ x in QiS i₀ ∩ {x | W1p.value v x < k}, ‖W1p.gradient v x‖ ∂volume ≤
      K' * k * (2 * s) ^ (n - 1) := by
    have hint_B : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖) (Metric.ball y r) volume :=
      (memLp_one_iff_integrable.1 (Lp.memLp (W1p.gradient u))).norm.mono_measure
        (Measure.restrict_mono hball le_rfl)
    have hmono := setIntegral_mono_set (hint_B.mono_set inter_subset_left)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (inter_subset_inter_left S_lt hQi_sub_ball).eventuallySubset
    have hrhs_eq : K' * k * (2 * s) ^ (n - 1) = max K 1 * k * r ^ (n - 1) := by
      dsimp only [K']; rw [h2s_eq, div_pow]; field_simp [(pow_pos hN_real_pos _).ne']
    rw [hv_grad_eq, hrhs_eq]
    exact (hmono.trans hgrad).trans (by gcongr; exact le_max_left K 1)
  have hv_meas_ge : α' * volume.real (QiS i₀) ≤
      (volume.restrict (QiS i₀)).real {x | k ≤ W1p.value v x} := by
    have hvolQi : volume.real (QiS i₀) = (r / N) ^ n := by
      dsimp only [QiS, Qi, subcube]
      rw [measureReal_def, volume_openCube (subcubeCenter y.ofLp r2 N i₀) hs_pos,
        ENNReal.toReal_ofReal (by positivity), h2s_eq]
    have hα'_eq : α' * volume.real (QiS i₀) = (α * volume.real B_half) / (N : ℝ) ^ n := by
      rw [hvolQi, hvolB_half]; dsimp only [α', c_n, r2]; rw [div_pow, div_pow]; ring
    have : IsFiniteMeasure (volume.restrict (QiS i₀)) :=
      isFiniteMeasure_restrict.2 (isBounded_openCube _ _).measure_lt_top.ne
    have hcongr_v : (volume.restrict (QiS i₀)).real {x | k ≤ W1p.value u x} =
        (volume.restrict (QiS i₀)).real {x | k ≤ W1p.value v x} :=
      measureReal_congr (by filter_upwards [hv_ae] with x hx; simp [hx])
    exact hα'_eq ▸ hi₀_ge.trans ((measureReal_mono inter_subset_right).trans_eq hcongr_v)
  obtain ⟨xBar, hxBar_Qi, hQBar_sub_Qi, hQBar_meas⟩ :=
    hcube (subcubeCenter y.ofLp r2 N i₀) hs_pos v hk hα' (by positivity) hξ hν'
      hv_grad_le hv_meas_ge
  have hrBar_eq : δ₀ * α' ^ 2 * ((1 - ξ) * ν' / max K' 1) * s = rBar := by
    have hn_sub : (N : ℝ) ^ (n - 1) * (N : ℝ) = (N : ℝ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n)]
    rw [hmaxK']; dsimp only [rBar, δ, α', ν', K', s, r2]; rw [← hn_sub]
    field_simp [(by positivity : (0 : ℝ) < max K 1).ne',
      (pow_pos hN_real_pos _).ne', hN_real_pos.ne']
  rw [hrBar_eq] at hQBar_sub_Qi hQBar_meas
  let QBar : Set (EuclideanSpace ℝ (Fin n)) := (openCube xBar.ofLp rBar : Set _)
  let BBar : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball xBar rBar
  have hBBar_sub_QBar : BBar ⊆ QBar := ball_subset_openCube_ofLp xBar rBar
  have hrBar_pos : 0 < rBar := by have := sub_pos.2 hξ.2; positivity [hα.1, hν.1]
  have hm_v : Measurable (W1p.value v : _ → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hQBar_lt : (volume.restrict QBar).real {x | W1p.value v x < ξ * k} ≤
      ν' * volume.real QBar := by
    dsimp only [QBar]
    have hadd := measureReal_restrict_lt_add_le
      (isBounded_openCube xBar.ofLp rBar).measure_lt_top hm_v (ξ * k)
    rw [sub_mul, one_mul] at hQBar_meas
    exact (eq_sub_of_add_eq hadd).trans_le (sub_le_comm.1 hQBar_meas)
  have hvol_ratio : volume.real QBar = (1 / c_n) * volume.real BBar := by
    have h1 : volume.real QBar = (2 * rBar) ^ n := by
      rw [measureReal_def, volume_openCube xBar.ofLp hrBar_pos,
        ENNReal.toReal_ofReal (by positivity)]
    have h2 : volume.real BBar = ω * rBar ^ n := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume xBar hrBar_pos,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        mul_comm]; rfl
    rw [h1, h2]; dsimp only [c_n]; rw [mul_pow]; field_simp [hω_pos.ne']
  have hBBar_lt : (volume.restrict BBar).real {x | W1p.value u x < ξ * k} ≤
      ν * volume.real BBar := by
    have hres := Measure.restrict_mono (hBBar_sub_QBar.trans hQBar_sub_Qi) le_rfl (μ := volume)
    have hcongr : (volume.restrict BBar).real {x | W1p.value u x < ξ * k} =
        (volume.restrict BBar).real {x | W1p.value v x < ξ * k} :=
      measureReal_congr
        (by filter_upwards [hv_ae.filter_mono (ae_mono hres)] with x hx; simp [hx])
    have : IsFiniteMeasure (volume.restrict QBar) :=
      isFiniteMeasure_restrict.2 (isBounded_openCube _ _).measure_lt_top.ne
    have hmono : (volume.restrict BBar).real {x | W1p.value v x < ξ * k} ≤
        (volume.restrict QBar).real {x | W1p.value v x < ξ * k} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (Measure.restrict_mono hBBar_sub_QBar le_rfl _)
    calc (volume.restrict BBar).real {x | W1p.value u x < ξ * k}
        ≤ (volume.restrict QBar).real {x | W1p.value v x < ξ * k} := hcongr.trans_le hmono
      _ ≤ (c_n * ν) * ((1 / c_n) * volume.real BBar) := hQBar_lt.trans_eq (by rw [hvol_ratio])
      _ = ν * volume.real BBar := by field_simp [hc_pos.ne']
  refine ⟨xBar, hQi_sub_ball hxBar_Qi, hBBar_sub_QBar.trans (hQBar_sub_Qi.trans hQi_sub_ball), ?_⟩
  have hadd := measureReal_restrict_lt_add_le
    (measure_ball_lt_top (x := xBar) (r := rBar)) hm_u (ξ * k)
  rw [sub_mul, one_mul]
  exact sub_le_comm.1 ((eq_sub_of_add_eq hadd).symm.trans_le hBBar_lt)

/-- **Non-vacuity sanity witness on the unit cube**: for every `n ≥ 1`, the constant Sobolev
function `1` on `openCube 0 1` satisfies the hypotheses of
`MeasureTheory.localClustering_openCube` at level `k = 1`, yielding a concrete interior subcube
with full measure density `≥ 1 - ν` above `ξ * 1`. -/
theorem localClustering_openCube_const_witness {n : ℕ} [NeZero n] :
    ∃ (δ : ℝ) (u : W1p volume (openCube (0 : Fin n → ℝ) 1) 1),
      0 < δ ∧ δ < 1 ∧
      (∀ᵐ x ∂volume.restrict (openCube (0 : Fin n → ℝ) 1 : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value u x = 1) ∧
      let Q : Set (EuclideanSpace ℝ (Fin n)) := (openCube (0 : Fin n → ℝ) 1 : Set _)
      let rBar : ℝ := δ * (1 / 2 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) * (1 / 2) / max 1 1) * 1
      ∃ xBar ∈ Q,
        (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ⊆ Q ∧
        (1 - (1 / 2 : ℝ)) *
            volume.real (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ≤
          (volume.restrict (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n)))).real
            {x | (1 / 2 : ℝ) * 1 ≤ W1p.value u x} := by
  obtain ⟨δ, hδ0, hδ1, hcube⟩ := localClustering_openCube (n := n)
  let Q := openCube (0 : Fin n → ℝ) 1
  have : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 (isBounded_openCube 0 1).measure_lt_top.ne
  let u : W1p volume Q 1 := W1p.const 1
  have hval1 : ⇑(W1p.value u) =ᵐ[volume.restrict (Q : Set _)] fun _ ↦ (1 : ℝ) := by
    rw [W1p.value_const]; exact Lp.coeFn_const 1 _ (1 : ℝ)
  have hgrad : ∫ x in (Q : Set _) ∩ {x | W1p.value u x < 1},
      ‖W1p.gradient u x‖ ∂volume ≤ (1 : ℝ) * 1 * (2 * 1) ^ (n - 1) := by
    have h0 : ⇑(W1p.gradient u) =ᵐ[volume.restrict (Q : Set _)] 0 := by
      rw [W1p.gradient_const]; exact Lp.coeFn_zero _ _ _
    rw [inter_comm, ← Measure.restrict_restrict
      (measurableSet_lt (Lp.stronglyMeasurable (W1p.value u)).measurable measurable_const),
      integral_eq_zero_of_ae (by filter_upwards [ae_restrict_of_ae h0] with x hx; simp [hx])]
    positivity
  have hmeas : (1 / 2 : ℝ) * volume.real (Q : Set (EuclideanSpace ℝ (Fin n))) ≤
      (volume.restrict (Q : Set _)).real {x | (1 : ℝ) ≤ W1p.value u x} := by
    have hset : {x | (1 : ℝ) ≤ W1p.value u x} =ᵐ[volume.restrict (Q : Set _)] Set.univ := by
      filter_upwards [hval1] with x hx; simp [hx]
    rw [measureReal_congr hset, measureReal_def (μ := volume.restrict _),
      Measure.restrict_apply_univ, ← measureReal_def]
    linarith [measureReal_nonneg (μ := volume) (s := (Q : Set (EuclideanSpace ℝ (Fin n))))]
  exact ⟨δ, u, hδ0, hδ1, hval1, hcube 0 one_pos u one_pos ⟨by norm_num, by norm_num⟩ one_pos
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hgrad hmeas⟩

end MeasureTheory
