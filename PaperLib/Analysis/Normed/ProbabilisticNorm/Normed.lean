module

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Canonical Normed Realizations of Probabilistic Normed Spaces

This module constructs the canonical probabilistic norms induced by an ordinary normed vector space,
proves their convergence equivalences, and supplies concrete non-vacuity and separation witnesses on
`ℝ`, `EuclideanSpace ℝ (Fin 2)`, and `lp (fun _ : ℕ ↦ ℝ) 2`:

1. **Standard normed probabilistic norm** (`PaperLib.ProbabilisticNorm.normProbNorm`):
   `ϑ x t = t / (t + ‖x‖)` for `t > 0` and `0` for `t ≤ 0`, forming a probabilistic normed space
   under the Gödel t-norm `TNorm.godel`.
2. **Heaviside probabilistic norm** (`PaperLib.ProbabilisticNorm.heavisideProbNorm`):
   `ϑ x t = 1` for `t > ‖x‖` and `0` for `t ≤ ‖x‖`, likewise forming a probabilistic normed space
   under `TNorm.godel`.
3. **Product-coordinate probabilistic norm and separation witnesses**
   (`PaperLib.ProbabilisticNorm.prodProbNorm2`): a genuine `TNorm.product`-probabilistic norm on
   `EuclideanSpace ℝ (Fin 2)` failing the Gödel triangle inequality, together with non-vacuity and
   distinctness witnesses on `ℝ`, `EuclideanSpace ℝ (Fin 2)`, and `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `PaperLib.ProbabilisticNorm.normProbNorm`, `PaperLib.ProbabilisticNorm.normProbNorm_def`,
  `PaperLib.ProbabilisticNorm.normProbNorm_apply`,
  `PaperLib.ProbabilisticNorm.normProbNorm_of_nonpos`,
  `PaperLib.ProbabilisticNorm.normProbNorm_of_pos`,
  `PaperLib.ProbabilisticNorm.one_sub_lt_normProbNorm_iff`,
  `PaperLib.ProbabilisticNorm.normProbNorm_le_one_sub_iff`,
  `PaperLib.ProbabilisticNorm.instIsProbabilisticNormNormProbNormGodel`,
  `PaperLib.ProbabilisticNorm.tendsto_normProbNorm_iff`.
- `PaperLib.ProbabilisticNorm.heavisideProbNorm`,
  `PaperLib.ProbabilisticNorm.heavisideProbNorm_def`,
  `PaperLib.ProbabilisticNorm.heavisideProbNorm_apply`,
  `PaperLib.ProbabilisticNorm.heavisideProbNorm_of_lt`,
  `PaperLib.ProbabilisticNorm.heavisideProbNorm_of_le`,
  `PaperLib.ProbabilisticNorm.one_sub_lt_heavisideProbNorm_iff`,
  `PaperLib.ProbabilisticNorm.one_sub_le_heavisideProbNorm_iff`,
  `PaperLib.ProbabilisticNorm.instIsProbabilisticNormHeavisideProbNormGodel`,
  `PaperLib.ProbabilisticNorm.tendsto_heavisideProbNorm_iff`.
- `PaperLib.ProbabilisticNorm.prodProbNorm2`,
  `PaperLib.ProbabilisticNorm.isProbabilisticNorm_prodProbNorm2_product`,
  `PaperLib.ProbabilisticNorm.not_isProbabilisticNorm_prodProbNorm2_godel`, and concrete space
  witnesses on `ℝ`, `EuclideanSpace ℝ (Fin 2)`, and `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Rahul Mondal, Nesar Hossain, *Rough Statistical Convergence of Double Sequences in
  Probabilistic Normed Spaces*, arXiv:2302.11142 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal

namespace PaperLib.ProbabilisticNorm

/-! ### Canonical Standard Normed Probabilistic Norm -/

/-- The canonical standard probabilistic norm induced by a seminormed group `X`, given by
`t / (t + ‖x‖)` for `t > 0` and `0` for `t ≤ 0`. -/
@[expose]
noncomputable def normProbNorm (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t / (t + ‖x‖)

/-- Definitional unfolding of `normProbNorm`. -/
theorem normProbNorm_def (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) :
    normProbNorm X x t = if t ≤ 0 then 0 else t / (t + ‖x‖) :=
  rfl

/-- Pointwise evaluation formula for `normProbNorm`. -/
@[simp, grind =]
lemma normProbNorm_apply (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) :
    normProbNorm X x t = if t ≤ 0 then 0 else t / (t + ‖x‖) :=
  rfl

/-- For `t ≤ 0`, `normProbNorm X x t` equals `0`. -/
theorem normProbNorm_of_nonpos {X : Type*} [SeminormedAddCommGroup X] (x : X) {t : ℝ}
    (ht : t ≤ 0) : normProbNorm X x t = 0 := by
  simp [ht]

/-- For `0 < t`, `normProbNorm X x t` equals `t / (t + ‖x‖)`. -/
theorem normProbNorm_of_pos {X : Type*} [SeminormedAddCommGroup X] (x : X) {t : ℝ}
    (ht : 0 < t) : normProbNorm X x t = t / (t + ‖x‖) := by
  simp [not_le.mpr ht]

/-- Strict threshold characterization for `normProbNorm`: for `t > 0` and `lam < 1`,
`1 - lam < normProbNorm X x t` holds if and only if `‖x‖ < lam * t / (1 - lam)`. -/
theorem one_sub_lt_normProbNorm_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (ht : 0 < t) (hlam : lam < 1) :
    1 - lam < normProbNorm X x t ↔ ‖x‖ < lam * t / (1 - lam) := by
  rw [normProbNorm_of_pos x ht]
  have hden1 : 0 < t + ‖x‖ := add_pos_of_pos_of_nonneg ht (norm_nonneg x)
  have hden2 : 0 < 1 - lam := sub_pos.mpr hlam
  rw [lt_div_iff₀ hden1, lt_div_iff₀' hden2]
  constructor <;> intro h <;> nlinarith

/-- Non-strict upper threshold characterization for `normProbNorm`: for `t > 0` and `lam < 1`,
`normProbNorm X x t ≤ 1 - lam` holds if and only if `lam * t / (1 - lam) ≤ ‖x‖`. -/
theorem normProbNorm_le_one_sub_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (ht : 0 < t) (hlam : lam < 1) :
    normProbNorm X x t ≤ 1 - lam ↔ lam * t / (1 - lam) ≤ ‖x‖ := by
  rw [← not_lt, one_sub_lt_normProbNorm_iff ht hlam, not_lt]

/-- Non-strict lower threshold characterization for `normProbNorm`: for `t > 0` and `lam < 1`,
`1 - lam ≤ normProbNorm X x t` holds if and only if `‖x‖ ≤ lam * t / (1 - lam)`. -/
theorem one_sub_le_normProbNorm_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (ht : 0 < t) (hlam : lam < 1) :
    1 - lam ≤ normProbNorm X x t ↔ ‖x‖ ≤ lam * t / (1 - lam) := by
  rw [normProbNorm_of_pos x ht]
  have hden1 : 0 < t + ‖x‖ := add_pos_of_pos_of_nonneg ht (norm_nonneg x)
  have hden2 : 0 < 1 - lam := sub_pos.mpr hlam
  rw [le_div_iff₀ hden1, le_div_iff₀' hden2]
  constructor <;> intro h <;> nlinarith

private lemma isProbDistFun_normProbNorm {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    IsProbDistFun (normProbNorm X x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [normProbNorm_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact div_nonneg (by linarith) (add_nonneg (by linarith) (norm_nonneg x))
    · linarith
    · have ha_pos : 0 < a := lt_of_not_ge ha
      have hb_pos : 0 < b := lt_of_not_ge hb
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg ha_pos (norm_nonneg x))
        (add_pos_of_pos_of_nonneg hb_pos (norm_nonneg x))]
      nlinarith [norm_nonneg x]
  · intro t
    by_cases ht : t ≤ 0
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        exact normProbNorm_of_nonpos x (le_trans hs ht)
      · exact normProbNorm_of_nonpos x ht
    · have ht_pos : 0 < t := lt_of_not_ge ht
      have hne : t + ‖x‖ ≠ 0 := (add_pos_of_pos_of_nonneg ht_pos (norm_nonneg x)).ne'
      have hcont : ContinuousAt (fun s : ℝ ↦ s / (s + ‖x‖)) t :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) hne
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with s hs
        exact normProbNorm_of_pos x hs
      · exact normProbNorm_of_pos x ht_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
    exact (normProbNorm_of_nonpos x ht).symm
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ 1 - ‖x‖ / (t + ‖x‖))
        Filter.atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact Filter.tendsto_atTop_add_const_right Filter.atTop ‖x‖ Filter.tendsto_id
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hne : t + ‖x‖ ≠ 0 := (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).ne'
    rw [normProbNorm_of_pos x ht]
    field_simp [hne]
    ring

private lemma normProbNorm_triangle_godel {X : Type*} [SeminormedAddCommGroup X]
    (x y : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min (normProbNorm X x t) (normProbNorm X y s) ≤ normProbNorm X (x + y) (s + t) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [normProbNorm_of_nonpos y le_rfl, zero_add]
    have hx_nonneg : 0 ≤ normProbNorm X x t := (isProbDistFun_normProbNorm x).nonneg t
    rw [min_eq_right hx_nonneg]
    exact (isProbDistFun_normProbNorm (x + y)).nonneg t
  · by_cases ht0 : t = 0
    · subst ht0
      simp only [normProbNorm_of_nonpos x le_rfl, add_zero]
      have hy_nonneg : 0 ≤ normProbNorm X y s := (isProbDistFun_normProbNorm y).nonneg s
      rw [min_eq_left hy_nonneg]
      exact (isProbDistFun_normProbNorm (x + y)).nonneg s
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hst_pos : 0 < s + t := add_pos hs_pos ht_pos
      rw [normProbNorm_of_pos (x + y) hst_pos]
      set m : ℝ := min (normProbNorm X x t) (normProbNorm X y s)
      have hm_le_x : m ≤ t / (t + ‖x‖) :=
        (min_le_left _ _).trans_eq (normProbNorm_of_pos x ht_pos)
      have hm_le_y : m ≤ s / (s + ‖y‖) :=
        (min_le_right _ _).trans_eq (normProbNorm_of_pos y hs_pos)
      have hm_nonneg : 0 ≤ m := le_min
        ((isProbDistFun_normProbNorm x).nonneg t) ((isProbDistFun_normProbNorm y).nonneg s)
      have hx_mul : m * (t + ‖x‖) ≤ t :=
        (le_div_iff₀ (add_pos_of_pos_of_nonneg ht_pos (norm_nonneg x))).mp hm_le_x
      have hy_mul : m * (s + ‖y‖) ≤ s :=
        (le_div_iff₀ (add_pos_of_pos_of_nonneg hs_pos (norm_nonneg y))).mp hm_le_y
      have hxy_norm : m * ‖x + y‖ ≤ m * (‖x‖ + ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le x y) hm_nonneg
      rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hst_pos (norm_nonneg (x + y)))]
      linarith

/-- Any real normed vector space `X` equipped with `normProbNorm X` forms a Šerstnev probabilistic
normed space under the Gödel t-norm `TNorm.godel`. -/
instance instIsProbabilisticNormNormProbNormGodel (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsProbabilisticNorm (normProbNorm X) TNorm.godel where
  distFun := isProbDistFun_normProbNorm
  continuous_tNorm := PaperLib.TNorm.isContinuous_godel
  map_zero_param x := normProbNorm_of_nonpos x le_rfl
  forall_pos_eq_one_iff x := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 := h 1 one_pos
      rw [normProbNorm_of_pos x one_pos, div_eq_one_iff_eq
        (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'] at h1
      exact norm_eq_zero.mp (by linarith)
    · rintro rfl t ht
      rw [normProbNorm_of_pos 0 ht, norm_zero, add_zero, div_self ht.ne']
  smul_apply α hα x {t} ht := by
    have hα_pos : 0 < |α| := abs_pos.mpr hα
    have hdiv_pos : 0 < t / |α| := div_pos ht hα_pos
    rw [normProbNorm_of_pos (α • x) ht, normProbNorm_of_pos x hdiv_pos, norm_smul, Real.norm_eq_abs]
    field_simp [hα_pos.ne']
  triangle x y {s t} hs ht := by
    simpa [TNorm.coe_godel] using normProbNorm_triangle_godel x y hs ht

/-- Filter convergence in `normProbNorm X` coincides with convergence in the normed topology of
`X`. -/
theorem tendsto_normProbNorm_iff {X : Type*} [SeminormedAddCommGroup X]
    {α : Type*} {F : Filter α} {u : α → X} {ξ : X} :
    (∀ t > 0, Filter.Tendsto (fun n ↦ normProbNorm X (u n - ξ) t) F (𝓝 1)) ↔
      Filter.Tendsto u F (𝓝 ξ) := by
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun hu t ht ↦ ?_⟩
  · let lam : ℝ := ε / (ε + 1)
    have hlam_pos : 0 < lam := div_pos hε (by linarith)
    have hlam_lt : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1 : 1 - lam < (1 : ℝ) := by linarith
    have hev : ∀ᶠ n in F, 1 - lam < normProbNorm X (u n - ξ) 1 :=
      (h 1 one_pos) (IsOpen.mem_nhds isOpen_Ioi h1)
    refine hev.mono fun n hn ↦ ?_
    rw [dist_eq_norm]
    have hbound := (one_sub_lt_normProbNorm_iff one_pos hlam_lt).mp hn
    have hε_eq : lam * 1 / (1 - lam) = ε := by
      dsimp only [lam]
      field_simp [(by linarith : ε + 1 ≠ 0)]
      ring
    rwa [hε_eq] at hbound
  · have hnorm : Filter.Tendsto (fun n ↦ ‖u n - ξ‖) F (𝓝 0) := by
      simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hu
    have hdiv : Filter.Tendsto (fun n ↦ t / (t + ‖u n - ξ‖)) F (𝓝 (t / (t + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hnorm) (by linarith)
    rw [add_zero, div_self ht.ne'] at hdiv
    refine hdiv.congr' (Filter.Eventually.of_forall fun n ↦ (normProbNorm_of_pos (u n - ξ) ht).symm)

/-! ### Canonical Heaviside Probabilistic Norm -/

/-- The canonical Heaviside probabilistic norm induced by a seminormed group `X`, equal to `1`
when `‖x‖ < t` and `0` when `t ≤ ‖x‖`. -/
@[expose]
noncomputable def heavisideProbNorm (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) : ℝ :=
  if ‖x‖ < t then 1 else 0

/-- Definitional unfolding of `heavisideProbNorm`. -/
theorem heavisideProbNorm_def (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) :
    heavisideProbNorm X x t = if ‖x‖ < t then 1 else 0 :=
  rfl

/-- Pointwise evaluation formula for `heavisideProbNorm`. -/
@[simp, grind =]
lemma heavisideProbNorm_apply (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) :
    heavisideProbNorm X x t = if ‖x‖ < t then 1 else 0 :=
  rfl

/-- For `‖x‖ < t`, `heavisideProbNorm X x t` equals `1`. -/
theorem heavisideProbNorm_of_lt {X : Type*} [SeminormedAddCommGroup X] {x : X} {t : ℝ}
    (ht : ‖x‖ < t) : heavisideProbNorm X x t = 1 := by
  simp [ht]

/-- For `t ≤ ‖x‖`, `heavisideProbNorm X x t` equals `0`. -/
theorem heavisideProbNorm_of_le {X : Type*} [SeminormedAddCommGroup X] {x : X} {t : ℝ}
    (ht : t ≤ ‖x‖) : heavisideProbNorm X x t = 0 := by
  simp [not_lt.mpr ht]

/-- Strict threshold characterization for `heavisideProbNorm`: for `lam ∈ (0, 1)`,
`1 - lam < heavisideProbNorm X x t` holds if and only if `‖x‖ < t`. -/
theorem one_sub_lt_heavisideProbNorm_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    1 - lam < heavisideProbNorm X x t ↔ ‖x‖ < t := by
  rw [heavisideProbNorm_apply]
  split_ifs with h
  · exact iff_of_true (by linarith [hlam.1]) h
  · exact iff_of_false (by linarith [hlam.2]) h

/-- Non-strict lower threshold characterization for `heavisideProbNorm`: for `lam ∈ (0, 1)`,
`1 - lam ≤ heavisideProbNorm X x t` holds if and only if `‖x‖ < t`. -/
theorem one_sub_le_heavisideProbNorm_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    1 - lam ≤ heavisideProbNorm X x t ↔ ‖x‖ < t := by
  rw [heavisideProbNorm_apply]
  split_ifs with h
  · exact iff_of_true (by linarith [hlam.1]) h
  · exact iff_of_false (by linarith [hlam.2]) h

private lemma isProbDistFun_heavisideProbNorm {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    IsProbDistFun (heavisideProbNorm X x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [heavisideProbNorm_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact False.elim (hb (lt_of_lt_of_le ha hab))
    · exact zero_le_one
    · exact le_rfl
  · intro t
    by_cases ht : t ≤ ‖x‖
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        exact heavisideProbNorm_of_le (le_trans hs ht)
      · exact heavisideProbNorm_of_le ht
    · have hlt : ‖x‖ < t := lt_of_not_ge ht
      have hev : ∀ᶠ s in 𝓝 t, (1 : ℝ) = heavisideProbNorm X x s := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi hlt] with s hs
        exact (heavisideProbNorm_of_lt hs).symm
      have hcont : ContinuousAt (heavisideProbNorm X x) t := by
        refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [hev] with s hs
        exact hs
      exact hcont.continuousWithinAt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot ‖x‖] with t ht
    exact (heavisideProbNorm_of_le ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ‖x‖] with t ht
    exact (heavisideProbNorm_of_lt ht).symm

/-- Any real normed vector space `X` equipped with `heavisideProbNorm X` forms a Šerstnev
probabilistic normed space under the Gödel t-norm `TNorm.godel`. -/
instance instIsProbabilisticNormHeavisideProbNormGodel (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsProbabilisticNorm (heavisideProbNorm X) TNorm.godel where
  distFun := isProbDistFun_heavisideProbNorm
  continuous_tNorm := PaperLib.TNorm.isContinuous_godel
  map_zero_param x := heavisideProbNorm_of_le (norm_nonneg x)
  forall_pos_eq_one_iff x := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hle : ‖x‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 := h ε hε
        rw [zero_add]
        refine le_of_not_gt fun hlt ↦ ?_
        rw [heavisideProbNorm_of_le hlt.le] at h1
        norm_num at h1
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg x))
    · rintro rfl t ht
      exact heavisideProbNorm_of_lt (by simpa using ht)
  smul_apply α hα x {t} _ := by
    have hα_pos : 0 < |α| := abs_pos.mpr hα
    simp only [heavisideProbNorm_apply, norm_smul, Real.norm_eq_abs, lt_div_iff₀' hα_pos]
  triangle x y {s t} _ _ := by
    rw [TNorm.coe_godel, IsProbDistFun.coe_unitVal, IsProbDistFun.coe_unitVal]
    by_cases hx : ‖x‖ < t <;> by_cases hy : ‖y‖ < s
    · have hxy : ‖x + y‖ < s + t := (norm_add_le x y).trans_lt (by linarith)
      rw [heavisideProbNorm_of_lt hx, heavisideProbNorm_of_lt hy,
        heavisideProbNorm_of_lt hxy, min_self]
    · rw [heavisideProbNorm_of_le (not_lt.mp hy)]
      exact (min_le_right _ _).trans ((isProbDistFun_heavisideProbNorm (x + y)).nonneg (s + t))
    · rw [heavisideProbNorm_of_le (not_lt.mp hx)]
      exact (min_le_left _ _).trans ((isProbDistFun_heavisideProbNorm (x + y)).nonneg (s + t))
    · rw [heavisideProbNorm_of_le (not_lt.mp hx)]
      exact (min_le_left _ _).trans ((isProbDistFun_heavisideProbNorm (x + y)).nonneg (s + t))

/-- Filter convergence in `heavisideProbNorm X` coincides with convergence in the normed topology
of `X`. -/
theorem tendsto_heavisideProbNorm_iff {X : Type*} [SeminormedAddCommGroup X]
    {α : Type*} {F : Filter α} {u : α → X} {ξ : X} :
    (∀ t > 0, Filter.Tendsto (fun n ↦ heavisideProbNorm X (u n - ξ) t) F (𝓝 1)) ↔
      Filter.Tendsto u F (𝓝 ξ) := by
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun hu t ht ↦ ?_⟩
  · have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
    have hev : ∀ᶠ n in F, 1 / 2 < heavisideProbNorm X (u n - ξ) ε :=
      (h ε hε) (IsOpen.mem_nhds isOpen_Ioi hhalf)
    refine hev.mono fun n hn ↦ ?_
    rw [dist_eq_norm]
    exact (one_sub_lt_heavisideProbNorm_iff (lam := 1 / 2) ⟨by norm_num, by norm_num⟩).mp
      (by linarith)
  · have hev : ∀ᶠ n in F, dist (u n) ξ < t := Metric.tendsto_nhds.mp hu t ht
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    rw [dist_eq_norm] at hn
    exact (heavisideProbNorm_of_lt hn).symm

/-! ### Concrete Non-Vacuity and Separation Witnesses -/

/-- Coordinatewise product of `normProbNorm ℝ` on `EuclideanSpace ℝ (Fin 2)`, forming a genuine
`TNorm.product` probabilistic norm that fails the Gödel triangle inequality. -/
@[expose]
noncomputable def prodProbNorm2 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  normProbNorm ℝ (x 0) t * normProbNorm ℝ (x 1) t

/-- Definitional unfolding of `prodProbNorm2`. -/
theorem prodProbNorm2_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    prodProbNorm2 x t = normProbNorm ℝ (x 0) t * normProbNorm ℝ (x 1) t :=
  rfl

/-- Pointwise evaluation formula for `prodProbNorm2`. -/
@[simp, grind =]
lemma prodProbNorm2_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    prodProbNorm2 x t = normProbNorm ℝ (x 0) t * normProbNorm ℝ (x 1) t :=
  rfl

private lemma isProbDistFun_mul {f g : ℝ → ℝ} (hf : IsProbDistFun f) (hg : IsProbDistFun g) :
    IsProbDistFun (fun t ↦ f t * g t) where
  monotone _ _ hab := mul_le_mul (hf.monotone hab) (hg.monotone hab) (hg.nonneg _) (hf.nonneg _)
  continuousWithinAt_Iic t := (hf.continuousWithinAt_Iic t).mul (hg.continuousWithinAt_Iic t)
  tendsto_atBot := by simpa using hf.tendsto_atBot.mul hg.tendsto_atBot
  tendsto_atTop := by simpa using hf.tendsto_atTop.mul hg.tendsto_atTop

/-- `prodProbNorm2` is a probabilistic norm on `EuclideanSpace ℝ (Fin 2)` with respect to the
product t-norm `TNorm.product`. -/
theorem isProbabilisticNorm_prodProbNorm2_product :
    IsProbabilisticNorm prodProbNorm2 TNorm.product where
  distFun x := isProbDistFun_mul
    (isProbDistFun_normProbNorm (x 0)) (isProbDistFun_normProbNorm (x 1))
  continuous_tNorm := PaperLib.TNorm.isContinuous_product
  map_zero_param x := by simp
  forall_pos_eq_one_iff x := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hx_eq : ∀ i : Fin 2, x i = 0 := fun i ↦ by
        refine (instIsProbabilisticNormNormProbNormGodel ℝ).forall_pos_eq_one_iff (x i) |>.mp
          fun t ht ↦ ?_
        have ht1 : normProbNorm ℝ (x 0) t * normProbNorm ℝ (x 1) t = 1 := by
          simpa only [prodProbNorm2_apply] using h t ht
        have h0_mem : normProbNorm ℝ (x 0) t ∈ Set.Icc (0 : ℝ) 1 :=
          (isProbDistFun_normProbNorm (x 0)).mem_Icc t
        have h1_mem : normProbNorm ℝ (x 1) t ∈ Set.Icc (0 : ℝ) 1 :=
          (isProbDistFun_normProbNorm (x 1)).mem_Icc t
        have h0_eq : normProbNorm ℝ (x 0) t = 1 := by
          nlinarith [h0_mem.1, h0_mem.2, h1_mem.1, h1_mem.2]
        have h1_eq : normProbNorm ℝ (x 1) t = 1 := by
          nlinarith [h0_mem.1, h0_mem.2, h1_mem.1, h1_mem.2]
        fin_cases i
        · exact h0_eq
        · exact h1_eq
      ext i
      exact hx_eq i
    · rintro rfl t ht
      simp [not_le.mpr ht, ht.ne']
  smul_apply α hα x {t} ht := by
    simp only [prodProbNorm2_apply, PiLp.smul_apply, smul_eq_mul]
    simpa only [smul_eq_mul] using congrArg₂ (· * ·)
      ((instIsProbabilisticNormNormProbNormGodel ℝ).smul_apply α hα (x 0) ht)
      ((instIsProbabilisticNormNormProbNormGodel ℝ).smul_apply α hα (x 1) ht)
  triangle x y {s t} hs ht := by
    have h0 := normProbNorm_triangle_godel (x 0) (y 0) hs ht
    have h1 := normProbNorm_triangle_godel (x 1) (y 1) hs ht
    have hprod0 : normProbNorm ℝ (x 0) t * normProbNorm ℝ (y 0) s ≤
        min (normProbNorm ℝ (x 0) t) (normProbNorm ℝ (y 0) s) := by
      have ha := (isProbDistFun_normProbNorm (x 0)).mem_Icc t
      have hb := (isProbDistFun_normProbNorm (y 0)).mem_Icc s
      exact le_min (mul_le_of_le_one_right ha.1 hb.2) (mul_le_of_le_one_left hb.1 ha.2)
    have hprod1 : normProbNorm ℝ (x 1) t * normProbNorm ℝ (y 1) s ≤
        min (normProbNorm ℝ (x 1) t) (normProbNorm ℝ (y 1) s) := by
      have ha := (isProbDistFun_normProbNorm (x 1)).mem_Icc t
      have hb := (isProbDistFun_normProbNorm (y 1)).mem_Icc s
      exact le_min (mul_le_of_le_one_right ha.1 hb.2) (mul_le_of_le_one_left hb.1 ha.2)
    have hle0 : normProbNorm ℝ (x 0) t * normProbNorm ℝ (y 0) s ≤
        normProbNorm ℝ ((x + y) 0) (s + t) := hprod0.trans h0
    have hle1 : normProbNorm ℝ (x 1) t * normProbNorm ℝ (y 1) s ≤
        normProbNorm ℝ ((x + y) 1) (s + t) := hprod1.trans h1
    have hnn0 : 0 ≤ normProbNorm ℝ ((x + y) 0) (s + t) :=
      (isProbDistFun_normProbNorm ((x + y) 0)).nonneg (s + t)
    simp only [TNorm.coe_product, prodProbNorm2_apply]
    calc
      normProbNorm ℝ (x 0) t * normProbNorm ℝ (x 1) t *
          (normProbNorm ℝ (y 0) s * normProbNorm ℝ (y 1) s)
        = (normProbNorm ℝ (x 0) t * normProbNorm ℝ (y 0) s) *
            (normProbNorm ℝ (x 1) t * normProbNorm ℝ (y 1) s) := by ring
      _ ≤ normProbNorm ℝ ((x + y) 0) (s + t) * normProbNorm ℝ ((x + y) 1) (s + t) :=
          mul_le_mul hle0 hle1 (mul_nonneg ((isProbDistFun_normProbNorm (x 1)).nonneg t)
            ((isProbDistFun_normProbNorm (y 1)).nonneg s)) hnn0 |>.trans_eq rfl

/-- Sharpness witness: `prodProbNorm2` fails the Gödel triangle inequality on
`EuclideanSpace ℝ (Fin 2)`, hence is not a `TNorm.godel`-probabilistic norm. -/
theorem not_isProbabilisticNorm_prodProbNorm2_godel :
    ¬ IsProbabilisticNorm prodProbNorm2 TNorm.godel := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have htri := h.triangle e₀ e₁ zero_le_one zero_le_one
  simp only [TNorm.coe_godel, IsProbDistFun.coe_unitVal, prodProbNorm2_apply,
    PiLp.add_apply, e₀, e₁, PiLp.single_apply] at htri
  norm_num [normProbNorm_apply] at htri

/-- Non-vacuity witness on `ℝ`: `normProbNorm ℝ` forms a `TNorm.godel`-PNS. -/
theorem isProbabilisticNorm_normProbNorm_real :
    IsProbabilisticNorm (normProbNorm ℝ) TNorm.godel :=
  inferInstance

/-- Non-vacuity witness on `ℝ`: `heavisideProbNorm ℝ` forms a `TNorm.godel`-PNS. -/
theorem isProbabilisticNorm_heavisideProbNorm_real :
    IsProbabilisticNorm (heavisideProbNorm ℝ) TNorm.godel :=
  inferInstance

/-- Separation witness on `ℝ`: `normProbNorm ℝ` and `heavisideProbNorm ℝ` are distinct. -/
theorem normProbNorm_real_ne_heavisideProbNorm_real :
    normProbNorm ℝ ≠ heavisideProbNorm ℝ := by
  intro h
  have hval := congrFun₂ h 1 1
  norm_num [normProbNorm_apply, heavisideProbNorm_apply] at hval

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `normProbNorm` forms a `TNorm.godel`-PNS. -/
theorem isProbabilisticNorm_normProbNorm_euclideanTwo :
    IsProbabilisticNorm (normProbNorm (EuclideanSpace ℝ (Fin 2))) TNorm.godel :=
  inferInstance

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `heavisideProbNorm` forms a
`TNorm.godel`-PNS. -/
theorem isProbabilisticNorm_heavisideProbNorm_euclideanTwo :
    IsProbabilisticNorm (heavisideProbNorm (EuclideanSpace ℝ (Fin 2))) TNorm.godel :=
  inferInstance

/-- Separation witness on `EuclideanSpace ℝ (Fin 2)`: `normProbNorm` and `heavisideProbNorm`
are distinct at the first standard basis vector. -/
theorem normProbNorm_euclideanTwo_ne_heavisideProbNorm_euclideanTwo :
    normProbNorm (EuclideanSpace ℝ (Fin 2)) ≠ heavisideProbNorm (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e₀) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [e₀]
  have hval := congrFun₂ h e₀ 1
  norm_num [normProbNorm_apply, heavisideProbNorm_apply, he₀] at hval

/-- Non-vacuity witness on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`:
`normProbNorm` forms a `TNorm.godel`-PNS. -/
theorem isProbabilisticNorm_normProbNorm_lpTwo :
    IsProbabilisticNorm (normProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) TNorm.godel :=
  inferInstance

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: `heavisideProbNorm` forms a
`TNorm.godel`-PNS. -/
theorem isProbabilisticNorm_heavisideProbNorm_lpTwo :
    IsProbabilisticNorm (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) TNorm.godel :=
  inferInstance

/-- Separation witness on `lp (fun _ : ℕ ↦ ℝ) 2`: `normProbNorm` and `heavisideProbNorm` are
distinct at the `0`-th unit coordinate vector. -/
theorem normProbNorm_lpTwo_ne_heavisideProbNorm_lpTwo :
    normProbNorm (lp (fun _ : ℕ ↦ ℝ) 2) ≠ heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (2 : ℝ≥0∞) 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  have hval := congrFun₂ h e₀ 1
  norm_num [normProbNorm_apply, heavisideProbNorm_apply, he₀] at hval

end PaperLib.ProbabilisticNorm
