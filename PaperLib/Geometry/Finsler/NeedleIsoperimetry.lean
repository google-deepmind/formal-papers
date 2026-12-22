module

public import PaperLib.Geometry.Finsler.NeedleComparison

import Mathlib.Topology.Connected.Basic

/-!
# One-Dimensional Quantitative Balanced Gaussian Isoperimetry on Finsler Needles

Unconditional one-dimensional balanced Gaussian isoperimetric inequality on Klartag–Ohta geodesic
needles of smooth Finsler measure spaces `(M, F, 𝔪)` satisfying `Ric_∞ ≥ K > 0`, proved entirely
under standard Lean axioms.

## Main results

- `PaperLib.FinslerGeometry.finite_balanced_profile_lower_bound`: finite algebraic core bounding
  the Gaussian profile `I(q')` of an ordered family of balanced subintervals of `[0, 1]` by the
  profiles of at most two right endpoints.
- `PaperLib.FinslerGeometry.FinslerNeedle.one_sided_balanced_isoperimetric`: quantitative
  one-sided balanced Gaussian isoperimetric lower bound on a single Finsler needle.

## References

- B. Klartag, *Needle decompositions in Riemannian geometry*, Mem. Amer. Math. Soc. 249 (2017),
  no. 1180, DOI `10.1090/memo/1180`.
- S. Ohta, *Needle decompositions and isoperimetric inequalities in Finsler geometry*, J. Math.
  Soc. Japan 70 (2018), no. 2, 651–693, DOI `10.2969/jmsj/07027604`.
- S. Ohta, *Comparison Finsler Geometry*, Springer Monographs in Mathematics, Springer, 2021,
  Chapter 15, DOI `10.1007/978-3-030-80650-7`.
-
.

Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open FinslerGeometry

namespace PaperLib.FinslerGeometry

universe u

/-! ### 4. Quantitative One-Sided Balanced Gaussian Isoperimetric Inequality -/

section NeedleIsoperimetry

/-- Finite algebraic core of the one-dimensional balanced Gaussian isoperimetric inequality:
for ordered disjoint subintervals `[w_k, u_k] ⊆ [0, 1]` of total length `q' ∈ (0, 1)` obeying an
approximate forward balance defect `δ' ≥ 0`, at most two right endpoints `u_k` and `u_{k-1}`
capture `(1 - δ' / (q' * (1 - q'))) * I(q')`. -/
theorem finite_balanced_profile_lower_bound {m : ℕ} {w u : Fin m → ℝ} {q' δ' : ℝ}
    (hq' : q' ∈ Set.Ioo 0 1)
    (hwu : ∀ k : Fin m, 0 ≤ w k ∧ w k ≤ u k ∧ u k ≤ 1)
    (hord : ∀ j k : Fin m, j < k → u j ≤ w k)
    (hsum : ∑ k : Fin m, (u k - w k) = q')
    (hbal : ∀ k : Fin m, q' * w k - δ' ≤ ∑ j ∈ Finset.univ.filter (· < k), (u j - w j)) :
    ∃ k : Fin m,
      (1 - δ' / (q' * (1 - q'))) * gaussianIsoperimetricProfile q' ≤
        gaussianIsoperimetricProfile (u k) +
          if 0 < k.val then
            gaussianIsoperimetricProfile (u ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
          else 0 := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    linarith [hq'.1]
  have htele : ∀ r : ℕ, (hr : r < m) →
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ r), (u j - w j) ≤ u ⟨r, hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val ≤ 0) = {⟨0, hr⟩} := by
        ext j; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      linarith [(hwu ⟨0, hr⟩).1]
    | succ r ih =>
      intro hr
      have hr' : r < m := Nat.lt_of_succ_lt hr
      have hsplit : Finset.univ.filter (fun j : Fin m ↦ j.val ≤ r + 1) =
          insert ⟨r + 1, hr⟩ (Finset.univ.filter (fun j : Fin m ↦ j.val ≤ r)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨r + 1, hr⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ r) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hprev := ih hr'
      have hstep := hord ⟨r, hr'⟩ ⟨r + 1, hr⟩ (by simp [Fin.lt_def])
      linarith
  have hex : ∃ r : ℕ, ∃ hr : r < m, q' ≤ u ⟨r, hr⟩ := by
    refine ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos, ?_⟩
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val ≤ m - 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have h := htele (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
    rwa [hfilt, hsum] at h
  classical
  set r₀ := Nat.find hex
  obtain ⟨hr₀, hq_le⟩ := Nat.find_spec hex
  set k : Fin m := ⟨r₀, hr₀⟩
  refine ⟨k, ?_⟩
  set S := ∑ j ∈ Finset.univ.filter (· < k), (u j - w j)
  have hS_add_le : S + (u k - w k) ≤ q' := by
    rw [← hsum]
    have hnotmem : k ∉ Finset.univ.filter (· < k) := by simp
    dsimp only [S]
    rw [add_comm, ← Finset.sum_insert (f := fun j ↦ u j - w j) hnotmem]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sub_nonneg.mpr (hwu j).2.1
  have hw_ge : S + u k - q' ≤ w k := by linarith
  have hbal_k := hbal k
  have hden_pos : 0 < q' * (1 - q') := mul_pos hq'.1 (sub_pos.mpr hq'.2)
  have hcomb : 1 - δ' / (q' * (1 - q')) ≤ S / q' + (1 - u k) / (1 - q') := by
    have h1 : q' * (S + u k - q') - δ' ≤ S := by
      have := mul_le_mul_of_nonneg_left hw_ge hq'.1.le
      linarith
    have h2 : q' * (1 - q') - δ' ≤ (1 - q') * S + q' * (1 - u k) := by nlinarith
    have h3 := div_le_div_of_nonneg_right h2 hden_pos.le
    refine (le_of_eq ?_).trans (h3.trans_eq ?_)
    · field_simp [hq'.1.ne', (sub_pos.mpr hq'.2).ne']
    · field_simp [hq'.1.ne', (sub_pos.mpr hq'.2).ne']
  have hIq_pos : 0 < gaussianIsoperimetricProfile q' := gaussianIsoperimetricProfile_pos hq'
  have hright : ((1 - u k) / (1 - q')) * gaussianIsoperimetricProfile q' ≤
      gaussianIsoperimetricProfile (u k) :=
    mul_gaussianIsoperimetricProfile_le_right hq'.1.le hq_le (hwu k).2.2 hq'.2
  have hleft : (S / q') * gaussianIsoperimetricProfile q' ≤
      if 0 < k.val then
        gaussianIsoperimetricProfile (u ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
      else 0 := by
    split_ifs with hk0
    · have hr₀_pos : 0 < r₀ := hk0
      have hk1_lt : r₀ - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr₀
      have hS_le_u : S ≤ u ⟨r₀ - 1, hk1_lt⟩ := by
        have hfeq : Finset.univ.filter (· < k) =
            Finset.univ.filter (fun j : Fin m ↦ j.val ≤ r₀ - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, k]
          omega
        simpa only [S, hfeq] using htele (r₀ - 1) hk1_lt
      have hu_lt : u ⟨r₀ - 1, hk1_lt⟩ < q' := by
        by_contra hge
        push Not at hge
        exact Nat.find_min hex (Nat.sub_lt hr₀_pos Nat.one_pos) ⟨hk1_lt, hge⟩
      have h1 : (S / q') * gaussianIsoperimetricProfile q' ≤
          (u ⟨r₀ - 1, hk1_lt⟩ / q') * gaussianIsoperimetricProfile q' :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS_le_u hq'.1.le) hIq_pos.le
      have h2 := mul_gaussianIsoperimetricProfile_le_left
        ((hwu ⟨r₀ - 1, hk1_lt⟩).1.trans (hwu ⟨r₀ - 1, hk1_lt⟩).2.1) hu_lt.le hq'.2.le hq'.1
      exact h1.trans h2
    · have hr₀_zero : r₀ = 0 := Nat.eq_zero_of_not_pos hk0
      have hS0 : S = 0 := by
        have hempty : Finset.univ.filter (· < k) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.lt_def, k, hr₀_zero]
          omega
        simp [S, hempty]
      simp [hS0]
  have hmul := mul_le_mul_of_nonneg_right hcomb hIq_pos.le
  rw [add_mul] at hmul
  linarith

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {K : ℝ}

/-- **One-dimensional quantitative balanced Gaussian isoperimetric inequality** on a Finsler
needle (`1 ≤ n`, `0 < K`, finite total measure `Z = μ(ℝ)`): if `A ⊆ N.domain` is measurable with
`q₀ = μ(A) / Z ∈ (0, 1)` and satisfies the approximate forward balance condition
`μ(A ∩ (-∞, s]) / Z ≥ q₀ * F(s) - δ` for all `s ∈ N.domain`, then
`liminf_{ε → 0⁺} (μ(A^{ε,+}) - μ(A)) / ε ≥ √K * Z * max 0 (1 - δ / (q₀ * (1 - q₀))) * I(q₀)`. -/
theorem FinslerNeedle.one_sided_balanced_isoperimetric (hn : 1 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) (hK : 0 < K) (hfin : N.paramMeasure Set.univ ≠ ⊤)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ N.domain)
    (hq0 : (N.paramMeasure A).toReal / (N.paramMeasure Set.univ).toReal ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbal : ∀ s ∈ N.domain,
      ((N.paramMeasure A).toReal / (N.paramMeasure Set.univ).toReal) * N.cdf s - δ ≤
        (N.paramMeasure (A ∩ Set.Iic s)).toReal / (N.paramMeasure Set.univ).toReal) :
    ENNReal.ofReal (Real.sqrt K * (N.paramMeasure Set.univ).toReal *
      max 0 (1 - δ / (((N.paramMeasure A).toReal / (N.paramMeasure Set.univ).toReal) *
        (1 - (N.paramMeasure A).toReal / (N.paramMeasure Set.univ).toReal))) *
      gaussianIsoperimetricProfile
        ((N.paramMeasure A).toReal / (N.paramMeasure Set.univ).toReal)) ≤
      Filter.liminf (fun ε : ℝ ↦
        (N.paramMeasure (needleRightThickening N.domain A ε) - N.paramMeasure A) /
          ENNReal.ofReal ε) (𝓝[>] 0) := by
  set Z := (N.paramMeasure Set.univ).toReal
  set q₀ := (N.paramMeasure A).toReal / Z
  have hZ_pos : 0 < Z := ENNReal.toReal_pos N.paramMeasure_univ_pos.ne' hfin
  have hA_fin : N.paramMeasure A ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  by_cases hpos_factor : 1 - δ / (q₀ * (1 - q₀)) ≤ 0
  · rw [max_eq_left hpos_factor, mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  push Not at hpos_factor
  rw [max_eq_right hpos_factor.le]
  set L₀ := Real.sqrt K * Z * (1 - δ / (q₀ * (1 - q₀))) * gaussianIsoperimetricProfile q₀
  have hL₀_pos : 0 < L₀ := by
    have hI_pos := gaussianIsoperimetricProfile_pos hq0
    have hsK_pos := Real.sqrt_pos.mpr hK
    positivity
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne_top : r ≠ ⊤ := ne_top_of_lt (hr.trans_le le_top)
  set L_target := r.toReal
  have hLt_lt : L_target < L₀ := (ENNReal.toReal_lt_toReal hr_ne_top ENNReal.ofReal_ne_top).mpr
    (by simpa [L₀] using hr) |>.trans_eq (ENNReal.toReal_ofReal hL₀_pos.le)
  have hr_eq : r = ENNReal.ofReal L_target := (ENNReal.ofReal_toReal hr_ne_top).symm
  rw [hr_eq]
  refine le_liminf_of_le (⟨(⊤ : ℝ≥0∞), fun _ _ ↦ le_top⟩) ?_
  -- Choose a uniform continuity radius `γ > 0` around `(q₀, 0)`
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt K * Z * (1 - (δ + p.2) / (p.1 * (1 - p.1))) * gaussianIsoperimetricProfile p.1
  have hΦ_cont : ContinuousAt Φ (q₀, 0) := by
    have hden_ne : q₀ * (1 - q₀) ≠ 0 := (mul_pos hq0.1 (sub_pos.mpr hq0.2)).ne'
    have hI_cont : ContinuousAt gaussianIsoperimetricProfile q₀ :=
      continuousOn_gaussianIsoperimetricProfile_Ioo.continuousAt (isOpen_Ioo.mem_nhds hq0)
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (δ + p.2) / (p.1 * (1 - p.1))) (q₀, 0) :=
      (continuousAt_const.add continuousAt_snd).div
        (continuousAt_fst.mul (continuousAt_const.sub continuousAt_fst)) hden_ne
    exact ((continuousAt_const.mul (continuousAt_const.sub h1)).mul
      (ContinuousAt.comp (g := gaussianIsoperimetricProfile) (f := Prod.fst) hI_cont
        continuousAt_fst))
  have hΦ_val : Φ (q₀, 0) = L₀ := by simp [Φ, L₀]
  set gap := (L₀ - L_target) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := Metric.continuousAt_iff.mp hΦ_cont gap hgap_pos
  set γ := min (γ₁ / 4) (min (min q₀ (1 - q₀) / 4) (gap / (Z * K + 1)))
  have hγ_pos : 0 < γ := by
    have h1 : 0 < min q₀ (1 - q₀) / 4 := div_pos (lt_min hq0.1 (sub_pos.mpr hq0.2)) (by norm_num)
    have h2 : 0 < gap / (Z * K + 1) := div_pos hgap_pos (by positivity)
    exact lt_min (by linarith) (lt_min h1 h2)
  set ε₀ := min γ (Z * γ / (|L_target| + 1))
  have hε₀_pos : 0 < ε₀ := lt_min hγ_pos (div_pos (mul_pos hZ_pos hγ_pos) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_γ : ε < γ := hε.2.trans_le (min_le_left _ _)
  have hε_lt_div : ε < Z * γ / (|L_target| + 1) := hε.2.trans_le (min_le_right _ _)
  -- Open right-thickening `V_ε = ⋃ s ∈ A, ((s, s + ε) ∩ N.domain)`
  let V : Set ℝ := ⋃ s ∈ A, (Set.Ioo s (s + ε) ∩ N.domain)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_Ioo.inter N.isOpen_domain
  have hV_sub_dom : V ⊆ N.domain := by
    intro t ht; simp only [V, Set.mem_iUnion] at ht; obtain ⟨_, _, _, hdom⟩ := ht; exact hdom
  have hV_sub_thick : V ⊆ needleRightThickening N.domain A ε := by
    intro t ht
    simp only [V, Set.mem_iUnion] at ht
    obtain ⟨s, hsA, ⟨hst, hts⟩, hdom⟩ := ht
    rw [needleRightThickening_def]
    exact ⟨hdom, s, hsA, by linarith, by linarith⟩
  have hAV_countable : (A \ V).Countable := by
    have hdisj : ∀ s₁ ∈ A \ V, ∀ s₂ ∈ A \ V, s₁ < s₂ → s₁ ≤ s₂ - ε := by
      intro s₁ hs₁ s₂ hs₂ hlt
      by_contra hgt
      push Not at hgt
      exact hs₂.2 (Set.mem_biUnion hs₁.1 ⟨⟨hlt, by linarith⟩, hA_sub hs₂.1⟩)
    have hr : ∀ s : (A \ V : Set ℝ), ∃ r : ℚ, s.val - ε < (r : ℝ) ∧ (r : ℝ) < s.val :=
      fun s ↦ exists_rat_btwn (by linarith : s.val - ε < s.val)
    choose f hf using hr
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
      · have h1 := hdisj s₁.val s₁.property s₂.val s₂.property hlt
        have h2 := (hf s₁).2
        have h3 := (hf s₂).1
        rw [heq] at h2
        linarith
      · have h1 := hdisj s₂.val s₂.property s₁.val s₁.property hgt
        have h2 := (hf s₂).2
        have h3 := (hf s₁).1
        rw [heq] at h3
        linarith
    exact Set.countable_coe_iff.mp (hf_inj.countable)
  have hAV_zero : N.paramMeasure (A \ V) = 0 := by
    rw [← Set.biUnion_of_singleton (A \ V)]
    exact (measure_biUnion_null_iff hAV_countable).mpr fun x _ ↦ N.paramMeasure_singleton x
  have hV_eq_add : N.paramMeasure V = N.paramMeasure A + N.paramMeasure (V \ A) := by
    have hA_eq : N.paramMeasure A = N.paramMeasure (A ∩ V) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc N.paramMeasure A = N.paramMeasure ((A ∩ V) ∪ (A \ V)) := by rw [Set.inter_union_sdiff]
        _ ≤ N.paramMeasure (A ∩ V) + N.paramMeasure (A \ V) := measure_union_le _ _
        _ = N.paramMeasure (A ∩ V) := by rw [hAV_zero, add_zero]
    have hVu : V = (A ∩ V) ∪ (V \ A) := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj_VA : Disjoint (A ∩ V) (V \ A) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    conv_lhs => rw [hVu]
    rw [measure_union hdisj_VA (hV_open.measurableSet.diff hA_meas), ← hA_eq]
  have hVA_le_sub : N.paramMeasure (V \ A) ≤
      N.paramMeasure (needleRightThickening N.domain A ε) - N.paramMeasure A := by
    have h1 : N.paramMeasure (V \ A) = N.paramMeasure V - N.paramMeasure A := by
      rw [hV_eq_add, ENNReal.add_sub_cancel_left hA_fin]
    rw [h1]
    exact tsub_le_tsub_right (measure_mono hV_sub_thick) _
  have hVA_fin : N.paramMeasure (V \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  -- It suffices to prove `L_target * ε ≤ (N.paramMeasure (V \ A)).toReal`
  suffices hreal : L_target * ε ≤ (N.paramMeasure (V \ A)).toReal by
    have h1 : ENNReal.ofReal L_target ≤ N.paramMeasure (V \ A) / ENNReal.ofReal ε := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← ENNReal.ofReal_mul hε_pos.le,
        mul_comm ε, ← ENNReal.ofReal_toReal hVA_fin]
      exact ENNReal.ofReal_le_ofReal hreal
    exact h1.trans (ENNReal.div_le_div_right hVA_le_sub _)
  set Δ := (N.paramMeasure (V \ A)).toReal / Z
  have hΔ_nn : 0 ≤ Δ := div_nonneg ENNReal.toReal_nonneg hZ_pos.le
  by_cases hΔ_big : γ ≤ Δ
  · have h1 : L_target ≤ |L_target| + 1 := by linarith [le_abs_self L_target]
    have h2 : (|L_target| + 1) * ε < Z * γ :=
      (lt_div_iff₀' (by positivity : (0 : ℝ) < |L_target| + 1)).mp hε_lt_div
    have h3 : Z * γ ≤ Z * Δ := mul_le_mul_of_nonneg_left hΔ_big hZ_pos.le
    have h4 : Z * Δ = (N.paramMeasure (V \ A)).toReal := mul_div_cancel₀ _ hZ_pos.ne'
    nlinarith
  push Not at hΔ_big
  -- Small defect regime `Δ < γ`: truncate to `[a, b] ⊆ N.domain` with tail mass `η = γ / 2`
  set η := γ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨a, ha_dom, b, hb_dom, hab, ha_cdf, hb_cdf⟩ := N.exists_cdf_lt_and_gt hfin hη_pos
  have hIcc_dom : Set.Icc a b ⊆ N.domain := N.convex_domain.ordConnected.out ha_dom hb_dom
  -- Connected components of `V` meeting `[a, b]`
  let 𝒞 : Set (Set ℝ) := {C | ∃ t ∈ V ∩ Set.Icc a b, C = connectedComponentIn V t}
  have hC_props : ∀ C ∈ 𝒞,
      C ⊆ V ∧ IsOpen C ∧ IsPreconnected C ∧ C.Nonempty ∧ (C ∩ Set.Icc a b).Nonempty := by
    rintro C ⟨t, ht, rfl⟩
    refine ⟨connectedComponentIn_subset V t, hV_open.connectedComponentIn,
      isPreconnected_connectedComponentIn, ⟨t, mem_connectedComponentIn ht.1⟩,
      ⟨t, mem_connectedComponentIn ht.1, ht.2⟩⟩
  have hC_disj : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    rintro C₁ ⟨t₁, ht₁, rfl⟩ C₂ ⟨t₂, ht₂, rfl⟩ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((connectedComponentIn_eq hx₁).trans (connectedComponentIn_eq hx₂).symm)
  -- Key geometric property of every right endpoint `d = sSup C ∈ N.domain`:
  -- `(d - ε, d) ⊆ C \ A` and `d - ε ∈ N.domain`
  have hright_gap : ∀ C ∈ 𝒞, BddAbove C → sSup C ∈ N.domain →
      sSup C - ε ∈ N.domain ∧ Set.Ioo (sSup C - ε) (sSup C) ⊆ C \ A := by
    intro C hC hbdd hd_dom
    obtain ⟨hCV, hC_open, hC_conn, hC_ne, _⟩ := hC_props C hC
    set d := sSup C
    have hd_notV : d ∉ V := by
      intro hdV
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hV_open d hdV
      obtain ⟨y, hyC, hyd⟩ := exists_lt_of_lt_csSup hC_ne (by linarith : d - δ₁ < d)
      have hseg_sub : Set.Ioo (d - δ₁) (d + δ₁) ⊆ V := fun x hx ↦
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hC_eq : C = connectedComponentIn V y := by
        obtain ⟨t, _, rfl⟩ := hC; exact connectedComponentIn_eq hyC
      have hsub_C : Set.Ioo (d - δ₁) (d + δ₁) ⊆ C := by
        rw [hC_eq]
        exact isPreconnected_Ioo.subset_connectedComponentIn
          ⟨hyd, lt_of_le_of_lt (le_csSup hbdd hyC) (by linarith)⟩ hseg_sub
      have hmem : d + δ₁ / 2 ∈ C := hsub_C ⟨by linarith, by linarith⟩
      linarith [le_csSup hbdd hmem]
    have hA_no : ∀ s ∈ A, ¬ (d - ε < s ∧ s < d) := fun s hs ⟨h1, h2⟩ ↦
      hd_notV (Set.mem_biUnion hs ⟨⟨h2, by linarith⟩, hd_dom⟩)
    obtain ⟨y₀, hy₀C, hy₀_gt⟩ := exists_lt_of_lt_csSup hC_ne (by linarith : d - ε < d)
    have hy₀_lt : y₀ < d := lt_of_le_of_ne (le_csSup hbdd hy₀C) (fun h ↦ hd_notV (h ▸ hCV hy₀C))
    obtain ⟨s₀, hs₀A, ⟨hs₀y, hys₀⟩, _⟩ := Set.mem_iUnion₂.mp (hCV hy₀C)
    have hs₀_le : s₀ ≤ d - ε := by
      by_contra hgt; push Not at hgt; exact hA_no s₀ hs₀A ⟨hgt, hs₀y.trans hy₀_lt⟩
    have hd_sub_dom : d - ε ∈ N.domain :=
      N.convex_domain.ordConnected.out (hA_sub hs₀A) hd_dom ⟨hs₀_le, by linarith⟩
    refine ⟨hd_sub_dom, fun x hx ↦ ⟨?_, fun hxA ↦ hA_no x hxA hx⟩⟩
    obtain ⟨y, hyC, hxy⟩ := exists_lt_of_lt_csSup hC_ne hx.2
    have hy_lt : y < d := lt_of_le_of_ne (le_csSup hbdd hyC) (fun h ↦ hd_notV (h ▸ hCV hyC))
    obtain ⟨s, hsA, ⟨hsy, hys⟩, _⟩ := Set.mem_iUnion₂.mp (hCV hyC)
    have hs_le : s ≤ d - ε := by
      by_contra hgt; push Not at hgt; exact hA_no s hsA ⟨hgt, hsy.trans hy_lt⟩
    have hIcc_V : Set.Icc x y ⊆ V := fun z hz ↦
      Set.mem_biUnion hsA ⟨⟨by linarith [hx.1, hz.1], by linarith [hz.2, hys]⟩,
        N.convex_domain.ordConnected.out (hA_sub hsA) (hV_sub_dom (hCV hyC))
          ⟨by linarith [hx.1, hz.1], hz.2⟩⟩
    have hC_eq : C = connectedComponentIn V y := by
      obtain ⟨t, _, rfl⟩ := hC; exact connectedComponentIn_eq hyC
    rw [hC_eq]
    exact isPreconnected_Icc.subset_connectedComponentIn (Set.right_mem_Icc.mpr hxy.le) hIcc_V
      (Set.left_mem_Icc.mpr hxy.le)
  -- Every component `C ∈ 𝒞` not containing `b` has `sSup C ∈ [a, b]`
  have hC_notb_sup : ∀ C ∈ 𝒞, b ∉ C → BddAbove C ∧ sSup C ∈ Set.Icc a b := by
    intro C hC hbC
    obtain ⟨_, _, hC_conn, hC_ne, ⟨y, hyC, hyab⟩⟩ := hC_props C hC
    have hle_b : ∀ x ∈ C, x ≤ b := fun x hx ↦ by
      by_contra hgt; push Not at hgt
      exact hbC (hC_conn.ordConnected.out hyC hx ⟨hyab.2, hgt.le⟩)
    have hbdd : BddAbove C := ⟨b, hle_b⟩
    exact ⟨hbdd, ⟨hyab.1.trans (le_csSup hbdd hyC), csSup_le hC_ne hle_b⟩⟩
  -- Finiteness of `𝒞` via `C ↦ ⌊sSup C / ε⌋` on `{C ∈ 𝒞 | b ∉ C}`
  have h𝒞_fin : 𝒞.Finite := by
    have h1 : {C ∈ 𝒞 | b ∈ C}.Subsingleton := fun C₁ h₁ C₂ h₂ ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hC_disj C₁ h₁.1 C₂ h₂.1 hne) h₁.2 h₂.2
    have h2 : {C ∈ 𝒞 | b ∉ C}.Finite := by
      let φ : Set ℝ → ℤ := fun C ↦ ⌊sSup C / ε⌋
      have hmaps : Set.MapsTo φ {C ∈ 𝒞 | b ∉ C} (Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋ : Set ℤ) := by
        intro C hC
        obtain ⟨_, hsup⟩ := hC_notb_sup C hC.1 hC.2
        simp only [Finset.coe_Icc, Set.mem_Icc, φ]
        exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hsup.1 hε_pos.le),
          Int.floor_mono (div_le_div_of_nonneg_right hsup.2 hε_pos.le)⟩
      have hinj : Set.InjOn φ {C ∈ 𝒞 | b ∉ C} := by
        intro C₁ h₁ C₂ h₂ heq
        by_contra hne
        obtain ⟨hbdd₁, hsup₁⟩ := hC_notb_sup C₁ h₁.1 h₁.2
        obtain ⟨hbdd₂, hsup₂⟩ := hC_notb_sup C₂ h₂.1 h₂.2
        have hgap : ∀ {A₁ A₂ : Set ℝ}, A₁ ∈ 𝒞 → A₂ ∈ 𝒞 → A₁ ≠ A₂ → BddAbove A₁ → BddAbove A₂ →
            sSup A₂ ∈ N.domain → sSup A₁ ≤ sSup A₂ → sSup A₁ + ε ≤ sSup A₂ := by
          intro A₁ A₂ hA₁ hA₂ hne' hb₁ hb₂ hd₂ hle
          by_contra hgt; push Not at hgt
          obtain ⟨_, _, _, hA₁_ne, _⟩ := hC_props A₁ hA₁
          obtain ⟨_, hsub₂⟩ := hright_gap A₂ hA₂ hb₂ hd₂
          have hlt : max (sSup A₂ - ε) (sSup A₁ - ε) < sSup A₁ :=
            max_lt (by linarith) (by linarith)
          obtain ⟨y, hy₁, hygt⟩ := exists_lt_of_lt_csSup hA₁_ne hlt
          have hy_le : y ≤ sSup A₁ := le_csSup hb₁ hy₁
          have hy_lt₂ : y < sSup A₂ := by
            rcases lt_or_eq_of_le (hy_le.trans hle) with hlt' | heq'
            · exact hlt'
            · exfalso
              obtain ⟨hA₁V, hA₁_open, _, _, _⟩ := hC_props A₁ hA₁
              obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hA₁_open y hy₁
              have hmem : y + δ₁ / 2 ∈ A₁ := hball (by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
              linarith [le_csSup hb₁ hmem]
          exact Set.disjoint_left.mp (hC_disj A₁ hA₁ A₂ hA₂ hne') hy₁
            (hsub₂ ⟨lt_of_le_of_lt (le_max_left _ _) hygt, hy_lt₂⟩).1
        rcases le_total (sSup C₁) (sSup C₂) with hle | hle
        · have hsep := hgap h₁.1 h₂.1 hne hbdd₁ hbdd₂ (hIcc_dom hsup₂) hle
          have hdiv : sSup C₁ / ε + 1 ≤ sSup C₂ / ε := by
            rw [← div_self hε_pos.ne', ← add_div, div_le_div_iff_of_pos_right hε_pos]; linarith
          have hfl : ⌊sSup C₁ / ε⌋ + 1 ≤ ⌊sSup C₂ / ε⌋ := by
            simpa only [Int.floor_add_one] using Int.floor_mono hdiv
          linarith [show ⌊sSup C₁ / ε⌋ = ⌊sSup C₂ / ε⌋ from heq]
        · have hsep := hgap h₂.1 h₁.1 (Ne.symm hne) hbdd₂ hbdd₁ (hIcc_dom hsup₁) hle
          have hdiv : sSup C₂ / ε + 1 ≤ sSup C₁ / ε := by
            rw [← div_self hε_pos.ne', ← add_div, div_le_div_iff_of_pos_right hε_pos]; linarith
          have hfl : ⌊sSup C₂ / ε⌋ + 1 ≤ ⌊sSup C₁ / ε⌋ := by
            simpa only [Int.floor_add_one] using Int.floor_mono hdiv
          linarith [show ⌊sSup C₁ / ε⌋ = ⌊sSup C₂ / ε⌋ from heq]
      exact Set.Finite.of_finite_image
        ((Finset.finite_toSet (Finset.Icc ⌊a / ε⌋ ⌊b / ε⌋)).subset hmaps.image_subset) hinj
    have hu : 𝒞 = {C ∈ 𝒞 | b ∈ C} ∪ {C ∈ 𝒞 | b ∉ C} := by
      ext C; simp only [Set.mem_union, Set.mem_sep_iff]; tauto
    rw [hu]
    exact h1.finite.union h2
  -- Sort `𝒞` by the strictly separating key `key C := if b ∈ C then b + 1 else sSup C`
  classical
  let key : Set ℝ → ℝ := fun C ↦ if b ∈ C then b + 1 else sSup C
  have hkey_inj : Set.InjOn key 𝒞 := by
    intro C₁ h₁ C₂ h₂ heq
    by_contra hne
    by_cases hb₁ : b ∈ C₁ <;> by_cases hb₂ : b ∈ C₂
    · exact Set.disjoint_left.mp (hC_disj C₁ h₁ C₂ h₂ hne) hb₁ hb₂
    · simp only [key, hb₁, hb₂, ite_true, ite_false] at heq
      linarith [(hC_notb_sup C₂ h₂ hb₂).2.2]
    · simp only [key, hb₁, hb₂, ite_true, ite_false] at heq
      linarith [(hC_notb_sup C₁ h₁ hb₁).2.2]
    · simp only [key, hb₁, hb₂, ite_false] at heq
      obtain ⟨hbdd₁, hsup₁⟩ := hC_notb_sup C₁ h₁ hb₁
      obtain ⟨hbdd₂, hsup₂⟩ := hC_notb_sup C₂ h₂ hb₂
      have h1 := (hright_gap C₁ h₁ hbdd₁ (hIcc_dom hsup₁)).2
      have h2 := (hright_gap C₂ h₂ hbdd₂ (hIcc_dom hsup₂)).2
      rw [heq] at h1
      have hpt : sSup C₂ - ε / 2 ∈ Set.Ioo (sSup C₂ - ε) (sSup C₂) := ⟨by linarith, by linarith⟩
      exact Set.disjoint_left.mp (hC_disj C₁ h₁ C₂ h₂ hne) (h1 hpt).1 (h2 hpt).1
  let Kset : Finset ℝ := h𝒞_fin.toFinset.image key
  set m := Kset.card
  let emb : Fin m ↪o ℝ := Kset.orderEmbOfFin rfl
  have hex_comp : ∀ k : Fin m, ∃ C ∈ 𝒞, key C = emb k := fun k ↦ by
    have hmem : emb k ∈ Kset := Finset.orderEmbOfFin_mem Kset rfl k
    rcases Finset.mem_image.mp hmem with ⟨C, hC, hCk⟩
    exact ⟨C, h𝒞_fin.mem_toFinset.mp hC, hCk⟩
  choose comp hcomp_mem hcomp_key using hex_comp
  have hcomp_inj : Function.Injective comp := fun j k heq ↦
    emb.injective ((hcomp_key j).symm.trans (by rw [heq]; exact hcomp_key k))
  have hcomp_ord : ∀ j k : Fin m, j < k → ∀ x ∈ comp j, ∀ y ∈ comp k, x < y := by
    intro j k hjk x hx y hy
    have hkey_lt : key (comp j) < key (comp k) := by
      rw [hcomp_key j, hcomp_key k]; exact emb.strictMono hjk
    have hbj : b ∉ comp j := by
      intro hbj
      by_cases hbk : b ∈ comp k
      · exact hjk.ne (hcomp_inj (by
          by_contra hne; exact Set.disjoint_left.mp (hC_disj _ (hcomp_mem j) _ (hcomp_mem k) hne)
            hbj hbk))
      · simp only [key, hbj, hbk, ite_true, ite_false] at hkey_lt
        linarith [(hC_notb_sup (comp k) (hcomp_mem k) hbk).2.2]
    obtain ⟨hbddj, hsupj⟩ := hC_notb_sup (comp j) (hcomp_mem j) hbj
    have hx_lt_sup : x < sSup (comp j) := by
      obtain ⟨_, hopen, _, _, _⟩ := hC_props (comp j) (hcomp_mem j)
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hmem : x + δ₁ / 2 ∈ comp j := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      linarith [le_csSup hbddj hmem]
    by_contra hge
    push Not at hge
    have hne : comp j ≠ comp k := fun h ↦ hjk.ne (hcomp_inj h)
    have hdisj := hC_disj _ (hcomp_mem j) _ (hcomp_mem k) hne
    -- Since `y ≤ x < sSup (comp j)`, every point of `comp k` must be `< x`
    -- (else convexity of `comp k` forces `x ∈ comp k`, contradicting disjointness)
    have hall_lt : ∀ z ∈ comp k, z < x := fun z hz ↦ by
      by_contra hzx; push Not at hzx
      obtain ⟨_, _, hconn_k, _, _⟩ := hC_props (comp k) (hcomp_mem k)
      exact Set.disjoint_left.mp hdisj hx (hconn_k.ordConnected.out hy hz ⟨hge, hzx⟩)
    by_cases hbk : b ∈ comp k
    · have hbx := hall_lt b hbk
      linarith [hsupj.2]
    · simp only [key, hbj, hbk, ite_false] at hkey_lt
      obtain ⟨_, _, _, hne_k, _⟩ := hC_props (comp k) (hcomp_mem k)
      have hsupk_le : sSup (comp k) ≤ x := csSup_le hne_k fun z hz ↦ (hall_lt z hz).le
      linarith
  -- Define `leftOf C`, `upTo C`, and normalized endpoints `w k, u k`
  let leftOf : Set ℝ → Set ℝ := fun C ↦ {t : ℝ | ∀ x ∈ C, t < x}
  let upTo : Set ℝ → Set ℝ := fun C ↦ {t : ℝ | ∃ x ∈ C, t ≤ x}
  have hleft_meas : ∀ C ∈ 𝒞, MeasurableSet (leftOf C) := fun C hC ↦ by
    obtain ⟨_, hopen, _, hne, _⟩ := hC_props C hC
    by_cases hbdd : BddBelow C
    · have heq : leftOf C = Set.Iic (sInf C) := by
        ext t; simp only [leftOf, Set.mem_ofPred_eq, Set.mem_Iic]
        constructor
        · intro h; exact le_csInf hne fun x hx ↦ (h x hx).le
        · intro h x hx
          obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have hmem : x - δ₁ / 2 ∈ C := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          linarith [csInf_le hbdd hmem]
      rw [heq]; exact measurableSet_Iic
    · have heq : leftOf C = ∅ := by
        ext t; simp only [leftOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hbdd ⟨t, fun x hx ↦ (h x hx).le⟩
      rw [heq]; exact MeasurableSet.empty
  have hup_meas : ∀ C ∈ 𝒞, MeasurableSet (upTo C) := fun C hC ↦ by
    obtain ⟨_, hopen, _, hne, _⟩ := hC_props C hC
    by_cases hbdd : BddAbove C
    · have heq : upTo C = Set.Iio (sSup C) := by
        ext t; simp only [upTo, Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · rintro ⟨x, hx, htx⟩
          obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have hmem : x + δ₁ / 2 ∈ C := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          linarith [le_csSup hbdd hmem]
        · intro ht
          obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup hne ht
          exact ⟨x, hx, htx.le⟩
      rw [heq]; exact measurableSet_Iio
    · have heq : upTo C = Set.univ := by
        ext t; simp only [upTo, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_contra h; push Not at h; exact hbdd ⟨t, fun x hx ↦ (h x hx).le⟩
      rw [heq]; exact MeasurableSet.univ
  have hup_diff_left : ∀ C ∈ 𝒞, upTo C \ leftOf C = C := fun C hC ↦ by
    obtain ⟨_, _, hconn, _, _⟩ := hC_props C hC
    ext t
    simp only [Set.mem_sdiff, upTo, leftOf, Set.mem_ofPred_eq, not_forall, not_lt]
    constructor
    · rintro ⟨⟨x, hx, htx⟩, ⟨y, hy, hyt⟩⟩
      exact hconn.ordConnected.out hy hx ⟨hyt, htx⟩
    · intro ht; exact ⟨⟨t, ht, le_rfl⟩, ⟨t, ht, le_rfl⟩⟩
  have hleft_sub_up : ∀ C ∈ 𝒞, leftOf C ⊆ upTo C := fun C hC t ht ↦ by
    obtain ⟨_, _, _, ⟨x, hx⟩, _⟩ := hC_props C hC
    exact ⟨x, hx, (ht x hx).le⟩
  let w : Fin m → ℝ := fun k ↦ (N.paramMeasure (leftOf (comp k))).toReal / Z
  let u : Fin m → ℝ := fun k ↦ (N.paramMeasure (upTo (comp k))).toReal / Z
  have huw_eq : ∀ k : Fin m, u k - w k = (N.paramMeasure (comp k)).toReal / Z := fun k ↦ by
    have hC := hcomp_mem k
    have hadd : N.paramMeasure (leftOf (comp k)) + N.paramMeasure (comp k) =
        N.paramMeasure (upTo (comp k)) := by
      calc N.paramMeasure (leftOf (comp k)) + N.paramMeasure (comp k)
          = N.paramMeasure (leftOf (comp k)) +
              N.paramMeasure (upTo (comp k) \ leftOf (comp k)) := by rw [hup_diff_left _ hC]
        _ = N.paramMeasure (leftOf (comp k) ∪ (upTo (comp k) \ leftOf (comp k))) :=
              (measure_union disjoint_sdiff_self_right
                ((hup_meas _ hC).diff (hleft_meas _ hC))).symm
        _ = N.paramMeasure (upTo (comp k)) := by
              rw [Set.union_sdiff_cancel (hleft_sub_up _ hC)]
    have h1 : N.paramMeasure (leftOf (comp k)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have h2 : N.paramMeasure (comp k) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    simp only [u, w, ← sub_div]
    rw [← hadd, ENNReal.toReal_add h1 h2]
    ring
  have hwu : ∀ k : Fin m, 0 ≤ w k ∧ w k ≤ u k ∧ u k ≤ 1 := fun k ↦ by
    refine ⟨div_nonneg ENNReal.toReal_nonneg hZ_pos.le, ?_, ?_⟩
    · have h := huw_eq k
      have hnn : 0 ≤ (N.paramMeasure (comp k)).toReal / Z :=
        div_nonneg ENNReal.toReal_nonneg hZ_pos.le
      linarith
    · rw [div_le_one hZ_pos]
      exact ENNReal.toReal_mono hfin (measure_mono (subset_univ _))
  have hord : ∀ j k : Fin m, j < k → u j ≤ w k := fun j k hjk ↦ by
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) (measure_mono ?_)) hZ_pos.le
    rintro t ⟨x, hx, htx⟩ y hy
    exact htx.trans_lt (hcomp_ord j k hjk x hx y hy)
  set q' := ∑ k : Fin m, (u k - w k)
  have hq'_eq : q' = (N.paramMeasure (⋃ k : Fin m, comp k)).toReal / Z := by
    have hpw : Pairwise (Disjoint on comp) := fun j k hne ↦
      hC_disj _ (hcomp_mem j) _ (hcomp_mem k) (fun h ↦ hne (hcomp_inj h))
    have hmeas_c : ∀ k : Fin m, MeasurableSet (comp k) := fun k ↦
      (hC_props _ (hcomp_mem k)).2.1.measurableSet
    have hsum_m : N.paramMeasure (⋃ k : Fin m, comp k) = ∑ k : Fin m, N.paramMeasure (comp k) := by
      rw [measure_iUnion hpw hmeas_c, tsum_fintype]
    simp only [q', huw_eq, ← Finset.sum_div, hsum_m,
      ENNReal.toReal_sum fun k _ ↦ ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))]
  have hVab_sub : V ∩ Set.Icc a b ⊆ ⋃ k : Fin m, comp k := by
    intro t ht
    have hC_mem : connectedComponentIn V t ∈ 𝒞 := ⟨t, ht, rfl⟩
    have hkey_mem : key (connectedComponentIn V t) ∈ Kset :=
      Finset.mem_image.mpr ⟨_, h𝒞_fin.mem_toFinset.mpr hC_mem, rfl⟩
    obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin Kset rfl ▸ hkey_mem :
      key (connectedComponentIn V t) ∈ Set.range emb)
    have hceq : comp k = connectedComponentIn V t :=
      hkey_inj (hcomp_mem k) hC_mem ((hcomp_key k).trans hk)
    exact Set.mem_iUnion.mpr ⟨k, hceq ▸ mem_connectedComponentIn ht.1⟩
  have hunion_sub_V : (⋃ k : Fin m, comp k) ⊆ V :=
    Set.iUnion_subset fun k ↦ (hC_props _ (hcomp_mem k)).1
  have hq'_le : q' ≤ q₀ + Δ := by
    have h1 : N.paramMeasure (⋃ k : Fin m, comp k) ≤ N.paramMeasure V :=
      measure_mono hunion_sub_V
    have h2 : (N.paramMeasure (⋃ k : Fin m, comp k)).toReal ≤
        (N.paramMeasure A).toReal + (N.paramMeasure (V \ A)).toReal := by
      have hto := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) h1
      rwa [hV_eq_add, ENNReal.toReal_add hA_fin hVA_fin] at hto
    rw [hq'_eq]
    have := div_le_div_of_nonneg_right h2 hZ_pos.le
    simpa only [add_div, q₀, Δ] using this
  have hq'_ge : q₀ - 2 * η ≤ q' := by
    have hA_sub_u : A ⊆ Set.Iic a ∪ Set.Ioi b ∪ (A \ V) ∪ (V ∩ Set.Icc a b) := by
      intro t ht
      by_cases hta : t ≤ a
      · exact Or.inl (Or.inl (Or.inl hta))
      · by_cases htb : b < t
        · exact Or.inl (Or.inl (Or.inr htb))
        · by_cases htV : t ∈ V
          · exact Or.inr ⟨htV, le_of_not_ge hta, le_of_not_gt htb⟩
          · exact Or.inl (Or.inr ⟨ht, htV⟩)
    have hmeas_le : N.paramMeasure A ≤
        N.paramMeasure (Set.Iic a) + N.paramMeasure (Set.Ioi b) +
          N.paramMeasure (⋃ k : Fin m, comp k) := by
      calc N.paramMeasure A
          ≤ N.paramMeasure (Set.Iic a ∪ Set.Ioi b ∪ (A \ V) ∪ (V ∩ Set.Icc a b)) :=
              measure_mono hA_sub_u
        _ ≤ N.paramMeasure (Set.Iic a) + N.paramMeasure (Set.Ioi b) +
              N.paramMeasure (A \ V) + N.paramMeasure (V ∩ Set.Icc a b) := by
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              exact measure_union_le _ _
        _ ≤ N.paramMeasure (Set.Iic a) + N.paramMeasure (Set.Ioi b) +
              N.paramMeasure (⋃ k : Fin m, comp k) := by
              rw [hAV_zero, add_zero]
              exact add_le_add le_rfl (measure_mono hVab_sub)
    have hfin1 : N.paramMeasure (Set.Iic a) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have hfin2 : N.paramMeasure (Set.Ioi b) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have hfin3 : N.paramMeasure (⋃ k : Fin m, comp k) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩,
      hfin3⟩) hmeas_le
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2] at hto
    have hadd_b :
        (N.paramMeasure (Set.Iic b)).toReal + (N.paramMeasure (Set.Ioi b)).toReal = Z := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) hfin2,
        ← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
    have hIb : (N.paramMeasure (Set.Ioi b)).toReal / Z < η := by
      have h1 : N.cdf b = (N.paramMeasure (Set.Iic b)).toReal / Z := FinslerNeedle.cdf_def N b
      rw [div_lt_iff₀ hZ_pos]
      rw [h1, lt_div_iff₀ hZ_pos] at hb_cdf
      nlinarith
    have hIa : (N.paramMeasure (Set.Iic a)).toReal / Z < η := by
      rwa [FinslerNeedle.cdf_def] at ha_cdf
    have hdiv := div_le_div_of_nonneg_right hto hZ_pos.le
    rw [add_div, add_div] at hdiv
    rw [hq'_eq]
    linarith [show q₀ = (N.paramMeasure A).toReal / Z from rfl]
  have hq'_mem : q' ∈ Set.Ioo 0 1 := by
    have hγ_q : γ ≤ min q₀ (1 - q₀) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : γ ≤ q₀ / 4 := hγ_q.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 : γ ≤ (1 - q₀) / 4 :=
      hγ_q.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    dsimp only [η] at hq'_ge
    exact ⟨by linarith, by linarith⟩
  -- Approximate balance at each component `comp k` with defect `δ' = δ + η + Δ`
  set δ' := δ + η + Δ
  have hbal_fin : ∀ k : Fin m,
      q' * w k - δ' ≤ ∑ j ∈ Finset.univ.filter (· < k), (u j - w j) := by
    intro k
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (· < k), (u j - w j) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hwu j).2.1
    by_cases hbdd_l : BddBelow (comp k)
    · set c := sInf (comp k)
      have hleft_eq : leftOf (comp k) = Set.Iic c := by
        obtain ⟨_, hopen, _, hne, _⟩ := hC_props (comp k) (hcomp_mem k)
        ext t; simp only [leftOf, Set.mem_ofPred_eq, Set.mem_Iic]
        constructor
        · intro h; exact le_csInf hne fun x hx ↦ (h x hx).le
        · intro h x hx
          obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have hmem : x - δ₁ / 2 ∈ comp k := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          linarith [csInf_le hbdd_l hmem]
      have hwk_eq : w k = N.cdf c := by simp only [w, hleft_eq, FinslerNeedle.cdf_def, Z]
      by_cases hca : c ≤ a
      · have hcdf_le : N.cdf c ≤ η := (N.mono_cdf hfin hca).trans ha_cdf.le
        have hcdf_nn : 0 ≤ N.cdf c := by rw [FinslerNeedle.cdf_def]; positivity
        have hmul_le : q' * w k ≤ η := by
          rw [hwk_eq]
          nlinarith [hq'_mem.1, hq'_mem.2, hcdf_le, hcdf_nn]
        dsimp only [δ']; linarith
      push Not at hca
      obtain ⟨_, _, _, _, ⟨y, hyk, hyab⟩⟩ := hC_props (comp k) (hcomp_mem k)
      have hcb : c ≤ b := (csInf_le hbdd_l hyk).trans hyab.2
      have hc_dom : c ∈ N.domain := hIcc_dom ⟨hca.le, hcb⟩
      have hc_notV : c ∉ V := by
        intro hcV
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hV_open c hcV
        obtain ⟨_, _, _, hne_k, _⟩ := hC_props (comp k) (hcomp_mem k)
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hne_k (by linarith : c < c + δ₁)
        have hseg_sub : Set.Ioo (c - δ₁) (c + δ₁) ⊆ V := fun x hx ↦
          hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        have hC_eq : comp k = connectedComponentIn V y₁ := by
          obtain ⟨t, _, ht⟩ := hcomp_mem k; rw [ht]; exact connectedComponentIn_eq (ht ▸ hy₁)
        have hsub_C : Set.Ioo (c - δ₁) (c + δ₁) ⊆ comp k := by
          rw [hC_eq]
          exact isPreconnected_Ioo.subset_connectedComponentIn
            ⟨lt_of_lt_of_le (by linarith) (csInf_le hbdd_l hy₁), hy₁_lt⟩ hseg_sub
        have hmem : c - δ₁ / 2 ∈ comp k := hsub_C ⟨by linarith, by linarith⟩
        linarith [csInf_le hbdd_l hmem]
      have hsub_union : A ∩ Set.Iic c ⊆
          Set.Iic a ∪ (A \ V) ∪ ⋃ j ∈ Finset.univ.filter (· < k), comp j := by
        intro t ⟨htA, htc⟩
        simp only [Set.mem_Iic] at htc
        by_cases hta : t ≤ a
        · exact Or.inl (Or.inl hta)
        · by_cases htV : t ∈ V
          · right
            have htab : t ∈ Set.Icc a b := ⟨le_of_not_ge hta, htc.trans hcb⟩
            have hC_mem : connectedComponentIn V t ∈ 𝒞 := ⟨t, ⟨htV, htab⟩, rfl⟩
            have hkey_mem : key (connectedComponentIn V t) ∈ Kset :=
              Finset.mem_image.mpr ⟨_, h𝒞_fin.mem_toFinset.mpr hC_mem, rfl⟩
            obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin Kset rfl ▸ hkey_mem :
              key (connectedComponentIn V t) ∈ Set.range emb)
            have hceq : comp j = connectedComponentIn V t :=
              hkey_inj (hcomp_mem j) hC_mem ((hcomp_key j).trans hj)
            have htj : t ∈ comp j := hceq ▸ mem_connectedComponentIn htV
            have hjk : j < k := by
              by_contra hkj; push Not at hkj
              rcases eq_or_lt_of_le hkj with rfl | hlt
              · have hct : c ≤ t := csInf_le hbdd_l htj
                have hteq : t = c := le_antisymm htc hct
                exact hc_notV (hteq ▸ htV)
              · obtain ⟨_, _, _, ⟨x, hxk⟩, _⟩ := hC_props (comp k) (hcomp_mem k)
                have hxt := hcomp_ord k j hlt x hxk t htj
                linarith [csInf_le hbdd_l hxk]
            exact Set.mem_biUnion (by simp [hjk]) htj
          · exact Or.inl (Or.inr ⟨htA, htV⟩)
      have hpw_filt : Set.PairwiseDisjoint (Finset.univ.filter (· < k) : Set (Fin m)) comp :=
        fun j₁ _ j₂ _ hne ↦ hC_disj _ (hcomp_mem j₁) _ (hcomp_mem j₂) (fun h ↦ hne (hcomp_inj h))
      have hmeas_u : N.paramMeasure (⋃ j ∈ Finset.univ.filter (· < k), comp j) =
          ∑ j ∈ Finset.univ.filter (· < k), N.paramMeasure (comp j) :=
        measure_biUnion_finset hpw_filt fun j _ ↦ (hC_props _ (hcomp_mem j)).2.1.measurableSet
      have hle_m : N.paramMeasure (A ∩ Set.Iic c) ≤
          N.paramMeasure (Set.Iic a) +
            ∑ j ∈ Finset.univ.filter (· < k), N.paramMeasure (comp j) := by
        calc N.paramMeasure (A ∩ Set.Iic c)
            ≤ N.paramMeasure (Set.Iic a ∪ (A \ V) ∪
                ⋃ j ∈ Finset.univ.filter (· < k), comp j) := measure_mono hsub_union
          _ ≤ N.paramMeasure (Set.Iic a) + N.paramMeasure (A \ V) +
                N.paramMeasure (⋃ j ∈ Finset.univ.filter (· < k), comp j) :=
                (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
          _ = N.paramMeasure (Set.Iic a) +
                ∑ j ∈ Finset.univ.filter (· < k), N.paramMeasure (comp j) := by
                rw [hAV_zero, add_zero, hmeas_u]
      have hfin_a : N.paramMeasure (Set.Iic a) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
      have hfin_s : (∑ j ∈ Finset.univ.filter (· < k), N.paramMeasure (comp j)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun j _ ↦ ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_a, hfin_s⟩) hle_m
      rw [ENNReal.toReal_add hfin_a hfin_s,
        ENNReal.toReal_sum fun j _ ↦ ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))] at hto
      have hdiv := div_le_div_of_nonneg_right hto hZ_pos.le
      rw [add_div, Finset.sum_div] at hdiv
      have hsum_eq : ∑ j ∈ Finset.univ.filter (· < k), (N.paramMeasure (comp j)).toReal / Z =
          ∑ j ∈ Finset.univ.filter (· < k), (u j - w j) :=
        Finset.sum_congr rfl fun j _ ↦ (huw_eq j).symm
      rw [hsum_eq] at hdiv
      have hbal_c : q₀ * N.cdf c - δ ≤ (N.paramMeasure (A ∩ Set.Iic c)).toReal / Z := hbal c hc_dom
      have hIa_c : (N.paramMeasure (Set.Iic a)).toReal / Z < η := by
        rwa [FinslerNeedle.cdf_def] at ha_cdf
      have hcdf_le1 : N.cdf c ≤ 1 := by
        rw [← hwk_eq]; exact (hwu k).2.1.trans (hwu k).2.2
      have hcdf_nn : 0 ≤ N.cdf c := by rw [← hwk_eq]; exact (hwu k).1
      have hmul_diff : (q' - q₀) * N.cdf c ≤ Δ := by
        have h1 : q' - q₀ ≤ Δ := by linarith [hq'_le]
        have h2 : (q' - q₀) * N.cdf c ≤ Δ * N.cdf c :=
          mul_le_mul_of_nonneg_right h1 hcdf_nn
        have h3 : Δ * N.cdf c ≤ Δ * 1 := mul_le_mul_of_nonneg_left hcdf_le1 hΔ_nn
        linarith
      rw [hwk_eq]
      dsimp only [δ']
      linarith
    · have hleft_empty : leftOf (comp k) = ∅ := by
        ext t; simp only [leftOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hbdd_l ⟨t, fun x hx ↦ (h x hx).le⟩
      have hwk0 : w k = 0 := by simp [w, hleft_empty]
      rw [hwk0, mul_zero]
      dsimp only [δ']
      linarith
  -- Apply the finite algebraic lemma
  obtain ⟨k₀, hk₀⟩ := finite_balanced_profile_lower_bound hq'_mem hwu hord rfl hbal_fin
  -- Lower bound each single component's boundary contribution `(comp j \ A)` via Caffarelli
  have hcomp_bdry : ∀ j : Fin m,
      Real.sqrt K * gaussianIsoperimetricProfile (u j) - (K / 2) * ε ≤
        (N.paramMeasure (comp j \ A)).toReal / (Z * ε) := by
    intro j
    by_cases hdom_sup : BddAbove (comp j) ∧ sSup (comp j) ∈ N.domain
    · obtain ⟨hbdd_j, hd_dom⟩ := hdom_sup
      set d := sSup (comp j)
      obtain ⟨hd_sub_dom, hIoo_sub⟩ := hright_gap (comp j) (hcomp_mem j) hbdd_j hd_dom
      have hup_eq : upTo (comp j) = Set.Iio d := by
        obtain ⟨_, hopen, _, hne, _⟩ := hC_props (comp j) (hcomp_mem j)
        ext t; simp only [upTo, Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · rintro ⟨x, hx, htx⟩
          obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have hmem : x + δ₁ / 2 ∈ comp j := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          linarith [le_csSup hbdd_j hmem]
        · intro ht; obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup hne ht; exact ⟨x, hx, htx.le⟩
      have huj_eq : u j = N.cdf d := by
        have hIic : Set.Iic d = Set.Iio d ∪ {d} := (Set.Iio_union_right (a := d)).symm
        have hm : N.paramMeasure (Set.Iio d) = N.paramMeasure (Set.Iic d) := by
          refine le_antisymm (measure_mono Set.Iio_subset_Iic_self) ?_
          calc N.paramMeasure (Set.Iic d)
              = N.paramMeasure (Set.Iio d ∪ {d}) := by rw [hIic]
            _ ≤ N.paramMeasure (Set.Iio d) + N.paramMeasure {d} := measure_union_le _ _
            _ = N.paramMeasure (Set.Iio d) := by rw [N.paramMeasure_singleton d, add_zero]
        simp [u, hup_eq, hm, FinslerNeedle.cdf_def, Z]
      have hcdf_mem : N.cdf d ∈ Set.Ioo 0 1 := N.cdf_mem_Ioo hfin hd_dom
      have hq_sub := N.gaussianQuantile_cdf_sub_ge hn hK hfin hd_sub_dom hd_dom (by linarith)
      have hcdf_le :
          N.cdf (d - ε) ≤ gaussianCDF (gaussianQuantile (N.cdf d) - Real.sqrt K * ε) := by
        rw [← gaussianCDF_gaussianQuantile (N.cdf_mem_Ioo hfin hd_sub_dom)]
        exact strictMono_gaussianCDF.monotone (by linarith)
      have htaylor := gaussianCDF_sub_ge_mul_profile hcdf_mem
        (mul_nonneg (Real.sqrt_nonneg K) hε_pos.le)
      have hIoo_eq : N.cdf d - N.cdf (d - ε) =
          (N.paramMeasure (Set.Ioo (d - ε) d)).toReal / Z := by
        have hIoc_eq : N.paramMeasure (Set.Ioo (d - ε) d) = N.paramMeasure (Set.Ioc (d - ε) d) := by
          have hu_s : Set.Ioc (d - ε) d = Set.Ioo (d - ε) d ∪ {d} := by
            ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
            constructor
            · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
              · exact Or.inr rfl
              · exact Or.inl ⟨h1, hlt⟩
            · rintro (⟨h1, h2⟩ | rfl)
              · exact ⟨h1, h2.le⟩
              · exact ⟨by linarith, le_rfl⟩
          refine le_antisymm (measure_mono Set.Ioo_subset_Ioc_self) ?_
          calc N.paramMeasure (Set.Ioc (d - ε) d)
              = N.paramMeasure (Set.Ioo (d - ε) d ∪ {d}) := by rw [hu_s]
            _ ≤ N.paramMeasure (Set.Ioo (d - ε) d) + N.paramMeasure {d} := measure_union_le _ _
            _ = N.paramMeasure (Set.Ioo (d - ε) d) := by rw [N.paramMeasure_singleton d, add_zero]
        have hadd : N.paramMeasure (Set.Iic (d - ε)) + N.paramMeasure (Set.Ioc (d - ε) d) =
            N.paramMeasure (Set.Iic d) := by
          rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
            Set.Iic_union_Ioc_eq_Iic (by linarith)]
        have h1 : N.paramMeasure (Set.Iic (d - ε)) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
        have h2 : N.paramMeasure (Set.Ioc (d - ε) d) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
        simp only [FinslerNeedle.cdf_def, ← sub_div, hIoc_eq]
        rw [← hadd, ENNReal.toReal_add h1 h2]; ring
      have hmeas_mono : (N.paramMeasure (Set.Ioo (d - ε) d)).toReal / Z ≤
          (N.paramMeasure (comp j \ A)).toReal / Z :=
        div_le_div_of_nonneg_right (ENNReal.toReal_mono
          (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) (measure_mono hIoo_sub))
          hZ_pos.le
      have hsq : (Real.sqrt K * ε) ^ 2 / 2 = (K / 2) * ε * ε := by
        rw [mul_pow, Real.sq_sqrt hK.le]; ring
      have hcomb : gaussianIsoperimetricProfile (u j) * (Real.sqrt K * ε) - (K / 2) * ε * ε ≤
          (N.paramMeasure (comp j \ A)).toReal / Z := by
        rw [huj_eq, ← hsq]; linarith
      have hdiv := div_le_div_of_nonneg_right hcomb hε_pos.le
      refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
      · field_simp [hε_pos.ne']
      · rw [div_div]
    · -- Otherwise `upTo (comp j) ⊇ N.domain`, so `u j = 1` and `I(u j) = 0`
      have hdom_sub_up : N.domain ⊆ upTo (comp j) := by
        intro t ht_dom
        by_cases hbdd_j : BddAbove (comp j)
        · have hd_not : sSup (comp j) ∉ N.domain := fun h ↦ hdom_sup ⟨hbdd_j, h⟩
          obtain ⟨_, _, _, ⟨x₀, hx₀⟩, _⟩ := hC_props (comp j) (hcomp_mem j)
          have hx₀_dom : x₀ ∈ N.domain := hV_sub_dom ((hC_props _ (hcomp_mem j)).1 hx₀)
          have ht_lt : t < sSup (comp j) := by
            by_contra hge; push Not at hge
            exact hd_not (N.convex_domain.ordConnected.out hx₀_dom ht_dom
              ⟨le_csSup hbdd_j hx₀, hge⟩)
          obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ ht_lt
          exact ⟨x, hx, htx.le⟩
        · by_contra hnot
          exact hbdd_j ⟨t, fun x hx ↦ le_of_not_ge fun htx ↦ hnot ⟨x, hx, htx⟩⟩
      have huj1 : u j = 1 := by
        have hm : N.paramMeasure (upTo (comp j)) = N.paramMeasure Set.univ := by
          refine le_antisymm (measure_mono (subset_univ _)) ?_
          have h1 : N.paramMeasure Set.univ = N.paramMeasure N.domain := by
            refine le_antisymm ?_ (measure_mono (subset_univ _))
            calc N.paramMeasure Set.univ
                = N.paramMeasure (N.domain ∪ N.domainᶜ) := by rw [Set.union_compl_self]
              _ ≤ N.paramMeasure N.domain + N.paramMeasure N.domainᶜ := measure_union_le _ _
              _ = N.paramMeasure N.domain := by rw [N.paramMeasure_compl_domain, add_zero]
          rw [h1]
          exact measure_mono hdom_sub_up
        simp only [u, hm]
        exact div_self hZ_pos.ne'
      rw [huj1, gaussianIsoperimetricProfile_one, mul_zero, zero_sub]
      have h1 : 0 ≤ (K / 2) * ε := by positivity
      have h2 : 0 ≤ (N.paramMeasure (comp j \ A)).toReal / (Z * ε) :=
        div_nonneg ENNReal.toReal_nonneg (mul_pos hZ_pos hε_pos).le
      linarith
  -- Sum over at most two disjoint components `k₀` (and `k₀ - 1` if `0 < k₀.1`)
  have hsum_bdry : Real.sqrt K * (1 - δ' / (q' * (1 - q'))) *
        gaussianIsoperimetricProfile q' - K * ε ≤
      (N.paramMeasure (V \ A)).toReal / (Z * ε) := by
    have hmul := mul_le_mul_of_nonneg_left hk₀ (Real.sqrt_nonneg K)
    by_cases hk0_pos : 0 < k₀.val
    · set k₁ : Fin m := ⟨k₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.isLt⟩
      simp only [hk0_pos, ite_true] at hmul
      have hne : k₁ ≠ k₀ := fun h ↦ by
        have := congr_arg Fin.val h; simp only [k₁] at this; omega
      have hdisj : Disjoint (comp k₀ \ A) (comp k₁ \ A) :=
        (hC_disj _ (hcomp_mem k₀) _ (hcomp_mem k₁) (fun h ↦ hne (hcomp_inj h).symm)).mono
          Set.sdiff_subset Set.sdiff_subset
      have hsub_VA : (comp k₀ \ A) ∪ (comp k₁ \ A) ⊆ V \ A :=
        Set.union_subset
          (Set.sdiff_subset_sdiff_left (hC_props _ (hcomp_mem k₀)).1)
          (Set.sdiff_subset_sdiff_left (hC_props _ (hcomp_mem k₁)).1)
      have hadd_m : (N.paramMeasure (comp k₀ \ A)).toReal + (N.paramMeasure (comp k₁ \ A)).toReal ≤
          (N.paramMeasure (V \ A)).toReal := by
        have hm1 : N.paramMeasure (comp k₀ \ A) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
        have hm2 : N.paramMeasure (comp k₁ \ A) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
        rw [← ENNReal.toReal_add hm1 hm2,
          ← measure_union hdisj ((hC_props _ (hcomp_mem k₁)).2.1.measurableSet.diff hA_meas)]
        exact ENNReal.toReal_mono hVA_fin (measure_mono hsub_VA)
      have hdiv := div_le_div_of_nonneg_right hadd_m (mul_pos hZ_pos hε_pos).le
      rw [add_div] at hdiv
      have hb0 := hcomp_bdry k₀
      have hb1 := hcomp_bdry k₁
      rw [mul_add] at hmul
      linarith
    · simp only [hk0_pos, ite_false, add_zero] at hmul
      have hsub_VA : comp k₀ \ A ⊆ V \ A :=
        Set.sdiff_subset_sdiff_left (hC_props _ (hcomp_mem k₀)).1
      have hmono : (N.paramMeasure (comp k₀ \ A)).toReal / (Z * ε) ≤
          (N.paramMeasure (V \ A)).toReal / (Z * ε) :=
        div_le_div_of_nonneg_right (ENNReal.toReal_mono hVA_fin (measure_mono hsub_VA))
          (mul_pos hZ_pos hε_pos).le
      have hb0 := hcomp_bdry k₀
      have hKε : 0 ≤ (K / 2) * ε := by positivity
      linarith
  -- Compare `Φ (q', η + Δ)` against `L_target + Z * K * γ`
  have hΦ_close : L_target + Z * K * γ ≤ Φ (q', η + Δ) := by
    have hdist : dist (q', η + Δ) (q₀, 0) < γ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [Real.dist_eq, abs_lt]
        have h1 : γ ≤ γ₁ / 4 := min_le_left _ _
        dsimp only [η] at hq'_ge
        exact ⟨by linarith, by linarith⟩
      · dsimp only
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have h1 : γ ≤ γ₁ / 4 := min_le_left _ _
        dsimp only [η]
        linarith
    have hclose := hγ₁ hdist
    rw [Real.dist_eq, hΦ_val, abs_lt] at hclose
    have hZK : Z * K * γ ≤ gap := by
      have hγ_gap : γ ≤ gap / (Z * K + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : (Z * K + 1) * γ ≤ gap :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < Z * K + 1)).mp hγ_gap
      linarith
    dsimp only [gap] at hclose hZK
    linarith [hclose.1]
  have hmul_Z : Φ (q', η + Δ) - Z * K * ε ≤ (N.paramMeasure (V \ A)).toReal / ε := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bdry hZ_pos.le
    have h2 : Z * ((N.paramMeasure (V \ A)).toReal / (Z * ε)) =
        (N.paramMeasure (V \ A)).toReal / ε := by
      field_simp [hZ_pos.ne', hε_pos.ne']
    rw [h2] at h1
    refine (le_of_eq ?_).trans h1
    simp only [Φ, δ']
    ring
  have hfinal_div : L_target ≤ (N.paramMeasure (V \ A)).toReal / ε := by
    have hZK_le : Z * K * ε ≤ Z * K * γ :=
      mul_le_mul_of_nonneg_left hε_lt_γ.le (by positivity)
    linarith
  exact (le_div_iff₀ hε_pos).mp hfinal_div

end NeedleIsoperimetry

end PaperLib.FinslerGeometry
