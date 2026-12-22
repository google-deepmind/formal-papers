module

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Report-Noisy-Max Mechanism and Adaptive Composition

This module develops two foundational measure-theoretic results for pure differential privacy:

1. **Adaptive kernel composition (`InformationTheory.IsApproxIndistinguishable.bind_kernel`)**:
   if $P_1 \approx_{\varepsilon_1, 0} Q_1$ and $K_1, K_2 : R_1 \to \mathrm{Measure}\,R_2$ are
   measurable probability kernels satisfying $K_1(r) \approx_{\varepsilon_2, 0} K_2(r)$ for every
   $r \in R_1$, then $P_1.\mathrm{bind}\,K_1 \approx_{\varepsilon_1 + \varepsilon_2, 0}
   Q_1.\mathrm{bind}\,K_2$.
2. **Report-Noisy-Max with Laplace noise (`InformationTheory.reportNoisyMaxMeasure`)**:
   given a score vector $u : \mathrm{Fin}\,m \to \mathbb{R}$ ($m \ge 1$) and scale $b > 0$,
   adding independent $\mathrm{Lap}(b)$ noise to each coordinate and returning the first maximizing
   index `InformationTheory.argmaxIndex` yields a probability measure on `Fin m` satisfying:
   - $(2\Delta / b, 0)$-indistinguishability for arbitrary score vectors with
     $\max_i |u_i - u'_i| \le \Delta$
     (`InformationTheory.isApproxIndistinguishable_reportNoisyMaxMeasure`);
   - $(\Delta / b, 0)$-indistinguishability for monotonic score vectors satisfying
     $0 \le u'_i - u_i \le \Delta$ for all $i$ or $0 \le u_i - u'_i \le \Delta$ for all $i$
     (`InformationTheory.isApproxIndistinguishable_reportNoisyMaxMeasure_of_le`,
     `InformationTheory.isApproxIndistinguishable_reportNoisyMaxMeasure_of_ge`);
   - **non-monotonic sharpness**: for non-monotonic $1$-sensitive scores on `Fin 2` with gap
     $c - a \ge 20$ and scale $b = 1$, `reportNoisyMaxMeasure` fails $(1, 0)$-indistinguishability
     (`InformationTheory.not_isApproxIndistinguishable_reportNoisyMaxMeasure_of_gap`,
     `InformationTheory.not_isApproxIndistinguishable_reportNoisyMaxMeasure_half`), proving that
     the factor of $2$ in $2\Delta / b$ is necessary without monotonicity.

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.bind_kernel`: adaptive composition of pure
  measure-theoretic indistinguishability via `Measure.bind`.
- `InformationTheory.argmaxIndex`, `InformationTheory.argmaxIndex_eq_iff`,
  `InformationTheory.measurable_argmaxIndex`: deterministic tie-breaking argmax on
  $\mathrm{Fin}\,m \to \mathbb{R}$.
- `InformationTheory.reportNoisyMaxMeasure`,
  `InformationTheory.isProbabilityMeasure_reportNoisyMaxMeasure`: Laplace Report-Noisy-Max
  probability distribution on `Fin m`.
- `InformationTheory.isApproxIndistinguishable_reportNoisyMaxMeasure`,
  `InformationTheory.isApproxIndistinguishable_reportNoisyMaxMeasure_of_le`,
  `InformationTheory.isApproxIndistinguishable_reportNoisyMaxMeasure_of_ge`: general and
  monotonic privacy bounds for Report-Noisy-Max.
- `InformationTheory.not_isApproxIndistinguishable_reportNoisyMaxMeasure_of_gap`,
  `InformationTheory.not_isApproxIndistinguishable_reportNoisyMaxMeasure_half`: sharpness
  counterexamples for non-monotonic Report-Noisy-Max.

## References

* Vladimir Dvorkin, Audun Botterud, *Differentially Private Algorithms for Synthetic Power
  System Datasets*, arXiv:2303.11079 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Adaptive kernel composition for pure indistinguishability -/

section AdaptiveComposition

private lemma bind_kernel_apply_le {R₁ R₂ : Type*} [MeasurableSpace R₁] [MeasurableSpace R₂]
    {ε₁ ε₂ : ℝ} {P₁ Q₁ : Measure R₁} {K₁ K₂ : R₁ → Measure R₂}
    (h₁ : IsApproxIndistinguishable ε₁ 0 P₁ Q₁)
    (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    (h₂ : ∀ r, IsApproxIndistinguishable ε₂ 0 (K₁ r) (K₂ r))
    {E : Set R₂} (hE : MeasurableSet E) :
    (P₁.bind K₁) E ≤ ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (Q₁.bind K₂) E := by
  rw [Measure.bind_apply hE hK₁m.aemeasurable, Measure.bind_apply hE hK₂m.aemeasurable]
  have hstep₁ :
      (∫⁻ r, K₁ r E ∂P₁) ≤ ENNReal.ofReal (Real.exp ε₂) * ∫⁻ r, K₂ r E ∂P₁ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun r ↦ ?_
    simpa [smul_apply, smul_eq_mul] using (h₂ r).le_smul E
  have hstep₂ :
      (∫⁻ r, K₂ r E ∂P₁) ≤ ENNReal.ofReal (Real.exp ε₁) * ∫⁻ r, K₂ r E ∂Q₁ := by
    calc
      (∫⁻ r, K₂ r E ∂P₁) ≤ ∫⁻ r, K₂ r E ∂(ENNReal.ofReal (Real.exp ε₁) • Q₁) :=
        lintegral_mono' h₁.le_smul le_rfl
      _ = ENNReal.ofReal (Real.exp ε₁) * ∫⁻ r, K₂ r E ∂Q₁ := by
        rw [lintegral_smul_measure, smul_eq_mul]
  calc
    (∫⁻ r, K₁ r E ∂P₁)
        ≤ ENNReal.ofReal (Real.exp ε₂) * (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ r, K₂ r E ∂Q₁) :=
      hstep₁.trans (mul_le_mul_of_nonneg_left hstep₂ (by positivity))
    _ = (ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂)) * ∫⁻ r, K₂ r E ∂Q₁ := by
      ring
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ r, K₂ r E ∂Q₁ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add]

/-- Adaptive kernel composition for pure measure-theoretic indistinguishability: if
$P_1 \approx_{\varepsilon_1, 0} Q_1$ and $K_1, K_2 : R_1 \to \mathrm{Measure}\,R_2$ are measurable
probability kernels satisfying $K_1(r) \approx_{\varepsilon_2, 0} K_2(r)$ for every $r \in R_1$,
then $P_1.\mathrm{bind}\,K_1 \approx_{\varepsilon_1 + \varepsilon_2, 0} Q_1.\mathrm{bind}\,K_2$. -/
theorem IsApproxIndistinguishable.bind_kernel {R₁ R₂ : Type*}
    [MeasurableSpace R₁] [MeasurableSpace R₂] {ε₁ ε₂ : ℝ}
    {P₁ Q₁ : Measure R₁} {K₁ K₂ : R₁ → Measure R₂}
    (h₁ : IsApproxIndistinguishable ε₁ 0 P₁ Q₁)
    (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    (hK₁p : ∀ r, IsProbabilityMeasure (K₁ r))
    (hK₂p : ∀ r, IsProbabilityMeasure (K₂ r))
    (h₂ : ∀ r, IsApproxIndistinguishable ε₂ 0 (K₁ r) (K₂ r)) :
    IsApproxIndistinguishable (ε₁ + ε₂) 0 (P₁.bind K₁) (Q₁.bind K₂) := by
  have _ : IsFiniteMeasure P₁ := h₁.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q₁ := h₁.isFiniteMeasure_right
  have _ : ∀ r, IsProbabilityMeasure (K₁ r) := hK₁p
  have _ : ∀ r, IsProbabilityMeasure (K₂ r) := hK₂p
  have _ : IsFiniteMeasure (P₁.bind K₁) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK₁m.aemeasurable]
    simp [measure_lt_top P₁ Set.univ]⟩
  have _ : IsFiniteMeasure (Q₁.bind K₂) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK₂m.aemeasurable]
    simp [measure_lt_top Q₁ Set.univ]⟩
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  have h12 := bind_kernel_apply_le h₁ hK₁m hK₂m h₂ hE
  have h21 := bind_kernel_apply_le h₁.symm hK₂m hK₁m (fun r ↦ (h₂ r).symm) hE
  have hleft := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q₁.bind K₂) E)) h12
  have hright := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P₁.bind K₁) E)) h21
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ← measureReal_def] at hleft hright
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨by simpa using hleft, by simpa using hright⟩

end AdaptiveComposition

/-! ### Deterministic Argmax and Report-Noisy-Max Measure -/

section ReportNoisyMaxDefs

variable {m : ℕ} [NeZero m]

/-- Smallest index in `Fin m` attaining the maximum coordinate value of `z : Fin m → ℝ`. -/
noncomputable def argmaxIndex (z : Fin m → ℝ) : Fin m :=
  Finset.min' (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin m, z j ≤ z i) (by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩)

/-- Characterization of `InformationTheory.argmaxIndex`: `argmaxIndex z = k` if and only if
`z j ≤ z k` for every `j` and `z j < z k` for every `j < k`. -/
lemma argmaxIndex_eq_iff (z : Fin m → ℝ) (k : Fin m) :
    argmaxIndex z = k ↔ (∀ j : Fin m, z j ≤ z k) ∧ ∀ j : Fin m, j < k → z j < z k := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin m, z j ≤ z i
  have hne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩
  change Finset.min' S hne = k ↔ _
  constructor
  · intro hk
    have hk_mem : k ∈ S := hk ▸ Finset.min'_mem S hne
    have hmax : ∀ j : Fin m, z j ≤ z k := (Finset.mem_filter.mp hk_mem).2
    refine ⟨hmax, fun j hjk ↦ ?_⟩
    by_contra hge
    have hzk : z k ≤ z j := not_lt.mp hge
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun l ↦ (hmax l).trans hzk⟩
    have hkj : k ≤ j := hk ▸ Finset.min'_le S j hj_mem
    exact (not_le_of_gt hjk) hkj
  · rintro ⟨hmax, hlt⟩
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmax⟩
    refine le_antisymm (Finset.min'_le S k hk_mem) ?_
    refine Finset.le_min' S hne k fun j hj ↦ ?_
    by_contra hlt'
    have hjk : j < k := lt_of_not_ge hlt'
    have hkj : z k ≤ z j := (Finset.mem_filter.mp hj).2 k
    exact (not_le_of_gt (hlt j hjk)) hkj

/-- `argmaxIndex z` maximizes `z` across all coordinates. -/
lemma le_argmaxIndex (z : Fin m → ℝ) (j : Fin m) : z j ≤ z (argmaxIndex z) :=
  ((argmaxIndex_eq_iff z (argmaxIndex z)).mp rfl).1 j

/-- Adding a constant to every coordinate leaves `InformationTheory.argmaxIndex` unchanged. -/
lemma argmaxIndex_add_const (z : Fin m → ℝ) (c : ℝ) :
    argmaxIndex (fun i ↦ z i + c) = argmaxIndex z := by
  rw [argmaxIndex_eq_iff]
  have h := (argmaxIndex_eq_iff z (argmaxIndex z)).mp rfl
  exact ⟨fun j ↦ by linarith [h.1 j], fun j hj ↦ by linarith [h.2 j hj]⟩

/-- On `Fin 2`, `argmaxIndex z = 0` holds if and only if `z 1 ≤ z 0`. -/
lemma argmaxIndex_fin_two_eq_zero_iff (z : Fin 2 → ℝ) :
    argmaxIndex z = 0 ↔ z 1 ≤ z 0 := by
  rw [argmaxIndex_eq_iff]
  constructor
  · intro h; exact h.1 1
  · intro h
    refine ⟨fun j ↦ ?_, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩
    fin_cases j
    · exact le_rfl
    · exact h

/-- `InformationTheory.argmaxIndex` is measurable from `Fin m → ℝ` to `Fin m`. -/
theorem measurable_argmaxIndex : Measurable (argmaxIndex (m := m)) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : argmaxIndex ⁻¹' ({k} : Set (Fin m)) =
      (⋂ j : Fin m, {z : Fin m → ℝ | z j ≤ z k}) ∩
        (⋂ j : Fin m, ⋂ (_ : j < k), {z : Fin m → ℝ | z j < z k}) := by
    ext z
    simp [argmaxIndex_eq_iff]
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k)
  · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply k)

/-- Laplace Report-Noisy-Max mechanism on `Fin m`: adds independent $\mathrm{Lap}(b)$ noise to each
score coordinate $u_i$ and returns the maximizing index `argmaxIndex`. -/
noncomputable def reportNoisyMaxMeasure (u : Fin m → ℝ) (b : ℝ) : Measure (Fin m) :=
  (laplacePiMeasure u b).map argmaxIndex

/-- Unfolding equation for `InformationTheory.reportNoisyMaxMeasure`. -/
lemma reportNoisyMaxMeasure_def (u : Fin m → ℝ) (b : ℝ) :
    reportNoisyMaxMeasure u b = (laplacePiMeasure u b).map argmaxIndex := by rfl

/-- For `0 < b`, `reportNoisyMaxMeasure u b` is a probability measure on `Fin m`. -/
theorem isProbabilityMeasure_reportNoisyMaxMeasure {b : ℝ} (hb : 0 < b) (u : Fin m → ℝ) :
    IsProbabilityMeasure (reportNoisyMaxMeasure u b) := by
  have _ : IsProbabilityMeasure (laplacePiMeasure u b) :=
    isProbabilityMeasure_laplacePiMeasure hb u
  rw [reportNoisyMaxMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_argmaxIndex.aemeasurable).mpr inferInstance

end ReportNoisyMaxDefs

/-! ### General and Monotonic Privacy Bounds for Report-Noisy-Max -/

section ReportNoisyMaxPrivacy

variable {m : ℕ} [NeZero m]

private lemma reportNoisyMaxMeasure_singleton_le_of_shift {u u' : Fin m → ℝ} {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (k : Fin m)
    (hshift : ∀ j : Fin m, j ≠ k → (u' j - u j) ≤ (u' k - u k) + c) :
    reportNoisyMaxMeasure u b {k} ≤
      ENNReal.ofReal (Real.exp (c / b)) * reportNoisyMaxMeasure u' b {k} := by
  let shift : Fin m → ℝ := (u' - u) + Pi.single k c
  let v : Fin m → ℝ := u' + Pi.single k c
  let T : (Fin m → ℝ) → (Fin m → ℝ) := fun z ↦ z + shift
  have hTm : Measurable T := measurable_id.add measurable_const
  have hsub : argmaxIndex ⁻¹' ({k} : Set (Fin m)) ⊆
      T ⁻¹' (argmaxIndex ⁻¹' ({k} : Set (Fin m))) := by
    intro z hz
    simp only [mem_preimage, mem_singleton_iff, argmaxIndex_eq_iff] at hz ⊢
    constructor
    · intro j
      by_cases hjk : j = k
      · subst hjk; exact le_rfl
      · have h1 := hz.1 j
        have h2 := hshift j hjk
        simp only [T, shift, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hjk, add_zero]
        linarith
    · intro j hjk
      have hne : j ≠ k := ne_of_lt hjk
      have h1 := hz.2 j hjk
      have h2 := hshift j hne
      simp only [T, shift, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne, add_zero]
      linarith
  have hmap : (laplacePiMeasure u b).map T = laplacePiMeasure v b := by
    have hu : u + shift = v := by
      ext j
      simp only [shift, v, Pi.add_apply, Pi.sub_apply]
      ring
    rw [laplacePiMeasure_map_add_const, hu]
  have hind : IsApproxIndistinguishable (c / b) 0
      (laplacePiMeasure v b) (laplacePiMeasure u' b) := by
    have hsum : ∑ j : Fin m, |v j - u' j| = c := by
      rw [Finset.sum_eq_single k]
      · simp [v, abs_of_nonneg hc]
      · intro j _ hjk; simp [v, Pi.single_eq_of_ne hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simpa [hsum] using isApproxIndistinguishable_laplacePiMeasure hb v u'
  have hEk : MeasurableSet (argmaxIndex ⁻¹' ({k} : Set (Fin m))) :=
    measurable_argmaxIndex (measurableSet_singleton k)
  rw [reportNoisyMaxMeasure_def, reportNoisyMaxMeasure_def,
    Measure.map_apply measurable_argmaxIndex (measurableSet_singleton k),
    Measure.map_apply measurable_argmaxIndex (measurableSet_singleton k)]
  calc
    laplacePiMeasure u b (argmaxIndex ⁻¹' {k})
        ≤ laplacePiMeasure u b (T ⁻¹' (argmaxIndex ⁻¹' {k})) := measure_mono hsub
    _ = ((laplacePiMeasure u b).map T) (argmaxIndex ⁻¹' {k}) :=
          (Measure.map_apply hTm hEk).symm
    _ = laplacePiMeasure v b (argmaxIndex ⁻¹' {k}) := by rw [hmap]
    _ ≤ ENNReal.ofReal (Real.exp (c / b)) * laplacePiMeasure u' b (argmaxIndex ⁻¹' {k}) := by
          simpa [smul_apply, smul_eq_mul] using hind.le_smul (argmaxIndex ⁻¹' {k})

private lemma isApproxIndistinguishable_reportNoisyMaxMeasure_of_shift {u u' : Fin m → ℝ}
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (h1 : ∀ k j : Fin m, j ≠ k → (u' j - u j) ≤ (u' k - u k) + c)
    (h2 : ∀ k j : Fin m, j ≠ k → (u j - u' j) ≤ (u k - u' k) + c) :
    IsApproxIndistinguishable (c / b) 0
      (reportNoisyMaxMeasure u b) (reportNoisyMaxMeasure u' b) := by
  have _ : IsProbabilityMeasure (reportNoisyMaxMeasure u b) :=
    isProbabilityMeasure_reportNoisyMaxMeasure hb u
  have _ : IsProbabilityMeasure (reportNoisyMaxMeasure u' b) :=
    isProbabilityMeasure_reportNoisyMaxMeasure hb u'
  rw [isApproxIndistinguishable_iff_forall]
  intro E _
  classical
  let S : Finset (Fin m) := Finset.univ.filter (· ∈ E)
  have hE : E = ⋃ k ∈ S, ({k} : Set (Fin m)) := by ext k; simp [S]
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint (fun k : Fin m ↦ ({k} : Set (Fin m))) := by
    intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  have hreal_le : ∀ (P Q : Measure (Fin m)) [IsFiniteMeasure P] [IsFiniteMeasure Q],
      (∀ k : Fin m, P {k} ≤ ENNReal.ofReal (Real.exp (c / b)) * Q {k}) →
      P.real E ≤ Real.exp (c / b) * Q.real E := by
    intro P Q _ _ hpt
    rw [hE, measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k),
      measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q {k})) (hpt k)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def]
      using hto
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr
    ⟨by simpa using hreal_le (reportNoisyMaxMeasure u b) (reportNoisyMaxMeasure u' b)
          fun k ↦ reportNoisyMaxMeasure_singleton_le_of_shift hb hc k (h1 k),
     by simpa using hreal_le (reportNoisyMaxMeasure u' b) (reportNoisyMaxMeasure u b)
          fun k ↦ reportNoisyMaxMeasure_singleton_le_of_shift hb hc k (h2 k)⟩

/-- General (non-monotonic) privacy guarantee for Report-Noisy-Max with Laplace noise: if
$b > 0$, $\Delta \ge 0$, and $|u_i - u'_i| \le \Delta$ for all $i \in \mathrm{Fin}\,m$, then
`reportNoisyMaxMeasure u b` and `reportNoisyMaxMeasure u' b` are
$(2\Delta / b, 0)$-indistinguishable. In particular, scale $b = 2\Delta / \varepsilon$ attains
$\varepsilon$-differential privacy. -/
theorem isApproxIndistinguishable_reportNoisyMaxMeasure {u u' : Fin m → ℝ} {b Δ : ℝ}
    (hb : 0 < b) (hΔ : 0 ≤ Δ) (hu : ∀ i : Fin m, |u i - u' i| ≤ Δ) :
    IsApproxIndistinguishable (2 * Δ / b) 0
      (reportNoisyMaxMeasure u b) (reportNoisyMaxMeasure u' b) := by
  refine isApproxIndistinguishable_reportNoisyMaxMeasure_of_shift hb (by linarith) ?_ ?_
  · intro k j _
    have hk := (abs_le.mp (hu k)).2
    have hj := (abs_le.mp (hu j)).1
    linarith
  · intro k j _
    have hk := (abs_le.mp (hu k)).1
    have hj := (abs_le.mp (hu j)).2
    linarith

/-- Monotonic privacy guarantee for Report-Noisy-Max (Dwork--Roth §3.3): if $b > 0$, $\Delta \ge 0$,
and $0 \le u'_i - u_i \le \Delta$ for all $i \in \mathrm{Fin}\,m$, then `reportNoisyMaxMeasure u b`
and `reportNoisyMaxMeasure u' b` are $(\Delta / b, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_reportNoisyMaxMeasure_of_le {u u' : Fin m → ℝ} {b Δ : ℝ}
    (hb : 0 < b) (hΔ : 0 ≤ Δ) (hle : ∀ i : Fin m, u i ≤ u' i)
    (hdiff : ∀ i : Fin m, u' i - u i ≤ Δ) :
    IsApproxIndistinguishable (Δ / b) 0
      (reportNoisyMaxMeasure u b) (reportNoisyMaxMeasure u' b) := by
  refine isApproxIndistinguishable_reportNoisyMaxMeasure_of_shift hb hΔ ?_ ?_
  · intro k j _
    have hk := hle k
    have hj := hdiff j
    linarith
  · intro k j _
    have hk := hdiff k
    have hj := hle j
    linarith

/-- Symmetric monotonic privacy guarantee for Report-Noisy-Max when $0 \le u_i - u'_i \le \Delta$
for all $i \in \mathrm{Fin}\,m$. -/
theorem isApproxIndistinguishable_reportNoisyMaxMeasure_of_ge {u u' : Fin m → ℝ} {b Δ : ℝ}
    (hb : 0 < b) (hΔ : 0 ≤ Δ) (hge : ∀ i : Fin m, u' i ≤ u i)
    (hdiff : ∀ i : Fin m, u i - u' i ≤ Δ) :
    IsApproxIndistinguishable (Δ / b) 0
      (reportNoisyMaxMeasure u b) (reportNoisyMaxMeasure u' b) :=
  (isApproxIndistinguishable_reportNoisyMaxMeasure_of_le hb hΔ hge hdiff).symm

end ReportNoisyMaxPrivacy

/-! ### Sharpness Counterexample for Non-Monotonic Report-Noisy-Max -/

section ReportNoisyMaxSharpness

private lemma laplacePiMeasure_fin_two_eq_map (u : Fin 2 → ℝ) {b : ℝ} (hb : 0 < b) :
    laplacePiMeasure u b =
      ((TauCeti.Probability.laplaceMeasure (u 0) b).prod
        (TauCeti.Probability.laplaceMeasure (u 1) b)).map (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
  have _ : ∀ i : Fin 2, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (u i) b) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (u i)
  rw [laplacePiMeasure_def]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
    rw [measurable_pi_iff]
    intro i; fin_cases i
    · simpa using measurable_fst
    · simpa using measurable_snd
  refine Measure.pi_eq (μ := fun i : Fin 2 ↦
    TauCeti.Probability.laplaceMeasure (u i) b) fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> simpa
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private lemma reportNoisyMaxMeasure_fin_two_zero_eq (u₀ u₁ : ℝ) :
    reportNoisyMaxMeasure ![u₀, u₁] 1 {0} =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
        (fun p ↦ TauCeti.Probability.laplacePDF u₀ 1 p.1 *
          TauCeti.Probability.laplacePDF u₁ 1 p.2) (x, y) ∂volume ∂volume := by
  let φ : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
  have hφm : Measurable φ := by
    rw [measurable_pi_iff]
    intro i; fin_cases i
    · simpa [φ] using measurable_fst
    · simpa [φ] using measurable_snd
  have hA : MeasurableSet ({p : ℝ × ℝ | p.2 ≤ p.1}) :=
    measurableSet_le measurable_snd measurable_fst
  have hpre : φ ⁻¹' (argmaxIndex ⁻¹' ({0} : Set (Fin 2))) = {p : ℝ × ℝ | p.2 ≤ p.1} := by
    ext ⟨x, y⟩
    simp [φ, argmaxIndex_fin_two_eq_zero_iff]
  have h1 : reportNoisyMaxMeasure ![u₀, u₁] 1 {0} =
      ((TauCeti.Probability.laplaceMeasure u₀ 1).prod
        (TauCeti.Probability.laplaceMeasure u₁ 1)) {p : ℝ × ℝ | p.2 ≤ p.1} := by
    rw [reportNoisyMaxMeasure_def,
      Measure.map_apply measurable_argmaxIndex (measurableSet_singleton 0),
      laplacePiMeasure_fin_two_eq_map _ zero_lt_one,
      Measure.map_apply hφm (measurable_argmaxIndex (measurableSet_singleton 0)), hpre]
    rfl
  rw [h1]
  have hμ₀ : TauCeti.Probability.laplaceMeasure u₀ 1 =
      volume.withDensity (TauCeti.Probability.laplacePDF u₀ 1) :=
    TauCeti.Probability.laplaceMeasure_eq_withDensity u₀ 1
  have hμ₁ : TauCeti.Probability.laplaceMeasure u₁ 1 =
      volume.withDensity (TauCeti.Probability.laplacePDF u₁ 1) :=
    TauCeti.Probability.laplaceMeasure_eq_withDensity u₁ 1
  rw [hμ₀, hμ₁, Measure.prod_apply_symm hA]
  have hlin : ∀ y : ℝ,
      volume.withDensity (TauCeti.Probability.laplacePDF u₀ 1)
        ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1}) =
      ∫⁻ x : ℝ, ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
        (fun p ↦ TauCeti.Probability.laplacePDF u₀ 1 p.1) (x, y) ∂volume := fun y ↦ by
    have hsy : MeasurableSet ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1}) :=
      measurable_id.prodMk measurable_const hA
    rw [withDensity_apply _ hsy, ← lintegral_indicator hsy]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxy : y ≤ x
    · simp [hxy]
    · simp [hxy]
  simp_rw [hlin]
  rw [lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_laplacePDF u₁ 1)
    (by
      have hm : Measurable (({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
          (fun p : ℝ × ℝ ↦ TauCeti.Probability.laplacePDF u₀ 1 p.1)) :=
        ((TauCeti.Probability.measurable_laplacePDF u₀ 1).comp measurable_fst).indicator hA
      exact hm.lintegral_prod_left')]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (by
    have hm : Measurable (({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
        (fun p : ℝ × ℝ ↦ TauCeti.Probability.laplacePDF u₀ 1 p.1)) :=
      ((TauCeti.Probability.measurable_laplacePDF u₀ 1).comp measurable_fst).indicator hA
    exact hm.comp (measurable_id.prodMk measurable_const))]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxy : y ≤ x
  · simp [hxy, mul_comm]
  · simp [hxy]

private lemma laplacePDF_mid_ratio {c x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ c) :
    TauCeti.Probability.laplacePDF 1 1 x * TauCeti.Probability.laplacePDF c 1 y =
      ENNReal.ofReal (Real.exp 2) *
        (TauCeti.Probability.laplacePDF 0 1 x * TauCeti.Probability.laplacePDF (c + 1) 1 y) := by
  simp only [TauCeti.Probability.laplacePDF_of_pos zero_lt_one, div_one]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_nonneg 2)]
  congr 1
  have h1 : |x - 1| = x - 1 := abs_of_nonneg (by linarith)
  have h2 : |x - 0| = x := by rw [sub_zero]; exact abs_of_nonneg (by linarith)
  have h3 : |y - c| = c - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
  have h4 : |y - (c + 1)| = c + 1 - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
  rw [h1, h2, h3, h4]
  have hexp : Real.exp (-(x - 1)) * Real.exp (-(c - y)) =
      Real.exp 2 * (Real.exp (-x) * Real.exp (-(c + 1 - y))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc
    (2 * (1 : ℝ))⁻¹ * Real.exp (-(x - 1)) * ((2 * (1 : ℝ))⁻¹ * Real.exp (-(c - y)))
        = (2 * (1 : ℝ))⁻¹ * (2 * (1 : ℝ))⁻¹ * (Real.exp (-(x - 1)) * Real.exp (-(c - y))) := by
          ring
    _ = (2 * (1 : ℝ))⁻¹ * (2 * (1 : ℝ))⁻¹ *
          (Real.exp 2 * (Real.exp (-x) * Real.exp (-(c + 1 - y)))) := by rw [hexp]
    _ = Real.exp 2 *
          ((2 * (1 : ℝ))⁻¹ * Real.exp (-x) * ((2 * (1 : ℝ))⁻¹ * Real.exp (-(c + 1 - y)))) := by
          ring

private lemma reportNoisyMaxMeasure_fin_two_lower (c : ℝ) :
    ENNReal.ofReal ((c - 2) / 4 * Real.exp (-c - 2)) ≤
      ((TauCeti.Probability.laplaceMeasure 0 1).prod
        (TauCeti.Probability.laplaceMeasure (c + 1) 1))
        {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 ≤ c ∧ p.2 ≤ p.1} := by
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 ≤ c ∧ p.2 ≤ p.1}
  have hR : MeasurableSet R :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le measurable_snd measurable_fst))
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    TauCeti.Probability.laplaceMeasure_eq_withDensity, Measure.prod_apply_symm hR]
  have hstep : ∀ y ∈ Set.Icc (1 : ℝ) (c - 1),
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-c - 2)) ≤
        volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R) *
          TauCeti.Probability.laplacePDF (c + 1) 1 y := by
    intro y hy
    have hsub : Set.Icc y (y + 1) ⊆ (fun x : ℝ ↦ (x, y)) ⁻¹' R := by
      intro x hx
      exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2], hx.1⟩
    have hinner : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(y + 1))) ≤
        volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R) := by
      calc
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(y + 1)))
            = ∫⁻ _x in Set.Icc y (y + 1), ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(y + 1))) := by
              rw [setLIntegral_const, Real.volume_Icc]
              have hlen : (y + 1) - y = 1 := by ring
              rw [hlen, ENNReal.ofReal_one, mul_one]
        _ ≤ ∫⁻ x in Set.Icc y (y + 1), TauCeti.Probability.laplacePDF 0 1 x := by
              refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
              rw [TauCeti.Probability.laplacePDF_of_pos zero_lt_one]
              refine ENNReal.ofReal_le_ofReal ?_
              have hax : |x - 0| = x := by
                rw [sub_zero]
                exact abs_of_nonneg (by linarith [hy.1, hx.1])
              rw [hax, div_one, mul_one, one_div]
              gcongr
              exact hx.2
        _ = volume.withDensity (TauCeti.Probability.laplacePDF 0 1) (Set.Icc y (y + 1)) :=
              (withDensity_apply _ measurableSet_Icc).symm
        _ ≤ volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R) :=
              measure_mono hsub
    have hy_pdf : TauCeti.Probability.laplacePDF (c + 1) 1 y =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (y - (c + 1))) := by
      rw [TauCeti.Probability.laplacePDF_of_pos zero_lt_one]
      have hay : |y - (c + 1)| = (c + 1) - y := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hy.2])
      rw [hay, div_one, mul_one]
      congr 1; ring_nf
    calc
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-c - 2))
          = ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(y + 1))) *
              ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (y - (c + 1))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hexp : Real.exp (-(y + 1)) * Real.exp (y - (c + 1)) = Real.exp (-c - 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              (1 / 4 : ℝ) * Real.exp (-c - 2)
                  = (1 / 4 : ℝ) * (Real.exp (-(y + 1)) * Real.exp (y - (c + 1))) := by rw [hexp]
              _ = (1 / 2 : ℝ) * Real.exp (-(y + 1)) * ((1 / 2 : ℝ) * Real.exp (y - (c + 1))) := by
                  ring
      _ ≤ volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R) *
            TauCeti.Probability.laplacePDF (c + 1) 1 y := by
          rw [hy_pdf]
          gcongr
  have hmeas_g : Measurable (fun y : ℝ ↦
      volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R)) :=
    measurable_measure_prodMk_right hR
  rw [lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_laplacePDF (c + 1) 1)
    hmeas_g]
  calc
    ENNReal.ofReal ((c - 2) / 4 * Real.exp (-c - 2))
        = ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-c - 2)) * ENNReal.ofReal (c - 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
    _ = ∫⁻ _y in Set.Icc (1 : ℝ) (c - 1),
          ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-c - 2)) := by
          rw [setLIntegral_const, Real.volume_Icc]
          have hlen : (c - 1) - 1 = c - 2 := by ring
          rw [hlen]
    _ ≤ ∫⁻ y in Set.Icc (1 : ℝ) (c - 1),
          TauCeti.Probability.laplacePDF (c + 1) 1 y *
            volume.withDensity (TauCeti.Probability.laplacePDF 0 1)
              ((fun x : ℝ ↦ (x, y)) ⁻¹' R) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
          rw [mul_comm (TauCeti.Probability.laplacePDF (c + 1) 1 y)]
          exact hstep y hy
    _ ≤ ∫⁻ y : ℝ,
          TauCeti.Probability.laplacePDF (c + 1) 1 y *
            volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R) :=
          setLIntegral_le_lintegral _ _

private lemma reportNoisyMaxMeasure_fin_two_tail_le {c : ℝ} (hc : 20 ≤ c) :
    ((TauCeti.Probability.laplaceMeasure 0 1).prod
        (TauCeti.Probability.laplaceMeasure (c + 1) 1))
      ({p : ℝ × ℝ | p.2 ≤ p.1} \ {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 ≤ c ∧ p.2 ≤ p.1}) ≤
      ENNReal.ofReal (Real.exp (-c)) := by
  let μ := (TauCeti.Probability.laplaceMeasure 0 1).prod
    (TauCeti.Probability.laplaceMeasure (c + 1) 1)
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (c + 1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one (c + 1)
  have hsub :
      ({p : ℝ × ℝ | p.2 ≤ p.1} \ {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 ≤ c ∧ p.2 ≤ p.1}) ⊆
        (Set.Iio (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) ∪ (Set.Ici c ×ˢ Set.Ioi c) := by
    rintro ⟨x, y⟩ ⟨hyx, hnot⟩
    by_cases hx : x < 1
    · exact Or.inl ⟨hx, le_trans hyx hx.le⟩
    · have hx1 : 1 ≤ x := not_lt.mp hx
      have hyc : c < y := by
        by_contra hle
        exact hnot ⟨hx1, not_lt.mp hle, hyx⟩
      exact Or.inr ⟨le_trans hyc.le hyx, hyc⟩
  have h1 : μ (Set.Iio (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) ≤ ENNReal.ofReal (Real.exp (-c) / 2) := by
    rw [Measure.prod_prod]
    have hL : TauCeti.Probability.laplaceMeasure 0 1 (Set.Iio 1) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
    have hR : TauCeti.Probability.laplaceMeasure (c + 1) 1 (Set.Iic 1) =
        ENNReal.ofReal (Real.exp (-c) / 2) := by
      have hr := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le (μ := c + 1) (b := 1)
        zero_lt_one (x := 1) (by linarith)
      have heq : (1 - (c + 1)) / (1 : ℝ) = -c := by ring
      rw [heq] at hr
      rw [← hr, ofReal_measureReal]
    calc
      TauCeti.Probability.laplaceMeasure 0 1 (Set.Iio 1) *
          TauCeti.Probability.laplaceMeasure (c + 1) 1 (Set.Iic 1)
          ≤ 1 * ENNReal.ofReal (Real.exp (-c) / 2) := by rw [hR]; gcongr
      _ = ENNReal.ofReal (Real.exp (-c) / 2) := one_mul _
  have h2 : μ (Set.Ici c ×ˢ Set.Ioi c) ≤ ENNReal.ofReal (Real.exp (-c) / 2) := by
    rw [Measure.prod_prod]
    have hR : TauCeti.Probability.laplaceMeasure (c + 1) 1 (Set.Ioi c) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
    have hL : TauCeti.Probability.laplaceMeasure 0 1 (Set.Ici c) =
        ENNReal.ofReal (Real.exp (-c) / 2) := by
      have hsingle : TauCeti.Probability.laplaceMeasure 0 1 {c} = 0 := by
        rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
          withDensity_apply _ (measurableSet_singleton c), setLIntegral_measure_zero _ _ (by simp)]
      have hunion : Set.Ici c = {c} ∪ Set.Ioi c := by
        ext x; simp [le_iff_eq_or_lt]
      have hmeas_eq : TauCeti.Probability.laplaceMeasure 0 1 (Set.Ici c) =
          TauCeti.Probability.laplaceMeasure 0 1 (Set.Ioi c) := by
        rw [hunion, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
          hsingle, zero_add]
      have hr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure (μ := 0) (b := 1)
        zero_lt_one (x := c) (by linarith)
      have heq : -(c - 0) / (1 : ℝ) = -c := by ring
      rw [heq] at hr
      rw [hmeas_eq, ← hr, ofReal_measureReal]
    calc
      TauCeti.Probability.laplaceMeasure 0 1 (Set.Ici c) *
          TauCeti.Probability.laplaceMeasure (c + 1) 1 (Set.Ioi c)
          ≤ ENNReal.ofReal (Real.exp (-c) / 2) * 1 := by rw [hL]; gcongr
      _ = ENNReal.ofReal (Real.exp (-c) / 2) := mul_one _
  calc
    μ ({p : ℝ × ℝ | p.2 ≤ p.1} \ {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 ≤ c ∧ p.2 ≤ p.1})
        ≤ μ ((Set.Iio (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) ∪ (Set.Ici c ×ˢ Set.Ioi c)) := measure_mono hsub
    _ ≤ μ (Set.Iio (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) + μ (Set.Ici c ×ˢ Set.Ioi c) :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-c) / 2) + ENNReal.ofReal (Real.exp (-c) / 2) :=
          add_le_add h1 h2
    _ = ENNReal.ofReal (Real.exp (-c)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

private lemma not_isApproxIndistinguishable_reportNoisyMaxMeasure_zero {c : ℝ} (hc : 20 ≤ c) :
    ¬ IsApproxIndistinguishable 1 0
        (reportNoisyMaxMeasure ![1, c] 1) (reportNoisyMaxMeasure ![0, c + 1] 1) := by
  intro hDP
  let μ₁ := (TauCeti.Probability.laplaceMeasure 1 1).prod
    (TauCeti.Probability.laplaceMeasure c 1)
  let μ₂ := (TauCeti.Probability.laplaceMeasure 0 1).prod
    (TauCeti.Probability.laplaceMeasure (c + 1) 1)
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 ≤ c ∧ p.2 ≤ p.1}
  have hR_meas : MeasurableSet R :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le measurable_snd measurable_fst))
  have hR_sub : R ⊆ A := fun _ h ↦ h.2.2
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (c + 1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one (c + 1)
  have _ : IsProbabilityMeasure (reportNoisyMaxMeasure ![1, c] 1) :=
    isProbabilityMeasure_reportNoisyMaxMeasure zero_lt_one ![1, c]
  have _ : IsProbabilityMeasure (reportNoisyMaxMeasure ![0, c + 1] 1) :=
    isProbabilityMeasure_reportNoisyMaxMeasure zero_lt_one ![0, c + 1]
  have hμ₂R_eq : μ₂ R = ∫⁻ y : ℝ, ∫⁻ x : ℝ, R.indicator
      (fun p ↦ TauCeti.Probability.laplacePDF 0 1 p.1 *
        TauCeti.Probability.laplacePDF (c + 1) 1 p.2) (x, y) ∂volume ∂volume := by
    rw [show μ₂ = (volume.withDensity (TauCeti.Probability.laplacePDF 0 1)).prod
      (volume.withDensity (TauCeti.Probability.laplacePDF (c + 1) 1)) by
      simp only [μ₂, TauCeti.Probability.laplaceMeasure_eq_withDensity],
      Measure.prod_apply_symm hR_meas]
    have hlin : ∀ y : ℝ,
        volume.withDensity (TauCeti.Probability.laplacePDF 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' R) =
        ∫⁻ x : ℝ, R.indicator (fun p ↦ TauCeti.Probability.laplacePDF 0 1 p.1) (x, y) ∂volume :=
      fun y ↦ by
        have hsy : MeasurableSet ((fun x : ℝ ↦ (x, y)) ⁻¹' R) :=
          measurable_id.prodMk measurable_const hR_meas
        rw [withDensity_apply _ hsy, ← lintegral_indicator hsy]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxy : (x, y) ∈ R
        · simp [hxy]
        · simp [hxy]
    simp_rw [hlin]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_laplacePDF (c + 1) 1)
      (by
        have hm : Measurable (R.indicator
            (fun p : ℝ × ℝ ↦ TauCeti.Probability.laplacePDF 0 1 p.1)) :=
          ((TauCeti.Probability.measurable_laplacePDF 0 1).comp measurable_fst).indicator hR_meas
        exact hm.lintegral_prod_left')]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ (by
      have hm : Measurable (R.indicator
          (fun p : ℝ × ℝ ↦ TauCeti.Probability.laplacePDF 0 1 p.1)) :=
        ((TauCeti.Probability.measurable_laplacePDF 0 1).comp measurable_fst).indicator hR_meas
      exact hm.comp (measurable_id.prodMk measurable_const))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxy : (x, y) ∈ R
    · simp [hxy, mul_comm]
    · simp [hxy]
  have hP1_ge : ENNReal.ofReal (Real.exp 2) * μ₂ R ≤ reportNoisyMaxMeasure ![1, c] 1 {0} := by
    rw [reportNoisyMaxMeasure_fin_two_zero_eq, hμ₂R_eq,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    by_cases hxy : (x, y) ∈ R
    · have hxyA : (x, y) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hR_sub hxy
      rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxyA]
      exact (laplacePDF_mid_ratio hxy.1 hxy.2.1).ge
    · simp [indicator_of_notMem hxy]
  have hP2_eq : reportNoisyMaxMeasure ![0, c + 1] 1 {0} = μ₂ A := by
    let φ : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
    have hφm : Measurable φ := by
      rw [measurable_pi_iff]
      intro i; fin_cases i
      · simpa [φ] using measurable_fst
      · simpa [φ] using measurable_snd
    have hpre : φ ⁻¹' (argmaxIndex ⁻¹' ({0} : Set (Fin 2))) = A := by
      ext ⟨x, y⟩; simp [φ, A, argmaxIndex_fin_two_eq_zero_iff]
    rw [reportNoisyMaxMeasure_def,
      Measure.map_apply measurable_argmaxIndex (measurableSet_singleton 0),
      laplacePiMeasure_fin_two_eq_map _ zero_lt_one,
      Measure.map_apply hφm (measurable_argmaxIndex (measurableSet_singleton 0)), hpre]
    rfl
  have hP2_le : μ₂ A ≤ μ₂ R + ENNReal.ofReal (Real.exp (-c)) := by
    have hdecomp : A = R ∪ (A \ R) := (Set.union_sdiff_cancel hR_sub).symm
    calc
      μ₂ A = μ₂ (R ∪ (A \ R)) := by rw [← hdecomp]
      _ ≤ μ₂ R + μ₂ (A \ R) := measure_union_le _ _
      _ ≤ μ₂ R + ENNReal.ofReal (Real.exp (-c)) :=
            add_le_add le_rfl (reportNoisyMaxMeasure_fin_two_tail_le hc)
  have hDP0 := hDP.le_smul ({0} : Set (Fin 2))
  simp only [smul_apply, smul_eq_mul] at hDP0
  have hcomb : ENNReal.ofReal (Real.exp 2) * μ₂ R ≤
      ENNReal.ofReal (Real.exp 1) * (μ₂ R + ENNReal.ofReal (Real.exp (-c))) :=
    hP1_ge.trans (hDP0.trans (by rw [hP2_eq]; gcongr))
  have hR_ne_top : μ₂ R ≠ ⊤ := measure_ne_top μ₂ R
  have hcomb_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hR_ne_top, ENNReal.ofReal_ne_top⟩))
    hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hR_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_nonneg 2), ENNReal.toReal_ofReal (Real.exp_nonneg 1),
    ENNReal.toReal_ofReal (Real.exp_nonneg (-c))] at hcomb_real
  have hR_low := ENNReal.toReal_mono hR_ne_top (reportNoisyMaxMeasure_fin_two_lower c)
  have hc2 : 0 ≤ c - 2 := by linarith
  rw [ENNReal.toReal_ofReal (by positivity)] at hR_low
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hexpc2 : Real.exp (-c - 2) = Real.exp (-c) / (Real.exp 1 * Real.exp 1) := by
    rw [← hexp2, Real.exp_sub]
  have hpos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  rw [hexp2] at hcomb_real
  rw [hexpc2] at hR_low
  have hR_mul : (c - 2) / 4 * Real.exp (-c) ≤ Real.exp 1 * Real.exp 1 * (μ₂ R).toReal := by
    have h1 : 0 < Real.exp 1 * Real.exp 1 := mul_pos (Real.exp_pos 1) (Real.exp_pos 1)
    have h2 := mul_le_mul_of_nonneg_left hR_low h1.le
    have h3 :
        Real.exp 1 * Real.exp 1 * ((c - 2) / 4 * (Real.exp (-c) / (Real.exp 1 * Real.exp 1))) =
          (c - 2) / 4 * Real.exp (-c) := by
      field_simp [h1.ne']
    linarith
  have hkey : (Real.exp 1 * Real.exp 1 - Real.exp 1) * (μ₂ R).toReal ≤
      Real.exp 1 * Real.exp (-c) := by linarith
  have hmul : (Real.exp 1 - 1) * ((c - 2) / 4 * Real.exp (-c)) ≤
      Real.exp 1 * Real.exp 1 * Real.exp (-c) := by
    have h1 : 0 ≤ Real.exp 1 - 1 := by linarith
    have h2 : (Real.exp 1 - 1) * (Real.exp 1 * Real.exp 1 * (μ₂ R).toReal) =
        Real.exp 1 * ((Real.exp 1 * Real.exp 1 - Real.exp 1) * (μ₂ R).toReal) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hR_mul h1,
      mul_le_mul_of_nonneg_left hkey (Real.exp_nonneg 1)]
  have hstrict : Real.exp 1 * Real.exp 1 < (Real.exp 1 - 1) * ((c - 2) / 4) := by nlinarith
  nlinarith

/-- Non-monotonic sharpness of Report-Noisy-Max on `Fin 2`: whenever two score vectors
`![a + 1, c]` and `![a, c + 1]` satisfy the gap condition `20 ≤ c - a`, adding $\mathrm{Lap}(1)$
noise and returning `argmaxIndex` fails $(1, 0)$-indistinguishability, even though every score
coordinate changes by at most $\Delta = 1$. -/
theorem not_isApproxIndistinguishable_reportNoisyMaxMeasure_of_gap {a c : ℝ}
    (hgap : 20 ≤ c - a) :
    ¬ IsApproxIndistinguishable 1 0
        (reportNoisyMaxMeasure ![a + 1, c] 1) (reportNoisyMaxMeasure ![a, c + 1] 1) := by
  intro hDP
  have htrans : ∀ u₀ u₁ : ℝ,
      reportNoisyMaxMeasure ![u₀, u₁] 1 = reportNoisyMaxMeasure ![u₀ - a, u₁ - a] 1 :=
    fun u₀ u₁ ↦ by
      rw [reportNoisyMaxMeasure_def, reportNoisyMaxMeasure_def]
      let shift : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ z + fun _ : Fin 2 ↦ -a
      have hshift_m : Measurable shift := measurable_id.add measurable_const
      have hadd : (laplacePiMeasure ![u₀, u₁] 1).map shift =
          laplacePiMeasure ![u₀ - a, u₁ - a] 1 := by
        rw [laplacePiMeasure_map_add_const]
        congr 1
        ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rw [← hadd, Measure.map_map measurable_argmaxIndex hshift_m]
      congr 1
      funext z
      exact (argmaxIndex_add_const z (-a)).symm
  rw [htrans (a + 1) c, htrans a (c + 1)] at hDP
  have h1 : ![a + 1 - a, c - a] = ![(1 : ℝ), c - a] := by ext i; fin_cases i <;> simp
  have h2 : ![a - a, c + 1 - a] = ![(0 : ℝ), (c - a) + 1] := by
    ext i; fin_cases i <;> simp; ring
  rw [h1, h2] at hDP
  exact not_isApproxIndistinguishable_reportNoisyMaxMeasure_zero hgap hDP

/-- Concrete sharpness witness for non-monotonic Report-Noisy-Max: on `Fin 2` with
$1$-sensitive score vectors $u = (1, 20)$ and $u' = (0, 21)$ and Laplace scale $b = 1$,
`reportNoisyMaxMeasure` is not $(1, 0)$-indistinguishable (demonstrating that the factor of $2$
in `isApproxIndistinguishable_reportNoisyMaxMeasure` cannot be dropped without monotonicity). -/
theorem not_isApproxIndistinguishable_reportNoisyMaxMeasure_half :
    ¬ IsApproxIndistinguishable 1 0
        (reportNoisyMaxMeasure ![(1 : ℝ), 20] 1) (reportNoisyMaxMeasure ![(0 : ℝ), 21] 1) := by
  have h := not_isApproxIndistinguishable_reportNoisyMaxMeasure_of_gap
    (a := 0) (c := 20) (by norm_num)
  have h1 : ![(0 : ℝ) + 1, 20] = ![1, 20] := by ext i; fin_cases i <;> norm_num
  have h2 : ![(0 : ℝ), 20 + 1] = ![0, 21] := by ext i; fin_cases i <;> norm_num
  rwa [h1, h2] at h

end ReportNoisyMaxSharpness

end InformationTheory
