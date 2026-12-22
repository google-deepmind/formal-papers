module

public import PaperLib.Probability.Concentration.Bennett

import PaperLib.Probability.LogSobolev.Entropy
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Bousquet's and Klein–Rio's Empirical Concentration Machinery

One-step variance bounds, dual entropy induction on finite product spaces `Measure.pi`,
Bousquet's upper-tail empirical concentration inequality (with exact linear term
$\frac{2}{3} a t$), and Massart's upper-tail empirical concentration inequality for suprema of
sums of independent, bounded, centered random variables.

The shared entropy-induction engine (`ProbabilityTheory.gibbs_dual_mgf_finset_sup'_sum_pi`,
`ProbabilityTheory.integral_sq_finset_sup'_sub_le`, and
`ProbabilityTheory.measureReal_iSup_sum_ge_le_bousquet`) is also reused by
`PaperLib.Probability.EmpiricalProcess.KleinRio` for the symmetric Klein–Rio lower-tail
inequality, Massart's lower-tail inequality, and the Einmahl–Li / Adamczak sub-Gaussian plus
exponential split.

## Main declarations

- `ProbabilityTheory.integral_sq_finset_sup'_sub_le`: one-step master variance bound for
  $Y(x) = \max_{j \in J} (s_j + f_j(x))$ against an arbitrary measurable selector $k$.
- `ProbabilityTheory.gibbs_dual_mgf_finset_sup'_sum_pi`: finite-product MGF bound obtained from
  one-step logarithmic MGF inequalities via Donsker–Varadhan entropy duality and the product
  entropy chain rule.
- `ProbabilityTheory.measureReal_iSup_sum_ge_le_bousquet`,
  `ProbabilityTheory.measureReal_iSup_abs_sum_ge_le_bousquet`: Bousquet's upper-tail empirical
  concentration inequalities for one-sided and two-sided countable suprema.
- `ProbabilityTheory.measureReal_iSup_abs_sum_ge_le_massart`: Massart's upper-tail empirical
  concentration inequality with explicit constants $K_1 = 4$ and $K_2(\eta) = 2.5 + 32/\eta$.
- `ProbabilityTheory.exists_bousquet_rademacher_witness`: `[Nontrivial]` two-coordinate
  Rademacher product non-vacuity witness with strictly positive $a$, $\sigma^2$, and
  $\mathbb{E}[Z]$.
-/

open MeasureTheory Real Set Filter
open scoped Topology BigOperators

namespace ProbabilityTheory

public section

/-! ### Measurable selectors, integrability, and log-MGF helpers -/

private lemma measurable_finset_sup' {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {h : ι → S → ℝ} (hh : ∀ j ∈ J, Measurable (h j)) :
    Measurable (fun x ↦ J.sup' hJ (fun j ↦ h j x)) := by
  convert Finset.measurable_sup' (s := J) hJ (f := h) hh using 1; ext x; simp [Finset.sup'_apply]

/-- For any nonempty finite family of measurable real-valued functions on a measurable space `S`,
there exists a measurable selector `k : S → ι` taking values in `J` that attains the pointwise
maximum `J.sup' hJ (fun j ↦ h j x)` everywhere. -/
theorem exists_measurable_finset_argmax {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {h : ι → S → ℝ} (hh : ∀ j ∈ J, Measurable (h j)) :
    ∃ k : S → ι, (∀ x, k x ∈ J) ∧ (∀ j ∈ J, MeasurableSet {x | k x = j}) ∧
      (∀ x, h (k x) x = J.sup' hJ (fun j ↦ h j x)) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact absurd hJ Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨k₀, hk₀_mem, hk₀_meas, hk₀_eq⟩ :=
        ih hs (fun j hj ↦ hh j (Finset.mem_insert_of_mem hj))
      let A : Set S := {x | s.sup' hs (fun j ↦ h j x) ≤ h a x}
      have hA : MeasurableSet A := measurableSet_le
        (measurable_finset_sup' s hs (fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)))
        (hh a (Finset.mem_insert_self a s))
      refine ⟨fun x ↦ if x ∈ A then a else k₀ x, fun x ↦ ?_, fun j hj ↦ ?_, fun x ↦ ?_⟩
      · by_cases hx : x ∈ A <;> simp [hx, Finset.mem_insert_of_mem (hk₀_mem x)]
      · by_cases hja : j = a
        · subst hja; convert hA using 1; ext x; by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx, show k₀ x ≠ j from fun h ↦ ha (h ▸ hk₀_mem x)]
        · have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hja
          convert hA.compl.inter (hk₀_meas j hjs) using 1
          ext x; by_cases hx : x ∈ A <;> simp [hx, Ne.symm hja]
      · rw [Finset.sup'_insert hs]
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte]; exact (sup_eq_left.mpr hx).symm
        · simp only [hx, ↓reduceIte, hk₀_eq x]
          have hlt := le_of_not_ge (show ¬ s.sup' hs (fun j ↦ h j x) ≤ h a x from hx)
          exact (sup_eq_right.mpr hlt).symm
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      refine ⟨fun _ ↦ a, fun _ ↦ Finset.mem_singleton_self a, fun j hj ↦ ?_, fun _ ↦ by simp⟩
      obtain rfl := Finset.mem_singleton.mp hj; simp

private lemma measurable_piecewise_finset {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) {k : S → ι} (hk_mem : ∀ x, k x ∈ J)
    (hk_meas : ∀ j ∈ J, MeasurableSet {x | k x = j})
    {g : ι → S → ℝ} (hg : ∀ j ∈ J, Measurable (g j)) :
    Measurable (fun x ↦ g (k x) x) := by
  classical
  have heq : (fun x ↦ g (k x) x) =
      fun x ↦ ∑ j ∈ J, Set.indicator {y | k y = j} (g j) x := by
    ext x; rw [Finset.sum_eq_single (k x)]
    · simp
    · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h; exact absurd (hk_mem x) h
  rw [heq]
  exact Finset.measurable_sum J (fun j hj ↦ (hg j hj).indicator (hk_meas j hj))

private lemma abs_finset_sup'_le {S ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {h : ι → S → ℝ} {b : ι → ℝ} (hb : ∀ j ∈ J, ∀ x, |h j x| ≤ b j) (x : S) :
    |J.sup' hJ (fun j ↦ h j x)| ≤ J.sup' hJ b := by
  obtain ⟨j₀, hj₀, h_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ h j x)
  rw [h_eq]; exact (hb j₀ hj₀ x).trans (Finset.le_sup' b hj₀)

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma integrable_exp_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, |g ω| ≤ B) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * g ω)) μ :=
  integrable_of_abs_le (hg.const_mul c |>.exp) (C := Real.exp (|c| * B)) fun ω ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _))

private lemma integral_exp_pos_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, |g ω| ≤ B)
    (c : ℝ) : 0 < ∫ ω, Real.exp (c * g ω) ∂μ := by
  have h1 := integral_mono (integrable_const (Real.exp (-(|c| * B))))
    (integrable_exp_of_bdd (μ := μ) hg hB c) fun ω ↦ Real.exp_le_exp.mpr <| by
      have habs : |c * g ω| ≤ |c| * B := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _)
      linarith [(abs_le.mp habs).1]
  rw [integral_const, probReal_univ, one_smul] at h1
  exact (Real.exp_pos _).trans_le h1

/-- Single-variable Bennett logarithmic MGF bound for a centered bounded measurable random variable
satisfying `D ω ≤ b` everywhere with `b > 0`. -/
theorem log_integral_exp_centered_le_bennettPhi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD_meas : Measurable D) {B b lam : ℝ}
    (hD_bdd : ∀ ω, |D ω| ≤ B) (hD_mean : ∫ ω, D ω ∂μ = 0) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hD_le : ∀ ω, D ω ≤ b) :
    Real.log (∫ ω, Real.exp (lam * D ω) ∂μ) ≤
      (bennettPhi (lam * b) / b ^ 2) * ∫ ω, D ω ^ 2 ∂μ := by
  have hD_int := integrable_of_abs_le (μ := μ) hD_meas hD_bdd
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) μ :=
    integrable_of_abs_le (hD_meas.pow_const 2) (C := B ^ 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hD_bdd ω, abs_nonneg (D ω), sq_abs (D ω)]
  have h1_int : Integrable (fun ω ↦ 1 + lam * D ω) μ :=
    (integrable_const 1).add (hD_int.const_mul lam)
  have h1 : ∫ ω, Real.exp (lam * D ω) ∂μ ≤
      ∫ ω, ((1 + lam * D ω) + (bennettPhi (lam * b) / b ^ 2) * D ω ^ 2) ∂μ :=
    integral_mono (integrable_exp_of_bdd hD_meas hD_bdd lam)
      (h1_int.add (hD2_int.const_mul _)) fun ω ↦
        exp_mul_le_one_add_mul_add_bennettPhi hb hlam (hD_le ω)
  rw [integral_add h1_int (hD2_int.const_mul _),
    integral_add (integrable_const 1) (hD_int.const_mul lam), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, hD_mean, mul_zero, add_zero] at h1
  linarith [Real.log_le_sub_one_of_pos (integral_exp_pos_of_bdd (μ := μ) hD_meas hD_bdd lam)]

/-- Shifting a bounded measurable random variable `Y` by a constant `c` shifts its logarithmic MGF
at parameter `γ` by `-γ * c`. -/
theorem log_integral_exp_sub_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : Measurable Y) {B : ℝ}
    (hY_bdd : ∀ ω, |Y ω| ≤ B) (γ c : ℝ) :
    Real.log (∫ ω, Real.exp (γ * (Y ω - c)) ∂μ) =
      Real.log (∫ ω, Real.exp (γ * Y ω) ∂μ) - γ * c := by
  have heq : ∫ ω, Real.exp (γ * (Y ω - c)) ∂μ =
      Real.exp (-(γ * c)) * ∫ ω, Real.exp (γ * Y ω) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  rw [heq, Real.log_mul (Real.exp_ne_zero _)
    (integral_exp_pos_of_bdd (μ := μ) hY_meas hY_bdd γ).ne', Real.log_exp]; ring

/-- Chernoff / exponential Markov tail inequality from a logarithmic MGF upper bound. -/
theorem measureReal_ge_le_exp_of_log_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : Measurable Y) {B : ℝ}
    (hY_bdd : ∀ ω, |Y ω| ≤ B) {lam u M : ℝ} (hlam : 0 < lam)
    (hmgf : Real.log (∫ ω, Real.exp (lam * Y ω) ∂μ) ≤ M) :
    μ.real {ω | u ≤ Y ω} ≤ Real.exp (-(lam * u - M)) := by
  have hsub : {ω | u ≤ Y ω} ⊆ {ω | Real.exp (lam * u) ≤ Real.exp (lam * Y ω)} :=
    fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    (integrable_exp_of_bdd (μ := μ) hY_meas hY_bdd lam) (Real.exp (lam * u))
  have hle : Real.exp (lam * u) * μ.real {ω | u ≤ Y ω} ≤ ∫ ω, Real.exp (lam * Y ω) ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
  have hexp_le : ∫ ω, Real.exp (lam * Y ω) ∂μ ≤ Real.exp M :=
    (Real.log_le_iff_le_exp (integral_exp_pos_of_bdd (μ := μ) hY_meas hY_bdd lam)).mp hmgf
  calc μ.real {ω | u ≤ Y ω}
      ≤ Real.exp (-(lam * u)) * ∫ ω, Real.exp (lam * Y ω) ∂μ := by
          rw [Real.exp_neg]; exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hle
    _ ≤ Real.exp (-(lam * u)) * Real.exp M :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (-(lam * u - M)) := by rw [← Real.exp_add]; congr 1; ring

private lemma abs_sum_le_mul_card {n : ℕ} {g : Fin n → ℝ} {a : ℝ} (hg : ∀ i, |g i| ≤ a) :
    |∑ i, g i| ≤ (n : ℝ) * a :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hg i).trans (by simp)

private lemma abs_sum_le_card {S : Type*} {n : ℕ} {g : S → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (x : Fin n → S) : |∑ i, g (x i)| ≤ n := by
  simpa using abs_sum_le_mul_card (g := fun i ↦ g (x i)) (a := 1) fun i ↦ hg (x i)

private lemma integrable_finset_sup'_affine {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {c : ι → ℝ} {β B : ℝ} {g : ι → S → ℝ}
    (hg : ∀ j ∈ J, Measurable (g j)) (hB : ∀ j ∈ J, ∀ x, |g j x| ≤ B) :
    Integrable (fun x ↦ J.sup' hJ (fun j ↦ c j + β * g j x)) μ :=
  integrable_of_abs_le
    (measurable_finset_sup' J hJ fun j hj ↦ measurable_const.add (measurable_const.mul (hg j hj)))
    (abs_finset_sup'_le J hJ (b := fun j ↦ |c j| + |β| * B) fun j hj x ↦ by
      have h1 := abs_add_le (c j) (β * g j x)
      rw [abs_mul] at h1; nlinarith [hB j hj x, abs_nonneg β])

private lemma mul_finset_sup' {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ℝ) : c * J.sup' hJ g = J.sup' hJ (fun j ↦ c * g j) :=
  le_antisymm
    (by obtain ⟨j₀, hj₀, h⟩ := Finset.exists_mem_eq_sup' hJ g
        rw [h]; exact Finset.le_sup' (fun j ↦ c * g j) hj₀)
    (Finset.sup'_le hJ _ fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' g hj) hc)

private lemma finset_sup'_sum_pi_props {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) {n : ℕ} (μ : Fin n → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] :
    let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, f j (x i))
    Measurable Z ∧ (∀ x, |Z x| ≤ n) ∧ Integrable Z (Measure.pi μ) ∧
      0 ≤ J.sup' hJ (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) := by
  intro Z
  have hZ_meas : Measurable Z := measurable_finset_sup' J hJ fun j hj ↦
    Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i)
  have hZ_bdd : ∀ x, |Z x| ≤ n := fun x ↦ by
    simpa [Finset.sup'_const] using
      abs_finset_sup'_le J hJ (fun j hj y ↦ abs_sum_le_card (hbound j hj) y) x
  have hσ : 0 ≤ J.sup' hJ (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) := by
    obtain ⟨j₀, hj₀⟩ := hJ
    exact (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) hj₀)
  exact ⟨hZ_meas, hZ_bdd, integrable_of_abs_le hZ_meas hZ_bdd, hσ⟩

private lemma integral_finset_sup'_sum_nonneg {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) {n : ℕ} (μ : Fin n → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] (hmean : ∀ j ∈ J, ∀ i, ∫ x, f j x ∂(μ i) = 0) :
    0 ≤ ∫ x, J.sup' hJ (fun j ↦ ∑ i, f j (x i)) ∂(Measure.pi μ) := by
  have ⟨j₀, hj₀⟩ := hJ
  have hcoord : ∀ i : Fin n, Integrable (fun x : Fin n → S ↦ f j₀ (x i)) (Measure.pi μ) := fun i ↦
    integrable_of_abs_le ((hf j₀ hj₀).comp (measurable_pi_apply i)) (fun x ↦ hbound j₀ hj₀ (x i))
  have hsum0 : ∫ x, (∑ i, f j₀ (x i)) ∂(Measure.pi μ) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ hcoord i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmp := measurePreserving_eval μ i
    rw [← hmean j₀ hj₀ i, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hf j₀ hj₀).aestronglyMeasurable]
  have ⟨_, _, hZ_int, _⟩ := finset_sup'_sum_pi_props J hJ hf hbound μ
  linarith [integral_mono (integrable_finsetSum _ fun i _ ↦ hcoord i) hZ_int
    (fun x ↦ Finset.le_sup' (fun j ↦ ∑ i, f j (x i)) hj₀)]

private lemma sup'_add_props {S ι : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] (J : Finset ι) (hJ : J.Nonempty) {s : ι → ℝ} {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) :
    Measurable (fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)) ∧
      (∀ x, |J.sup' hJ (fun j ↦ s j + f j x)| ≤ J.sup' hJ (fun j ↦ |s j| + 1)) ∧
      Integrable (fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)) μ := by
  have hm : Measurable (fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)) :=
    measurable_finset_sup' J hJ (fun j hj ↦ measurable_const.add (hf j hj))
  have hb : ∀ x, |J.sup' hJ (fun j ↦ s j + f j x)| ≤ J.sup' hJ (fun j ↦ |s j| + 1) :=
    abs_finset_sup'_le J hJ (b := fun j ↦ |s j| + 1) fun j hj x ↦ by
      linarith [abs_add_le (s j) (f j x), hbound j hj x]
  exact ⟨hm, hb, integrable_of_abs_le hm hb⟩

private lemma integrable_piecewise_vf {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι)
    {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1)
    {k : S → ι} (hk_mem : ∀ x, k x ∈ J) (hk_meas : ∀ j ∈ J, MeasurableSet {x | k x = j}) :
    Integrable (fun x ↦ ∫ y, (f (k x) y) ^ 2 ∂μ) μ ∧
      Integrable (fun x ↦ f (k x) x) μ ∧
      Integrable (fun x ↦ (∫ y, (f (k x) y) ^ 2 ∂μ) + 2 * f (k x) x) μ := by
  have hv : Integrable (fun x ↦ ∫ y, (f (k x) y) ^ 2 ∂μ) μ :=
    integrable_of_abs_le
      (measurable_piecewise_finset J hk_mem hk_meas (g := fun j _ ↦ ∫ y, (f j y) ^ 2 ∂μ)
        (fun j _ ↦ measurable_const)) (C := 1) fun x ↦ by
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hf2 : Integrable (fun y ↦ (f (k x) y) ^ 2) μ :=
          integrable_of_abs_le ((hf _ (hk_mem x)).pow_const 2) (C := 1) fun y ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
        simpa using integral_mono hf2 (integrable_const (1 : ℝ)) fun y ↦ by
          nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
  have hfk : Integrable (fun x ↦ f (k x) x) μ :=
    integrable_of_abs_le (measurable_piecewise_finset J hk_mem hk_meas hf)
      (fun x ↦ hbound (k x) (hk_mem x) x)
  exact ⟨hv, hfk, hv.add (hfk.const_mul 2)⟩

private lemma sup'_sub_integral_le_one {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0) (x : S) :
    J.sup' hJ (fun j ↦ s j + f j x) - ∫ y, J.sup' hJ (fun j ↦ s j + f j y) ∂μ ≤ 1 := by
  obtain ⟨j₀, hj₀, hY_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ s j + f j x)
  have hf_int := integrable_of_abs_le (μ := μ) (hf j₀ hj₀) (hbound j₀ hj₀)
  have ⟨_, _, hY_int⟩ := sup'_add_props (μ := μ) (s := s) J hJ hf hbound
  have h1 : ∫ y, (s j₀ + f j₀ y) ∂μ ≤ ∫ y, J.sup' hJ (fun j ↦ s j + f j y) ∂μ :=
    integral_mono ((integrable_const (s j₀)).add hf_int) hY_int
      (fun y ↦ Finset.le_sup' (fun j ↦ s j + f j y) hj₀)
  rw [integral_add (integrable_const _) hf_int, integral_const, probReal_univ, one_smul,
    hmean j₀ hj₀, add_zero] at h1
  rw [hY_eq]; linarith [(abs_le.mp (hbound j₀ hj₀ x)).2]

/-! ### One-step master variance bound and dual entropy induction -/

/-- **One-step master variance bound** for a finite maximum `Y(x) = J.sup' hJ (fun j ↦ s j + f j x)`
of centered `[-1, 1]`-valued measurable functions: for any measurable selector `k : S → ι` into `J`,
`Var(Y) ≤ ∫ (v(k x) + 2 f(k x, x)) dμ + 2 ∫ (Y x - (s (k x) + f (k x) x)) dμ`. -/
theorem integral_sq_finset_sup'_sub_le {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0)
    {k : S → ι} (hk_mem : ∀ x, k x ∈ J) (hk_meas : ∀ j ∈ J, MeasurableSet {x | k x = j}) :
    ∫ x, (J.sup' hJ (fun j ↦ s j + f j x) -
        ∫ y, J.sup' hJ (fun j ↦ s j + f j y) ∂μ) ^ 2 ∂μ ≤
      (∫ x, ((∫ y, (f (k x) y) ^ 2 ∂μ) + 2 * f (k x) x) ∂μ) +
        2 * ∫ x, (J.sup' hJ (fun j ↦ s j + f j x) - (s (k x) + f (k x) x)) ∂μ := by
  classical
  let v : ι → ℝ := fun j ↦ ∫ x, (f j x) ^ 2 ∂μ
  let Y : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)
  let Δ : S → ℝ := fun x ↦ Y x - (s (k x) + f (k x) x)
  let M : ℝ := J.sup' hJ (fun j ↦ |s j| + 1)
  have ⟨hY_meas, hY_bdd, hY_int⟩ := sup'_add_props (μ := μ) (s := s) J hJ hf hbound
  have ⟨hvk_int, hfk_int, _⟩ := integrable_piecewise_vf (μ := μ) J hf hbound hk_mem hk_meas
  have hf_int : ∀ j ∈ J, Integrable (f j) μ := fun j hj ↦
    integrable_of_abs_le (hf j hj) (hbound j hj)
  have hf2_int : ∀ j ∈ J, Integrable (fun x ↦ (f j x) ^ 2) μ := fun j hj ↦
    integrable_of_abs_le ((hf j hj).pow_const 2) (C := 1) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hbound j hj x)]
  let c : ℝ := ∫ y, Y y ∂μ
  let D : S → ℝ := fun x ↦ Y x - c
  have hsk_int : Integrable (fun x ↦ s (k x)) μ :=
    integrable_of_abs_le
      (measurable_piecewise_finset J hk_mem hk_meas (fun j _ ↦ measurable_const (a := s j)))
      (C := M) fun x ↦ (show |s (k x)| ≤ |s (k x)| + 1 by linarith).trans
        (Finset.le_sup' (fun j ↦ |s j| + 1) (hk_mem x))
  have hΔ_int : Integrable Δ μ := hY_int.sub (hsk_int.add hfk_int)
  let p : ι → ℝ := fun j ↦ μ.real {y | k y = j}
  have hp_nonneg : ∀ j, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  have hp_sum : ∑ j ∈ J, p j = 1 := by
    have hunion : (⋃ j ∈ J, {y | k y = j}) = Set.univ := by ext y; simp [hk_mem y]
    have hdisj : Set.PairwiseDisjoint (J : Set ι) (fun j ↦ {y | k y = j}) :=
      fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hyi hyj ↦ hij (hyi.symm.trans hyj)
    rw [← measureReal_biUnion_finset hdisj (fun j hj ↦ hk_meas j hj), hunion, probReal_univ]
  have hint_const_k : ∀ (g : ι → ℝ), ∫ y, g (k y) ∂μ = ∑ j ∈ J, p j * g j := fun g ↦ by
    have heq : (fun y ↦ g (k y)) =
        fun y ↦ ∑ j ∈ J, Set.indicator {z | k z = j} (fun _ ↦ g j) y := by
      ext y; rw [Finset.sum_eq_single (k y)]
      · simp
      · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro h; exact absurd (hk_mem y) h
    rw [heq, integral_finsetSum _ (fun j hj ↦ (integrable_const _).indicator (hk_meas j hj))]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_indicator_const _ (hk_meas j hj), smul_eq_mul]
  let A : ℝ := ∫ y, f (k y) y ∂μ
  let EΔ : ℝ := ∫ y, Δ y ∂μ
  let B : S → ℝ := fun x ↦ ∑ j ∈ J, p j * f j x
  have hlower : ∀ x, 0 ≤ D x - B x + A + EΔ := fun x ↦ by
    have hf_kx_int : Integrable (fun y ↦ f (k y) x) μ :=
      integrable_of_abs_le
        (measurable_piecewise_finset J hk_mem hk_meas (fun j _ ↦ measurable_const (a := f j x)))
        (fun y ↦ hbound (k y) (hk_mem y) x)
    have hint_le : ∫ y, (Y y - Y x) ∂μ ≤ ∫ y, ((f (k y) y - f (k y) x) + Δ y) ∂μ :=
      integral_mono (hY_int.sub (integrable_const (Y x)))
        ((hfk_int.sub hf_kx_int).add hΔ_int) fun y ↦ by
          have hle := Finset.le_sup' (fun j ↦ s j + f j x) (hk_mem y)
          dsimp only [Y, Δ]; linarith
    have hlhs : ∫ y, (Y y - Y x) ∂μ = c - Y x := by
      rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hrhs : ∫ y, ((f (k y) y - f (k y) x) + Δ y) ∂μ = A - B x + EΔ := by
      have hsub : Integrable (fun y ↦ f (k y) y - f (k y) x) μ := hfk_int.sub hf_kx_int
      rw [integral_add hsub hΔ_int, integral_sub hfk_int hf_kx_int, hint_const_k (fun j ↦ f j x)]
    dsimp only [D]; linarith
  have hB_meas : Measurable B :=
    Finset.measurable_sum J (fun j hj ↦ measurable_const.mul (hf j hj))
  have hB_bdd : ∀ x, |B x| ≤ 1 := fun x ↦ by
    calc |∑ j ∈ J, p j * f j x|
        ≤ ∑ j ∈ J, |p j * f j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J, p j * 1 := Finset.sum_le_sum fun j hj ↦ by
          rw [abs_mul, abs_of_nonneg (hp_nonneg j)]
          exact mul_le_mul_of_nonneg_left (hbound j hj x) (hp_nonneg j)
      _ = 1 := by simp [hp_sum]
  have hB_int : Integrable B μ := integrable_of_abs_le hB_meas hB_bdd
  have hB2_int : Integrable (fun x ↦ B x ^ 2) μ :=
    integrable_of_abs_le (hB_meas.pow_const 2) (C := 1) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hB_bdd x)]
  have hD_int : Integrable D μ := hY_int.sub (integrable_const c)
  have hD2_int : Integrable (fun x ↦ D x ^ 2) μ :=
    integrable_of_abs_le ((hY_meas.sub measurable_const).pow_const 2) (C := (M + |c|) ^ 2)
      fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hDx : |D x| ≤ M + |c| := by linarith [abs_sub (Y x) c, hY_bdd x]
        nlinarith [abs_nonneg (D x), sq_abs (D x)]
  have hD_mean : ∫ x, D x ∂μ = 0 := by
    rw [integral_sub hY_int (integrable_const c), integral_const, probReal_univ, one_smul]
    simp [Y, c]
  have hB_mean : ∫ x, B x ∂μ = 0 := by
    rw [integral_finsetSum _ (fun j hj ↦ (hf_int j hj).const_mul (p j))]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [integral_const_mul, hmean j hj, mul_zero]
  have hB2_le : ∫ x, B x ^ 2 ∂μ ≤ ∫ y, v (k y) ∂μ := by
    calc ∫ x, B x ^ 2 ∂μ
        ≤ ∫ x, ∑ j ∈ J, p j * (f j x) ^ 2 ∂μ := integral_mono hB2_int
            (integrable_finsetSum J fun j hj ↦ (hf2_int j hj).const_mul (p j)) fun x ↦ by
            simpa [B, smul_eq_mul] using (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := J)
              (w := p) (p := fun j ↦ f j x) (fun j _ ↦ hp_nonneg j) hp_sum (fun _ _ ↦ trivial)
      _ = ∑ j ∈ J, p j * v j := by
          rw [integral_finsetSum _ (fun j hj ↦ (hf2_int j hj).const_mul (p j))]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∫ y, v (k y) ∂μ := (hint_const_k v).symm
  have h1_int : Integrable (fun x ↦ B x ^ 2 + 2 * D x) μ := hB2_int.add (hD_int.const_mul 2)
  have h2_int : Integrable (fun x ↦ B x ^ 2 + 2 * D x - 2 * B x) μ :=
    h1_int.sub (hB_int.const_mul 2)
  have h3_int : Integrable (fun x ↦ 2 * (A + EΔ) * (1 - D x)) μ :=
    ((integrable_const 1).sub hD_int).const_mul (2 * (A + EΔ))
  have hfinal : ∫ x, D x ^ 2 ∂μ ≤
      ∫ x, ((B x ^ 2 + 2 * D x - 2 * B x) + 2 * (A + EΔ) * (1 - D x)) ∂μ :=
    integral_mono hD2_int (h2_int.add h3_int) fun x ↦ by
      have hD_le1 : D x ≤ 1 := sup'_sub_integral_le_one (s := s) J hJ hf hbound hmean x
      have h3 := mul_nonneg (hlower x) (sub_nonneg.mpr hD_le1)
      nlinarith [sq_nonneg (B x - D x)]
  rw [integral_add h2_int h3_int, integral_sub h1_int (hB_int.const_mul 2),
    integral_add hB2_int (hD_int.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (integrable_const 1) hD_int, integral_const,
    probReal_univ, one_smul, hD_mean, hB_mean] at hfinal
  change ∫ x, D x ^ 2 ∂μ ≤ (∫ x, (v (k x) + 2 * f (k x) x) ∂μ) + 2 * EΔ
  rw [integral_add hvk_int (hfk_int.const_mul 2), integral_const_mul]
  dsimp only [D, c, A, EΔ] at hfinal ⊢; linarith

private lemma one_step_upper_mgf {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    let v : ι → ℝ := fun j ↦ ∫ x, (f j x) ^ 2 ∂μ
    let c₁ : ℝ := bennettPhi lam / lam
    let c₂ : ℝ := 1 + 2 * c₁
    Real.log (∫ x, Real.exp (lam * J.sup' hJ (fun j ↦ s j + f j x)) ∂μ) ≤
      lam * ∫ x, J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x) ∂μ := by
  classical
  intro v c₁ c₂
  let Y : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)
  let W : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x)
  obtain ⟨k, hk_mem, hk_meas, hk_eq⟩ := exists_measurable_finset_argmax J hJ
    (h := fun j x ↦ s j + f j x) (fun j hj ↦ measurable_const.add (hf j hj))
  let M : ℝ := J.sup' hJ (fun j ↦ |s j| + 1)
  have ⟨hY_meas, hY_bdd, hY_int⟩ := sup'_add_props (μ := μ) (s := s) J hJ hf hbound
  have hW_int : Integrable W μ :=
    integrable_finset_sup'_affine (c := fun j ↦ s j + c₁ * v j) (β := c₂) J hJ hf hbound
  let c : ℝ := ∫ y, Y y ∂μ
  let D : S → ℝ := fun x ↦ Y x - c
  have hvar : ∫ x, D x ^ 2 ∂μ ≤ ∫ x, (v (k x) + 2 * f (k x) x) ∂μ := by
    have h0 := integral_sq_finset_sup'_sub_le (s := s) J hJ hf hbound hmean hk_mem hk_meas
    have hΔ0 : (fun x ↦ J.sup' hJ (fun j ↦ s j + f j x) - (s (k x) + f (k x) x)) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [hk_eq x, sub_self]
    rw [hΔ0, integral_zero, mul_zero, add_zero] at h0; exact h0
  have hD0 : ∫ x, D x ∂μ = 0 := by
    rw [integral_sub hY_int (integrable_const c), integral_const, probReal_univ, one_smul]
    simp [Y, c]
  have hlogD : Real.log (∫ x, Real.exp (lam * D x) ∂μ) ≤ bennettPhi lam * ∫ x, D x ^ 2 ∂μ := by
    simpa [D] using log_integral_exp_centered_le_bennettPhi (μ := μ) (D := D)
      (hY_meas.sub measurable_const) (B := M + |c|)
      (fun x ↦ by dsimp only [D]; linarith [abs_sub (Y x) c, hY_bdd x]) hD0
      zero_lt_one hlam.le (sup'_sub_integral_le_one J hJ hf hbound hmean)
  have hlog_le := hlogD.trans (mul_le_mul_of_nonneg_left hvar (bennettPhi_nonneg lam))
  have hlogY := log_integral_exp_sub_const (μ := μ) hY_meas hY_bdd lam c
  have ⟨_, _, hvf_int⟩ := integrable_piecewise_vf (μ := μ) J hf hbound hk_mem hk_meas
  have hYW : ∫ x, (Y x + c₁ * (v (k x) + 2 * f (k x) x)) ∂μ ≤ ∫ x, W x ∂μ :=
    integral_mono (hY_int.add (hvf_int.const_mul c₁)) hW_int fun x ↦ by
      have heq : Y x + c₁ * (v (k x) + 2 * f (k x) x) =
          s (k x) + c₁ * v (k x) + c₂ * f (k x) x := by
        dsimp only [Y, c₂]; rw [← hk_eq x]; ring
      rw [heq]; exact Finset.le_sup' (fun j ↦ s j + c₁ * v j + c₂ * f j x) (hk_mem x)
  rw [integral_add hY_int (hvf_int.const_mul c₁), integral_const_mul] at hYW
  have hstep := mul_le_mul_of_nonneg_left hYW hlam.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at hstep
  change Real.log (∫ x, Real.exp (lam * Y x) ∂μ) ≤ lam * ∫ x, W x ∂μ
  dsimp only [D, c] at hlog_le hlogY hstep ⊢; linarith

private lemma abs_mul_log_le_of_nonneg_le {u C : ℝ} (hu : 0 ≤ u) (huC : u ≤ C) :
    |u * Real.log u| ≤ max 1 (C * |Real.log C|) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    by_cases hu1 : u ≤ 1
    · rw [abs_mul, abs_of_nonneg hu, abs_of_nonpos (Real.log_nonpos hu hu1)]
      have h1 : -Real.log u ≤ u⁻¹ := by
        have := Real.add_one_le_exp (-(Real.log u))
        rw [Real.exp_neg, Real.exp_log hpos] at this; linarith
      have h2 : u * (-Real.log u) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1 hu; rwa [mul_inv_cancel₀ hpos.ne'] at this
      exact h2.trans (le_max_left _ _)
    · push Not at hu1
      have h1C : 1 ≤ C := le_trans hu1.le huC
      rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg (Real.log_nonneg hu1.le)]
      have h2 : u * Real.log u ≤ C * |Real.log C| := by
        rw [abs_of_nonneg (Real.log_nonneg h1C)]
        exact mul_le_mul huC (Real.log_le_log hpos huC) (Real.log_nonneg hu1.le) (by linarith)
      exact h2.trans (le_max_right _ _)

private lemma dual_entropy_induction_pi {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty)
    {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1)
    {γ α β : ℝ} (n : ℕ) (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (hstep : ∀ (i : Fin n) (s : ι → ℝ),
      Real.log (∫ y, Real.exp (γ * J.sup' hJ (fun j ↦ s j + f j y)) ∂(μ i)) ≤
        γ * ∫ y, J.sup' hJ
          (fun j ↦ s j + α * (∫ z, (f j z) ^ 2 ∂(μ i)) + β * f j y) ∂(μ i))
    {g : (Fin n → S) → ℝ} (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    {C : ℝ} (hg_bdd : ∀ x, g x ≤ C) (hg_int1 : ∫ x, g x ∂(Measure.pi μ) = 1) (s : ι → ℝ) :
    γ * ∫ x, g x * J.sup' hJ (fun j ↦ s j + ∑ i, f j (x i)) ∂(Measure.pi μ) -
        (Measure.pi μ).entropy g ≤
      γ * ∫ x, J.sup' hJ (fun j ↦ s j + α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
          β * ∑ i, f j (x i)) ∂(Measure.pi μ) := by
  induction n generalizing s with
  | zero =>
    have hP_ent : 0 ≤ (Measure.pi μ).entropy g :=
      Measure.entropy_nonneg (Measure.pi μ) (ae_of_all _ hg0)
        (integrable_of_abs_le hg_meas fun x ↦ by rw [abs_of_nonneg (hg0 x)]; exact hg_bdd x)
        (integrable_of_abs_le (hg_meas.mul hg_meas.log) fun x ↦
          abs_mul_log_le_of_nonneg_le (hg0 x) (hg_bdd x))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, integral_mul_const,
      hg_int1, one_mul, integral_const, probReal_univ, one_smul]
    linarith
  | succ n ih =>
    let μ₀ : Measure S := μ 0
    let μ' : Fin n → Measure S := fun k ↦ μ k.succ
    let P' : Measure (Fin n → S) := Measure.pi μ'
    let e : (Fin n → S) × S ≃ᵐ (Fin (n + 1) → S) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ S) 0).symm
    have hmp : MeasurePreserving e (P'.prod μ₀) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm.comp Measure.measurePreserving_swap
    have he_sum : ∀ (h : S → ℝ) (x' : Fin n → S) (y : S),
        ∑ i : Fin (n + 1), h (e (x', y) i) = h y + ∑ k : Fin n, h (x' k) := fun h x' y ↦ by
      rw [Fin.sum_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
    let g' : (Fin n → S) × S → ℝ := g ∘ e
    have hg'_meas : Measurable g' := hg_meas.comp e.measurable
    have hg'0 : ∀ p, 0 ≤ g' p := fun p ↦ hg0 (e p)
    have hg'_bdd : ∀ p, g' p ≤ C := fun p ↦ hg_bdd (e p)
    have hC0 : 0 ≤ C := by
      have := MeasureTheory.nonempty_of_isProbabilityMeasure (Measure.pi μ)
      exact (hg0 (Classical.arbitrary _)).trans (hg_bdd _)
    have hg'_int : Integrable g' (P'.prod μ₀) :=
      integrable_of_abs_le hg'_meas fun p ↦ by rw [abs_of_nonneg (hg'0 p)]; exact hg'_bdd p
    have hg'log_int : Integrable (fun p ↦ g' p * Real.log (g' p)) (P'.prod μ₀) :=
      integrable_of_abs_le (hg'_meas.mul hg'_meas.log) fun p ↦
        abs_mul_log_le_of_nonneg_le (hg'0 p) (hg'_bdd p)
    have hent_eq : (Measure.pi μ).entropy g = (P'.prod μ₀).entropy g' :=
      (hmp.entropy_comp hg_meas.aemeasurable).symm
    let G : (Fin n → S) → ℝ := fun x' ↦ ∫ y, g' (x', y) ∂μ₀
    have hchain := Measure.entropy_prod_eq_add hg'0 hg'_int hg'log_int
    have hG_meas : Measurable G :=
      (show StronglyMeasurable (Function.uncurry fun x' y ↦ g' (x', y)) from
        hg'_meas.stronglyMeasurable).integral_prod_right.measurable
    have hG0 : ∀ x', 0 ≤ G x' := fun x' ↦ integral_nonneg fun y ↦ hg'0 (x', y)
    have hG_bdd : ∀ x', G x' ≤ C := fun x' ↦ by
      have hg_sl : Integrable (fun y ↦ g' (x', y)) μ₀ :=
        integrable_of_abs_le (hg'_meas.comp (measurable_const.prodMk measurable_id)) fun y ↦ by
          rw [abs_of_nonneg (hg'0 _)]; exact hg'_bdd _
      simpa [G] using integral_mono hg_sl (integrable_const C) (fun y ↦ hg'_bdd (x', y))
    have hG_int1 : ∫ x', G x' ∂P' = 1 := by
      rw [← integral_prod _ hg'_int]; simpa [g', hg_int1] using hmp.integral_comp' g
    have hsum_meas : ∀ j ∈ J, Measurable fun p : (Fin n → S) × S ↦ ∑ k : Fin n, f j (p.1 k) :=
      fun j hj ↦ Finset.measurable_sum _ fun k _ ↦
        (hf j hj).comp ((measurable_pi_apply k).comp measurable_fst)
    let Z_prod : (Fin n → S) × S → ℝ := fun p ↦
      J.sup' hJ (fun j ↦ s j + ∑ k : Fin n, f j (p.1 k) + f j p.2)
    have hZ_meas : Measurable Z_prod := measurable_finset_sup' J hJ fun j hj ↦
      (measurable_const.add (hsum_meas j hj)).add ((hf j hj).comp measurable_snd)
    have hZ_bdd : ∀ j ∈ J, ∀ p : (Fin n → S) × S,
        |s j + ∑ k : Fin n, f j (p.1 k) + f j p.2| ≤ |s j| + n + 1 := fun j hj p ↦ by
      linarith [abs_add_le (s j + ∑ k : Fin n, f j (p.1 k)) (f j p.2),
        abs_add_le (s j) (∑ k : Fin n, f j (p.1 k)), abs_sum_le_card (hbound j hj) p.1,
        hbound j hj p.2]
    have hgZ_int : Integrable (fun p ↦ g' p * Z_prod p) (P'.prod μ₀) :=
      integrable_of_abs_le (hg'_meas.mul hZ_meas) fun p ↦ by
        rw [abs_mul, abs_of_nonneg (hg'0 p)]
        exact mul_le_mul (hg'_bdd p) (abs_finset_sup'_le J hJ hZ_bdd p) (abs_nonneg _) hC0
    have hlhs_int_eq : ∫ x, g x * J.sup' hJ (fun j ↦ s j + ∑ i, f j (x i)) ∂(Measure.pi μ) =
        ∫ x', ∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀ ∂P' := by
      rw [← hmp.integral_comp' (fun x ↦ g x * J.sup' hJ (fun j ↦ s j + ∑ i, f j (x i))),
        ← integral_prod _ hgZ_int]
      refine integral_congr_ae (ae_of_all _ fun ⟨x', y⟩ ↦ ?_)
      dsimp only [g', Z_prod, Function.comp_apply]; congr 1
      exact Finset.sup'_congr hJ rfl fun j _ ↦ by rw [he_sum (f j) x' y]; ring
    let H : (Fin n → S) × S → ℝ := fun p ↦
      J.sup' hJ (fun j ↦ s j + ∑ k : Fin n, f j (p.1 k) + α * (∫ z, (f j z) ^ 2 ∂μ₀) + β * f j p.2)
    have hH_meas : Measurable H := measurable_finset_sup' J hJ fun j hj ↦
      ((measurable_const.add (hsum_meas j hj)).add measurable_const).add
        (measurable_const.mul ((hf j hj).comp measurable_snd))
    have hH_bdd : ∀ j ∈ J, ∀ p : (Fin n → S) × S,
        |s j + ∑ k : Fin n, f j (p.1 k) + α * (∫ z, (f j z) ^ 2 ∂μ₀) + β * f j p.2| ≤
          |s j| + n + |α * (∫ z, (f j z) ^ 2 ∂μ₀)| + |β| := fun j hj p ↦ by
      have h1 := abs_add_le
        (s j + ∑ k : Fin n, f j (p.1 k) + α * ∫ z, (f j z) ^ 2 ∂μ₀) (β * f j p.2)
      have h2 := abs_add_le (s j + ∑ k : Fin n, f j (p.1 k)) (α * ∫ z, (f j z) ^ 2 ∂μ₀)
      have h3 := abs_add_le (s j) (∑ k : Fin n, f j (p.1 k))
      rw [abs_mul β] at h1
      nlinarith [abs_sum_le_card (hbound j hj) p.1, hbound j hj p.2, abs_nonneg β]
    have hGH_int : Integrable (fun p : (Fin n → S) × S ↦ G p.1 * H p) (P'.prod μ₀) :=
      integrable_of_abs_le ((hG_meas.comp measurable_fst).mul hH_meas) fun p ↦ by
        rw [abs_mul, abs_of_nonneg (hG0 p.1)]
        exact mul_le_mul (hG_bdd p.1) (abs_finset_sup'_le J hJ hH_bdd p) (abs_nonneg _) hC0
    have hfiber : ∀ x' : Fin n → S,
        γ * (∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀) - μ₀.entropy (fun y ↦ g' (x', y)) ≤
          γ * (G x' * ∫ y, H (x', y) ∂μ₀) := fun x' ↦ by
      have hsl : Measurable fun y : S ↦ g' (x', y) :=
        hg'_meas.comp (measurable_const.prodMk measurable_id)
      have hZsl : Measurable fun y : S ↦ Z_prod (x', y) :=
        hZ_meas.comp (measurable_const.prodMk measurable_id)
      have hWg : Integrable (fun y ↦ (γ * Z_prod (x', y)) * g' (x', y)) μ₀ :=
        (integrable_of_abs_le (hsl.mul (hZsl.const_mul γ))
          (C := C * (|γ| * J.sup' hJ (fun j ↦ |s j| + n + 1))) fun y ↦ by
            dsimp only [Pi.mul_apply]
            rw [abs_mul, abs_of_nonneg (hg'0 _), abs_mul]
            exact mul_le_mul (hg'_bdd _)
              (mul_le_mul_of_nonneg_left (abs_finset_sup'_le J hJ hZ_bdd (x', y)) (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0).congr
          (ae_of_all _ fun y ↦ mul_comm _ _)
      have hdv := μ₀.integral_mul_le_entropy_add_mul_log_integral_exp
        (ae_of_all _ fun y ↦ hg'0 (x', y))
        (integrable_of_abs_le hsl fun y ↦ by rw [abs_of_nonneg (hg'0 _)]; exact hg'_bdd _)
        (integrable_of_abs_le (hsl.mul hsl.log) fun y ↦
          abs_mul_log_le_of_nonneg_le (hg'0 (x', y)) (hg'_bdd _))
        (integrable_exp_of_bdd (μ := μ₀) hZsl (fun y ↦ abs_finset_sup'_le J hJ hZ_bdd (x', y)) γ)
        hWg
      have hmul_u : ∫ y, (γ * Z_prod (x', y)) * g' (x', y) ∂μ₀ =
          γ * ∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀ := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have h1G := mul_le_mul_of_nonneg_left
        (hstep 0 (fun j ↦ s j + ∑ k : Fin n, f j (x' k))) (hG0 x')
      rw [hmul_u] at hdv; dsimp only [G, Z_prod, H, μ₀] at hdv h1G ⊢; linarith
    have hlhs1 := hgZ_int.integral_prod_left.const_mul γ
    have hGlog_int : Integrable (fun x' ↦ G x' * Real.log (G x')) P' :=
      integrable_of_abs_le (hG_meas.mul hG_meas.log) fun x' ↦
        abs_mul_log_le_of_nonneg_le (hG0 x') (hG_bdd x')
    have hlhs2 := Measure.integrable_entropy_prod_left P' μ₀ g' hg'log_int hGlog_int
    have hrhs1 : Integrable (fun x' ↦ γ * (G x' * ∫ y, H (x', y) ∂μ₀)) P' :=
      (hGH_int.integral_prod_left.congr (ae_of_all _ fun x' ↦ by
        dsimp only; rw [integral_const_mul])).const_mul γ
    have hint_fiber : ∫ x', (γ * (∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀) -
        μ₀.entropy (fun y ↦ g' (x', y))) ∂P' ≤ ∫ x', γ * (G x' * ∫ y, H (x', y) ∂μ₀) ∂P' :=
      integral_mono (hlhs1.sub hlhs2) hrhs1 hfiber
    rw [integral_sub hlhs1 hlhs2, integral_const_mul, integral_const_mul] at hint_fiber
    have hswap : ∫ x', G x' * ∫ y, H (x', y) ∂μ₀ ∂P' = ∫ y, ∫ x', G x' * H (x', y) ∂P' ∂μ₀ := by
      rw [show (fun x' ↦ G x' * ∫ y, H (x', y) ∂μ₀) = fun x' ↦ ∫ y, G x' * H (x', y) ∂μ₀ from
        funext fun x' ↦ (integral_const_mul _ _).symm]
      exact integral_integral_swap hGH_int
    let R_prod : (Fin n → S) × S → ℝ := fun p ↦
      J.sup' hJ (fun j ↦ s j + α * (∑ i : Fin (n + 1), ∫ z, (f j z) ^ 2 ∂(μ i)) +
        β * ∑ i : Fin (n + 1), f j (e p i))
    have hstep_y : ∀ y : S, γ * (∫ x', G x' * H (x', y) ∂P') - P'.entropy G ≤
        γ * ∫ x', R_prod (x', y) ∂P' := fun y ↦ by
      let sy : ι → ℝ := fun j ↦ s j + α * (∫ z, (f j z) ^ 2 ∂μ₀) + β * f j y
      have hih := ih μ' (fun k s' ↦ hstep k.succ s') hG_meas hG0 hG_bdd hG_int1 sy
      have hH_eq : ∀ x', H (x', y) = J.sup' hJ (fun j ↦ sy j + ∑ k : Fin n, f j (x' k)) :=
        fun x' ↦ Finset.sup'_congr hJ rfl fun j _ ↦ by dsimp only [sy]; ring
      have hR_eq : ∀ x', J.sup' hJ (fun j ↦ sy j + α * (∑ k : Fin n, ∫ z, (f j z) ^ 2 ∂(μ' k)) +
          β * ∑ k : Fin n, f j (x' k)) = R_prod (x', y) := fun x' ↦
        Finset.sup'_congr hJ rfl fun j _ ↦ by
          rw [Fin.sum_univ_succ (f := fun i ↦ ∫ z, (f j z) ^ 2 ∂(μ i)), he_sum (f j) x' y]
          dsimp only [sy, μ₀, μ']; ring
      simp_rw [hH_eq, ← hR_eq]; exact hih
    have hR_int : Integrable R_prod (P'.prod μ₀) :=
      integrable_finset_sup'_affine (μ := P'.prod μ₀)
        (c := fun j ↦ s j + α * ∑ i : Fin (n + 1), ∫ z, (f j z) ^ 2 ∂(μ i)) (β := β)
        (B := (n + 1 : ℝ)) J hJ
        (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦
          (hf j hj).comp ((measurable_pi_apply i).comp e.measurable))
        (fun j hj p ↦ by simpa using abs_sum_le_card (hbound j hj) (e p))
    have hy1 := hGH_int.integral_prod_right.const_mul γ
    have hint_y : ∫ y, (γ * (∫ x', G x' * H (x', y) ∂P') - P'.entropy G) ∂μ₀ ≤
        ∫ y, γ * (∫ x', R_prod (x', y) ∂P') ∂μ₀ :=
      integral_mono (hy1.sub (integrable_const (P'.entropy G)))
        (hR_int.integral_prod_right.const_mul γ) hstep_y
    rw [integral_sub hy1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul] at hint_y
    have hrhs_eq : ∫ y, ∫ x', R_prod (x', y) ∂P' ∂μ₀ =
        ∫ x, J.sup' hJ (fun j ↦ s j + α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
          β * ∑ i, f j (x i)) ∂(Measure.pi μ) := by
      rw [← integral_integral_swap hR_int, ← integral_prod _ hR_int]
      exact hmp.integral_comp' (fun x ↦ J.sup' hJ (fun j ↦ s j +
        α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) + β * ∑ i, f j (x i)))
    rw [hlhs_int_eq, hent_eq, hchain, ← hrhs_eq]; rw [hswap] at hint_fiber; linarith

/-- **Finite-product MGF induction via entropy duality**: if each coordinate probability space
`(S, μ i)` satisfies the one-step logarithmic MGF bound with parameters `(γ, α, β)`, then the
product measure `Measure.pi μ` satisfies the corresponding $n$-coordinate logarithmic MGF bound
for the empirical supremum `J.sup' hJ (fun j ↦ ∑ i, f j (x i))`. -/
theorem gibbs_dual_mgf_finset_sup'_sum_pi {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty)
    {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1)
    {γ α β : ℝ} {n : ℕ} (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (hstep : ∀ (i : Fin n) (s : ι → ℝ),
      Real.log (∫ y, Real.exp (γ * J.sup' hJ (fun j ↦ s j + f j y)) ∂(μ i)) ≤
        γ * ∫ y, J.sup' hJ
          (fun j ↦ s j + α * (∫ z, (f j z) ^ 2 ∂(μ i)) + β * f j y) ∂(μ i)) :
    Real.log (∫ x, Real.exp (γ * J.sup' hJ (fun j ↦ ∑ i, f j (x i))) ∂(Measure.pi μ)) ≤
      γ * ∫ x, J.sup' hJ (fun j ↦ α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
        β * ∑ i, f j (x i)) ∂(Measure.pi μ) := by
  let P := Measure.pi μ
  let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, f j (x i))
  have ⟨hZ_meas, hZ_bdd, _, _⟩ := finset_sup'_sum_pi_props J hJ hf hbound μ
  have hexp_int := integrable_exp_of_bdd (μ := P) hZ_meas hZ_bdd γ
  let L : ℝ := ∫ x, Real.exp (γ * Z x) ∂P
  have hL_pos : 0 < L := integral_exp_pos_of_bdd (μ := P) hZ_meas hZ_bdd γ
  let g : (Fin n → S) → ℝ := fun x ↦ Real.exp (γ * Z x) / L
  have hg_meas : Measurable g := (hZ_meas.const_mul γ |>.exp).div_const L
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (Real.exp_pos _).le hL_pos.le
  have hg_bdd : ∀ x, g x ≤ Real.exp (|γ| * n) / L := fun x ↦
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ_bdd x) (abs_nonneg _))) hL_pos.le
  have hg_int1 : ∫ x, g x ∂P = 1 := by rw [integral_div]; exact div_self hL_pos.ne'
  have hgZ_int : Integrable (fun x ↦ g x * Z x) P :=
    integrable_of_abs_le (hg_meas.mul hZ_meas) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (hg0 x)]
      exact mul_le_mul (hg_bdd x) (hZ_bdd x) (abs_nonneg _)
        (div_nonneg (Real.exp_pos _).le hL_pos.le)
  have hent_eq : P.entropy g = γ * (∫ x, g x * Z x ∂P) - Real.log L := by
    rw [Measure.entropy_def, hg_int1, Real.log_one, mul_zero, sub_zero]
    have hpt : (fun x ↦ g x * Real.log (g x)) = fun x ↦ γ * (g x * Z x) - Real.log L * g x := by
      ext x; dsimp only [g]; rw [Real.log_div (Real.exp_ne_zero _) hL_pos.ne', Real.log_exp]; ring
    rw [hpt, integral_sub (hgZ_int.const_mul γ) ((hexp_int.div_const L).const_mul (Real.log L)),
      integral_const_mul, integral_const_mul, hg_int1, mul_one]
  have hmain := dual_entropy_induction_pi J hJ hf hbound n μ hstep hg_meas hg0 hg_bdd hg_int1
    (fun _ ↦ 0)
  simp only [zero_add] at hmain
  change Real.log L ≤ _; rw [hent_eq] at hmain; linarith

/-! ### Bousquet's upper-tail inequality and Massart's upper-tail inequality -/

private lemma bousquet_finset_pi {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1)
    {n : ℕ} (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (hmean : ∀ j ∈ J, ∀ i, ∫ x, f j x ∂(μ i) = 0) {t : ℝ} (ht : 0 ≤ t) :
    let P := Measure.pi μ
    let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, f j (x i))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i))
    P.real {x | ∫ y, Z y ∂P + t ≤ Z x} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * ∫ y, Z y ∂P) + (2 / 3) * t))) := by
  intro P Z σsq
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have ⟨hZ_meas, hZ_bdd, hZ_int, hσ_nonneg⟩ := finset_sup'_sum_pi_props J hJ hf hbound μ
  have hEZ_nonneg : 0 ≤ ∫ y, Z y ∂P := integral_finset_sup'_sum_nonneg J hJ hf hbound μ hmean
  let v : ℝ := σsq + 2 * ∫ y, Z y ∂P
  have hv_nonneg : 0 ≤ v := by linarith
  have htail_lam : ∀ lam > 0, P.real {x | ∫ y, Z y ∂P + t ≤ Z x} ≤
      Real.exp (-(lam * t - v * bennettPhi lam)) := fun lam hlam ↦ by
    let c₁ : ℝ := bennettPhi lam / lam
    let c₂ : ℝ := 1 + 2 * c₁
    have hc₁0 : 0 ≤ c₁ := div_nonneg (bennettPhi_nonneg _) hlam.le
    have hc₂0 : 0 ≤ c₂ := by linarith
    have hdual := gibbs_dual_mgf_finset_sup'_sum_pi J hJ hf hbound μ (γ := lam) (α := c₁) (β := c₂)
      (fun i s ↦ one_step_upper_mgf J hJ hf hbound (fun j hj ↦ hmean j hj i) hlam)
    have hrhs_le : ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
        c₂ * ∑ i, f j (x i)) ∂P ≤ c₁ * σsq + c₂ * ∫ y, Z y ∂P := by
      have h1_int := integrable_finset_sup'_affine (μ := P)
        (c := fun j ↦ c₁ * ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) (β := c₂) (B := n) J hJ
        (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i))
        (fun j hj x ↦ abs_sum_le_card (hbound j hj) x)
      have h2 : ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
          c₂ * ∑ i, f j (x i)) ∂P ≤ ∫ x, (c₁ * σsq + c₂ * Z x) ∂P :=
        integral_mono h1_int ((integrable_const (c₁ * σsq)).add (hZ_int.const_mul c₂))
          fun x ↦ Finset.sup'_le hJ _ fun j hj ↦ add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ ∑ i, ∫ z, (f k z) ^ 2 ∂(μ i)) hj) hc₁0)
            (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ∑ i, f k (x i)) hj) hc₂0)
      rw [integral_add (integrable_const _) (hZ_int.const_mul c₂), integral_const, probReal_univ,
        one_smul, integral_const_mul] at h2
      exact h2
    have hmgf : Real.log (∫ x, Real.exp (lam * (Z x - ∫ y, Z y ∂P)) ∂P) ≤ v * bennettPhi lam := by
      rw [log_integral_exp_sub_const (μ := P) hZ_meas hZ_bdd lam (∫ y, Z y ∂P)]
      have hstep := mul_le_mul_of_nonneg_left hrhs_le hlam.le
      have hcalc : lam * (c₁ * σsq + c₂ * ∫ y, Z y ∂P) - lam * ∫ y, Z y ∂P =
          v * bennettPhi lam := by
        dsimp only [v, c₂]
        calc lam * (c₁ * σsq + (1 + 2 * c₁) * ∫ y, Z y ∂P) - lam * ∫ y, Z y ∂P
            = (lam * c₁) * (σsq + 2 * ∫ y, Z y ∂P) := by ring
          _ = (σsq + 2 * ∫ y, Z y ∂P) * bennettPhi lam := by rw [mul_div_cancel₀ _ hlam.ne']; ring
      linarith
    have hset : {x | ∫ y, Z y ∂P + t ≤ Z x} = {x | t ≤ Z x - ∫ y, Z y ∂P} := by
      ext x; change ∫ y, Z y ∂P + t ≤ Z x ↔ t ≤ Z x - ∫ y, Z y ∂P
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset]
    exact measureReal_ge_le_exp_of_log_mgf (μ := P) (Y := fun x ↦ Z x - ∫ y, Z y ∂P) (u := t)
      (B := (n : ℝ) + |∫ y, Z y ∂P|) (hZ_meas.sub measurable_const)
      (fun x ↦ by linarith [abs_sub (Z x) (∫ y, Z y ∂P), hZ_bdd x]) hlam hmgf
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have h32 := htail_lam (3 / 2) (by norm_num)
    change P.real {x | ∫ y, Z y ∂P + t ≤ Z x} ≤ Real.exp (-(t ^ 2 / (2 * v + (2 / 3) * t)))
    rw [← hv0, zero_mul, sub_zero] at h32
    rw [← hv0, mul_zero, zero_add]
    refine h32.trans (Real.exp_le_exp.mpr ?_)
    rw [show t ^ 2 / ((2 / 3) * t) = (3 / 2) * t by field_simp [ht_pos.ne']]
  · let u := t / v
    have hu_pos : 0 < u := div_pos ht_pos hv_pos
    have h1 := htail_lam (Real.log (1 + u)) (Real.log_pos (by linarith))
    have hrate : Real.log (1 + u) * t - v * bennettPhi (Real.log (1 + u)) = v * bennettRate u := by
      have hmul : t = v * u := (mul_div_cancel₀ t hv_pos.ne').symm
      rw [hmul, show Real.log (1 + u) * (v * u) - v * bennettPhi (Real.log (1 + u)) =
        v * (Real.log (1 + u) * u - bennettPhi (Real.log (1 + u))) by ring,
        mul_sub_bennettPhi_log_one_add (by linarith : -1 < u)]
    have hden_eq : t ^ 2 / (2 * v + (2 / 3) * t) = v * (u ^ 2 / (2 * (1 + u / 3))) := by
      dsimp only [u]; field_simp [hv_pos.ne']
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    change -(Real.log (1 + u) * t - v * bennettPhi (Real.log (1 + u))) ≤
      -(t ^ 2 / (2 * v + (2 / 3) * t))
    rw [hrate, hden_eq]
    nlinarith [mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hu_pos.le) hv_pos.le]

private lemma finset_bousquet_indep {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) {a : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ a) (hmean : ∀ j ∈ J, ∀ i, ∫ ω, f j (X i ω) ∂μ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ J.sup' hJ (fun j ↦ ∑ i, f j (X i ω))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + (2 / 3) * a * t))) := by
  intro Z σsq
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hf0 : ∀ j ∈ J, ∀ x, f j x = 0 := fun j hj x ↦ abs_nonpos_iff.mp (hbound j hj x)
    have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ le_antisymm
      (Finset.sup'_le hJ _ fun j hj ↦ by simp [hf0 j hj])
      (by obtain ⟨j₀, hj₀⟩ := hJ
          exact (by simp [hf0 j₀ hj₀] : (0 : ℝ) ≤ ∑ i, f j₀ (X i ω)).trans
            (Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω)) hj₀))
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hempty : {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} = ∅ := by ext ω; simp [hZ0]; linarith
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · let ν : Fin n → Measure S := fun i ↦ μ.map (X i)
    have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
      ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let Φ : Ω → (Fin n → S) := fun ω i ↦ X i ω
    have hmp : MeasurePreserving Φ μ (Measure.pi ν) :=
      ⟨measurable_pi_iff.mpr hX,
        (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp h_indep⟩
    let g : ι → S → ℝ := fun j x ↦ f j x / a
    have hg_meas : ∀ j ∈ J, Measurable (g j) := fun j hj ↦ (hf j hj).div_const a
    have hg_bound : ∀ j ∈ J, ∀ x, |g j x| ≤ 1 := fun j hj x ↦ by
      dsimp only [g]; rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact hbound j hj x
    have hg_mean : ∀ j ∈ J, ∀ i, ∫ x, g j x ∂(ν i) = 0 := fun j hj i ↦ by
      dsimp only [ν, g]
      rw [integral_map (hX i).aemeasurable ((hf j hj).div_const a).aestronglyMeasurable,
        integral_div, hmean j hj i, zero_div]
    let Zg : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, g j (x i))
    let σg : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ z, (g j z) ^ 2 ∂(ν i))
    have hZg_meas : Measurable Zg := (finset_sup'_sum_pi_props J hJ hg_meas hg_bound ν).1
    have hZ_eq : ∀ ω, Z ω = a * Zg (Φ ω) := fun ω ↦ by
      dsimp only [Z, Zg, Φ, g]
      rw [mul_finset_sup' J hJ ha_pos.le]
      exact Finset.sup'_congr hJ rfl fun j _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel₀ _ ha_pos.ne').symm
    have hEZ_eq : ∫ ω', Z ω' ∂μ = a * ∫ y, Zg y ∂(Measure.pi ν) := by
      simp_rw [hZ_eq]
      rw [integral_const_mul, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hZg_meas.aestronglyMeasurable]
    have hσ_eq : σsq = a ^ 2 * σg := by
      dsimp only [σsq, σg, g, ν]
      rw [mul_finset_sup' J hJ (sq_nonneg a)]
      exact Finset.sup'_congr hJ rfl fun j hj ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_map (hX i).aemeasurable
          (((hf j hj).div_const a).pow_const 2).aestronglyMeasurable,
          show (fun ω ↦ (f j (X i ω) / a) ^ 2) = fun ω ↦ (f j (X i ω)) ^ 2 / a ^ 2 from
            funext fun ω ↦ div_pow _ _ 2, integral_div,
          mul_div_cancel₀ _ (pow_ne_zero 2 ha_pos.ne')]
    have hup := bousquet_finset_pi J hJ hg_meas hg_bound ν hg_mean (div_nonneg ht ha_pos.le)
    have hset_up : {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} =
        Φ ⁻¹' {x | ∫ y, Zg y ∂(Measure.pi ν) + t / a ≤ Zg x} := by
      ext ω; change ∫ ω', Z ω' ∂μ + t ≤ Z ω ↔ ∫ y, Zg y ∂(Measure.pi ν) + t / a ≤ Zg (Φ ω)
      rw [hZ_eq, hEZ_eq,
        show a * ∫ y, Zg y ∂Measure.pi ν + t = a * (∫ y, Zg y ∂Measure.pi ν + t / a) by
          rw [mul_add, mul_div_cancel₀ _ ha_pos.ne'], mul_le_mul_iff_right₀ ha_pos]
    rw [hset_up,
      hmp.measureReal_preimage (measurableSet_le measurable_const hZg_meas).nullMeasurableSet]
    have hexp_up : (t / a) ^ 2 / (2 * (σg + 2 * ∫ y, Zg y ∂(Measure.pi ν)) + (2 / 3) * (t / a)) =
        t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + (2 / 3) * a * t) := by
      rw [hσ_eq, hEZ_eq]; field_simp [ha_pos.ne']
    dsimp only at hup
    change (Measure.pi ν).real {x | ∫ y, Zg y ∂(Measure.pi ν) + t / a ≤ Zg x} ≤
      Real.exp (-((t / a) ^ 2 /
        (2 * (σg + 2 * ∫ y, Zg y ∂(Measure.pi ν)) + (2 / 3) * (t / a)))) at hup
    rwa [hexp_up] at hup

private lemma integral_sq_le_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {a : ℝ} (hb : ∀ ω, |g ω| ≤ a) :
    ∫ ω, g ω ^ 2 ∂μ ≤ a ^ 2 := by
  calc ∫ ω, g ω ^ 2 ∂μ
      ≤ ∫ _, a ^ 2 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_const _) (ae_of_all _ fun ω ↦ by
          change g ω ^ 2 ≤ a ^ 2
          rw [← sq_abs (g ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
    _ = a ^ 2 := by simp

/-- Nonnegativity of the expected empirical supremum `∫ ω, ⨆ j, ∑ i, f j (X i ω) ∂μ` and the
weak variance `⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ` for a countable nonempty class of centered
bounded measurable functions. -/
theorem integral_iSup_sum_nonneg_and_var_nonneg {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {a : ℝ} (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) :
    0 ≤ ∫ ω, (⨆ j, ∑ i, f j (X i ω)) ∂μ ∧ 0 ≤ ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hsum_bdd : ∀ ω j, |∑ i, f j (X i ω)| ≤ (n : ℝ) * a := fun ω j ↦
    abs_sum_le_mul_card (g := fun i ↦ f j (X i ω)) (a := a) fun i ↦ hbound j (X i ω)
  have hZ_bddAbove : ∀ ω, BddAbove (range fun j ↦ ∑ i, f j (X i ω)) := fun ω ↦
    ⟨(n : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hsum_bdd ω j)⟩
  have hZ_meas : Measurable fun ω ↦ ⨆ j, ∑ i, f j (X i ω) :=
    Measurable.iSup fun j ↦ Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i)
  have hZ_int : Integrable (fun ω ↦ ⨆ j, ∑ i, f j (X i ω)) μ :=
    integrable_of_abs_le hZ_meas (C := (n : ℝ) * a) fun ω ↦ abs_le.mpr
      ⟨((neg_le_abs _).trans (hsum_bdd ω j₀) |> neg_le.mp).trans (le_ciSup (hZ_bddAbove ω) j₀),
        ciSup_le fun j ↦ (le_abs_self _).trans (hsum_bdd ω j)⟩
  have h0_int : Integrable (fun ω ↦ ∑ i, f j₀ (X i ω)) μ :=
    integrable_of_abs_le (Finset.measurable_sum _ fun i _ ↦ (hf j₀).comp (hX i))
      (fun ω ↦ hsum_bdd ω j₀)
  have h0 : ∫ ω, ∑ i, f j₀ (X i ω) ∂μ = 0 := by
    have hi : ∀ i : Fin n, Integrable (fun ω ↦ f j₀ (X i ω)) μ := fun i ↦
      integrable_of_abs_le (μ := μ) ((hf j₀).comp (hX i)) fun ω ↦ hbound j₀ _
    rw [integral_finsetSum _ fun i _ ↦ hi i]; simp [hmean]
  have hEZ : 0 ≤ ∫ ω, (⨆ j, ∑ i, f j (X i ω)) ∂μ := by
    rw [← h0]; exact integral_mono h0_int hZ_int fun ω ↦ le_ciSup (hZ_bddAbove ω) j₀
  have hvar_le : ∀ j i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ a ^ 2 := fun j i ↦
    integral_sq_le_sq_of_abs_le fun ω ↦ hbound j (X i ω)
  have hσ_bddAbove : BddAbove (range fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) :=
    ⟨(n : ℝ) * a ^ 2, by
      rintro _ ⟨j, rfl⟩; exact (Finset.sum_le_sum fun i _ ↦ hvar_le j i).trans_eq (by simp)⟩
  exact ⟨hEZ, (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
    (le_ciSup hσ_bddAbove j₀)⟩

/-- **Bousquet's upper-tail empirical concentration inequality**: for mutually independent
measurable random variables `X : Fin n → Ω → S` and a countable nonempty class of centered
measurable functions `f : ι → S → ℝ` uniformly bounded by `a ≥ 0`, the supremum
`Z = ⨆ j, ∑ i, f j (X i)` satisfies the Bernstein-type upper tail bound with exact linear
coefficient `(2 / 3) * a * t`. -/
theorem measureReal_iSup_sum_ge_le_bousquet {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + (2 / 3) * a * t))) := by
  classical
  intro Z σsq
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by
      have h0 : ∀ j, ∑ i, f j (X i ω) = 0 := fun j ↦
        Finset.sum_eq_zero fun i _ ↦ abs_nonpos_iff.mp (hbound j (X i ω))
      simp [Z, h0]
    have he : {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} = ∅ := by ext ω; simp [hZ0]; linarith
    rw [he, measureReal_empty]; exact (Real.exp_pos _).le
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let J : ℕ → Finset ι := fun k ↦ (Finset.range (k + 1)).image e
    have hJk : ∀ k, (J k).Nonempty := fun k ↦
      ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
    have hJ_mono : Monotone J := fun _ _ h ↦
      Finset.image_subset_image (Finset.range_mono (by omega))
    let Zk : ℕ → Ω → ℝ := fun k ω ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, f j (X i ω))
    let σk : ℕ → ℝ := fun k ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    have hsum_bdd : ∀ ω j, |∑ i, f j (X i ω)| ≤ (n : ℝ) * a := fun ω j ↦
      abs_sum_le_mul_card (g := fun i ↦ f j (X i ω)) (a := a) fun i ↦ hbound j (X i ω)
    have hZ_bddAbove : ∀ ω, BddAbove (range fun j ↦ ∑ i, f j (X i ω)) := fun ω ↦
      ⟨(n : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hsum_bdd ω j)⟩
    have hvar_le : ∀ j i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ a ^ 2 := fun j i ↦
      integral_sq_le_sq_of_abs_le fun ω ↦ hbound j (X i ω)
    have hσ_bddAbove : BddAbove (range fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) :=
      ⟨(n : ℝ) * a ^ 2, by
        rintro _ ⟨j, rfl⟩; exact (Finset.sum_le_sum fun i _ ↦ hvar_le j i).trans_eq (by simp)⟩
    have hZk_mono : ∀ ω, Monotone (fun k ↦ Zk k ω) := fun ω _ _ h ↦ Finset.sup'_mono _ (hJ_mono h) _
    have hZk_le : ∀ ω k, Zk k ω ≤ Z ω := fun ω k ↦
      Finset.sup'_le _ _ fun j _ ↦ le_ciSup (hZ_bddAbove ω) j
    have hZk_tendsto : ∀ ω, Tendsto (fun k ↦ Zk k ω) atTop (nhds (Z ω)) := fun ω ↦ by
      have hsup : ⨆ k, Zk k ω = Z ω := le_antisymm (ciSup_le fun k ↦ hZk_le ω k)
        (ciSup_le fun j ↦ by
          obtain ⟨k, rfl⟩ := he j
          exact (Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω))
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)).trans
            (le_ciSup ⟨Z ω, by rintro _ ⟨m, rfl⟩; exact hZk_le ω m⟩ k))
      rw [← hsup]
      exact tendsto_atTop_ciSup (hZk_mono ω) ⟨Z ω, by rintro _ ⟨m, rfl⟩; exact hZk_le ω m⟩
    have hZk_meas : ∀ k, Measurable (Zk k) := fun k ↦
      measurable_finset_sup' (J k) (hJk k) fun j _ ↦
        Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i)
    have hZk_abs : ∀ k ω, |Zk k ω| ≤ (n : ℝ) * a := fun k ω ↦ by
      simpa [Finset.sup'_const] using
        abs_finset_sup'_le (J k) (hJk k) (b := fun _ ↦ (n : ℝ) * a) (fun j _ y ↦ hsum_bdd y j) ω
    have hEZ_tendsto : Tendsto (fun k ↦ ∫ ω, Zk k ω ∂μ) atTop (nhds (∫ ω, Z ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) * a)
        (fun k ↦ (hZk_meas k).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hZk_abs k ω)
        (ae_of_all _ hZk_tendsto)
    have hZk_int : ∀ k, Integrable (Zk k) μ := fun k ↦
      integrable_of_abs_le (μ := μ) (hZk_meas k) (hZk_abs k)
    have hEZ_mono : Monotone (fun k ↦ ∫ ω, Zk k ω ∂μ) := fun _ _ h ↦
      integral_mono (hZk_int _) (hZk_int _) fun ω ↦ hZk_mono ω h
    have hEZk_le : ∀ k, ∫ ω, Zk k ω ∂μ ≤ ∫ ω, Z ω ∂μ := fun k ↦
      ge_of_tendsto hEZ_tendsto (eventually_atTop.mpr ⟨k, fun m hm ↦ hEZ_mono hm⟩)
    have hEZk_nonneg : ∀ k, 0 ≤ ∫ ω, Zk k ω ∂μ := fun k ↦ by
      have hi : ∀ i : Fin n, Integrable (fun ω ↦ f (e 0) (X i ω)) μ := fun i ↦
        integrable_of_abs_le (μ := μ) ((hf _).comp (hX i)) fun ω ↦ hbound _ _
      have h0 : ∫ ω, ∑ i, f (e 0) (X i ω) ∂μ = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ hi i]; simp [hmean]
      rw [← h0]
      exact integral_mono (integrable_of_abs_le (μ := μ)
        (Finset.measurable_sum _ fun i _ ↦ (hf _).comp (hX i)) fun ω ↦ hsum_bdd ω _)
        (hZk_int k) fun ω ↦ Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω))
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩)
    have hσk_nonneg : ∀ k, 0 ≤ σk k := fun k ↦
      le_trans (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.le_sup' (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩))
    have hσk_le : ∀ k, σk k ≤ σsq := fun k ↦ Finset.sup'_le _ _ fun j _ ↦ le_ciSup hσ_bddAbove j
    have ⟨hEZ_nonneg, hσ_nonneg⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
    let V : ℝ := σsq + 2 * a * ∫ ω', Z ω' ∂μ
    have hV : 0 ≤ V := by positivity
    let sm : ℕ → ℝ := fun m ↦ t * (1 - 1 / ((m : ℝ) + 2))
    have hsm_pos : ∀ m, 0 < sm m := fun m ↦ by
      have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      exact mul_pos ht_pos (sub_pos.mpr ((div_lt_one h1).mpr (by linarith)))
    have hsm_lt : ∀ m, sm m < t := fun m ↦ by
      have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      nlinarith
    have hsm_tendsto : Tendsto sm atTop (nhds t) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sm] using
        (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have hden : 2 * V + (2 / 3) * a * t ≠ 0 := ne_of_gt (by positivity)
    have htend : Tendsto (fun m ↦ Real.exp (-((sm m) ^ 2 / (2 * V + (2 / 3) * a * sm m)))) atTop
        (nhds (Real.exp (-(t ^ 2 / (2 * V + (2 / 3) * a * t))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (((hsm_tendsto.pow 2).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hsm_tendsto)) hden).neg)
    refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
    let A : ℕ → Set Ω := fun k ↦ {ω | ∫ ω', Z ω' ∂μ + sm m ≤ Zk k ω}
    have hA_mono : Monotone A := fun _ _ h ω hω ↦ hω.trans (hZk_mono ω h)
    have hsub : {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ⊆ ⋃ k, A k := fun ω hω ↦ by
      have hω' : ∫ ω', Z ω' ∂μ + t ≤ Z ω := hω
      have hlt : ∫ ω', Z ω' ∂μ + sm m < Z ω := by linarith [hsm_lt m]
      obtain ⟨k, hk⟩ := ((hZk_tendsto ω).eventually (Ioi_mem_nhds hlt)).exists
      exact mem_iUnion.mpr ⟨k, hk.le⟩
    have hμ_tendsto : Tendsto (fun k ↦ μ.real (A k)) atTop (nhds (μ.real (⋃ k, A k))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hA_mono)
    refine (measureReal_mono hsub).trans
      (le_of_tendsto hμ_tendsto (Eventually.of_forall fun k ↦ ?_))
    have hAk_sub : A k ⊆ {ω | ∫ ω', Zk k ω' ∂μ + sm m ≤ Zk k ω} := fun ω hω ↦ by
      have hω' : ∫ ω', Z ω' ∂μ + sm m ≤ Zk k ω := hω
      change ∫ ω', Zk k ω' ∂μ + sm m ≤ Zk k ω; linarith [hEZk_le k]
    have hfin := finset_bousquet_indep hX h_indep (J k) (hJk k) (fun j _ ↦ hf j) ha
      (fun j _ x ↦ hbound j x) (fun j _ i ↦ hmean j i) (hsm_pos m).le
    refine (measureReal_mono hAk_sub).trans (hfin.trans (Real.exp_le_exp.mpr ?_))
    have hden_pos : 0 < 2 * (σk k + 2 * a * ∫ ω', Zk k ω' ∂μ) + (2 / 3) * a * sm m := by
      have := hσk_nonneg k; have := hEZk_nonneg k; have := hsm_pos m; positivity
    have hden_le : 2 * (σk k + 2 * a * ∫ ω', Zk k ω' ∂μ) + (2 / 3) * a * sm m ≤
        2 * V + (2 / 3) * a * sm m := by
      dsimp only [V]; nlinarith [hσk_le k, hEZk_le k]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le)

/-- Symmetrizing a bounded measurable family `f : ι → S → ℝ` to `Sum.elim f (-f)` on `ι ⊕ ι`
identifies the one-sided supremum with the absolute-value supremum `⨆ j, |∑ i, f j (X i ω)|` and
preserves the weak variance `⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ`. -/
theorem iSup_sum_elim_neg_eq_abs {Ω S ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    [Nonempty ι] {f : ι → S → ℝ} {a : ℝ} (hbound : ∀ j x, |f j x| ≤ a) :
    let g : ι ⊕ ι → S → ℝ := Sum.elim f (fun j x ↦ -(f j x))
    (∀ ω, (⨆ j' : ι ⊕ ι, ∑ i, g j' (X i ω)) = ⨆ j : ι, |∑ i, f j (X i ω)|) ∧
      (⨆ j' : ι ⊕ ι, ∑ i, ∫ ω, (g j' (X i ω)) ^ 2 ∂μ) =
        ⨆ j : ι, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ := by
  intro g
  have hsum_bdd : ∀ ω j, |∑ i, f j (X i ω)| ≤ (n : ℝ) * a := fun ω j ↦
    abs_sum_le_mul_card (g := fun i ↦ f j (X i ω)) (a := a) fun i ↦ hbound j (X i ω)
  constructor
  · intro ω
    have hb1 : BddAbove (range fun j : ι ↦ |∑ i, f j (X i ω)|) :=
      ⟨(n : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact hsum_bdd ω j⟩
    have hb2 : BddAbove (range fun j' : ι ⊕ ι ↦ ∑ i, g j' (X i ω)) := by
      refine ⟨(n : ℝ) * a, ?_⟩
      rintro _ ⟨j' | j', rfl⟩
      · exact (le_abs_self _).trans (hsum_bdd ω j')
      · simp only [g, Sum.elim_inr, Finset.sum_neg_distrib]
        exact (neg_le_abs _).trans (hsum_bdd ω j')
    refine le_antisymm (ciSup_le fun j' ↦ ?_) (ciSup_le fun j ↦ ?_)
    · cases j' with
      | inl j => exact (le_abs_self _).trans (le_ciSup hb1 j)
      | inr j =>
        simp only [g, Sum.elim_inr, Finset.sum_neg_distrib]
        exact (neg_le_abs _).trans (le_ciSup hb1 j)
    · exact abs_le.mpr ⟨neg_le.mp (by
        simpa [g, Finset.sum_neg_distrib] using le_ciSup hb2 (Sum.inr j)),
        le_ciSup hb2 (Sum.inl j)⟩
  · have hvar : ∀ j i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ a ^ 2 := fun j i ↦
      integral_sq_le_sq_of_abs_le fun ω ↦ hbound j (X i ω)
    have hb1 : BddAbove (range fun j : ι ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) :=
      ⟨(n : ℝ) * a ^ 2, by
        rintro _ ⟨j, rfl⟩; exact (Finset.sum_le_sum fun i _ ↦ hvar j i).trans_eq (by simp)⟩
    have hb2 : BddAbove (range fun j' : ι ⊕ ι ↦ ∑ i, ∫ ω, (g j' (X i ω)) ^ 2 ∂μ) :=
      ⟨(n : ℝ) * a ^ 2, by
        rintro _ ⟨j' | j', rfl⟩ <;>
        exact (Finset.sum_le_sum fun i _ ↦ by simpa [g] using hvar j' i).trans_eq (by simp)⟩
    refine le_antisymm (ciSup_le fun j' ↦ ?_) (ciSup_le fun j ↦ ?_)
    · cases j' with
      | inl j => exact le_ciSup hb1 j
      | inr j => simpa [g] using le_ciSup hb1 j
    · exact le_ciSup hb2 (Sum.inl j)

/-- **Bousquet's upper-tail inequality for absolute-value empirical suprema**:
for `Z_abs = ⨆ j, |∑ i, f j (X i)|`, the upper tail bound with linear term `(2 / 3) * a * t`
holds by symmetrizing the index set `ι ⊕ ι`. -/
theorem measureReal_iSup_abs_sum_ge_le_bousquet {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + (2 / 3) * a * t))) := by
  let g : ι ⊕ ι → S → ℝ := Sum.elim f (fun j x ↦ -(f j x))
  have hg : ∀ j, Measurable (g j) := Sum.rec hf fun j ↦ (hf j).neg
  have hg_bound : ∀ j x, |g j x| ≤ a := Sum.rec hbound fun j x ↦ by simpa [g] using hbound j x
  have hg_mean : ∀ j i, ∫ ω, g j (X i ω) ∂μ = 0 :=
    Sum.rec hmean fun j i ↦ by simp [g, integral_neg, hmean]
  have ⟨hZ_eq, hσ_eq⟩ := iSup_sum_elim_neg_eq_abs (μ := μ) (X := X) hbound
  have h := measureReal_iSup_sum_ge_le_bousquet hX h_indep hg ha hg_bound hg_mean ht
  dsimp only [g] at h; dsimp only; simp_rw [hZ_eq, hσ_eq] at h; exact h

/-- **Massart's upper-tail empirical concentration inequality**:
for `Z = ⨆ j, |∑ i, f j (X i)|` with uniform bound `a > 0`, `η > 0`, and `t ≥ 0`,
`μ.real {ω | (1 + η) * E Z + √σ² * √(2 * 4 * t) + (2.5 + 32 / η) * a * t ≤ Z ω} ≤ exp (-t)`. -/
theorem measureReal_iSup_abs_sum_ge_le_massart {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 < a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | (1 + η) * ∫ ω', Z ω' ∂μ + √σsq * √(2 * 4 * t) +
      (2.5 + 32 / η) * a * t ≤ Z ω} ≤ Real.exp (-t) := by
  intro Z σsq
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let E : ℝ := ∫ ω', Z ω' ∂μ
  let A : ℝ := η * E
  let B : ℝ := √σsq * √(2 * 4 * t)
  let C : ℝ := (2.5 + 32 / η) * a * t
  let u : ℝ := A + B + C
  have ⟨hZ_eq, hσ_eq⟩ := iSup_sum_elim_neg_eq_abs (μ := μ) (X := X) hbound
  have ⟨hE, hσ⟩ : 0 ≤ E ∧ 0 ≤ σsq := by
    have h := integral_iSup_sum_nonneg_and_var_nonneg hX
      (f := Sum.elim f (fun j x ↦ -(f j x)))
      (Sum.rec hf fun j ↦ (hf j).neg)
      (Sum.rec hbound fun j x ↦ by simpa using hbound j x)
      (Sum.rec hmean fun j i ↦ by simp [integral_neg, hmean])
    simp_rw [hZ_eq, hσ_eq] at h; exact h
  have hA0 : 0 ≤ A := mul_nonneg hη.le hE
  have hB0 : 0 ≤ B := by positivity
  have hC_pos : 0 < C := by positivity
  have hup := measureReal_iSup_abs_sum_ge_le_bousquet hX h_indep hf ha.le hbound hmean
    (t := u) (by linarith)
  have hset : {ω | (1 + η) * E + B + C ≤ Z ω} = {ω | E + u ≤ Z ω} := by
    ext ω; change (1 + η) * E + B + C ≤ Z ω ↔ E + (η * E + B + C) ≤ Z ω; ring_nf
  rw [hset]
  refine hup.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hden_pos : 0 < 2 * (σsq + 2 * a * E) + (2 / 3) * a * u := by positivity
  rw [le_div_iff₀ hden_pos]
  have hBsq : B ^ 2 = 8 * σsq * t := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hσ, Real.sq_sqrt (by positivity)]; ring
  have hAC : 2 * A * C = (5 * η + 64) * a * E * t := by
    dsimp only [A, C]; field_simp [hη.ne']; ring
  have hC_ge : (2 / 3) * a * t ≤ C := by
    have h1 : (2 / 3 : ℝ) ≤ 2.5 + 32 / η := by linarith [div_pos (by norm_num : (0 : ℝ) < 32) hη]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg ha.le ht_pos.le)
    dsimp only [C]; linarith
  nlinarith [sq_nonneg A, mul_nonneg hA0 hB0, mul_nonneg hA0 (sub_nonneg.mpr hC_ge),
    mul_nonneg hB0 (sub_nonneg.mpr hC_ge), mul_nonneg hC_pos.le (sub_nonneg.mpr hC_ge)]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: on the `[Nontrivial]` two-coordinate Rademacher product space
`(Fin 2 → ℝ, Measure.pi (fun _ ↦ rademacherMeasure))`, the truncated coordinate signs
`f b x = ± max (-1) (min 1 x)` satisfy all hypotheses of Bousquet's, Klein–Rio's, Massart's, and
Einmahl–Li's inequalities with `a = 1 > 0`, `σ² = 2 > 0`, and `E[Z] = 1 > 0`. -/
theorem exists_bousquet_rademacher_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 2 → Ω → ℝ) (f : Bool → ℝ → ℝ) (a : ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ j, Measurable (f j)) ∧
      0 < a ∧ (∀ j x, |f j x| ≤ a) ∧ (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      0 < (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ∧
      0 < ∫ ω, (⨆ j, ∑ i, f j (X i ω)) ∂μ := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin 2 → ℝ) := Measure.pi ν
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let clip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  let f : Bool → ℝ → ℝ := fun b x ↦ if b then clip x else -clip x
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦ by
    cases b <;> [exact hclip_meas.neg; exact hclip_meas]
  have hclip_abs : ∀ x, |clip x| ≤ 1 := fun x ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have h_indep : iIndepFun X μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmap : ∀ i, μ.map (X i) = TauCeti.Probability.rademacherMeasure := fun i ↦
    (measurePreserving_eval ν i).map_eq
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, inferInstance, X, f, 1, hX, h_indep,
    hf_meas, zero_lt_one, fun b x ↦ by cases b <;> simpa [f] using hclip_abs x, ?_, ?_, ?_⟩
  · intro b i
    have hcomp : ∫ ω, f b (X i ω) ∂μ = ∫ x, f b x ∂TauCeti.Probability.rademacherMeasure := by
      rw [← hmap i, integral_map (hX i).aemeasurable (hf_meas b).aestronglyMeasurable]
    rw [hcomp, TauCeti.Probability.integral_rademacherMeasure]
    cases b <;> norm_num [f, clip]
  · have hvar : ∀ b, ∑ i : Fin 2, ∫ ω, (f b (X i ω)) ^ 2 ∂μ = 2 := fun b ↦ by
      have hi : ∀ i : Fin 2, ∫ ω, (f b (X i ω)) ^ 2 ∂μ = 1 := fun i ↦ by
        have hcomp : ∫ ω, (f b (X i ω)) ^ 2 ∂μ =
            ∫ x, (f b x) ^ 2 ∂TauCeti.Probability.rademacherMeasure := by
          rw [← hmap i, integral_map (hX i).aemeasurable
            ((hf_meas b).pow_const 2).aestronglyMeasurable]
        rw [hcomp, TauCeti.Probability.integral_rademacherMeasure]
        cases b <;> norm_num [f, clip]
      simp [hi]
    simp [hvar]
  · have hZ_eq : ∀ ω : Fin 2 → ℝ, (⨆ b : Bool, ∑ i, f b (X i ω)) =
        |clip (ω 0) + clip (ω 1)| := fun ω ↦ by
      have hsup : (⨆ b : Bool, ∑ i, f b (X i ω)) =
          max (∑ i, f false (X i ω)) (∑ i, f true (X i ω)) :=
        le_antisymm
          (ciSup_le fun b ↦ by cases b <;> [exact le_max_left _ _; exact le_max_right _ _])
          (max_le (le_ciSup (f := fun b ↦ ∑ i, f b (X i ω)) (finite_range _).bddAbove false)
            (le_ciSup (f := fun b ↦ ∑ i, f b (X i ω)) (finite_range _).bddAbove true))
      rw [hsup, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [f, X, Bool.false_eq_true, ↓reduceIte, ← neg_add, max_comm, abs_eq_max_neg]
    simp_rw [hZ_eq]
    have hmp := measurePreserving_piFinTwo ν
    have hmeas_abs : Measurable fun p : ℝ × ℝ ↦ |clip p.1 + clip p.2| :=
      continuous_abs.measurable.comp
        ((hclip_meas.comp measurable_fst).add (hclip_meas.comp measurable_snd))
    have hcomp : ∫ ω : Fin 2 → ℝ, |clip (ω 0) + clip (ω 1)| ∂μ =
        ∫ p : ℝ × ℝ, |clip p.1 + clip p.2| ∂((ν 0).prod (ν 1)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_abs.aestronglyMeasurable]
      rfl
    rw [hcomp, integral_prod _ (integrable_of_abs_le (μ := (ν 0).prod (ν 1)) hmeas_abs (C := 2)
      fun p ↦ by
        have := abs_add_le (clip p.1) (clip p.2)
        have := hclip_abs p.1; have := hclip_abs p.2; rw [abs_abs]; linarith)]
    simp only [ν, TauCeti.Probability.integral_rademacherMeasure]
    norm_num [clip]

end

end ProbabilityTheory
