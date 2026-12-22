module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Feller's Necessity Theorem and the Feller–Lévy–Lindeberg Equivalence

For a real triangular array `X : (n : ℕ) → ℕ → Ω n → ℝ` with row lengths `k : ℕ → ℕ` on probability
spaces `(Ω n, P n)`, `ProbabilityTheory.IsLindebergArray` suffices for Gaussian weak convergence of
the row sums together with uniform asymptotic negligibility of individual row variances
(`PaperLib.Probability.CentralLimitTheorem.LindebergFeller`). Conversely, **Feller's necessity
theorem** establishes that whenever the row summands are eventually mutually independent and
centered, the row second-moment sums converge to `v : ℝ≥0`, the maximal row second moments
`max_{j < k n} E[X n j ^ 2]` tend to `0`, and the row sums converge in distribution to
`gaussianReal 0 v`, the array necessarily satisfies `ProbabilityTheory.IsLindebergArray`.

Combining both directions yields the complete **Feller–Lévy–Lindeberg equivalence** in Lean with
standard axioms, avoiding complex-logarithm branch cuts via a closed left half-plane quadratic
exponential bound and real cosine moment convergence.

## Main declarations

* `ProbabilityTheory.IsLindebergArray.congr_rowLength_eventually`,
  `ProbabilityTheory.isLindebergArray_congr_eventually`,
  `ProbabilityTheory.iIndepFun_restrict_range_iff_fin`: eventual row-length/almost-everywhere
  congruence for `IsLindebergArray` and row-index equivalence between `Finset.range m` and `Fin m`.
* `ProbabilityTheory.norm_exp_sub_one_sub_le_half_sq_of_re_nonpos`: quadratic remainder
  `‖exp w - 1 - w‖ ≤ ‖w‖ ^ 2 / 2` on the closed left half-plane `w.re ≤ 0`.
* `ProbabilityTheory.charFun_map_sub_one_re`,
  `ProbabilityTheory.norm_charFun_map_sub_one_le_half_sq`,
  `ProbabilityTheory.norm_charFun_map_sub_exp_sub_one_le`,
  `ProbabilityTheory.norm_prod_charFun_map_sub_exp_sum_le`,
  `ProbabilityTheory.norm_charFun_map_sum_sub_exp_sum_le`,
  `ProbabilityTheory.norm_exp_sum_charFun_map_sub_one`: single-summand and row-wise comparison
  between characteristic-function products and exponentials of centered `L²` sums.
* `ProbabilityTheory.tendsto_sum_integral_one_sub_cos_of_tendstoInDistribution_sum`,
  `ProbabilityTheory.mul_sum_setIntegral_abs_gt_le_sum_integral_sq_sub_cos`: real cosine moment
  convergence and Feller's deterministic truncation inequality.
* `ProbabilityTheory.isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_eventually`,
  `ProbabilityTheory.isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum`,
  `ProbabilityTheory.isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_fin`,
  `ProbabilityTheory.isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_gaussianReal`:
  Feller's necessity theorem under eventual or global row-wise independence and centering.
* `ProbabilityTheory.IsLindebergArray.tendstoInDistribution_sum_eventually`,
  `ProbabilityTheory.isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum_eventually`,
  `ProbabilityTheory.isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum`: eventual
  Lindeberg–Feller sufficiency and the full Feller–Lévy–Lindeberg equivalence.
* `ProbabilityTheory.not_isLindebergArray_id_gaussianReal`,
  `ProbabilityTheory.exists_gaussianReal_sum_tendstoInDistribution_not_isLindebergArray`,
  `ProbabilityTheory.exists_rademacher_pi_isLindebergArray_and_tendstoInDistribution_sum`: sharpness
  of uniform variance negligibility on `gaussianReal 0 1` and multi-summand joint non-vacuity on
  product Rademacher spaces.

## References

* Akim Adekpedjou, Aladji Babacar Niang, Chérif Mamadou Moctar Traoré, Gane samb Lo, *Central
  limit theorems for associated possibly moving partial sums and application to the
  non-stationary invariance principle*, arXiv:2108.10906 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private Helpers -/

section Helpers

private lemma nullMeasurableSet_abs_gt' {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z μ) (ε : ℝ) : NullMeasurableSet {ω | ε < |Z ω|} μ :=
  (continuous_abs.measurable.comp_aemeasurable hZ).nullMeasurable measurableSet_Ioi

private lemma fold_max_zero_nonneg' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma le_fold_max_zero' {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma norm_exp_le_one_of_re_nonpos' {w : ℂ} (hw : w.re ≤ 0) : ‖Complex.exp w‖ ≤ 1 := by
  rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hw

private lemma norm_exp_sub_one_le_of_re_nonpos' {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * w) - 1
  have hg : ∀ t : ℝ, HasDerivAt g (Complex.exp ((t : ℂ) * w) * w) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa [g] using ht.cexp.sub_const (1 : ℂ)
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ‖w‖ * s) ‖w‖ t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ‖w‖
  simpa [g] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivWithinAt)
    (by simp [g]) hB
    (fun t ht ↦ by
      rw [norm_mul]
      have hre : ((t : ℂ) * w).re ≤ 0 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw
      exact mul_le_of_le_one_left (norm_nonneg w) (norm_exp_le_one_of_re_nonpos' hre))
    ⟨zero_le_one, le_rfl⟩

private lemma hasDerivAt_exp_mul_I' (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (y * Complex.I))
      (Complex.exp (x * Complex.I) * (1 * Complex.I)) x :=
  (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp

private lemma norm_exp_mul_I_sub_linear_le' (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I)‖ ≤ u ^ 2 / 2 := by
  wlog hu : 0 ≤ u generalizing u
  · have hconj : starRingEnd ℂ (Complex.exp ((-u : ℝ) * Complex.I) - (1 + (-u : ℝ) * Complex.I)) =
        Complex.exp (u * Complex.I) - (1 + u * Complex.I) := by simp [← Complex.exp_conj]
    rw [← hconj, RCLike.norm_conj, ← neg_sq u]; exact this (-u) (by linarith)
  let f : ℝ → ℂ := fun x ↦ Complex.exp (x * Complex.I) - (1 + x * Complex.I)
  let f' : ℝ → ℂ := fun x ↦ (Complex.exp (x * Complex.I) - 1) * Complex.I
  have hf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + y * Complex.I) (0 + 1 * Complex.I) x :=
      (hasDerivAt_const x (1 : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
    exact ((hasDerivAt_exp_mul_I' x).sub hlin).congr_deriv (by dsimp only [f']; ring)
  have hB (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    (by simp [f]) hB
    (fun x hx ↦ by
      simp only [f', norm_mul, Complex.norm_I, mul_one]
      have h1 : ‖Complex.exp (x * Complex.I) - 1‖ ≤ |x| := by
        simpa [mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
      exact h1.trans_eq (abs_of_nonneg hx.1)) ⟨hu, le_rfl⟩

private lemma one_sub_cos_le_sq_div_two' (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hre : 1 - Real.cos θ = ((1 + (θ : ℂ) * Complex.I) - Complex.exp (θ * Complex.I)).re := by
    simp [Complex.exp_ofReal_mul_I_re]
  rw [hre]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_sub_rev]
  exact norm_exp_mul_I_sub_linear_le' θ

private lemma integrable_exp_mul_I_of_aemeasurable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (u : ℝ) :
    Integrable (fun ω ↦ Complex.exp ((u * Y ω : ℝ) * Complex.I)) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private lemma integrable_one_sub_cos_mul_of_aemeasurable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (u : ℝ) :
    Integrable (fun ω ↦ 1 - Real.cos (u * Y ω)) μ :=
  Integrable.mono' (integrable_const (2 : ℝ))
    ((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      |>.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (u * Y ω)])]
      linarith [Real.neg_one_le_cos (u * Y ω)])

end Helpers

/-! ### Eventual Congruence and Row-Index Bridges -/

section EventualCongr

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- If an array `X` satisfies `ProbabilityTheory.IsLindebergArray`, `Y` has `L²` active entries
everywhere, and `X` and `Y` eventually share row lengths and agree almost everywhere on active
entries, then `Y` also satisfies `ProbabilityTheory.IsLindebergArray`. -/
theorem IsLindebergArray.congr_rowLength_eventually {X Y : (n : ℕ) → ℕ → Ω n → ℝ} {k₁ k₂ : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} (hX : IsLindebergArray X k₁ P)
    (hY : ∀ n, ∀ j < k₂ n, MemLp (Y n j) 2 (P n)) (hk : ∀ᶠ n in atTop, k₁ n = k₂ n)
    (hXY : ∀ᶠ n in atTop, ∀ j < k₁ n, X n j =ᵐ[P n] Y n j) : IsLindebergArray Y k₂ P := by
  rw [isLindebergArray_iff]
  refine ⟨hY, fun ε hε ↦ (hX.tendsto_sum_setIntegral hε).congr' ?_⟩
  filter_upwards [hk, hXY] with n hkn hXYn
  rw [← hkn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk₁ : j < k₁ n := Finset.mem_range.mp hj
  have hjk₂ : j < k₂ n := hkn ▸ hjk₁
  rw [← integral_indicator₀ (nullMeasurableSet_abs_gt' (hX.memLp n hjk₁).aemeasurable ε),
    ← integral_indicator₀ (nullMeasurableSet_abs_gt' (hY n j hjk₂).aemeasurable ε)]
  exact integral_congr_ae ((hXYn j hjk₁).mono fun _ hω ↦ by simp [Set.indicator_apply, hω])

/-- Equivalence of `ProbabilityTheory.IsLindebergArray` for two `L²` arrays whose row lengths and
active entries eventually agree almost everywhere. -/
theorem isLindebergArray_congr_rowLength_eventually {X Y : (n : ℕ) → ℕ → Ω n → ℝ} {k₁ k₂ : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} (hX : ∀ n, ∀ j < k₁ n, MemLp (X n j) 2 (P n))
    (hY : ∀ n, ∀ j < k₂ n, MemLp (Y n j) 2 (P n)) (hk : ∀ᶠ n in atTop, k₁ n = k₂ n)
    (hXY : ∀ᶠ n in atTop, ∀ j < k₁ n, X n j =ᵐ[P n] Y n j) :
    IsLindebergArray X k₁ P ↔ IsLindebergArray Y k₂ P :=
  ⟨fun h ↦ h.congr_rowLength_eventually hY hk hXY, fun h ↦
    h.congr_rowLength_eventually hX (hk.mono fun _ hn ↦ hn.symm)
      ((hk.and hXY).mono fun _ ⟨hkn, hXYn⟩ j hj ↦ (hXYn j (hkn.symm ▸ hj)).symm)⟩

/-- Transfer of `ProbabilityTheory.IsLindebergArray` across eventual almost-everywhere agreement on
active entries `j < k n`. -/
theorem IsLindebergArray.congr_eventually {X Y : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} (hX : IsLindebergArray X k P)
    (hY : ∀ n, ∀ j < k n, MemLp (Y n j) 2 (P n))
    (hXY : ∀ᶠ n in atTop, ∀ j < k n, X n j =ᵐ[P n] Y n j) : IsLindebergArray Y k P :=
  hX.congr_rowLength_eventually hY (.of_forall fun _ ↦ rfl) hXY

/-- Two `L²` triangular arrays agreeing almost everywhere on active entries `j < k n` for all
sufficiently large `n` satisfy `ProbabilityTheory.IsLindebergArray` simultaneously. -/
theorem isLindebergArray_congr_eventually {X Y : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} (hX : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hY : ∀ n, ∀ j < k n, MemLp (Y n j) 2 (P n))
    (hXY : ∀ᶠ n in atTop, ∀ j < k n, X n j =ᵐ[P n] Y n j) :
    IsLindebergArray X k P ↔ IsLindebergArray Y k P :=
  isLindebergArray_congr_rowLength_eventually hX hY (.of_forall fun _ ↦ rfl) hXY

/-- Mutual independence of the first `m` variables `(Z j)_{j < m}` indexed by `Finset.range m` is
equivalent to mutual independence indexed by `Fin m`. -/
theorem iIndepFun_restrict_range_iff_fin {Ω₀ E : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {mE : MeasurableSpace E} {μ : Measure Ω₀} {Z : ℕ → Ω₀ → E} {m : ℕ} :
    iIndepFun ((Finset.range m).restrict Z) μ ↔ iIndepFun (fun j : Fin m ↦ Z j) μ := by
  let toFin : Finset.range m → Fin m := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
  let toRange : Fin m → Finset.range m := fun j ↦ ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.precomp (g := toRange) fun a b hab ↦ Fin.ext (congrArg Subtype.val hab)
  · exact h.precomp (g := toFin) fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)

end EventualCongr

/-! ### Left Half-Plane Exponential Bound and Characteristic-Function Exponential Approximation -/

section CharFunExpApprox

/-- **Quadratic complex exponential remainder on the closed left half-plane**: for every `w : ℂ`
with `w.re ≤ 0`, `‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 / 2`. -/
theorem norm_exp_sub_one_sub_le_half_sq_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 / 2 := by
  let h : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * w) - 1 - (s : ℂ) * w
  have hh : ∀ s : ℝ, HasDerivAt h ((Complex.exp ((s : ℂ) * w) - 1) * w) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
    exact ((hlin.cexp.sub_const (1 : ℂ)).sub hlin).congr_deriv (by ring)
  have hB : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ ‖w‖ ^ 2 * t ^ 2 / 2) (‖w‖ ^ 2 * s) s := fun s ↦ by
    convert ((hasDerivAt_pow 2 s).const_mul (‖w‖ ^ 2)).div_const 2 using 1; ring
  simpa [h] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ ↦ (hh s).continuousAt.continuousWithinAt) (fun s _ ↦ (hh s).hasDerivWithinAt)
    (by simp [h]) hB
    (fun s hs ↦ by
      rw [norm_mul]
      have hre : ((s : ℂ) * w).re ≤ 0 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1 hw
      have h1 : ‖Complex.exp ((s : ℂ) * w) - 1‖ ≤ s * ‖w‖ :=
        (norm_exp_sub_one_le_of_re_nonpos' hre).trans_eq
          (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1])
      calc ‖Complex.exp ((s : ℂ) * w) - 1‖ * ‖w‖
          ≤ (s * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
        _ = ‖w‖ ^ 2 * s := by ring)
    ⟨zero_le_one, le_rfl⟩

/-- For an a.e. measurable real random variable `Y` on a probability space `(Ω₀, μ)`, the real part
of `charFun (μ.map Y) u - 1` equals `- ∫ ω, (1 - Real.cos (u * Y ω)) ∂μ`. -/
theorem charFun_map_sub_one_re {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (u : ℝ) :
    (charFun (μ.map Y) u - 1).re = - ∫ ω, (1 - Real.cos (u * Y ω)) ∂μ := by
  have hchar : charFun (μ.map Y) u = ∫ ω, Complex.exp ((u * Y ω : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hY (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hint : Integrable (fun ω ↦ Complex.exp ((u * Y ω : ℝ) * Complex.I)) μ :=
    integrable_exp_mul_I_of_aemeasurable hY u
  have hre : (∫ ω, Complex.exp ((u * Y ω : ℝ) * Complex.I) ∂μ).re =
      ∫ ω, Real.cos (u * Y ω) ∂μ := by
    have h1 := (integral_re hint).symm
    simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h1
    exact h1
  have hcos : Integrable (fun ω ↦ Real.cos (u * Y ω)) μ := by
    have h1 := hint.re
    simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using h1
  rw [hchar, Complex.sub_re, hre, Complex.one_re, ← integral_neg]
  have h1_int : (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ := by simp
  conv_lhs => rw [h1_int, ← integral_sub hcos (integrable_const (1 : ℝ))]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- For an a.e. measurable real random variable `Y` on a probability space `(Ω₀, μ)`,
`(charFun (μ.map Y) u - 1).re ≤ 0`. -/
theorem charFun_map_sub_one_re_nonpos {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (u : ℝ) :
    (charFun (μ.map Y) u - 1).re ≤ 0 := by
  rw [charFun_map_sub_one_re hY u, neg_nonpos]
  exact integral_nonneg fun ω ↦ sub_nonneg.mpr (Real.cos_le_one (u * Y ω))

/-- For an a.e. measurable real random variable `Y` on a probability space `(Ω₀, μ)`,
`‖Complex.exp (charFun (μ.map Y) u - 1)‖ ≤ 1`. -/
theorem norm_exp_charFun_map_sub_one_le_one {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (u : ℝ) :
    ‖Complex.exp (charFun (μ.map Y) u - 1)‖ ≤ 1 :=
  norm_exp_le_one_of_re_nonpos' (charFun_map_sub_one_re_nonpos hY u)

/-- For a centered random variable `Y ∈ L²(μ)` on a probability space `(Ω₀, μ)`,
`‖charFun (μ.map Y) u - 1‖ ≤ u ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂μ`. -/
theorem norm_charFun_map_sub_one_le_half_sq {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Y : Ω₀ → ℝ} (hY : MemLp Y 2 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (u : ℝ) :
    ‖charFun (μ.map Y) u - 1‖ ≤ u ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂μ := by
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hchar : charFun (μ.map Y) u = ∫ ω, Complex.exp ((u * Y ω : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hint_exp : Integrable (fun ω ↦ Complex.exp ((u * Y ω : ℝ) * Complex.I)) μ :=
    integrable_exp_mul_I_of_aemeasurable hY.aemeasurable u
  have hlin : Integrable (fun ω ↦ ((u * Y ω : ℝ) : ℂ) * Complex.I) μ :=
    (Complex.ofRealCLM.integrable_comp (hY1.const_mul u)).mul_const Complex.I
  have h1lin : Integrable (fun ω ↦ (1 : ℂ) + (u * Y ω : ℝ) * Complex.I) μ :=
    (integrable_const (1 : ℂ)).add hlin
  have hint_lin_eq : ∫ ω, ((1 : ℂ) + (u * Y ω : ℝ) * Complex.I) ∂μ = 1 := by
    rw [integral_add (integrable_const (1 : ℂ)) hlin]
    have h0 : ∫ ω, ((u * Y ω : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
      have hpull : (fun ω ↦ ((u * Y ω : ℝ) : ℂ) * Complex.I) =
          fun ω ↦ (Y ω : ℂ) * (u * Complex.I) := by ext ω; push_cast; ring
      rw [hpull, integral_mul_const, integral_complex_ofReal, hmean, Complex.ofReal_zero, zero_mul]
    rw [h0]; simp
  rw [hchar, ← hint_lin_eq, ← integral_sub hint_exp h1lin]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hint_exp.sub h1lin).norm (hY2.const_mul (u ^ 2 / 2)) fun ω ↦ ?_).trans_eq
    (integral_const_mul _ _)
  exact (norm_exp_mul_I_sub_linear_le' (u * Y ω)).trans_eq (by ring)

/-- For a centered random variable `Y ∈ L²(μ)` on a probability space `(Ω₀, μ)`,
`‖charFun (μ.map Y) u - Complex.exp (charFun (μ.map Y) u - 1)‖ ≤ u ^ 4 / 8 * (∫ ω, Y ω ^ 2 ∂μ) ^ 2`.
-/
theorem norm_charFun_map_sub_exp_sub_one_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Y : Ω₀ → ℝ} (hY : MemLp Y 2 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (u : ℝ) :
    ‖charFun (μ.map Y) u - Complex.exp (charFun (μ.map Y) u - 1)‖ ≤
      u ^ 4 / 8 * (∫ ω, Y ω ^ 2 ∂μ) ^ 2 := by
  let w : ℂ := charFun (μ.map Y) u - 1
  have hrew : charFun (μ.map Y) u - Complex.exp w = -(Complex.exp w - 1 - w) := by
    dsimp only [w]; ring
  rw [hrew, norm_neg]
  have hquad : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 / 2 :=
    norm_exp_sub_one_sub_le_half_sq_of_re_nonpos (charFun_map_sub_one_re_nonpos hY.aemeasurable u)
  have hw : ‖w‖ ≤ u ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂μ := norm_charFun_map_sub_one_le_half_sq hY hmean u
  have hsq : ‖w‖ ^ 2 ≤ (u ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂μ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg w) hw 2
  linarith

/-- **Product-to-exponential approximation for centered `L²` characteristic functions**: for any
centered `L²(μ)` variables `Z 0, …, Z (m - 1)` on a probability space `(Ω₀, μ)` and `u : ℝ`, the
distance between `∏ j ∈ Finset.range m, charFun (μ.map (Z j)) u` and
`Complex.exp (∑ j ∈ Finset.range m, (charFun (μ.map (Z j)) u - 1))` is bounded by
`u ^ 4 / 8 * (max_{j < m} ∫ Z j ^ 2) * (∑_{j < m} ∫ Z j ^ 2)`. -/
theorem norm_prod_charFun_map_sub_exp_sum_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : ℕ → Ω₀ → ℝ} {m : ℕ}
    (hmem : ∀ j < m, MemLp (Z j) 2 μ) (hmean : ∀ j < m, ∫ ω, Z j ω ∂μ = 0) (u : ℝ) :
    ‖(∏ j ∈ Finset.range m, charFun (μ.map (Z j)) u) -
        Complex.exp (∑ j ∈ Finset.range m, (charFun (μ.map (Z j)) u - 1))‖ ≤
      u ^ 4 / 8 * ((Finset.range m).fold max (0 : ℝ) fun j ↦ ∫ ω, Z j ω ^ 2 ∂μ) *
        ∑ j ∈ Finset.range m, ∫ ω, Z j ω ^ 2 ∂μ := by
  rw [Complex.exp_sum]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.range m)
    (fun _ _ ↦ norm_charFun_le_one u)
    (fun j hj ↦ norm_exp_charFun_map_sub_one_le_one
      (hmem j (Finset.mem_range.mp hj)).aemeasurable u)).trans ?_
  calc ∑ j ∈ Finset.range m,
          ‖charFun (μ.map (Z j)) u - Complex.exp (charFun (μ.map (Z j)) u - 1)‖
      ≤ ∑ j ∈ Finset.range m, u ^ 4 / 8 * (∫ ω, Z j ω ^ 2 ∂μ) ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ norm_charFun_map_sub_exp_sub_one_le
          (hmem j (Finset.mem_range.mp hj)) (hmean j (Finset.mem_range.mp hj)) u
    _ = u ^ 4 / 8 * ∑ j ∈ Finset.range m, (∫ ω, Z j ω ^ 2 ∂μ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ u ^ 4 / 8 * (((Finset.range m).fold max (0 : ℝ) fun i ↦ ∫ ω, Z i ω ^ 2 ∂μ) *
          ∑ j ∈ Finset.range m, ∫ ω, Z j ω ^ 2 ∂μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (le_fold_max_zero' (f := fun i ↦ ∫ ω, Z i ω ^ 2 ∂μ) hj)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = u ^ 4 / 8 * ((Finset.range m).fold max (0 : ℝ) fun j ↦ ∫ ω, Z j ω ^ 2 ∂μ) *
          ∑ j ∈ Finset.range m, ∫ ω, Z j ω ^ 2 ∂μ := (mul_assoc _ _ _).symm

/-- **Row-sum characteristic-function exponential approximation**: for mutually independent
centered `L²(μ)` variables `Z 0, …, Z (m - 1)` on `(Ω₀, μ)`, the characteristic function of
`∑ j ∈ Finset.range m, Z j ω` differs from
`Complex.exp (∑ j ∈ Finset.range m, (charFun (μ.map (Z j)) u - 1))` by at most
`u ^ 4 / 8 * (max_{j < m} ∫ Z j ^ 2) * (∑_{j < m} ∫ Z j ^ 2)`. -/
theorem norm_charFun_map_sum_sub_exp_sum_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : ℕ → Ω₀ → ℝ} {m : ℕ}
    (hindep : iIndepFun ((Finset.range m).restrict Z) μ)
    (hmem : ∀ j < m, MemLp (Z j) 2 μ) (hmean : ∀ j < m, ∫ ω, Z j ω ∂μ = 0) (u : ℝ) :
    ‖charFun (μ.map (fun ω ↦ ∑ j ∈ Finset.range m, Z j ω)) u -
        Complex.exp (∑ j ∈ Finset.range m, (charFun (μ.map (Z j)) u - 1))‖ ≤
      u ^ 4 / 8 * ((Finset.range m).fold max (0 : ℝ) fun j ↦ ∫ ω, Z j ω ^ 2 ∂μ) *
        ∑ j ∈ Finset.range m, ∫ ω, Z j ω ^ 2 ∂μ := by
  have hprod : charFun (μ.map (fun ω ↦ ∑ j ∈ Finset.range m, Z j ω)) u =
      ∏ j ∈ Finset.range m, charFun (μ.map (Z j)) u := by
    simpa [Finset.prod_apply] using congr_fun (hindep.charFun_map_fun_finsetSum_eq_prod
      fun j hj ↦ (hmem j (Finset.mem_range.mp hj)).aemeasurable) u
  rw [hprod]
  exact norm_prod_charFun_map_sub_exp_sum_le hmem hmean u

/-- Modulus identity `‖Complex.exp (∑ j ∈ Finset.range m, (charFun (μ.map (Z j)) u - 1))‖ =
Real.exp (- ∑ j ∈ Finset.range m, ∫ ω, (1 - Real.cos (u * Z j ω)) ∂μ)`. -/
theorem norm_exp_sum_charFun_map_sub_one {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω₀ → ℝ} {m : ℕ}
    (hZ : ∀ j < m, AEMeasurable (Z j) μ) (u : ℝ) :
    ‖Complex.exp (∑ j ∈ Finset.range m, (charFun (μ.map (Z j)) u - 1))‖ =
      Real.exp (- ∑ j ∈ Finset.range m, ∫ ω, (1 - Real.cos (u * Z j ω)) ∂μ) := by
  rw [Complex.norm_exp, Complex.re_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ charFun_map_sub_one_re (hZ j (Finset.mem_range.mp hj)) u

end CharFunExpApprox

/-! ### Real Cosine Moment Convergence and Feller's Necessity Theorem -/

section FellerNecessity

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Real cosine moment convergence**: if a triangular array `X` is eventually row-wise
independent, centered, and in `L²`, its maximal row second moments tend to `0`, its row
second-moment sums are eventually bounded above, and its row sums converge in distribution to
`gaussianReal 0 v`, then for every `u : ℝ`,
`∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (u * X n j ω)) ∂P n → v * u ^ 2 / 2`. -/
theorem tendsto_sum_integral_one_sub_cos_of_tendstoInDistribution_sum
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ᶠ n in atTop, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ᶠ n in atTop, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 0))
    (hbdd : ∃ B : ℝ, ∀ᶠ n in atTop, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n ≤ B)
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hdist : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P')
    (u : ℝ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (u * X n j ω)) ∂P n)
      atTop (𝓝 ((v : ℝ) * u ^ 2 / 2)) := by
  obtain ⟨B, hB⟩ := hbdd
  let M : ℕ → ℝ := fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n
  let V : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n
  have hchar_tendsto : Tendsto
      (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) u)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * u ^ 2 / 2))) := by
    have ht := hdist.tendsto_charFun u
    rw [hZ.map_eq, charFun_gaussianReal] at ht
    simpa [neg_div] using ht
  have hdiff_zero : Tendsto (fun n ↦
      Complex.exp (∑ j ∈ Finset.range (k n), (charFun ((P n).map (X n j)) u - 1)) -
        charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) u)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun n ↦ u ^ 4 / 8 * M n * max B 0) atTop (𝓝 0) := by
      simpa using (hmax.const_mul (u ^ 4 / 8)).mul_const (max B 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hmem, hindep, hmean, hB] with n hmemn hindepn hmeann hBn
    rw [norm_sub_rev]
    refine (norm_charFun_map_sum_sub_exp_sum_le hindepn hmemn hmeann u).trans ?_
    exact mul_le_mul_of_nonneg_left (hBn.trans (le_max_left B 0))
      (mul_nonneg (by positivity) (fold_max_zero_nonneg' _ _))
  have hexp_tendsto : Tendsto
      (fun n ↦ Complex.exp (∑ j ∈ Finset.range (k n), (charFun ((P n).map (X n j)) u - 1)))
      atTop (𝓝 (Complex.exp (-(v : ℝ) * u ^ 2 / 2))) := by
    simpa using hdiff_zero.add hchar_tendsto
  have hnorm_tendsto : Tendsto
      (fun n ↦ ‖Complex.exp (∑ j ∈ Finset.range (k n), (charFun ((P n).map (X n j)) u - 1))‖)
      atTop (𝓝 (Real.exp (-((v : ℝ) * u ^ 2 / 2)))) := by
    have hn := hexp_tendsto.norm
    have hlim : ‖Complex.exp (-(v : ℝ) * u ^ 2 / 2)‖ = Real.exp (-((v : ℝ) * u ^ 2 / 2)) := by
      rw [Complex.norm_exp]
      congr 1
      have hcast : (-(v : ℝ) * u ^ 2 / 2 : ℂ) = (((-((v : ℝ) * u ^ 2 / 2)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rwa [hlim] at hn
  have hrexp_tendsto : Tendsto
      (fun n ↦ Real.exp (- ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (u * X n j ω)) ∂P n))
      atTop (𝓝 (Real.exp (-((v : ℝ) * u ^ 2 / 2)))) := by
    refine hnorm_tendsto.congr' ?_
    filter_upwards [hmem] with n hmemn
    exact norm_exp_sum_charFun_map_sub_one (fun j hj ↦ (hmemn j hj).aemeasurable) u
  have hlog := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hrexp_tendsto
  have hneg : Tendsto
      (fun n ↦ - ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (u * X n j ω)) ∂P n)
      atTop (𝓝 (-((v : ℝ) * u ^ 2 / 2))) := by
    simpa [Function.comp_def, Real.log_exp] using hlog
  simpa using hneg.neg

/-- **Feller's deterministic truncation inequality**: for any `L²(μ)` variables `Z 0, …, Z (m - 1)`
on a probability space `(Ω₀, μ)`, any `ε > 0`, and any `u : ℝ`,
`(u ^ 2 / 2 - 2 / ε ^ 2) * ∑_{j < m} ∫_{ε < |Z j|} Z j ^ 2 ≤
u ^ 2 / 2 * ∑_{j < m} ∫ Z j ^ 2 - ∑_{j < m} ∫ (1 - cos (u * Z j))`. -/
theorem mul_sum_setIntegral_abs_gt_le_sum_integral_sq_sub_cos {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : ℕ → Ω₀ → ℝ} {m : ℕ}
    (hmem : ∀ j < m, MemLp (Z j) 2 μ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (u ^ 2 / 2 - 2 / ε ^ 2) * (∑ j ∈ Finset.range m, ∫ ω in {ω | ε < |Z j ω|}, Z j ω ^ 2 ∂μ) ≤
      u ^ 2 / 2 * (∑ j ∈ Finset.range m, ∫ ω, Z j ω ^ 2 ∂μ) -
        ∑ j ∈ Finset.range m, ∫ ω, (1 - Real.cos (u * Z j ω)) ∂μ := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have hZ2 : Integrable (fun ω ↦ Z j ω ^ 2) μ := (hmem j hjm).integrable_sq
  have hcos : Integrable (fun ω ↦ 1 - Real.cos (u * Z j ω)) μ :=
    integrable_one_sub_cos_mul_of_aemeasurable (hmem j hjm).aemeasurable u
  have hs : NullMeasurableSet {ω | ε < |Z j ω|} μ :=
    nullMeasurableSet_abs_gt' (hmem j hjm).aemeasurable ε
  have hsplit_sq : ∫ ω, Z j ω ^ 2 ∂μ =
      (∫ ω in {ω | ε < |Z j ω|}, Z j ω ^ 2 ∂μ) + (∫ ω in {ω | ε < |Z j ω|}ᶜ, Z j ω ^ 2 ∂μ) :=
    (integral_add_compl₀ hs hZ2).symm
  have hsplit_cos : ∫ ω, (1 - Real.cos (u * Z j ω)) ∂μ =
      (∫ ω in {ω | ε < |Z j ω|}, (1 - Real.cos (u * Z j ω)) ∂μ) +
        (∫ ω in {ω | ε < |Z j ω|}ᶜ, (1 - Real.cos (u * Z j ω)) ∂μ) :=
    (integral_add_compl₀ hs hcos).symm
  have htail : ∫ ω in {ω | ε < |Z j ω|}, (1 - Real.cos (u * Z j ω)) ∂μ ≤
      2 / ε ^ 2 * ∫ ω in {ω | ε < |Z j ω|}, Z j ω ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hcos.integrableOn (hZ2.const_mul (2 / ε ^ 2)).integrableOn ?_
    filter_upwards [ae_restrict_mem₀ hs] with ω (hω : ε < |Z j ω|)
    have hsq_gt : ε ^ 2 ≤ Z j ω ^ 2 := by
      rw [← sq_abs (Z j ω)]; exact pow_le_pow_left₀ hε.le hω.le 2
    have h1 : 1 ≤ Z j ω ^ 2 / ε ^ 2 := (one_le_div (pow_pos hε 2)).mpr hsq_gt
    have h2 : 1 - Real.cos (u * Z j ω) ≤ 2 := by linarith [Real.neg_one_le_cos (u * Z j ω)]
    calc 1 - Real.cos (u * Z j ω) ≤ 2 := h2
      _ ≤ 2 * (Z j ω ^ 2 / ε ^ 2) := by linarith
      _ = 2 / ε ^ 2 * Z j ω ^ 2 := by ring
  have hbulk : ∫ ω in {ω | ε < |Z j ω|}ᶜ, (1 - Real.cos (u * Z j ω)) ∂μ ≤
      u ^ 2 / 2 * ∫ ω in {ω | ε < |Z j ω|}ᶜ, Z j ω ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hcos.integrableOn (hZ2.const_mul (u ^ 2 / 2)).integrableOn
      (.of_forall fun ω ↦ ?_)
    exact (one_sub_cos_le_sq_div_two' (u * Z j ω)).trans_eq (by ring)
  rw [hsplit_sq, hsplit_cos]
  linarith

/-- **Feller's necessity theorem (`∀ᶠ n in atTop` row-independence and centering)**: if every
active entry of a real triangular array `X` belongs to `L²(P n)`, eventually each row is mutually
independent (`Finset.range (k n)` form) and centered, the row second-moment sums converge to
`v : ℝ≥0`, the maximal row second moments tend to `0`, and the row sums converge in distribution to
a random variable `Z` with law `gaussianReal 0 v`, then `X` satisfies
`ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_eventually
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ᶠ n in atTop, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hdist : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P') :
    IsLindebergArray X k P := by
  rw [isLindebergArray_iff]
  refine ⟨hmem, fun ε hε ↦ ?_⟩
  let u : ℝ := 4 / ε
  have hu_coeff : u ^ 2 / 2 - 2 / ε ^ 2 = 6 / ε ^ 2 := by dsimp only [u]; ring
  have hbdd : ∃ B : ℝ, ∀ᶠ n in atTop, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n ≤ B :=
    ⟨(v : ℝ) + 1, ((tendsto_order.mp hvar).2 ((v : ℝ) + 1) (by linarith)).mono fun _ hn ↦ hn.le⟩
  have hcos := tendsto_sum_integral_one_sub_cos_of_tendstoInDistribution_sum
    (.of_forall hmem) hindep hmean hmax hbdd hZ hdist u
  have hrhs : Tendsto (fun n ↦
      (ε ^ 2 / 6) * (u ^ 2 / 2 * (∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) -
        ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (u * X n j ω)) ∂P n))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦
        u ^ 2 / 2 * (∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) -
          ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (u * X n j ω)) ∂P n)
        atTop (𝓝 (u ^ 2 / 2 * (v : ℝ) - (v : ℝ) * u ^ 2 / 2)) :=
      (hvar.const_mul (u ^ 2 / 2)).sub hcos
    rw [show u ^ 2 / 2 * (v : ℝ) - (v : ℝ) * u ^ 2 / 2 = 0 by ring] at hsub
    simpa using hsub.const_mul (ε ^ 2 / 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have htrunc := mul_sum_setIntegral_abs_gt_le_sum_integral_sq_sub_cos (hmem n) hε u
  rw [hu_coeff] at htrunc
  have hpos : 0 < ε ^ 2 / 6 := by positivity
  have hmul := mul_le_mul_of_nonneg_left htrunc hpos.le
  have hcancel : (ε ^ 2 / 6) * (6 / ε ^ 2) = 1 := by field_simp [hε.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- **Feller's necessity theorem (`Fin (k n)` eventual independence)**: variant accepting eventual
row-wise independence in `Fin (k n)` form. -/
theorem isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_fin
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ᶠ n in atTop, iIndepFun (fun j : Fin (k n) ↦ X n j) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hdist : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P') :
    IsLindebergArray X k P :=
  isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_eventually hmem
    (hindep.mono fun _ hn ↦ iIndepFun_restrict_range_iff_fin.mpr hn) hmean hvar hmax hZ hdist

/-- **Feller's necessity theorem**: if a row-wise mutually independent centered `L²` triangular
array has row second-moment sums converging to `v : ℝ≥0`, maximal row second moments converging to
`0`, and row sums converging in distribution to `gaussianReal 0 v`, then it satisfies
`ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hdist : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P') :
    IsLindebergArray X k P :=
  isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_eventually hmem
    (.of_forall hindep) (.of_forall hmean) hvar hmax hZ hdist

/-- Specialization of Feller's necessity theorem when the distributional limit is expressed
directly against `id` under `gaussianReal 0 v` with eventual `Fin (k n)` independence and
centering. -/
theorem isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_gaussianReal
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ᶠ n in atTop, iIndepFun (fun j : Fin (k n) ↦ X n j) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 0))
    (hdist : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
      atTop id P (gaussianReal 0 v)) :
    IsLindebergArray X k P :=
  isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_fin hmem hindep
    hmean hvar hmax ⟨aemeasurable_id, Measure.map_id⟩ hdist

end FellerNecessity

/-! ### The Full Feller–Lévy–Lindeberg Equivalence -/

section FellerLevyLindebergEquivalence

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Lindeberg–Feller sufficiency under eventual row-independence and centering**: if `X`
satisfies `ProbabilityTheory.IsLindebergArray`, eventually each row is mutually independent and
centered, and the row second-moment sums converge to `v : ℝ≥0`, then the row sums converge in
distribution to any random variable `Z` with law `gaussianReal 0 v`. -/
theorem IsLindebergArray.tendstoInDistribution_sum_eventually {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hX : IsLindebergArray X k P)
    (hindep : ∀ᶠ n in atTop, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hindep.and hmean)
  let k' : ℕ → ℕ := fun n ↦ if N ≤ n then k n else 0
  have hk' : ∀ᶠ n in atTop, k n = k' n :=
    (eventually_ge_atTop N).mono fun n hn ↦ (ite_eq_left hn).symm
  have hX' : IsLindebergArray X k' P := by
    refine hX.congr_rowLength_eventually (fun n j hj ↦ ?_) hk'
      (.of_forall fun _ _ _ ↦ EventuallyEq.rfl)
    by_cases hn : N ≤ n
    · have hk_eq : k' n = k n := ite_eq_left hn
      rw [hk_eq] at hj
      exact hX.memLp n hj
    · have hk_eq : k' n = 0 := ite_eq_right hn
      rw [hk_eq] at hj
      exact (Nat.not_lt_zero _ hj).elim
  have hindep' : ∀ n, iIndepFun ((Finset.range (k' n)).restrict (X n)) (P n) := fun n ↦ by
    by_cases hn : N ≤ n
    · have hk_eq : k' n = k n := ite_eq_left hn
      rw [hk_eq]
      exact (hN n hn).1
    · have hk_eq : k' n = 0 := ite_eq_right hn
      rw [hk_eq]
      have : Subsingleton (Finset.range 0) :=
        ⟨fun a _ ↦ (Nat.not_lt_zero _ (Finset.mem_range.mp a.property)).elim⟩
      exact iIndepFun.of_subsingleton
  have hmean' : ∀ n, ∀ j < k' n, ∫ ω, X n j ω ∂P n = 0 := fun n j hj ↦ by
    by_cases hn : N ≤ n
    · have hk_eq : k' n = k n := ite_eq_left hn
      rw [hk_eq] at hj
      exact (hN n hn).2 j hj
    · have hk_eq : k' n = 0 := ite_eq_right hn
      rw [hk_eq] at hj
      exact (Nat.not_lt_zero _ hj).elim
  have hvar' :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k' n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)) :=
    hvar.congr' (hk'.mono fun n hn ↦ by rw [hn])
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hX.memLp n (Finset.mem_range.mp hj)).aemeasurable) hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact (hX'.tendsto_charFun_sum hindep' hmean' hvar' t).congr'
    (hk'.mono fun n hn ↦ by rw [← hn])

/-- **Feller–Lévy–Lindeberg equivalence (`∀ᶠ n in atTop` row-independence and centering)**: for an
`L²` triangular array that is eventually row-wise mutually independent and centered with row
second-moment sums converging to `v : ℝ≥0`, `ProbabilityTheory.IsLindebergArray` holds if and only
if the maximal row second moments converge to `0` and the row sums converge in distribution to
`gaussianReal 0 v`. -/
theorem isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum_eventually
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ᶠ n in atTop, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    IsLindebergArray X k P ↔
      Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
        atTop (𝓝 0) ∧
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P' :=
  ⟨fun hL ↦ ⟨hL.tendsto_fold_max_integral_sq,
      hL.tendstoInDistribution_sum_eventually hindep hmean hvar hZ⟩,
    fun ⟨hmax, hdist⟩ ↦ isLindebergArray_of_tendsto_max_sq_and_tendstoInDistribution_sum_eventually
      hmem hindep hmean hvar hmax hZ hdist⟩

/-- **The Feller–Lévy–Lindeberg equivalence**: for a row-wise mutually independent centered `L²`
triangular array whose row second-moment sums converge to `v : ℝ≥0`,
`ProbabilityTheory.IsLindebergArray` holds if and only if the maximal row second moments converge
to `0` and the row sums converge in distribution to `gaussianReal 0 v`. -/
theorem isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    IsLindebergArray X k P ↔
      Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
        atTop (𝓝 0) ∧
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P' :=
  isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum_eventually hmem
    (.of_forall hindep) (.of_forall hmean) hvar hZ

end FellerLevyLindebergEquivalence

/-! ### Sharpness of Uniform Variance Negligigibility and Joint Non-Vacuity -/

section SharpnessAndNonVacuity

private lemma integral_sq_id_gaussianReal_zero_one : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa using h

/-- The single-summand standard Gaussian array (`k n = 1`, `X n j x = x` under `gaussianReal 0 1`)
fails `ProbabilityTheory.IsLindebergArray`. -/
theorem not_isLindebergArray_id_gaussianReal :
    ¬ IsLindebergArray (fun (_ : ℕ) (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ 1)
        (fun _ ↦ gaussianReal 0 1) := by
  intro hL
  have htend := hL.tendsto_fold_max_integral_sq
  have heq : (fun _ : ℕ ↦ (Finset.range 1).fold max (0 : ℝ)
        fun _ ↦ ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext _
    rw [Finset.range_one, Finset.fold_singleton, integral_sq_id_gaussianReal_zero_one]
    exact max_eq_left zero_le_one
  rw [heq] at htend
  exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)

/-- **Sharpness of uniform variance negligibility in Feller's necessity theorem**: the
single-summand standard Gaussian array (`k n = 1`, `X n 0 = id` under `gaussianReal 0 1`) satisfies
`L²` integrability, row-wise mutual independence, centering, unit row second-moment sum, and
distributional convergence of row sums to `gaussianReal 0 1`, yet fails
`ProbabilityTheory.IsLindebergArray` because `max_{j < k n} E[X n j ^ 2] = 1 ↛ 0`. -/
theorem exists_gaussianReal_sum_tendstoInDistribution_not_isLindebergArray :
    let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let k : ℕ → ℕ := fun _ ↦ 1
    let X : ℕ → ℕ → ℝ → ℝ := fun _ _ x ↦ x
    (∀ n, ∀ j < k n, MemLp (X n j) 2 (P n)) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
      (∀ n, ∀ j < k n, ∫ x, X n j x ∂P n = 0) ∧
      (∀ n, ∑ j ∈ Finset.range (k n), ∫ x, X n j x ^ 2 ∂P n = 1) ∧
      TendstoInDistribution (fun n x ↦ ∑ j ∈ Finset.range (k n), X n j x)
        atTop id P (gaussianReal 0 1) ∧
      ¬ Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ x, X n j x ^ 2 ∂P n)
          atTop (𝓝 0) ∧
      ¬ IsLindebergArray X k P := by
  dsimp only
  refine ⟨fun _ _ _ ↦ memLp_id_gaussianReal 2, fun _ ↦ ?_, fun _ _ _ ↦ integral_id_gaussianReal,
    fun _ ↦ by rw [Finset.sum_range_one, integral_sq_id_gaussianReal_zero_one],
    (tendstoInDistribution_const aemeasurable_id).congr
      (fun _ ↦ .of_forall fun x ↦ (Finset.sum_range_one _).symm) EventuallyEq.rfl,
    ?_, not_isLindebergArray_id_gaussianReal⟩
  · have : Subsingleton (Finset.range 1) :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha := Finset.mem_range.mp a.property
        have hb := Finset.mem_range.mp b.property
        omega)⟩
    exact iIndepFun.of_subsingleton
  · intro htend
    have heq : (fun _ : ℕ ↦ (Finset.range 1).fold max (0 : ℝ)
          fun _ ↦ ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext _
      rw [Finset.range_one, Finset.fold_singleton, integral_sq_id_gaussianReal_zero_one]
      exact max_eq_left zero_le_one
    rw [heq] at htend
    exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)

/-- **Joint intended-domain non-vacuity on product Rademacher spaces**: the standardized
multi-summand Rademacher array `X n j ω = (√(n + 1))⁻¹ * ω j` on
`Ω n = Fin (n + 1) → ℝ` with `P n = Measure.pi (fun _ ↦ rademacherMeasure)` and `k n = n + 1`
simultaneously satisfies all standing hypotheses and both equivalent sides of the
Feller–Lévy–Lindeberg equivalence at `v = 1`. -/
theorem exists_rademacher_pi_isLindebergArray_and_tendstoInDistribution_sum :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : (n : ℕ) → Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (k : ℕ → ℕ) (X : (n : ℕ) → ℕ → Ω n → ℝ),
      (∀ n, n < k n) ∧
      (∀ n, ∀ j < k n, MemLp (X n j) 2 (P n)) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
      (∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0) ∧
      (∀ n, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n = 1) ∧
      IsLindebergArray X k P ∧
      Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
        atTop (𝓝 0) ∧
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
        atTop id P (gaussianReal 0 1) := by
  let μR : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let Ω : ℕ → Type := fun n ↦ Fin (n + 1) → ℝ
  let P : (n : ℕ) → Measure (Ω n) := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μR
  let k : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if hj : j < n + 1 then (√((n : ℝ) + 1))⁻¹ * ω ⟨j, hj⟩ else 0
  have hlaw : ∀ n (i : Fin (n + 1)), HasLaw (fun ω : Ω n ↦ ω i) μR (P n) := fun n i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ μR) i).hasLaw
  have hmem_coord : ∀ n (i : Fin (n + 1)), MemLp (fun ω : Ω n ↦ ω i) 2 (P n) := fun n i ↦ by
    have hμR : MemLp (id : ℝ → ℝ) 2 μR :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
        (TauCeti.Probability.integrable_rademacherMeasure _)
    exact hμR.comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ μR) i)
  have hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n) := fun n j hj ↦ by
    have heq : X n j = fun ω : Ω n ↦ (√((n : ℝ) + 1))⁻¹ * ω ⟨j, hj⟩ :=
      funext fun ω ↦ dite_eq_left hj
    rw [heq]
    exact (hmem_coord n ⟨j, hj⟩).const_mul _
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := fun n ↦ by
    rw [iIndepFun_restrict_range_iff_fin]
    have hpi : iIndepFun (fun (i : Fin (n + 1)) (ω : Ω n) ↦ ω i) (P n) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    refine (hpi.comp (fun _ (x : ℝ) ↦ (√((n : ℝ) + 1))⁻¹ * x) fun _ ↦ by fun_prop).congr
      fun i ↦ .of_forall fun ω ↦ ?_
    change (√((n : ℝ) + 1))⁻¹ * ω i =
      if hj : (i : ℕ) < n + 1 then (√((n : ℝ) + 1))⁻¹ * ω ⟨i, hj⟩ else 0
    rw [dite_eq_left i.isLt]
  have hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0 := fun n j hj ↦ by
    have heq : X n j = fun ω : Ω n ↦ (√((n : ℝ) + 1))⁻¹ * ω ⟨j, hj⟩ :=
      funext fun ω ↦ dite_eq_left hj
    rw [heq, integral_const_mul]
    have hid : ∫ ω : Ω n, ω ⟨j, hj⟩ ∂P n = ∫ x : ℝ, x ∂μR := by
      rw [← (hlaw n ⟨j, hj⟩).map_eq,
        integral_map (hlaw n ⟨j, hj⟩).aemeasurable measurable_id'.aestronglyMeasurable]
    rw [hid, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  have hvar_eq : ∀ n, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n = 1 := fun n ↦ by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hterm : ∀ j ∈ Finset.range (n + 1), ∫ ω, X n j ω ^ 2 ∂P n = ((n : ℝ) + 1)⁻¹ :=
      fun j hj ↦ by
        have hjn : j < n + 1 := Finset.mem_range.mp hj
        have heq : (fun ω : Ω n ↦ X n j ω ^ 2) =
            fun ω : Ω n ↦ ((n : ℝ) + 1)⁻¹ * (ω ⟨j, hjn⟩) ^ 2 := funext fun ω ↦ by
          change (if h : j < n + 1 then (√((n : ℝ) + 1))⁻¹ * ω ⟨j, h⟩ else 0) ^ 2 = _
          rw [dite_eq_left hjn, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
        rw [heq, integral_const_mul]
        have hid2 : ∫ ω : Ω n, (ω ⟨j, hjn⟩) ^ 2 ∂P n = ∫ x : ℝ, x ^ 2 ∂μR := by
          rw [← (hlaw n ⟨j, hjn⟩).map_eq, integral_map (hlaw n ⟨j, hjn⟩).aemeasurable
            (continuous_pow 2).aestronglyMeasurable]
        rw [hid2, TauCeti.Probability.integral_pow_rademacherMeasure 2]
        norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hpos.ne']
  have hlind : IsLindebergArray X k P := by
    rw [isLindebergArray_iff]
    refine ⟨hmem, fun ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop ⌊ε⁻¹ ^ 2⌋₊] with n hn
    have hgt : ε⁻¹ ^ 2 < (n : ℝ) + 1 := (Nat.lt_floor_add_one _).trans_le <| by
      have : (⌊ε⁻¹ ^ 2⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
      linarith
    have hscale_le : (√((n : ℝ) + 1))⁻¹ ≤ ε := by
      refine ((inv_lt_comm₀ hε (Real.sqrt_pos.mpr (by positivity))).mp ?_).le
      rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    have hB : MeasurableSet {x : ℝ | ε < |(√((n : ℝ) + 1))⁻¹ * x|} :=
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_const.mul continuous_id))).measurableSet
    have heq : X n j = fun ω : Ω n ↦ (√((n : ℝ) + 1))⁻¹ * ω ⟨j, hjn⟩ :=
      funext fun ω ↦ dite_eq_left hjn
    rw [heq]
    have hmap : ∫ ω in {ω : Ω n | ε < |(√((n : ℝ) + 1))⁻¹ * ω ⟨j, hjn⟩|},
          ((√((n : ℝ) + 1))⁻¹ * ω ⟨j, hjn⟩) ^ 2 ∂P n =
        ∫ x in {x : ℝ | ε < |(√((n : ℝ) + 1))⁻¹ * x|},
          ((√((n : ℝ) + 1))⁻¹ * x) ^ 2 ∂μR := by
      rw [← (hlaw n ⟨j, hjn⟩).map_eq]
      exact (setIntegral_map hB
        ((continuous_pow 2).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (hlaw n ⟨j, hjn⟩).aemeasurable).symm
    rw [hmap, ← integral_indicator hB, TauCeti.Probability.integral_rademacherMeasure]
    have hout : ∀ x : ℝ, |x| = 1 → x ∉ {y : ℝ | ε < |(√((n : ℝ) + 1))⁻¹ * y|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, abs_mul, hx, mul_one, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), not_lt]
      exact hscale_le
    rw [Set.indicator_of_notMem (hout (-1) (by norm_num)),
      Set.indicator_of_notMem (hout 1 (by norm_num))]; norm_num
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    simp [hvar_eq]
  have hiff := (isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum hmem hindep hmean
    hvar ⟨aemeasurable_id, Measure.map_id⟩).mp hlind
  exact ⟨Ω, inferInstance, P, inferInstance, k, X, fun n ↦ Nat.lt_succ_self n, hmem, hindep, hmean,
    hvar_eq, hlind, hiff.1, hiff.2⟩

end SharpnessAndNonVacuity

end ProbabilityTheory
