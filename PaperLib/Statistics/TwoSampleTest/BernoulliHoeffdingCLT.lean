module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Statistics.TwoSampleTest.BernoulliPrefixFiltration
public import PaperLib.Statistics.TwoSampleTest.GraphAsymptotic

/-!
# Martingale Central Limit Theorem for Linear-Plus-Quadratic Bernoulli Statistics

Martingale-difference decomposition, predictable quadratic variation convergence in probability,
unconditional Lindeberg verification, and Hall–Heyde central limit theorem for linear-plus-quadratic
statistics in centered homogeneous Bernoulli indicators `bernoulliCentered p (b u)` under
`bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩`:

1. **Statistic, martingale decomposition, and filtration adaptedness**:
   `bernoulliHoeffdingStat`, prefix coefficients `bernoulliHoeffdingPrefixCoef`, martingale
   differences `bernoulliHoeffdingMartingaleDiff`, exact telescoping identity
   `sum_bernoulliHoeffdingMartingaleDiff_eq`, and `isMartingaleDiffArray_bernoulliHoeffding`
   with respect to `bernoulliPrefixFiltration`.
2. **Predictable quadratic variation convergence in probability**:
   `rowPredictableQuadVar_bernoulliHoeffding_ae_eq` and
   `tendsto_measureReal_rowPredictableQuadVar_bernoulliHoeffding` under asymptotic variance `v`,
   linear third-moment negligibility, edge fourth-moment concentration, two-path linear-quadratic
   interaction decay, and upper-triangular two-path quadratic decay.
3. **Unconditional Lindeberg condition and martingale Bernoulli CLT**:
   `isUncondLindebergArray_bernoulliHoeffding` and `tendstoInDistribution_bernoulliHoeffdingStat`
   concluding convergence in distribution to `gaussianReal 0 v`.

## Main declarations (in `ProbabilityTheory`)

- `bernoulliHoeffdingStat`, `bernoulliHoeffdingStat_def`, `bernoulliHoeffdingStat_apply`,
  `bernoulliHoeffdingPrefixCoef`, `bernoulliHoeffdingPrefixCoef_def`,
  `bernoulliHoeffdingPrefixCoef_apply`, `bernoulliHoeffdingMartingaleDiff`,
  `bernoulliHoeffdingMartingaleDiff_def`, `bernoulliHoeffdingMartingaleDiff_apply`,
  `sum_bernoulliHoeffdingMartingaleDiff_eq`, `isMartingaleDiffArray_bernoulliHoeffding`.
- `rowPredictableQuadVar_bernoulliHoeffding_ae_eq`,
  `tendsto_measureReal_rowPredictableQuadVar_bernoulliHoeffding`.
- `isUncondLindebergArray_bernoulliHoeffding`, `tendstoInDistribution_bernoulliHoeffdingStat`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Finset Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bernoulli Linear-Plus-Quadratic Statistic and Martingale Decomposition -/

section MartingaleDecomposition

/-- Linear-plus-quadratic statistic in centered Bernoulli indicators `bernoulliCentered p (b u)`:
`c₁ * ∑ u, g u * I_u + c₂ * ∑ u v, A u v * I_u * I_v`. -/
def bernoulliHoeffdingStat (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → Bool) : ℝ :=
  c₁ * (∑ u : Fin N, g u * bernoulliCentered p (b u)) +
    c₂ * (∑ u : Fin N, ∑ v : Fin N,
      A u v * bernoulliCentered p (b u) * bernoulliCentered p (b v))

/-- Definitional unfolding of `bernoulliHoeffdingStat`. -/
theorem bernoulliHoeffdingStat_def (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → Bool) :
    bernoulliHoeffdingStat N p c₁ c₂ g A b =
      c₁ * (∑ u : Fin N, g u * bernoulliCentered p (b u)) +
        c₂ * (∑ u : Fin N, ∑ v : Fin N,
          A u v * bernoulliCentered p (b u) * bernoulliCentered p (b v)) := by rfl

/-- Pointwise evaluation of `bernoulliHoeffdingStat`. -/
@[simp, grind =]
theorem bernoulliHoeffdingStat_apply (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → Bool) :
    bernoulliHoeffdingStat N p c₁ c₂ g A b =
      c₁ * (∑ u : Fin N, g u * bernoulliCentered p (b u)) +
        c₂ * (∑ u : Fin N, ∑ v : Fin N,
          A u v * bernoulliCentered p (b u) * bernoulliCentered p (b v)) := by rfl

/-- Predictable prefix coefficient multiplying `bernoulliCentered p (b ⟨j, hj⟩)` at step `j`:
`c₁ * g ⟨j, hj⟩ + 2 * c₂ * ∑_{u < j} A ⟨j, hj⟩ u * bernoulliCentered p (b u)` for `j < N`,
and `0` otherwise. -/
def bernoulliHoeffdingPrefixCoef (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) (b : Fin N → Bool) : ℝ :=
  if hj : j < N then
    c₁ * g ⟨j, hj⟩ +
      2 * c₂ * ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j),
        A ⟨j, hj⟩ u * bernoulliCentered p (b u)
  else 0

/-- Definitional unfolding of `bernoulliHoeffdingPrefixCoef`. -/
theorem bernoulliHoeffdingPrefixCoef_def (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) (b : Fin N → Bool) :
    bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b =
      if hj : j < N then
        c₁ * g ⟨j, hj⟩ +
          2 * c₂ * ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j),
            A ⟨j, hj⟩ u * bernoulliCentered p (b u)
      else 0 := by rfl

/-- Pointwise evaluation of `bernoulliHoeffdingPrefixCoef`. -/
@[simp, grind =]
theorem bernoulliHoeffdingPrefixCoef_apply (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) (b : Fin N → Bool) :
    bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b =
      if hj : j < N then
        c₁ * g ⟨j, hj⟩ +
          2 * c₂ * ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j),
            A ⟨j, hj⟩ u * bernoulliCentered p (b u)
      else 0 := by rfl

/-- Martingale difference increment at coordinate step `j` for `bernoulliHoeffdingStat`:
`bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b * bernoulliCentered p (b ⟨j, hj⟩)` for `j < N`,
and `0` otherwise. -/
def bernoulliHoeffdingMartingaleDiff (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) (b : Fin N → Bool) : ℝ :=
  if hj : j < N then
    bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b * bernoulliCentered p (b ⟨j, hj⟩)
  else 0

/-- Definitional unfolding of `bernoulliHoeffdingMartingaleDiff`. -/
theorem bernoulliHoeffdingMartingaleDiff_def (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) (b : Fin N → Bool) :
    bernoulliHoeffdingMartingaleDiff N p c₁ c₂ g A j b =
      if hj : j < N then
        bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b * bernoulliCentered p (b ⟨j, hj⟩)
      else 0 := by rfl

/-- Pointwise evaluation of `bernoulliHoeffdingMartingaleDiff`. -/
@[simp, grind =]
theorem bernoulliHoeffdingMartingaleDiff_apply (N : ℕ) (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) (b : Fin N → Bool) :
    bernoulliHoeffdingMartingaleDiff N p c₁ c₂ g A j b =
      if hj : j < N then
        bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b * bernoulliCentered p (b ⟨j, hj⟩)
      else 0 := by rfl

private lemma sum_symm_hollow_eq_two_mul_sum_lt {N : ℕ} {f : Fin N → Fin N → ℝ}
    (hf_symm : ∀ u v, f u v = f v u) (hf_diag : ∀ u, f u u = 0) :
    (∑ u : Fin N, ∑ v : Fin N, f u v) =
      2 * ∑ j : Fin N,
        ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j.val), f j u := by
  have hsplit (u v : Fin N) :
      f u v = (if v.val < u.val then f u v else 0) +
        (if u.val < v.val then f u v else 0) := by
    rcases lt_trichotomy u.val v.val with h | h | h
    · have hnot : ¬ v.val < u.val := by omega
      simp [h, hnot]
    · obtain rfl : u = v := Fin.ext h
      simp [hf_diag u]
    · have hnot : ¬ u.val < v.val := by omega
      simp [h, hnot]
  have hsum : (∑ u : Fin N, ∑ v : Fin N, f u v) =
      (∑ u : Fin N, ∑ v : Fin N, if v.val < u.val then f u v else 0) +
        ∑ u : Fin N, ∑ v : Fin N, if u.val < v.val then f u v else 0 := by
    calc
      (∑ u : Fin N, ∑ v : Fin N, f u v)
          = ∑ u : Fin N, ∑ v : Fin N,
              ((if v.val < u.val then f u v else 0) + (if u.val < v.val then f u v else 0)) :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hsplit u v
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ u : Fin N, ∑ v : Fin N, if v.val < u.val then f u v else 0) =
      ∑ j : Fin N, ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j.val), f j u :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter]
  have h2 : (∑ u : Fin N, ∑ v : Fin N, if u.val < v.val then f u v else 0) =
      ∑ j : Fin N, ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j.val), f j u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ hf_symm u j
  rw [hsum, h1, h2, ← two_mul]

/-- Exact martingale decomposition: summing `bernoulliHoeffdingMartingaleDiff` over `j < N`
recovers `bernoulliHoeffdingStat` whenever `A` is symmetric and hollow. -/
theorem sum_bernoulliHoeffdingMartingaleDiff_eq {N : ℕ} (p c₁ c₂ : ℝ) (g : Fin N → ℝ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_symm : A.IsSymm) (hA_hollow : IsHollowMatrix A)
    (b : Fin N → Bool) :
    (∑ j ∈ Finset.range N, bernoulliHoeffdingMartingaleDiff N p c₁ c₂ g A j b) =
      bernoulliHoeffdingStat N p c₁ c₂ g A b := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ bernoulliHoeffdingMartingaleDiff N p c₁ c₂ g A j b) N]
  have hterm (j : Fin N) :
      bernoulliHoeffdingMartingaleDiff N p c₁ c₂ g A j.val b =
        c₁ * (g j * bernoulliCentered p (b j)) +
          2 * c₂ * ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ u.val < j.val),
            A j u * bernoulliCentered p (b j) * bernoulliCentered p (b u) := by
    simp only [bernoulliHoeffdingMartingaleDiff_apply, bernoulliHoeffdingPrefixCoef_apply,
      j.isLt, ↓reduceDIte, Fin.eta]
    rw [add_mul, mul_assoc (2 * c₂), Finset.sum_mul]
    congr 1
    · ring
    · congr 1
      exact Finset.sum_congr rfl fun u _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [bernoulliHoeffdingStat_apply]
  congr 1
  have hquad := sum_symm_hollow_eq_two_mul_sum_lt
    (f := fun u v : Fin N ↦ A u v * bernoulliCentered p (b u) * bernoulliCentered p (b v))
    (fun u v ↦ by rw [hA_symm.apply v u]; ring)
    (fun u ↦ by simp [hA_hollow u])
  rw [hquad]
  ring

private lemma stronglyMeasurable_bernoulliHoeffdingPrefixCoef {N : ℕ} (p c₁ c₂ : ℝ)
    (g : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) :
    StronglyMeasurable[bernoulliPrefixFiltration N j]
      (bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j) := by
  refine stronglyMeasurable_bernoulliPrefixFiltration_of_eq_on_lt fun b₁ b₂ h ↦ ?_
  by_cases hj : j < N
  · simp only [bernoulliHoeffdingPrefixCoef_apply, hj, ↓reduceDIte]
    congr 2
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [h u (Finset.mem_filter.mp hu).2]
  · simp only [bernoulliHoeffdingPrefixCoef_apply, hj, ↓reduceDIte]

/-- `bernoulliHoeffdingMartingaleDiff` forms a square-integrable martingale difference array
with respect to `bernoulliPrefixFiltration` and `bernoulliHomMeasure`. -/
theorem isMartingaleDiffArray_bernoulliHoeffding (N : ℕ → ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c₁ c₂ : ℕ → ℝ)
    (g : (k : ℕ) → Fin (N k) → ℝ) (A : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ) :
    IsMartingaleDiffArray
      (fun k j b ↦ bernoulliHoeffdingMartingaleDiff (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b)
      (fun k ↦ bernoulliPrefixFiltration (N k)) N
      (fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩) := by
  rw [isMartingaleDiffArray_iff]
  intro k j hj
  have hsm : StronglyMeasurable[bernoulliPrefixFiltration (N k) (j + 1)]
      (bernoulliHoeffdingMartingaleDiff (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j) := by
    refine stronglyMeasurable_bernoulliPrefixFiltration_of_eq_on_lt fun b₁ b₂ h ↦ ?_
    simp only [bernoulliHoeffdingMartingaleDiff_apply, bernoulliHoeffdingPrefixCoef_apply,
      hj, ↓reduceDIte]
    have hj1 : b₁ ⟨j, hj⟩ = b₂ ⟨j, hj⟩ := h ⟨j, hj⟩ (Nat.lt_succ_self j)
    have hsum_eq :
        (∑ u ∈ Finset.univ.filter (fun u : Fin (N k) ↦ u.val < j),
            A k ⟨j, hj⟩ u * bernoulliCentered (p k) (b₁ u)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin (N k) ↦ u.val < j),
            A k ⟨j, hj⟩ u * bernoulliCentered (p k) (b₂ u) :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [h u (Nat.lt_succ_of_lt (Finset.mem_filter.mp hu).2)]
    rw [hj1, hsum_eq]
  have hmem : MemLp
      (bernoulliHoeffdingMartingaleDiff (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j)
      2 (bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩) :=
    (memLp_two_iff_integrable_sq
      ((hsm.mono ((bernoulliPrefixFiltration (N k)).le (j + 1))).aestronglyMeasurable)).mpr
      Integrable.of_finite
  have hint : Integrable
      (bernoulliHoeffdingMartingaleDiff (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j)
      (bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩) :=
    Integrable.of_finite
  have hcond :
      (bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩)[
          fun b ↦ bernoulliHoeffdingMartingaleDiff (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b |
          bernoulliPrefixFiltration (N k) j] =ᵐ[
          bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩] 0 := by
    have hsm_coef := stronglyMeasurable_bernoulliHoeffdingPrefixCoef
      (p k) (c₁ k) (c₂ k) (g k) (A k) j
    have hce := condExp_bernoulliPrefixFiltration_mul_centered_eq_zero
      (hp0 k) (hp1 k) ⟨j, hj⟩ hsm_coef
    filter_upwards [hce] with b hb
    simpa only [bernoulliHoeffdingMartingaleDiff_apply, hj, ↓reduceDIte] using hb
  exact ⟨hsm, hmem, hint, hcond⟩

end MartingaleDecomposition

/-! ### 2. Predictable Quadratic Variation Convergence in Probability -/

section PredictableQuadVar

/-- Almost-sure evaluation of the row predictable quadratic variation of
`bernoulliHoeffdingMartingaleDiff` as `p k * (1 - p k) * ∑ j < N k, prefixCoef_j(b)^2`. -/
theorem rowPredictableQuadVar_bernoulliHoeffding_ae_eq {N : ℕ → ℕ} {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c₁ c₂ : ℕ → ℝ)
    (g : (k : ℕ) → Fin (N k) → ℝ) (A : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ) (k : ℕ) :
    rowPredictableQuadVar
        (fun k j b ↦ bernoulliHoeffdingMartingaleDiff (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b)
        (fun k ↦ bernoulliPrefixFiltration (N k)) N
        (fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩) k
      =ᵐ[bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩]
      fun b ↦ p k * (1 - p k) *
        ∑ j ∈ Finset.range (N k),
          (bernoulliHoeffdingPrefixCoef (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b) ^ 2 := by
  let μ := bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩
  have hall : ∀ j : Fin (N k), ∀ᵐ b ∂μ,
      (μ[fun b' ↦ (bernoulliHoeffdingMartingaleDiff
          (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b') ^ 2 |
          bernoulliPrefixFiltration (N k) j.val]) b =
        p k * (1 - p k) *
          (bernoulliHoeffdingPrefixCoef (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b) ^ 2 := by
    intro j
    have hsm_sq : StronglyMeasurable[bernoulliPrefixFiltration (N k) j.val]
        (fun b ↦ (bernoulliHoeffdingPrefixCoef
          (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b) ^ 2) :=
      (stronglyMeasurable_bernoulliHoeffdingPrefixCoef
        (p k) (c₁ k) (c₂ k) (g k) (A k) j.val).pow 2
    have hce := condExp_bernoulliPrefixFiltration_mul_centered_sq (hp0 k) (hp1 k) j hsm_sq
    have hfn_eq : (fun b' : Fin (N k) → Bool ↦
          (bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b') ^ 2) =
        fun b' ↦ (bernoulliHoeffdingPrefixCoef
          (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b') ^ 2 *
          (bernoulliCentered (p k) (b' j)) ^ 2 := by
      ext b'
      simp only [bernoulliHoeffdingMartingaleDiff_apply, j.isLt, ↓reduceDIte, Fin.eta]
      ring
    filter_upwards [hce] with b hb
    simpa only [hfn_eq] using hb
  filter_upwards [eventually_all.mpr hall] with b hb
  rw [rowPredictableQuadVar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ hb ⟨j, Finset.mem_range.mp hj⟩

private lemma tendsto_zero_of_pow_tendsto_zero {f : ℕ → ℝ} {m : ℕ}
    (hf : ∀ k, 0 ≤ f k) (h : Tendsto (fun k ↦ (f k) ^ m) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hεm : 0 < ε ^ m := pow_pos hε m
  filter_upwards [(tendsto_order.mp h).2 (ε ^ m) hεm] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf k)]
  exact lt_of_pow_lt_pow_left₀ m hε.le hk

private lemma sum_abs_pow_four_cube_le {N : ℕ} (g : Fin N → ℝ) :
    (∑ i : Fin N, |g i| ^ 4) ^ 3 ≤ (∑ i : Fin N, |g i| ^ 3) ^ 4 := by
  have hS_nn : 0 ≤ ∑ i : Fin N, |g i| ^ 3 :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) 3
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let M : ℝ := ((Finset.univ.sup fun i : Fin N ↦ ‖g i‖₊ : ℝ≥0) : ℝ)
    have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
    have hle_M (i : Fin N) : |g i| ≤ M := by
      have h : ‖g i‖₊ ≤ Finset.univ.sup fun j : Fin N ↦ ‖g j‖₊ :=
        Finset.le_sup (f := fun j : Fin N ↦ ‖g j‖₊) (Finset.mem_univ i)
      simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, M] using h
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun i : Fin N ↦ ‖g i‖₊
    have hM_eq : M = |g i₀| := by
      simp only [M, hi₀, coe_nnNorm, Real.norm_eq_abs]
    have hM3 : M ^ 3 ≤ ∑ i : Fin N, |g i| ^ 3 := by
      rw [hM_eq]
      exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (g i)) 3) (Finset.mem_univ i₀)
    have h4_le : ∑ i : Fin N, |g i| ^ 4 ≤ M * ∑ i : Fin N, |g i| ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show |g i| ^ 4 = |g i| * |g i| ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (hle_M i) (pow_nonneg (abs_nonneg _) 3)
    have h4_nn : 0 ≤ ∑ i : Fin N, |g i| ^ 4 :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) 4
    calc
      (∑ i : Fin N, |g i| ^ 4) ^ 3 ≤ (M * ∑ i : Fin N, |g i| ^ 3) ^ 3 :=
        pow_le_pow_left₀ h4_nn h4_le 3
      _ = M ^ 3 * (∑ i : Fin N, |g i| ^ 3) ^ 3 := mul_pow _ _ 3
      _ ≤ (∑ i : Fin N, |g i| ^ 3) * (∑ i : Fin N, |g i| ^ 3) ^ 3 :=
        mul_le_mul_of_nonneg_right hM3 (pow_nonneg hS_nn 3)
      _ = (∑ i : Fin N, |g i| ^ 3) ^ 4 := by ring

private lemma bernoulliHoeffding_pqv_split {N : ℕ} {p : ℝ} (hp : 0 < p * (1 - p))
    (g : Fin N → ℝ) {A : Matrix (Fin N) (Fin N) ℝ} (hA_symm : A.IsSymm)
    (hA_hollow : IsHollowMatrix A) (b : Fin N → Bool) :
    let q := p * (1 - p)
    let c₁ := (√q)⁻¹
    let c₂ := (√(2 * q ^ 2))⁻¹
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u₁ u₂ ↦
      if u₁ = u₂ then 0 else ∑ j : Fin N,
        if u₁.val < j.val ∧ u₂.val < j.val then A u₁ j * A u₂ j else 0
    q * ∑ j ∈ Finset.range N,
        (bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b) ^ 2 =
      ((∑ i : Fin N, (g i) ^ 2) + graphWeightSum2 A A) +
      (4 * q * c₁ * c₂) * ∑ u : Fin N,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), A j u * g j) *
          bernoulliCentered p (b u) +
      (2 * (1 - 2 * p) / q) * ∑ u : Fin N,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), (A j u) ^ 2) *
          bernoulliCentered p (b u) +
      (2 / q) * ∑ u₁ : Fin N, ∑ u₂ : Fin N,
        M u₁ u₂ * bernoulliCentered p (b u₁) * bernoulliCentered p (b u₂) := by
  intro q c₁ c₂ M
  let I : Fin N → ℝ := fun u ↦ bernoulliCentered p (b u)
  let s (j : Fin N) : Finset (Fin N) := Finset.univ.filter fun u : Fin N ↦ u.val < j.val
  let S (j : Fin N) : ℝ := ∑ u ∈ s j, A j u * I u
  rw [← Fin.sum_univ_eq_sum_range
    (fun j ↦ (bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j b) ^ 2) N]
  have hcoef_sq (j : Fin N) :
      (bernoulliHoeffdingPrefixCoef N p c₁ c₂ g A j.val b) ^ 2 =
        c₁ ^ 2 * (g j) ^ 2 + (4 * c₁ * c₂) * (g j * S j) + 4 * c₂ ^ 2 * (S j) ^ 2 := by
    simp only [bernoulliHoeffdingPrefixCoef_apply, j.isLt, ↓reduceDIte, Fin.eta]
    change (c₁ * g j + 2 * c₂ * S j) ^ 2 = _
    ring
  simp_rw [hcoef_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hq1 : q * c₁ ^ 2 = 1 := by
    dsimp only [c₁]; rw [inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  have hq2 : q * (4 * c₂ ^ 2) = 2 / q := by
    have h2q : 0 < 2 * q ^ 2 := by positivity
    dsimp only [c₂]; rw [inv_pow, Real.sq_sqrt h2q.le]; field_simp [hp.ne']; norm_num
  have hlin_swap :
      (∑ j : Fin N, g j * S j) =
        ∑ u : Fin N,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), A j u * g j) * I u := by
    have hex (j : Fin N) : g j * S j =
        ∑ u : Fin N, if u.val < j.val then A j u * g j * I u else 0 := by
      dsimp only [S, s]; rw [Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    simp_rw [hex]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
  have hS_sq (j : Fin N) :
      (S j) ^ 2 =
        (∑ u ∈ s j, (A j u) ^ 2 * (I u) ^ 2) +
          ∑ u₁ ∈ s j, ∑ u₂ ∈ (s j).erase u₁, A j u₁ * A j u₂ * I u₁ * I u₂ := by
    dsimp only [S]
    rw [sq, Finset.sum_mul]
    have hrow (u₁ : Fin N) (hu₁ : u₁ ∈ s j) :
        (A j u₁ * I u₁) * (∑ u₂ ∈ s j, A j u₂ * I u₂) =
          (A j u₁) ^ 2 * (I u₁) ^ 2 +
            ∑ u₂ ∈ (s j).erase u₁, A j u₁ * A j u₂ * I u₁ * I u₂ := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase (s j) _ hu₁]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun u₂ _ ↦ by ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hdiag_split :
      (∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2 * (I u) ^ 2) =
        (1 - 2 * p) * (∑ u : Fin N,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), (A j u) ^ 2) * I u) +
          q * (∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2) := by
    have hpt (j u : Fin N) :
        (A j u) ^ 2 * (I u) ^ 2 =
          (1 - 2 * p) * ((A j u) ^ 2 * I u) + q * (A j u) ^ 2 := by
      dsimp only [I]; rw [bernoulliCentered_sq_eq]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    have hex (j : Fin N) : (∑ u ∈ s j, (A j u) ^ 2 * I u) =
        ∑ u : Fin N, if u.val < j.val then (A j u) ^ 2 * I u else 0 := by
      dsimp only [s]; rw [← Finset.sum_filter]
    simp_rw [hex]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
  have hdiag_frob :
      2 * (∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2) = graphWeightSum2 A A := by
    rw [graphWeightSum2_def]
    simp_rw [← sq]
    exact (sum_symm_hollow_eq_two_mul_sum_lt (f := fun u v : Fin N ↦ (A u v) ^ 2)
      (fun u v ↦ by rw [hA_symm.apply v u]) (fun u ↦ by simp [hA_hollow u])).symm
  have hoff_swap :
      (∑ j : Fin N, ∑ u₁ ∈ s j, ∑ u₂ ∈ (s j).erase u₁, A j u₁ * A j u₂ * I u₁ * I u₂) =
        ∑ u₁ : Fin N, ∑ u₂ : Fin N, M u₁ u₂ * I u₁ * I u₂ := by
    have hin (j : Fin N) :
        (∑ u₁ ∈ s j, ∑ u₂ ∈ (s j).erase u₁, A j u₁ * A j u₂ * I u₁ * I u₂) =
          ∑ u₁ : Fin N, ∑ u₂ : Fin N,
            (if u₁ = u₂ then 0 else if u₁.val < j.val ∧ u₂.val < j.val then
              A u₁ j * A u₂ j else 0) * I u₁ * I u₂ := by
      have h1 (u₁ : Fin N) :
          (∑ u₂ : Fin N,
            (if u₁ = u₂ then 0 else if u₁.val < j.val ∧ u₂.val < j.val then
              A u₁ j * A u₂ j else 0) * I u₁ * I u₂) =
            if u₁ ∈ s j then
              ∑ u₂ ∈ (s j).erase u₁, A j u₁ * A j u₂ * I u₁ * I u₂
            else 0 := by
        by_cases hu₁ : u₁ ∈ s j
        · simp only [hu₁, ↓reduceIte]
          have hu₁lt : u₁.val < j.val := (Finset.mem_filter.mp hu₁).2
          have hf (u₂ : Fin N) :
              (if u₁ = u₂ then 0 else if u₁.val < j.val ∧ u₂.val < j.val then
                A u₁ j * A u₂ j else 0) * I u₁ * I u₂ =
                if u₂ ∈ (s j).erase u₁ then A j u₁ * A j u₂ * I u₁ * I u₂ else 0 := by
            by_cases hne : u₁ = u₂
            · simp [hne]
            · have hmem : u₂ ∈ (s j).erase u₁ ↔ u₂.val < j.val := by
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
                  ne_eq, Ne.symm hne, not_false_eq_true, s]
              by_cases hu₂ : u₂.val < j.val
              · simp [hne, hu₁lt, hu₂, hmem.mpr hu₂, hA_symm.apply u₁ j, hA_symm.apply u₂ j]
              · simp [hne, hu₁lt, hu₂, hmem]
          simp_rw [hf, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext u₂; simp) (fun _ _ ↦ rfl)
        · have hu₁not : ¬ u₁.val < j.val := by simpa [s] using hu₁
          simp [hu₁, hu₁not]
      simp_rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext u₁; simp) (fun _ _ ↦ rfl)
    simp_rw [hin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    dsimp only [M]
    by_cases heq : u₁ = u₂
    · simp [heq]
    · simp only [Matrix.of_apply, heq, ↓reduceIte, Finset.sum_mul]
  rw [mul_add, mul_add]
  have h1 : q * (c₁ ^ 2 * ∑ j : Fin N, (g j) ^ 2) = ∑ j : Fin N, (g j) ^ 2 := by
    rw [← mul_assoc, hq1, one_mul]
  have h2 : q * (4 * c₁ * c₂ * ∑ j : Fin N, g j * S j) =
      4 * q * c₁ * c₂ * ∑ u : Fin N,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), A j u * g j) * I u := by
    rw [hlin_swap]; ring
  have h3 : q * (4 * c₂ ^ 2 * ∑ j : Fin N, (S j) ^ 2) =
      graphWeightSum2 A A +
        (2 * (1 - 2 * p) / q) * ∑ u : Fin N,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), (A j u) ^ 2) * I u +
        (2 / q) * ∑ u₁ : Fin N, ∑ u₂ : Fin N, M u₁ u₂ * I u₁ * I u₂ := by
    rw [← mul_assoc, hq2]
    simp_rw [hS_sq, Finset.sum_add_distrib]
    rw [hdiag_split, hoff_swap]
    have hq_diag :
        (2 / q) * (q * ∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2) = graphWeightSum2 A A := by
      rw [← hdiag_frob]
      calc
        (2 / q) * (q * ∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2)
            = 2 * (q / q) * ∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2 := by ring
        _ = 2 * ∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2 := by rw [div_self hp.ne', mul_one]
    calc
      (2 / q) * ((1 - 2 * p) * (∑ u : Fin N,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), (A j u) ^ 2) * I u) +
          q * (∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2) +
          ∑ u₁ : Fin N, ∑ u₂ : Fin N, M u₁ u₂ * I u₁ * I u₂)
          = (2 / q) * (q * ∑ j : Fin N, ∑ u ∈ s j, (A j u) ^ 2) +
              (2 * (1 - 2 * p) / q) * ∑ u : Fin N,
                (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ u.val < j.val), (A j u) ^ 2) * I u +
              (2 / q) * ∑ u₁ : Fin N, ∑ u₂ : Fin N, M u₁ u₂ * I u₁ * I u₂ := by ring
      _ = _ := by rw [hq_diag]
  rw [h1, h2, h3]; ring

/-- **Predictable quadratic variation convergence in probability** for
`bernoulliHoeffdingMartingaleDiff` under the canonical scales `(√(p(1-p)))⁻¹` and
`(√(2(p(1-p))^2))⁻¹`. -/
theorem tendsto_measureReal_rowPredictableQuadVar_bernoulliHoeffding
    {p_lim : ℝ} (hp_pos : 0 < p_lim) (hp_lt : p_lim < 1) {v : ℝ≥0}
    {N : ℕ → ℕ} {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hp_tend : Tendsto p atTop (𝓝 p_lim))
    {g : (k : ℕ) → Fin (N k) → ℝ} {A : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hA_symm : ∀ k, (A k).IsSymm) (hA_hollow : ∀ k, IsHollowMatrix (A k))
    (hvar : Tendsto (fun k ↦ (∑ i : Fin (N k), (g k i) ^ 2) + graphWeightSum2 (A k) (A k))
      atTop (𝓝 (v : ℝ)))
    (hCond2 : Tendsto (fun k ↦ ∑ i : Fin (N k), |g k i| ^ 3) atTop (𝓝 0))
    (hCond1A : Tendsto (fun k ↦ graphEdgeFourthMomentSum (A k)) atTop (𝓝 0))
    (hCond4A : Tendsto (fun k ↦ ∑ l : Fin (N k), ∑ i : Fin (N k),
      ∑ j ∈ Finset.univ.erase i, |A k i l * A k j l| * |g k i| * |g k j|) atTop (𝓝 0))
    (hTriA : Tendsto (fun k ↦ ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
      (∑ j : Fin (N k), if u₁.val < j.val ∧ u₂.val < j.val then A k u₁ j * A k u₂ j else 0) ^ 2)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦
        (bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩).real
          {b | ε ≤ |rowPredictableQuadVar
            (fun k j b ↦ bernoulliHoeffdingMartingaleDiff (N k) (p k)
              ((√(p k * (1 - p k)))⁻¹) ((√(2 * (p k * (1 - p k)) ^ 2))⁻¹) (g k) (A k) j b)
            (fun k ↦ bernoulliPrefixFiltration (N k)) N
            (fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩) k b - (v : ℝ)|})
        atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun k ↦ p k * (1 - p k)
  let c₁ : ℕ → ℝ := fun k ↦ (√(q k))⁻¹
  let c₂ : ℕ → ℝ := fun k ↦ (√(2 * (q k) ^ 2))⁻¹
  let μ : (k : ℕ) → Measure (Fin (N k) → Bool) :=
    fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩
  let D : ℕ → ℝ := fun k ↦ (∑ i : Fin (N k), (g k i) ^ 2) + graphWeightSum2 (A k) (A k)
  let M : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ := fun k ↦ Matrix.of fun u₁ u₂ ↦
    if u₁ = u₂ then 0 else ∑ j : Fin (N k),
      if u₁.val < j.val ∧ u₂.val < j.val then A k u₁ j * A k u₂ j else 0
  let T_cross : (k : ℕ) → (Fin (N k) → Bool) → ℝ := fun k b ↦
    (4 * q k * c₁ k * c₂ k) * ∑ u : Fin (N k),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N k) ↦ u.val < j.val), A k j u * g k j) *
        bernoulliCentered (p k) (b u)
  let T_diag : (k : ℕ) → (Fin (N k) → Bool) → ℝ := fun k b ↦
    (2 * (1 - 2 * p k) / q k) * ∑ u : Fin (N k),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N k) ↦ u.val < j.val), (A k j u) ^ 2) *
        bernoulliCentered (p k) (b u)
  let T_off : (k : ℕ) → (Fin (N k) → Bool) → ℝ := fun k b ↦
    (2 / q k) * ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
      M k u₁ u₂ * bernoulliCentered (p k) (b u₁) * bernoulliCentered (p k) (b u₂)
  let T_rem : (k : ℕ) → (Fin (N k) → Bool) → ℝ :=
    fun k b ↦ T_cross k b + T_diag k b + T_off k b
  have hq_lim_pos : 0 < p_lim * (1 - p_lim) := mul_pos hp_pos (sub_pos.mpr hp_lt)
  have hq_tend : Tendsto q atTop (𝓝 (p_lim * (1 - p_lim))) :=
    hp_tend.mul (tendsto_const_nhds.sub hp_tend)
  have hq_ev : ∀ᶠ k in atTop, 0 < q k := hq_tend.eventually (lt_mem_nhds hq_lim_pos)
  have hg4_tend : Tendsto (fun k ↦ ∑ i : Fin (N k), |g k i| ^ 4) atTop (𝓝 0) := by
    refine tendsto_zero_of_pow_tendsto_zero (m := 3)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 4) ?_
    refine squeeze_zero (fun k ↦ pow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 4) 3)
      (fun k ↦ sum_abs_pow_four_cube_le (g k)) ?_
    simpa using hCond2.pow 4
  have hGA_tend :
      Tendsto (fun k ↦ ∑ i : Fin (N k), (g k i) ^ 2 * ∑ u : Fin (N k), (A k i u) ^ 2)
        atTop (𝓝 0) := by
    refine tendsto_zero_of_pow_tendsto_zero (m := 2)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_
    have hle (k : ℕ) :
        (∑ i : Fin (N k), (g k i) ^ 2 * ∑ u : Fin (N k), (A k i u) ^ 2) ^ 2 ≤
          (∑ i : Fin (N k), |g k i| ^ 4) * graphEdgeFourthMomentSum (A k) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N k)))
        (fun i ↦ (g k i) ^ 2) (fun i ↦ ∑ u : Fin (N k), (A k i u) ^ 2)
      refine hcs.trans_eq ?_
      rw [graphEdgeFourthMomentSum_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq_abs (g k i), ← pow_mul]
    refine squeeze_zero (fun k ↦ sq_nonneg _) hle ?_
    simpa using hg4_tend.mul hCond1A
  have hcross_tend : Tendsto (fun k ↦ ∫ b, (T_cross k b) ^ 2 ∂μ k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ 8 *
        ((∑ i : Fin (N k), (g k i) ^ 2 * ∑ u : Fin (N k), (A k i u) ^ 2) +
          ∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
            |A k i l * A k j l| * |g k i| * |g k j|)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul (hGA_tend.add hCond4A)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hq_ev] with k hqk
    let b_cr : Fin (N k) → ℝ := fun u ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N k) ↦ u.val < j.val), A k j u * g k j
    have hint_eq : ∫ b, (T_cross k b) ^ 2 ∂μ k =
        (4 * q k * c₁ k * c₂ k) ^ 2 * q k * ∑ u : Fin (N k), (b_cr u) ^ 2 := by
      rw [show (fun b ↦ (T_cross k b) ^ 2) = fun b ↦
          (4 * q k * c₁ k * c₂ k) ^ 2 *
            (∑ u : Fin (N k), b_cr u * bernoulliCentered (p k) (b u)) ^ 2 by
          ext b; dsimp only [T_cross, b_cr]; ring,
        integral_const_mul, integral_sum_mul_bernoulliCentered_sq (hp0 k) (hp1 k) b_cr]
      dsimp only [q]; ring
    have hcoeff : (4 * q k * c₁ k * c₂ k) ^ 2 * q k = 8 := by
      have h2q : 0 < 2 * (q k) ^ 2 := by positivity
      dsimp only [c₁, c₂]
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hqk.le,
        Real.sq_sqrt h2q.le]
      field_simp [hqk.ne']
      ring
    have hsum_le : ∑ u : Fin (N k), (b_cr u) ^ 2 ≤
        (∑ i : Fin (N k), (g k i) ^ 2 * ∑ u : Fin (N k), (A k i u) ^ 2) +
          ∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
            |A k i l * A k j l| * |g k i| * |g k j| := by
      have hu_le (u : Fin (N k)) :
          (b_cr u) ^ 2 ≤
            (∑ i : Fin (N k), (g k i) ^ 2 * (A k i u) ^ 2) +
              ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
                |A k i u * A k j u| * |g k i| * |g k j| := by
        have h1 : (b_cr u) ^ 2 ≤ (∑ i : Fin (N k), |A k i u| * |g k i|) ^ 2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          dsimp only [b_cr]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        refine h1.trans_eq ?_
        rw [sq, Finset.sum_mul]
        have hrow (i : Fin (N k)) :
            (|A k i u| * |g k i|) * (∑ j : Fin (N k), |A k j u| * |g k j|) =
              (g k i) ^ 2 * (A k i u) ^ 2 +
                ∑ j ∈ Finset.univ.erase i, |A k i u * A k j u| * |g k i| * |g k j| := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · rw [← sq_abs (g k i), ← sq_abs (A k i u)]; ring
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul]; ring
        rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib]
      calc
        ∑ u : Fin (N k), (b_cr u) ^ 2
            ≤ ∑ u : Fin (N k), ((∑ i : Fin (N k), (g k i) ^ 2 * (A k i u) ^ 2) +
                ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
                  |A k i u * A k j u| * |g k i| * |g k j|) :=
          Finset.sum_le_sum fun u _ ↦ hu_le u
        _ = (∑ u : Fin (N k), ∑ i : Fin (N k), (g k i) ^ 2 * (A k i u) ^ 2) +
              ∑ u : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
                |A k i u * A k j u| * |g k i| * |g k j| := Finset.sum_add_distrib
        _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    rw [hint_eq, hcoeff]
    exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have hdiag_tend : Tendsto (fun k ↦ ∫ b, (T_diag k b) ^ 2 ∂μ k) atTop (𝓝 0) := by
    have hcoeff_tend :
        Tendsto (fun k ↦ 4 * (1 - 2 * p k) ^ 2 / q k) atTop
          (𝓝 (4 * (1 - 2 * p_lim) ^ 2 / (p_lim * (1 - p_lim)))) := by
      have hnum : Tendsto (fun k ↦ 4 * (1 - 2 * p k) ^ 2) atTop
          (𝓝 (4 * (1 - 2 * p_lim) ^ 2)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hp_tend)).pow 2)
      exact hnum.div hq_tend hq_lim_pos.ne'
    have hupper : Tendsto (fun k ↦ (4 * (1 - 2 * p k) ^ 2 / q k) *
        graphEdgeFourthMomentSum (A k)) atTop (𝓝 0) := by
      simpa using hcoeff_tend.mul hCond1A
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hq_ev] with k hqk
    let d_u : Fin (N k) → ℝ := fun u ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N k) ↦ u.val < j.val), (A k j u) ^ 2
    have hint_eq : ∫ b, (T_diag k b) ^ 2 ∂μ k =
        (4 * (1 - 2 * p k) ^ 2 / q k) * ∑ u : Fin (N k), (d_u u) ^ 2 := by
      rw [show (fun b ↦ (T_diag k b) ^ 2) = fun b ↦
          (2 * (1 - 2 * p k) / q k) ^ 2 *
            (∑ u : Fin (N k), d_u u * bernoulliCentered (p k) (b u)) ^ 2 by
          ext b; dsimp only [T_diag, d_u]; ring,
        integral_const_mul, integral_sum_mul_bernoulliCentered_sq (hp0 k) (hp1 k) d_u]
      change (2 * (1 - 2 * p k) / q k) ^ 2 * (q k * ∑ u : Fin (N k), (d_u u) ^ 2) = _
      have heq : (2 * (1 - 2 * p k) / q k) ^ 2 * q k = 4 * (1 - 2 * p k) ^ 2 / q k := by
        field_simp [hqk.ne']
        ring
      rw [← mul_assoc, heq]
    have hsum_le : ∑ u : Fin (N k), (d_u u) ^ 2 ≤ graphEdgeFourthMomentSum (A k) := by
      rw [graphEdgeFourthMomentSum_def]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
      dsimp only [d_u]
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hA_symm k).apply j u]
    rw [hint_eq]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hoff_tend : Tendsto (fun k ↦ ∫ b, (T_off k b) ^ 2 ∂μ k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ 8 * ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
        (∑ j : Fin (N k),
          if u₁.val < j.val ∧ u₂.val < j.val then A k u₁ j * A k u₂ j else 0) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul hTriA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hq_ev] with k hqk
    have hM_symm : (M k).IsSymm := by
      ext u₁ u₂
      simp only [Matrix.transpose_apply, M, Matrix.of_apply]
      by_cases heq : u₂ = u₁
      · subst heq; simp
      · simp only [heq, Ne.symm heq, ↓reduceIte]
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases h1 : u₂.val < j.val <;> by_cases h2 : u₁.val < j.val <;>
            simp [h1, h2, mul_comm]
    have hM_hollow : IsHollowMatrix (M k) := fun u ↦ by simp [M]
    have hint_eq : ∫ b, (T_off k b) ^ 2 ∂μ k =
        8 * ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k), (M k u₁ u₂) ^ 2 := by
      rw [show (fun b ↦ (T_off k b) ^ 2) = fun b ↦
          (2 / q k) ^ 2 * (∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
            M k u₁ u₂ * bernoulliCentered (p k) (b u₁) *
              bernoulliCentered (p k) (b u₂)) ^ 2 by
          ext b; dsimp only [T_off]; ring,
        integral_const_mul,
        integral_quadratic_bernoulliCentered_sq (hp0 k) (hp1 k) hM_symm hM_hollow]
      change (2 / q k) ^ 2 * (2 * (q k) ^ 2 * ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
        (M k u₁ u₂) ^ 2) = _
      have heq : (2 / q k) ^ 2 * (2 * (q k) ^ 2) = 8 := by field_simp [hqk.ne']; norm_num
      rw [← mul_assoc, heq]
    have hsum_le : ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k), (M k u₁ u₂) ^ 2 ≤
        ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
          (∑ j : Fin (N k),
            if u₁.val < j.val ∧ u₂.val < j.val then A k u₁ j * A k u₂ j else 0) ^ 2 := by
      refine Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ ?_
      dsimp only [M]; rw [Matrix.of_apply]
      split_ifs
      · simp [sq_nonneg]
      · exact le_rfl
    rw [hint_eq]
    exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have hrem_tend : Tendsto (fun k ↦ ∫ b, (T_rem k b) ^ 2 ∂μ k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ 3 * (∫ b, (T_cross k b) ^ 2 ∂μ k +
        ∫ b, (T_diag k b) ^ 2 ∂μ k + ∫ b, (T_off k b) ^ 2 ∂μ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
        ((hcross_tend.add hdiag_tend).add hoff_tend)
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hupper
    have hpt (b : Fin (N k) → Bool) :
        (T_rem k b) ^ 2 ≤ 3 * ((T_cross k b) ^ 2 + (T_diag k b) ^ 2 + (T_off k b) ^ 2) := by
      dsimp only [T_rem]
      nlinarith [sq_nonneg (T_cross k b - T_diag k b),
        sq_nonneg (T_diag k b - T_off k b), sq_nonneg (T_off k b - T_cross k b)]
    calc
      ∫ b, (T_rem k b) ^ 2 ∂μ k
          ≤ ∫ b, 3 * ((T_cross k b) ^ 2 + (T_diag k b) ^ 2 + (T_off k b) ^ 2) ∂μ k :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = 3 * (∫ b, (T_cross k b) ^ 2 ∂μ k + ∫ b, (T_diag k b) ^ 2 ∂μ k +
          ∫ b, (T_off k b) ^ 2 ∂μ k) := by
        rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite]
  intro ε hε
  have hD_ev : ∀ᶠ k in atTop, |D k - (v : ℝ)| < ε / 2 :=
    (Metric.tendsto_nhds.mp hvar (ε / 2) (half_pos hε)).mono fun k hk ↦ by
      simpa only [Real.dist_eq] using hk
  have hmarkov_tend :
      Tendsto (fun k ↦ (ε / 2)⁻¹ ^ 2 * ∫ b, (T_rem k b) ^ 2 ∂μ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (ε / 2)⁻¹ ^ 2)).mul hrem_tend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmarkov_tend
  filter_upwards [hq_ev, hD_ev] with k hqk hDk
  have hae := rowPredictableQuadVar_bernoulliHoeffding_ae_eq hp0 hp1 c₁ c₂ g A k
  have hcongr :
      (μ k).real {b | ε ≤ |rowPredictableQuadVar
          (fun k j b ↦ bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b)
          (fun k ↦ bernoulliPrefixFiltration (N k)) N μ k b - (v : ℝ)|} =
        (μ k).real {b | ε ≤ |q k * ∑ j ∈ Finset.range (N k),
          (bernoulliHoeffdingPrefixCoef
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b) ^ 2 - (v : ℝ)|} :=
    measureReal_congr (hae.mono fun b hb ↦ by
      simp only [Set.mem_ofPred_eq]
      have hbq : rowPredictableQuadVar
          (fun k j b ↦ bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b)
          (fun k ↦ bernoulliPrefixFiltration (N k)) N μ k b =
          q k * ∑ j ∈ Finset.range (N k),
            (bernoulliHoeffdingPrefixCoef
              (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b) ^ 2 := hb
      rw [hbq])
  rw [hcongr]
  have hsub :
      {b | ε ≤ |q k * ∑ j ∈ Finset.range (N k),
          (bernoulliHoeffdingPrefixCoef
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b) ^ 2 - (v : ℝ)|} ⊆
        {b | ε / 2 ≤ |T_rem k b|} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have hsplit : q k * ∑ j ∈ Finset.range (N k),
        (bernoulliHoeffdingPrefixCoef (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b) ^ 2 =
        D k + T_rem k b := by
      have hs := bernoulliHoeffding_pqv_split hqk (g k) (hA_symm k) (hA_hollow k) b
      dsimp only at hs
      rw [hs]
      dsimp only [D, T_rem, T_cross, T_diag, T_off, M, q, c₁, c₂]
      ring
    rw [hsplit] at hb
    have htri : |(D k + T_rem k b) - (v : ℝ)| ≤ |D k - (v : ℝ)| + |T_rem k b| := by
      rw [show (D k + T_rem k b) - (v : ℝ) = (D k - (v : ℝ)) + T_rem k b by ring]
      exact abs_add_le _ _
    linarith
  have hmeas_le : (μ k).real {b | ε / 2 ≤ |T_rem k b|} ≤
      (ε / 2)⁻¹ ^ 2 * ∫ b, (T_rem k b) ^ 2 ∂μ k := by
    have hpos : 0 < (ε / 2) ^ 2 := by positivity
    have hmul : (ε / 2) ^ 2 * (μ k).real {b | ε / 2 ≤ |T_rem k b|} ≤
        ∫ b, (T_rem k b) ^ 2 ∂μ k := by
      calc
        (ε / 2) ^ 2 * (μ k).real {b | ε / 2 ≤ |T_rem k b|}
            = ∫ _ in {b | ε / 2 ≤ |T_rem k b|}, (ε / 2) ^ 2 ∂μ k := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ b in {b | ε / 2 ≤ |T_rem k b|}, (T_rem k b) ^ 2 ∂μ k :=
            setIntegral_mono_on (integrable_const _) Integrable.of_finite.integrableOn
              MeasurableSet.of_discrete fun b hb ↦ by
                rw [← sq_abs (T_rem k b)]
                exact pow_le_pow_left₀ (by positivity) hb 2
        _ ≤ ∫ b, (T_rem k b) ^ 2 ∂μ k :=
            setIntegral_le_integral Integrable.of_finite (.of_forall fun _ ↦ sq_nonneg _)
    rw [inv_pow]
    exact (le_inv_mul_iff₀ hpos).mpr hmul
  exact (measureReal_mono hsub).trans hmeas_le

end PredictableQuadVar

/-! ### 3. Unconditional Lindeberg Condition and Martingale Bernoulli CLT -/

section LindebergAndCLT

private lemma ite_lt_abs_add_sq_le {ε a y : ℝ} (hε : 0 < ε) :
    (if ε < |a + y| then (a + y) ^ 2 else 0) ≤ (8 / ε) * |a| ^ 3 + (16 / ε ^ 2) * y ^ 4 := by
  by_cases hlt : ε < |a + y|
  · simp only [hlt, ↓reduceIte]
    have h1 : (a + y) ^ 2 ≤ (|a| + |y|) ^ 2 := by
      rw [← sq_abs (a + y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a y) 2
    by_cases hya : |y| ≤ |a|
    · have ha_pos : ε < 2 * |a| := hlt.trans_le ((abs_add_le a y).trans (by linarith))
      have hsq : (a + y) ^ 2 ≤ 4 * |a| ^ 2 := by
        calc (a + y) ^ 2 ≤ (|a| + |y|) ^ 2 := h1
          _ ≤ (2 * |a|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * |a| ^ 2 := by ring
      have ha_cub : 4 * |a| ^ 2 ≤ (8 / ε) * |a| ^ 3 := by
        have : 1 ≤ 2 * |a| / ε := (one_le_div hε).mpr ha_pos.le
        calc 4 * |a| ^ 2 = 4 * |a| ^ 2 * 1 := (mul_one _).symm
          _ ≤ 4 * |a| ^ 2 * (2 * |a| / ε) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = (8 / ε) * |a| ^ 3 := by ring
      have hy4 : 0 ≤ (16 / ε ^ 2) * y ^ 4 := by positivity
      linarith
    · have hay : |a| < |y| := lt_of_not_ge hya
      have hy_pos : ε < 2 * |y| := hlt.trans_le ((abs_add_le a y).trans (by linarith))
      have hsq : (a + y) ^ 2 ≤ 4 * y ^ 2 := by
        calc (a + y) ^ 2 ≤ (|a| + |y|) ^ 2 := h1
          _ ≤ (2 * |y|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * |y| ^ 2 := by ring
          _ = 4 * y ^ 2 := by rw [sq_abs]
      have hy_quart : 4 * y ^ 2 ≤ (16 / ε ^ 2) * y ^ 4 := by
        have h1' : ε ^ 2 ≤ 4 * y ^ 2 := by
          calc ε ^ 2 ≤ (2 * |y|) ^ 2 := pow_le_pow_left₀ hε.le hy_pos.le 2
            _ = 4 * y ^ 2 := by rw [mul_pow, sq_abs]; ring
        have : 1 ≤ 4 * y ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr h1'
        calc 4 * y ^ 2 = 4 * y ^ 2 * 1 := (mul_one _).symm
          _ ≤ 4 * y ^ 2 * (4 * y ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = (16 / ε ^ 2) * y ^ 4 := by ring
      have ha3 : 0 ≤ (8 / ε) * |a| ^ 3 := by positivity
      linarith
  · simp only [hlt, ↓reduceIte]
    positivity

/-- **Unconditional Lindeberg condition** for `bernoulliHoeffdingMartingaleDiff` under the
canonical scales `(√(p(1-p)))⁻¹` and `(√(2(p(1-p))^2))⁻¹`. -/
theorem isUncondLindebergArray_bernoulliHoeffding
    {p_lim : ℝ} (hp_pos : 0 < p_lim) (hp_lt : p_lim < 1)
    {N : ℕ → ℕ} {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hp_tend : Tendsto p atTop (𝓝 p_lim))
    {g : (k : ℕ) → Fin (N k) → ℝ} {A : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hCond2 : Tendsto (fun k ↦ ∑ i : Fin (N k), |g k i| ^ 3) atTop (𝓝 0))
    (hCond1A : Tendsto (fun k ↦ graphEdgeFourthMomentSum (A k)) atTop (𝓝 0)) :
    IsUncondLindebergArray
      (fun k j b ↦ bernoulliHoeffdingMartingaleDiff (N k) (p k)
        ((√(p k * (1 - p k)))⁻¹) ((√(2 * (p k * (1 - p k)) ^ 2))⁻¹) (g k) (A k) j b)
      N (fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩) := by
  let q : ℕ → ℝ := fun k ↦ p k * (1 - p k)
  let c₁ : ℕ → ℝ := fun k ↦ (√(q k))⁻¹
  let c₂ : ℕ → ℝ := fun k ↦ (√(2 * (q k) ^ 2))⁻¹
  let μ : (k : ℕ) → Measure (Fin (N k) → Bool) :=
    fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩
  have hq_lim_pos : 0 < p_lim * (1 - p_lim) := mul_pos hp_pos (sub_pos.mpr hp_lt)
  have hq_tend : Tendsto q atTop (𝓝 (p_lim * (1 - p_lim))) :=
    hp_tend.mul (tendsto_const_nhds.sub hp_tend)
  have hc₁_tend : Tendsto c₁ atTop (𝓝 (√(p_lim * (1 - p_lim)))⁻¹) :=
    (Real.continuous_sqrt.tendsto _ |>.comp hq_tend).inv₀ (Real.sqrt_pos.mpr hq_lim_pos).ne'
  have hc₂_tend : Tendsto c₂ atTop (𝓝 (√(2 * (p_lim * (1 - p_lim)) ^ 2))⁻¹) :=
    (Real.continuous_sqrt.tendsto _ |>.comp
      (tendsto_const_nhds.mul (hq_tend.pow 2))).inv₀ (by positivity)
  rw [isUncondLindebergArray_iff]
  intro ε hε
  have hlim1 : Tendsto (fun k ↦ (8 / ε) * |c₁ k| ^ 3 * ∑ i : Fin (N k), |g k i| ^ 3)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul (hc₁_tend.abs.pow 3)).mul hCond2)
  have hlim2 : Tendsto (fun k ↦ (16 / ε ^ 2) * (2 * c₂ k) ^ 4 * q k *
      graphEdgeFourthMomentSum (A k)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hc₂_tend).pow 4)).mul hq_tend).mul hCond1A)
  refine squeeze_zero (fun k ↦ Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg MeasurableSet.of_discrete fun _ _ ↦ sq_nonneg _)
    (fun k ↦ ?_) (by simpa using hlim1.add hlim2)
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    ∫ b in {b | ε < |bernoulliHoeffdingMartingaleDiff
      (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b|},
      (bernoulliHoeffdingMartingaleDiff
        (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j b) ^ 2 ∂μ k) (N k)]
  have hterm (j : Fin (N k)) :
      ∫ b in {b | ε < |bernoulliHoeffdingMartingaleDiff
          (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b|},
          (bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b) ^ 2 ∂μ k ≤
        (8 / ε) * |c₁ k| ^ 3 * |g k j| ^ 3 +
          (16 / ε ^ 2) * (2 * c₂ k) ^ 4 * q k * (∑ u : Fin (N k), (A k j u) ^ 2) ^ 2 := by
    let coef : (Fin (N k) → Bool) → ℝ := fun b ↦
      ∑ u ∈ Finset.univ.filter (fun u : Fin (N k) ↦ u.val < j.val),
        A k j u * bernoulliCentered (p k) (b u)
    let a : Fin (N k) → ℝ := fun u ↦ if u.val < j.val then A k j u else 0
    have hcoef_eq (b : Fin (N k) → Bool) :
        coef b = ∑ u : Fin (N k), a u * bernoulliCentered (p k) (b u) := by
      dsimp only [coef, a]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    have hpt (b : Fin (N k) → Bool) :
        {b | ε < |bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b|}.indicator
          (fun b ↦ (bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b) ^ 2) b ≤
          (8 / ε) * |c₁ k * g k j| ^ 3 + (16 / ε ^ 2) * (2 * c₂ k * coef b) ^ 4 := by
      have hI : |bernoulliCentered (p k) (b j)| ≤ 1 :=
        abs_bernoulliCentered_le_one (hp0 k) (hp1 k) (b j)
      have hIsq : (bernoulliCentered (p k) (b j)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hI
      have hD_eq : bernoulliHoeffdingMartingaleDiff
          (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b =
          (c₁ k * g k j + 2 * c₂ k * coef b) * bernoulliCentered (p k) (b j) := by
        simp only [bernoulliHoeffdingMartingaleDiff_apply, bernoulliHoeffdingPrefixCoef_apply,
          j.isLt, ↓reduceDIte, Fin.eta]
        rfl
      by_cases hb : ε < |bernoulliHoeffdingMartingaleDiff
          (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b|
      · rw [Set.indicator_of_mem hb, hD_eq]
        have hlt2 : ε < |c₁ k * g k j + 2 * c₂ k * coef b| := by
          refine hb.trans_le ?_
          rw [hD_eq, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) hI
        have hsq2 : ((c₁ k * g k j + 2 * c₂ k * coef b) * bernoulliCentered (p k) (b j)) ^ 2 ≤
            (c₁ k * g k j + 2 * c₂ k * coef b) ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) hIsq
        have hite := ite_lt_abs_add_sq_le (a := c₁ k * g k j) (y := 2 * c₂ k * coef b) hε
        simp only [hlt2, ↓reduceIte] at hite
        exact hsq2.trans hite
      · rw [Set.indicator_of_notMem hb]
        positivity
    rw [← integral_indicator MeasurableSet.of_discrete]
    have hint_le :
        ∫ b, {b | ε < |bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b|}.indicator
          (fun b ↦ (bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b) ^ 2) b ∂μ k ≤
          ∫ b, ((8 / ε) * |c₁ k * g k j| ^ 3 +
            (16 / ε ^ 2) * (2 * c₂ k * coef b) ^ 4) ∂μ k :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    refine hint_le.trans ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul]
    have h4 : ∫ b, (2 * c₂ k * coef b) ^ 4 ∂μ k ≤
        (2 * c₂ k) ^ 4 * (q k * (∑ u : Fin (N k), (A k j u) ^ 2) ^ 2) := by
      rw [show (fun b ↦ (2 * c₂ k * coef b) ^ 4) =
          fun b ↦ (2 * c₂ k) ^ 4 * (coef b) ^ 4 by ext b; ring,
        integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) 4)
      have hle4 := integral_sum_mul_bernoulliCentered_pow_four_le (hp0 k) (hp1 k) a
      simp_rw [← hcoef_eq] at hle4
      refine hle4.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 k) (sub_nonneg.mpr (hp1 k))))
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
      refine Finset.sum_le_sum fun u _ ↦ ?_
      dsimp only [a]; split_ifs <;> simp [sq_nonneg]
    have h1_eq : (8 / ε) * |c₁ k * g k j| ^ 3 = (8 / ε) * |c₁ k| ^ 3 * |g k j| ^ 3 := by
      rw [abs_mul, mul_pow]; ring
    calc
      (8 / ε) * |c₁ k * g k j| ^ 3 + (16 / ε ^ 2) * ∫ b, (2 * c₂ k * coef b) ^ 4 ∂μ k
          ≤ (8 / ε) * |c₁ k| ^ 3 * |g k j| ^ 3 +
              (16 / ε ^ 2) * ((2 * c₂ k) ^ 4 * (q k * (∑ u : Fin (N k), (A k j u) ^ 2) ^ 2)) :=
        add_le_add h1_eq.le (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = _ := by ring
  calc
    ∑ j : Fin (N k),
        ∫ b in {b | ε < |bernoulliHoeffdingMartingaleDiff
            (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b|},
            (bernoulliHoeffdingMartingaleDiff
              (N k) (p k) (c₁ k) (c₂ k) (g k) (A k) j.val b) ^ 2 ∂μ k
        ≤ ∑ j : Fin (N k),
            ((8 / ε) * |c₁ k| ^ 3 * |g k j| ^ 3 +
              (16 / ε ^ 2) * (2 * c₂ k) ^ 4 * q k * (∑ u : Fin (N k), (A k j u) ^ 2) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (8 / ε) * |c₁ k| ^ 3 * ∑ j : Fin (N k), |g k j| ^ 3 +
          (16 / ε ^ 2) * (2 * c₂ k) ^ 4 * q k * graphEdgeFourthMomentSum (A k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, graphEdgeFourthMomentSum_def]

/-- **Bernoulli linear-plus-quadratic Hoeffding CLT**: under `p k → p_lim ∈ (0, 1)`, variance
convergence `(∑ i, (g k i)^2) + graphWeightSum2 (A k) (A k) → v`, linear third-moment decay,
edge fourth-moment concentration decay, two-path linear-quadratic decay, and upper-triangular
two-path quadratic decay, `bernoulliHoeffdingStat` with canonical scales `(√(p(1-p)))⁻¹` and
`(√(2(p(1-p))^2))⁻¹` converges in distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_bernoulliHoeffdingStat
    {p_lim : ℝ} (hp_pos : 0 < p_lim) (hp_lt : p_lim < 1) {v : ℝ≥0}
    {N : ℕ → ℕ} {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hp_tend : Tendsto p atTop (𝓝 p_lim))
    {g : (k : ℕ) → Fin (N k) → ℝ} {A : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hA_symm : ∀ k, (A k).IsSymm) (hA_hollow : ∀ k, IsHollowMatrix (A k))
    (hvar : Tendsto (fun k ↦ (∑ i : Fin (N k), (g k i) ^ 2) + graphWeightSum2 (A k) (A k))
      atTop (𝓝 (v : ℝ)))
    (hCond2 : Tendsto (fun k ↦ ∑ i : Fin (N k), |g k i| ^ 3) atTop (𝓝 0))
    (hCond1A : Tendsto (fun k ↦ graphEdgeFourthMomentSum (A k)) atTop (𝓝 0))
    (hCond4A : Tendsto (fun k ↦ ∑ l : Fin (N k), ∑ i : Fin (N k),
      ∑ j ∈ Finset.univ.erase i, |A k i l * A k j l| * |g k i| * |g k j|) atTop (𝓝 0))
    (hTriA : Tendsto (fun k ↦ ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
      (∑ j : Fin (N k), if u₁.val < j.val ∧ u₂.val < j.val then A k u₁ j * A k u₂ j else 0) ^ 2)
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ bernoulliHoeffdingStat (N k) (p k)
        ((√(p k * (1 - p k)))⁻¹) ((√(2 * (p k * (1 - p k)) ^ 2))⁻¹) (g k) (A k))
      atTop (id : ℝ → ℝ) (fun k ↦ bernoulliHomMeasure (Fin (N k)) ⟨p k, hp0 k, hp1 k⟩)
      (gaussianReal 0 v) := by
  have hmda := isMartingaleDiffArray_bernoulliHoeffding N p hp0 hp1
    (fun k ↦ (√(p k * (1 - p k)))⁻¹) (fun k ↦ (√(2 * (p k * (1 - p k)) ^ 2))⁻¹) g A
  have hV_prob := tendsto_measureReal_rowPredictableQuadVar_bernoulliHoeffding
    hp_pos hp_lt hp0 hp1 hp_tend hA_symm hA_hollow hvar hCond2 hCond1A hCond4A hTriA
  have hL := isUncondLindebergArray_bernoulliHoeffding hp_pos hp_lt hp0 hp1 hp_tend hCond2 hCond1A
  have hclt := hmda.tendstoInDistribution_sum_of_uncondLindeberg hV_prob hL HasLaw.id
  have hsum_eq :
      (fun k b ↦ ∑ j ∈ Finset.range (N k),
        bernoulliHoeffdingMartingaleDiff (N k) (p k)
          ((√(p k * (1 - p k)))⁻¹) ((√(2 * (p k * (1 - p k)) ^ 2))⁻¹) (g k) (A k) j b) =
        fun k ↦ bernoulliHoeffdingStat (N k) (p k)
          ((√(p k * (1 - p k)))⁻¹) ((√(2 * (p k * (1 - p k)) ^ 2))⁻¹) (g k) (A k) := by
    ext k b
    exact sum_bernoulliHoeffdingMartingaleDiff_eq (p k) ((√(p k * (1 - p k)))⁻¹)
      ((√(2 * (p k * (1 - p k)) ^ 2))⁻¹) (g k) (hA_symm k) (hA_hollow k) b
  exact hsum_eq ▸ hclt

end LindebergAndCLT

end ProbabilityTheory

end
