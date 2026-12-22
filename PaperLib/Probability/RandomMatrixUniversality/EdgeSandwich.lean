module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeComparison
public import PaperLib.Probability.RandomMatrix.GaussianEdgeLimit

/-!
# Edge Eigenvalue Sandwich and Stage 1--2 Reduction

Provides the deterministic-to-probabilistic eigenvalue counting sandwich and the Stage 1--2
mixture reduction used to assemble Tracy--Widom `TW₂` edge universality:

1. **Measurable top-eigenvalue level sets** (`hermTopEigLeSet`, `isClosed_hermTopEigLeSet`,
   `measurableSet_topEig_le`, `measurable_edgeCutoff_smoothedCount_of_isHermitian`).
2. **Smoothed-count sandwich bounds** (`prob_topEig_le_sub_le_integral_edgeCutoff`,
   `integral_edgeCutoff_le_prob_topEig_le_add`): relate `P(λ_0(A) ≤ E₁ ± l)` to
   `E[gueEdgeCut (smoothedCount A E₁ E₂ η)]` via the Poisson-tail and upper-rigidity probabilities.
3. **Stage 1--2 reduction** (`prob_topEig_H_le_bounds_centeredStage1`,
   `abs_prob_centeredStage1_topEig_le_sub_le`): reduces the top-eigenvalue CDF of `H` to a
   uniform-in-good-`(T, gB)` bound for `edgeEnsembleHypSmallComplCentered`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped BigOperators NNReal ENNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Measurable Top-Eigenvalue Level Sets and Smoothed-Count Measurability -/

/-- Closed Rayleigh-quotient level set `{M | Mᴴ = M ∧ ∀ v, Re(vᴴ M v) ≤ r ‖v‖²}` of Hermitian
matrices whose top eigenvalue is at most `r`. -/
def hermTopEigLeSet (N : ℕ) (r : ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {M | M.IsHermitian ∧
    ∀ v : Fin N → ℂ, (star v ⬝ᵥ M *ᵥ v).re ≤ r * ∑ i : Fin N, ‖v i‖ ^ 2}

/-- `hermTopEigLeSet N r` is closed in `Matrix (Fin N) (Fin N) ℂ`. -/
theorem isClosed_hermTopEigLeSet (N : ℕ) (r : ℝ) : IsClosed (hermTopEigLeSet N r) := by
  have hHerm : IsClosed {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} := by
    let conjLM : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      { toFun := fun M ↦ Mᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun c M ↦ by ext i j; simp [Complex.real_smul] }
    exact isClosed_eq conjLM.continuous_of_finiteDimensional continuous_id
  have hRay (v : Fin N → ℂ) :
      IsClosed {M : Matrix (Fin N) (Fin N) ℂ |
        (star v ⬝ᵥ M *ᵥ v).re ≤ r * ∑ i : Fin N, ‖v i‖ ^ 2} := by
    let rayLM : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ (star v ⬝ᵥ M *ᵥ v).re
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
    exact isClosed_le rayLM.continuous_of_finiteDimensional continuous_const
  have heq : hermTopEigLeSet N r = {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} ∩
      ⋂ v : Fin N → ℂ, {M | (star v ⬝ᵥ M *ᵥ v).re ≤ r * ∑ i : Fin N, ‖v i‖ ^ 2} := by
    ext M; simp [hermTopEigLeSet]
  rw [heq]
  exact hHerm.inter (isClosed_iInter hRay)

/-- Characterization of membership in `hermTopEigLeSet N r` for Hermitian matrices. -/
@[simp] theorem mem_hermTopEigLeSet_iff {N : ℕ} (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (r : ℝ) :
    M ∈ hermTopEigLeSet N r ↔ hM.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig_eq (k : Fin (Fintype.card (Fin N))) : hM.eigenvalues (e k) = hM.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hre_star_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_dot_self (u : Fin N → ℂ) : (star u ⬝ᵥ u).re = ∑ i : Fin N, ‖u i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hre_star_mul (u i)
  constructor
  · intro ⟨_, hray⟩
    let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, by simpa using hN⟩
    let i₀ : Fin N := e k₀
    let v : Fin N → ℂ := (hM.eigenvectorBasis i₀).ofLp
    have hnorm : ∑ i : Fin N, ‖v i‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (hM.eigenvectorBasis i₀)
      rw [hM.eigenvectorBasis.orthonormal.1 i₀, one_pow] at h1
      simpa [v] using h1.symm
    have hdot_self : (star v ⬝ᵥ v).re = 1 := by rw [hre_dot_self, hnorm]
    have hmv : M *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis i₀
    have hray_v := hray v
    rw [hmv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hdot_self, hnorm, mul_one,
      mul_one, heig_eq k₀] at hray_v
    exact hray_v
  · intro hle
    refine ⟨hM, fun v ↦ ?_⟩
    let U : Matrix (Fin N) (Fin N) ℂ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    let w : Fin N → ℂ := Uᴴ *ᵥ v
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
    have hspec : M = (U * Matrix.diagonal fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ := by
      have hs := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
      exact hs
    have hsw : star w = star v ᵥ* U := by
      dsimp only [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hquad : star v ⬝ᵥ M *ᵥ v = ∑ i : Fin N, (hM.eigenvalues i : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← hsw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, w]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hre_quad : (star v ⬝ᵥ M *ᵥ v).re = ∑ i : Fin N, hM.eigenvalues i * ‖w i‖ ^ 2 := by
      rw [hquad, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.re_ofReal_mul, hre_star_mul]
    have hnorm_w : ∑ i : Fin N, ‖w i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
      rw [← hre_dot_self w, ← hre_dot_self v]
      congr 1
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [hre_quad, ← hnorm_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi_le : hM.eigenvalues i ≤ hM.eigenvalues₀ ⟨0, by simpa using hN⟩ := by
      rw [← e.apply_symm_apply i, heig_eq]
      exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact hi_le.trans hle

/-- Measurability of `{x | λ_0(A x) ≤ r}` for any measurable Hermitian-valued matrix map `A`. -/
theorem measurableSet_topEig_le {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 0 < N)
    {A : α → Matrix (Fin N) (Fin N) ℂ} (hAm : Measurable A) (hA : ∀ x, (A x).IsHermitian)
    (r : ℝ) :
    MeasurableSet {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} := by
  have heq : {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} =
      A ⁻¹' hermTopEigLeSet N r := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_hermTopEigLeSet_iff hN (hA x)]
  rw [heq]
  exact (isClosed_hermTopEigLeSet N r).measurableSet.preimage hAm

/-- Measurability of `x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η)` for any measurable
Hermitian-valued matrix map `A` (`η ≠ 0`). -/
theorem measurable_edgeCutoff_smoothedCount_of_isHermitian {α : Type*} [MeasurableSpace α]
    {N : ℕ} {A : α → Matrix (Fin N) (Fin N) ℂ} (hAm : Measurable A)
    (hA : ∀ x, (A x).IsHermitian) {E₁ E₂ η : ℝ} (hη : η ≠ 0) :
    Measurable fun x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η) := by
  let ψ : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun M ↦ gueEdgeCut (smoothedCount (hermOfCoord (gueHCoord M) + 0) E₁ E₂ η)
  have hcont_hc : Continuous (gueHCoord (N := N)) := by
    refine continuous_pi fun p ↦ ?_
    simp_rw [gueHCoord_def]
    split_ifs
    · exact Complex.continuous_re.comp ((continuous_apply p.2).comp (continuous_apply p.1))
    · exact Complex.continuous_im.comp ((continuous_apply p.1).comp (continuous_apply p.2))
  have hcont_ψ : Continuous ψ :=
    (continuous_and_integrable_edgeCutoff_smoothedCount 0 Matrix.isHermitian_zero E₁ E₂ hη).1.comp
      hcont_hc
  have heq : (fun x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η)) = ψ ∘ A := by
    funext x
    simp only [ψ, Function.comp_apply, hermOfCoord_hermCoord (hA x), add_zero]
  rw [heq]
  exact hcont_ψ.measurable.comp hAm

/-! ### Section 2: Deterministic-to-Probabilistic Smoothed-Count Sandwich Bounds -/

/-- Lower sandwich inequality:
`P(λ_0(A) ≤ E₁ - l) - P(tail > 1/3) ≤ E[gueEdgeCut (smoothedCount A E₁ E₂ η)]`. -/
theorem prob_topEig_le_sub_le_integral_edgeCutoff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {A : α → Matrix (Fin N) (Fin N) ℂ} (hAm : Measurable A) (hA : ∀ x, (A x).IsHermitian)
    {E₁ E₂ η l w : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) (hl : 0 < l) (hlw : l ≤ w) :
    μ.real {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ - l} -
      μ.real {x | 1 / 3 < (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
        (((A x - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im} ≤
      ∫ x, gueEdgeCut (smoothedCount (A x) E₁ E₂ η) ∂μ := by
  let Good := {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ - l}
  let BadTail := {x | 1 / 3 < (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
    (((A x - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im}
  have hGood_m : MeasurableSet Good := measurableSet_topEig_le hN hAm hA (E₁ - l)
  have hBad_m : MeasurableSet BadTail := by
    have htr_m : Measurable fun x ↦ (((A x - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im :=
      (measurable_trace_inv_im ((E₁ : ℂ) + (w : ℂ) * I)).comp hAm
    exact measurableSet_lt measurable_const (measurable_const.mul htr_m)
  have hDiff_m : MeasurableSet (Good \ BadTail) := hGood_m.diff hBad_m
  have hF_m : Measurable fun x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η) :=
    measurable_edgeCutoff_smoothedCount_of_isHermitian hAm hA hη.ne'
  have hF_int : Integrable (fun x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η)) μ :=
    Integrable.of_bound hF_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      have h := edgeCutoff_mem_Icc (smoothedCount (A x) E₁ E₂ η)
      rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hind_int : Integrable (Set.indicator (Good \ BadTail) (1 : α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hDiff_m
  have hpt : ∀ x, Set.indicator (Good \ BadTail) (1 : α → ℝ) x ≤
      gueEdgeCut (smoothedCount (A x) E₁ E₂ η) := fun x ↦ by
    by_cases hx : x ∈ Good \ BadTail
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hle : (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
          (((A x - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im ≤ 1 / 3 :=
        not_lt.mp hx.2
      rw [edgeCutoff_smoothedCount_eq_one hN (hA x) hE hη hl hlw hx.1 hle]
    · rw [Set.indicator_of_notMem hx]
      exact (edgeCutoff_mem_Icc _).1
  have hmono : μ.real (Good \ BadTail) ≤ ∫ x, gueEdgeCut (smoothedCount (A x) E₁ E₂ η) ∂μ := by
    rw [← integral_indicator_one hDiff_m]
    exact integral_mono hind_int hF_int hpt
  have hsub : Good ⊆ (Good \ BadTail) ∪ BadTail := fun x hx ↦ by
    by_cases hb : x ∈ BadTail
    · exact Or.inr hb
    · exact Or.inl ⟨hx, hb⟩
  have hprob_sub : μ.real Good ≤ μ.real (Good \ BadTail) + μ.real BadTail :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

/-- Upper sandwich inequality:
`E[gueEdgeCut (smoothedCount A E₁ E₂ η)] ≤ P(λ_0(A) ≤ E₁ + l) + P(λ_0(A) > E₂ - l)`. -/
theorem integral_edgeCutoff_le_prob_topEig_le_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {A : α → Matrix (Fin N) (Fin N) ℂ} (hAm : Measurable A) (hA : ∀ x, (A x).IsHermitian)
    {E₁ E₂ η l : ℝ} (hη : 0 < η) (hl : 0 < l) (hscale : (2 / Real.pi) * (η / l) ≤ 1 / 3) :
    ∫ x, gueEdgeCut (smoothedCount (A x) E₁ E₂ η) ∂μ ≤
      μ.real {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ + l} +
      μ.real {x | E₂ - l < (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩} := by
  let GoodLe := {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ + l}
  let BadRig := {x | E₂ - l < (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩}
  have hGood_m : MeasurableSet GoodLe := measurableSet_topEig_le hN hAm hA (E₁ + l)
  have hBad_m : MeasurableSet BadRig := by
    have hcomp : BadRig = {x | (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₂ - l}ᶜ := by
      ext x; simp [BadRig]
    rw [hcomp]
    exact (measurableSet_topEig_le hN hAm hA (E₂ - l)).compl
  have hU_m : MeasurableSet (GoodLe ∪ BadRig) := hGood_m.union hBad_m
  have hF_m : Measurable fun x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η) :=
    measurable_edgeCutoff_smoothedCount_of_isHermitian hAm hA hη.ne'
  have hF_int : Integrable (fun x ↦ gueEdgeCut (smoothedCount (A x) E₁ E₂ η)) μ :=
    Integrable.of_bound hF_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      have h := edgeCutoff_mem_Icc (smoothedCount (A x) E₁ E₂ η)
      rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hind_int : Integrable (Set.indicator (GoodLe ∪ BadRig) (1 : α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hU_m
  have hpt : ∀ x, gueEdgeCut (smoothedCount (A x) E₁ E₂ η) ≤
      Set.indicator (GoodLe ∪ BadRig) (1 : α → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ GoodLe ∪ BadRig
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (edgeCutoff_mem_Icc _).2
    · rw [Set.indicator_of_notMem hx]
      have hnot1 : ¬ (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ + l :=
        fun h ↦ hx (Or.inl h)
      have hnot2 : ¬ E₂ - l < (hA x).eigenvalues₀ ⟨0, by simpa using hN⟩ :=
        fun h ↦ hx (Or.inr h)
      rw [edgeCutoff_smoothedCount_eq_zero hN (hA x) hη hl (le_of_lt (not_le.mp hnot1))
        (not_lt.mp hnot2) hscale]
  calc ∫ x, gueEdgeCut (smoothedCount (A x) E₁ E₂ η) ∂μ
      ≤ ∫ x, Set.indicator (GoodLe ∪ BadRig) (1 : α → ℝ) x ∂μ := integral_mono hF_int hind_int hpt
    _ = μ.real (GoodLe ∪ BadRig) := integral_indicator_one hU_m
    _ ≤ μ.real GoodLe + μ.real BadRig := measureReal_union_le _ _

/-! ### Section 3: Stage 1 Truncation and Stage 2 Mixture Reduction -/

/-- Stage 1 truncation and recentering comparison for the top-eigenvalue CDF of `H` versus
`centeredStage1 ε P H`. -/
theorem prob_topEig_H_le_bounds_centeredStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (r : ℝ) :
    let Δ : ℝ := 2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - min ε 1 / 8)
    let p_tr : ℝ := 2 * (M + 1) * (N : ℝ) ^ (-min ε 1 / 8)
    P.real {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤
        r - Δ} - p_tr ≤
      P.real {ω | (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} ∧
    P.real {ω | (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} ≤
      P.real {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤
        r + Δ} + p_tr := by
  intro Δ p_tr
  have htr : P.real {ω | H ω ≠ truncStage1 ε H ω} ≤ p_tr :=
    prob_ne_truncStage1_le hN hε hM hW hmem hmom
  have hdiff (ω : Ω) :
      |(isHermitian_truncStage1 ε H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ -
          (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ ⟨0, by simpa using hN⟩| ≤ Δ :=
    abs_eigenvalues₀_truncStage1_sub_centeredStage1_le hN hε hM hW hmem hmom ω
      ⟨0, by simpa using hN⟩
  have heq_eig (ω : Ω) (heq : H ω = truncStage1 ε H ω) :
      (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ =
        (isHermitian_truncStage1 ε H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ := by
    have hmem_iff (t : ℝ) :
        (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ t ↔
          (isHermitian_truncStage1 ε H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ t := by
      rw [← mem_hermTopEigLeSet_iff hN (hW.isHermitian ω) t,
        ← mem_hermTopEigLeSet_iff hN (isHermitian_truncStage1 ε H ω) t, heq]
    exact le_antisymm ((hmem_iff _).mpr le_rfl) ((hmem_iff _).mp le_rfl)
  constructor
  · have hsub : {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ r - Δ} ⊆
        {ω | (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} ∪
          {ω | H ω ≠ truncStage1 ε H ω} := fun ω hω ↦ by
      by_cases heq : H ω = truncStage1 ε H ω
      · left
        change (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r
        rw [heq_eig ω heq]
        linarith [(abs_le.mp (hdiff ω)).2, show (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ r - Δ from hω]
      · exact Or.inr heq
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)
    linarith
  · have hsub : {ω | (hW.isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} ⊆
        {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ r + Δ} ∪
          {ω | H ω ≠ truncStage1 ε H ω} := fun ω hω ↦ by
      by_cases heq : H ω = truncStage1 ε H ω
      · left
        change (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r + Δ
        have h1 : (isHermitian_truncStage1 ε H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r := by
          rw [← heq_eig ω heq]; exact hω
        linarith [(abs_le.mp (hdiff ω)).1]
      · exact Or.inr heq
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)
    linarith

/-- Stage 2 mixture reduction specialized to the top-eigenvalue CDF of `centeredStage1 ε P H`:
reduces `|P(λ_0(centeredStage1) ≤ r) - L|` directly to a uniform bound over all good `(T, gB)`
instantiations `E := edgeEnsembleHypSmallComplCentered ...`. -/
theorem abs_prob_centeredStage1_topEig_le_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hsym : IsComplexHermitianEnsemble H P)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    {r L η_err : ℝ} (hη : 0 ≤ η_err)
    (hgood : ∀ (T : Finset (Fin N × Fin N)) (hG : GoodGraph N ε T)
      (gB : Fin N × Fin N → ℝ) (hBN : GoodBlockNorms N ε T gB)
      (hB0 : ∀ p ∉ blockCoords T, gB p = 0),
      let E := edgeEnsembleHypSmallComplCentered hN hε hM hW hsym hmem hmom hNlarge hG hBN hB0
      |(Measure.pi E.ν).real {g | (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} -
        L| ≤ η_err) :
    |P.real {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} -
        L| ≤
      η_err + 2 * (1 + |L|) * (600100 * (M + 1) ^ 3 * (N : ℝ) ^ (-min ε 1 / 24)) := by
  let F : Matrix (Fin N) (Fin N) ℂ → ℝ := Set.indicator (hermTopEigLeSet N r) 1
  have hS_m : MeasurableSet (hermTopEigLeSet N r) := (isClosed_hermTopEigLeSet N r).measurableSet
  have hFm : Measurable F := measurable_const.indicator hS_m
  have hC : 0 ≤ 1 + |L| := by positivity
  have hL : |L| ≤ 1 + |L| := by linarith
  have hFb : ∀ A, ‖F A‖ ≤ 1 + |L| := fun A ↦ by
    dsimp only [F]
    by_cases hA : A ∈ hermTopEigLeSet N r
    · rw [Set.indicator_of_mem hA, Pi.one_apply, norm_one]; linarith [abs_nonneg L]
    · rw [Set.indicator_of_notMem hA, norm_zero]; exact hC
  have hm_H := ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hmeas_c : Measurable (centeredStage1 ε P H) := by
    have heq : centeredStage1 ε P H =
        hermOfCoord ∘ fun ω p ↦ gueHCoord (centeredStage1 ε P H ω) p := by
      funext ω; exact (hermOfCoord_hermCoord (isHermitian_centeredStage1 ε P H ω)).symm
    rw [heq]
    exact (measurable_hermOfCoord N).comp
      (measurable_pi_iff.mpr fun p ↦ measurable_hermCoord_centeredStage1 ε P hm_H p)
  have hLHS : ∫ ω, F (centeredStage1 ε P H ω) ∂P =
      P.real {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
        ⟨0, by simpa using hN⟩ ≤ r} := by
    have hset : {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ r} = centeredStage1 ε P H ⁻¹' hermTopEigLeSet N r := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage,
        mem_hermTopEigLeSet_iff hN (isHermitian_centeredStage1 ε P H ω)]
    have hind : (fun ω ↦ F (centeredStage1 ε P H ω)) =
        Set.indicator {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ r} (1 : Ω → ℝ) := by
      funext ω
      by_cases hω : (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r
      · have h1 : centeredStage1 ε P H ω ∈ hermTopEigLeSet N r :=
          (mem_hermTopEigLeSet_iff hN (isHermitian_centeredStage1 ε P H ω) r).mpr hω
        have h2 : ω ∈ {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
            ⟨0, by simpa using hN⟩ ≤ r} := hω
        simp only [F, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
      · have h1 : centeredStage1 ε P H ω ∉ hermTopEigLeSet N r := fun hm ↦
          hω ((mem_hermTopEigLeSet_iff hN (isHermitian_centeredStage1 ε P H ω) r).mp hm)
        have h2 : ω ∉ {ω | (isHermitian_centeredStage1 ε P H ω).eigenvalues₀
            ⟨0, by simpa using hN⟩ ≤ r} := hω
        simp only [F, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hind, integral_indicator_one (measurableSet_topEig_le hN hmeas_c
      (isHermitian_centeredStage1 ε P H) r)]
  rw [← hLHS]
  refine abs_integral_centeredStage1_sub_le hN hε hM hW hsym hmem hmom hC hη hFm hFb hL
    fun T _ hG gB hBN hB0 _ _ ↦ ?_
  have hprob : ∀ p, IsProbabilityMeasure (coordLawStage1 ε P H p) :=
    isProbabilityMeasure_coordLawStage1 ε hW
  rw [@integral_smallComplMeasure_eq_centered N (coordLawStage1 ε P H) hprob
    (stage2Cutoff N ε) T F hFm (hermOfCoord gB)]
  let E := edgeEnsembleHypSmallComplCentered hN hε hM hW hsym hmem hmom hNlarge hG hBN hB0
  have hν_eq : smallComplCenteredMeasure (coordLawStage1 ε P H) (stage2Cutoff N ε) T =
      Measure.pi E.ν := by
    rw [smallComplCenteredMeasure_def, edgeEnsembleHypSmallComplCentered_ν]
  have hmat_eq (g : Fin N × Fin N → ℝ) :
      hermOfCoord g + (hermOfCoord gB +
        smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T) = E.mat g := by
    rw [EdgeEnsembleHyp.mat_def, edgeEnsembleHypSmallComplCentered_B,
      edgeEnsembleHypSmallComplCentered_M₂]
  have hmeas_mat : Measurable (E.mat) := by
    have hc : Continuous fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g + (E.B + E.M₂) :=
      (continuous_hermOfCoord N).add continuous_const
    have heq : E.mat = fun g ↦ hermOfCoord g + (E.B + E.M₂) :=
      funext fun g ↦ EdgeEnsembleHyp.mat_def E g
    rw [heq]; exact hc.measurable
  have hind_E : (fun g ↦ F (hermOfCoord g + (hermOfCoord gB +
        smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T))) =
      Set.indicator {g | (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r}
        (1 : (Fin N × Fin N → ℝ) → ℝ) := by
    funext g
    rw [hmat_eq g]
    by_cases hg : (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r
    · have h1 : E.mat g ∈ hermTopEigLeSet N r :=
        (mem_hermTopEigLeSet_iff hN (E.isHermitian_mat g) r).mpr hg
      have h2 : g ∈ {g | (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} := hg
      simp only [F, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
    · have h1 : E.mat g ∉ hermTopEigLeSet N r := fun hm ↦
        hg ((mem_hermTopEigLeSet_iff hN (E.isHermitian_mat g) r).mp hm)
      have h2 : g ∉ {g | (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} := hg
      simp only [F, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hν_eq, hind_E, integral_indicator_one (measurableSet_topEig_le hN hmeas_mat
    E.isHermitian_mat r)]
  exact hgood T hG gB hBN hB0

/-! ### Section 4: Comparison Error Asymptotic Aggregation -/

/-- Aggregates the eight error terms produced by `abs_integral_edgeComparison_le` at the canonical
edge scales `η = N^{-2/3 - e₀/32}` and `β = N^{-1/3 + e₀/20}` into `η_err / 4`. -/
theorem edge_comp_rhs_le {N : ℕ} {ε C_M C_v C_4 c' η_err : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4) (hc' : 0 < c')
    (hcomp1_le : (2 * (1 + 2 * (max C_4 (6 * c' ^ 2 + 1) + max C_v (2 * c' + 1)) *
      (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) + 14) * (N : ℝ) ^ (-7 : ℝ) ≤ η_err / 8)
    (hcomp2_le : (4096 * edgeCutoffDerivMax * max C_v (2 * c' + 1) * 3 +
      4096 * edgeCutoffDerivMax * max C_v (2 * c' + 1) * 197 +
      80000000 * edgeCutoffDerivMax *
        (2 * max C_4 (6 * c' ^ 2 + 1) + max C_v (2 * c' + 1)) * (19001 + Real.sqrt C_M) +
      4000000000 * edgeCutoffDerivMax * max C_4 (6 * c' ^ 2 + 1) * 3 +
      2 * (max C_4 (6 * c' ^ 2 + 1) + max C_v (2 * c' + 1)) * (12 * edgeCutoffDerivMax) *
        (16 * Real.sqrt (20 * C_M) + 2 * C_M) +
      57344 * edgeCutoffDerivMax * c' +
      6 * gaussTailConst * c' ^ 12) * (N : ℝ) ^ (-min ε 1 / 20) ≤ η_err / 8) :
    let e₀ := min ε 1
    let C_v' := max C_v (2 * c' + 1)
    let C_4' := max C_4 (6 * c' ^ 2 + 1)
    let η := (N : ℝ) ^ (-(2 : ℝ) / 3 - e₀ / 32)
    let β := (N : ℝ) ^ (-(1 : ℝ) / 3 + e₀ / 20)
    (2 * (N : ℝ) ^ 2 *
        (1 + (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
          (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))) +
        14 * (N : ℝ) ^ ((2 : ℝ) / 3 - e₀ / 8)) * (N : ℝ) ^ (-10 : ℝ) +
      4096 * edgeCutoffDerivMax * C_v' * (β + 2 * (N : ℝ) ^ (-3 * e₀ / 8)) +
      4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 4) *
        (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * e₀ / 32) +
          (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 + Real.sqrt C_M / (N : ℝ)) +
      4000000000 * edgeCutoffDerivMax * C_4' * (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8)) +
      (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (20 * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) + 2 * C_M) +
      57344 * edgeCutoffDerivMax * c' * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8) +
      6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) ≤ η_err / 4 := by
  intro e₀ C_v' C_4' η β
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have he₀ : 0 < e₀ := lt_min hε zero_lt_one
  have he₀_le : e₀ ≤ 1 := min_le_right ε 1
  have hC_v' : 0 < C_v' := lt_max_of_lt_left hC_v
  have hC_4' : 0 < C_4' := lt_max_of_lt_left hC_4
  have hMd : 0 < edgeCutoffDerivMax := edgeCutoffDerivMax_pos
  have hgt : 0 ≤ gaussTailConst := gaussTailConst_pos.le
  set K_comp1 : ℝ := 2 * (1 + 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) + 14
  set K_comp2 : ℝ := 4096 * edgeCutoffDerivMax * C_v' * 3 +
    4096 * edgeCutoffDerivMax * C_v' * 197 +
    80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (19001 + Real.sqrt C_M) +
    4000000000 * edgeCutoffDerivMax * C_4' * 3 +
    2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax) * (16 * Real.sqrt (20 * C_M) + 2 * C_M) +
    57344 * edgeCutoffDerivMax * c' +
    6 * gaussTailConst * c' ^ 12
  have hKM_eq : 2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N) =
      2 * (C_4' + C_v') * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [div_eq_mul_inv, mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
      ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 2; ring
  have hη_inv : η⁻¹ = (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32) := by
    dsimp only [η]; rw [← Real.rpow_neg hNpos.le]; congr 1; ring
  have hL_le : (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
        (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η)) ≤
      2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2) * (N : ℝ) := by
    rw [hKM_eq, div_eq_mul_inv _ η, hη_inv]
    have hpow : (N : ℝ) ^ (-(3 : ℝ) / 2) * ((N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32)) ≤
        (N : ℝ) := by
      have heq : (N : ℝ) ^ (-(3 : ℝ) / 2) * ((N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32)) =
          (N : ℝ) ^ ((1 : ℝ) / 6 + e₀ / 32) := by
        conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
      rw [heq]; conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2) by positivity)
    calc (2 * (C_4' + C_v') * (N : ℝ) ^ (-(3 : ℝ) / 2)) *
          (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32)))
        = 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2) *
            ((N : ℝ) ^ (-(3 : ℝ) / 2) * ((N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32))) := by ring
      _ ≤ 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2) * (N : ℝ) := hmul
  have hPart1 : (2 * (N : ℝ) ^ 2 *
        (1 + (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
          (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))) +
        14 * (N : ℝ) ^ ((2 : ℝ) / 3 - e₀ / 8)) * (N : ℝ) ^ (-10 : ℝ) ≤
      K_comp1 * (N : ℝ) ^ (-7 : ℝ) := by
    have hN23 : (N : ℝ) ^ ((2 : ℝ) / 3 - e₀ / 8) ≤ (N : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hN2_N3 : (N : ℝ) ^ 2 * (N : ℝ) = (N : ℝ) ^ (3 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by norm_cast]
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    have hbra : 2 * (N : ℝ) ^ 2 *
          (1 + (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
            (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))) +
          14 * (N : ℝ) ^ ((2 : ℝ) / 3 - e₀ / 8) ≤ K_comp1 * (N : ℝ) ^ (3 : ℝ) := by
      have hA : 1 + (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
            (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η)) ≤
          (1 + 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) * (N : ℝ) := by
        rw [add_mul, one_mul]; linarith
      have hB := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * (N : ℝ) ^ 2 by positivity)
      have hB' : 2 * (N : ℝ) ^ 2 *
            ((1 + 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) * (N : ℝ)) =
          2 * (1 + 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) *
            (N : ℝ) ^ (3 : ℝ) := by rw [← hN2_N3]; ring
      have hK1 : K_comp1 * (N : ℝ) ^ (3 : ℝ) =
          2 * (1 + 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) *
            (N : ℝ) ^ (3 : ℝ) + 14 * (N : ℝ) ^ (3 : ℝ) := by dsimp only [K_comp1]; ring
      rw [hB'] at hB; rw [hK1]; linarith [hB, hN23]
    calc _ ≤ (K_comp1 * (N : ℝ) ^ (3 : ℝ)) * (N : ℝ) ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hbra (by positivity)
      _ = K_comp1 * (N : ℝ) ^ (-7 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
  have hβ_le_e : β ≤ (N : ℝ) ^ (-e₀ / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hT1 : β + 2 * (N : ℝ) ^ (-3 * e₀ / 8) ≤ 3 * (N : ℝ) ^ (-e₀ / 20) := by
    have h1 : (N : ℝ) ^ (-3 * e₀ / 8) ≤ (N : ℝ) ^ (-e₀ / 20) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hT5 : β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8) ≤ 3 * (N : ℝ) ^ (-e₀ / 20) := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8) ≤ (N : ℝ) ^ (-e₀ / 20) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hT3 : (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 4) * (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) ≤
      197 * (N : ℝ) ^ (-e₀ / 20) := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 4) ≤ (N : ℝ) ^ (-e₀ / 20) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 4) * ((N : ℝ) ^ ((2 : ℝ) / 3) * β) ≤
        (N : ℝ) ^ (-e₀ / 20) := by
      dsimp only [β]
      rw [← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [mul_add]; linarith
  have hT4 : 19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * e₀ / 32) +
        (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 + Real.sqrt C_M / (N : ℝ) ≤
      (19001 + Real.sqrt C_M) * (N : ℝ) ^ (-e₀ / 20) := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * e₀ / 32) ≤ (N : ℝ) ^ (-e₀ / 20) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 ≤ (N : ℝ) ^ (-e₀ / 20) := by
      dsimp only [β]
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    have h3 : Real.sqrt C_M / (N : ℝ) ≤ Real.sqrt C_M * (N : ℝ) ^ (-e₀ / 20) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (Real.sqrt_nonneg _)
    rw [add_mul]; linarith
  have hT6 : (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (20 * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) + 2 * C_M) ≤
      (2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax) *
        (16 * Real.sqrt (20 * C_M) + 2 * C_M)) * (N : ℝ) ^ (-e₀ / 20) := by
    rw [hKM_eq, div_eq_mul_inv _ η, hη_inv]
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) :=
      Real.one_le_rpow hN1 (by linarith)
    have hbr : 16 * Real.sqrt (20 * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) + 2 * C_M ≤
        (16 * Real.sqrt (20 * C_M) + 2 * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) := by
      rw [add_mul]; nlinarith [h2, hC_M]
    have hpow : (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32) *
        (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) ≤ (N : ℝ) ^ (-e₀ / 20) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc _ ≤ (2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax) *
            (16 * Real.sqrt (20 * C_M) + 2 * C_M)) *
            ((N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32) *
              (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12)) := by
          have hc : 0 ≤ 2 * (C_4' + C_v') * (N : ℝ) ^ (-(3 : ℝ) / 2) *
              (12 * edgeCutoffDerivMax * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hbr hc
          calc _ ≤ 2 * (C_4' + C_v') * (N : ℝ) ^ (-(3 : ℝ) / 2) *
                (12 * edgeCutoffDerivMax * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 32)) *
                ((16 * Real.sqrt (20 * C_M) + 2 * C_M) *
                  (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12)) := hmul
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hT7 : (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8) ≤ (N : ℝ) ^ (-e₀ / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hT8 : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-e₀ / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hPart2 :
      4096 * edgeCutoffDerivMax * C_v' * (β + 2 * (N : ℝ) ^ (-3 * e₀ / 8)) +
      4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 4) *
        (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * e₀ / 32) +
          (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 + Real.sqrt C_M / (N : ℝ)) +
      4000000000 * edgeCutoffDerivMax * C_4' * (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8)) +
      (2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (20 * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - e₀ / 12) + 2 * C_M) +
      57344 * edgeCutoffDerivMax * c' * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 8) +
      6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) ≤
      K_comp2 * (N : ℝ) ^ (-e₀ / 20) := by
    have hm1 := mul_le_mul_of_nonneg_left hT1
      (show 0 ≤ 4096 * edgeCutoffDerivMax * C_v' by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hT3
      (show 0 ≤ 4096 * edgeCutoffDerivMax * C_v' by positivity)
    have hm3 := mul_le_mul_of_nonneg_left hT4
      (show 0 ≤ 80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') by positivity)
    have hm4 := mul_le_mul_of_nonneg_left hT5
      (show 0 ≤ 4000000000 * edgeCutoffDerivMax * C_4' by positivity)
    have hm7 := mul_le_mul_of_nonneg_left hT7
      (show 0 ≤ 57344 * edgeCutoffDerivMax * c' by positivity)
    have hm8 := mul_le_mul_of_nonneg_left hT8
      (show 0 ≤ 6 * gaussTailConst * c' ^ 12 by positivity)
    have hm2' : 4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - e₀ / 4) *
          (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) ≤
        4096 * edgeCutoffDerivMax * C_v' * (197 * (N : ℝ) ^ (-e₀ / 20)) := by
      rwa [mul_assoc]
    have hK2 : K_comp2 * (N : ℝ) ^ (-e₀ / 20) =
        4096 * edgeCutoffDerivMax * C_v' * (3 * (N : ℝ) ^ (-e₀ / 20)) +
        4096 * edgeCutoffDerivMax * C_v' * (197 * (N : ℝ) ^ (-e₀ / 20)) +
        80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
          ((19001 + Real.sqrt C_M) * (N : ℝ) ^ (-e₀ / 20)) +
        4000000000 * edgeCutoffDerivMax * C_4' * (3 * (N : ℝ) ^ (-e₀ / 20)) +
        (2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax) *
          (16 * Real.sqrt (20 * C_M) + 2 * C_M)) * (N : ℝ) ^ (-e₀ / 20) +
        57344 * edgeCutoffDerivMax * c' * (N : ℝ) ^ (-e₀ / 20) +
        6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-e₀ / 20) := by
      dsimp only [K_comp2]; ring
    linarith
  linarith [hPart1, hPart2, hcomp1_le, hcomp2_le]

end

end

end ProbabilityTheory
