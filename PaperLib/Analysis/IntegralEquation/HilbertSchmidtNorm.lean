module

public import PaperLib.Analysis.IntegralEquation.Compact
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Exact Hilbert–Schmidt Norm Identities, Spectral Multiplicity Bounds, and Isometric Reduction

For $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, $(X, \mu)$, and $s$-finite $(Y, \nu)$ with
separable $L^2(\nu)$ (or any countable Hilbert basis $b$), Parseval's identity and Tonelli's
theorem give $E_b(\mathcal{T}_K) = \|K\|_{L^2}^2$ and
$\|\mathcal{T}_K\|_{\mathrm{HS}} = \|K\|_{L^2}$.
Diagonalizing a Hilbert–Schmidt or compact self-adjoint operator yields $\|T\|_{\mathrm{HS}}^2 =
\sum_i \lambda_i^2$, Chebyshev's multiplicity bound $\sum_{\mu > c} \dim \ker(T - \mu I)\,c^2 \le
\|T\|_{\mathrm{HS}}^2$ (strict when $T \neq 0$), and Rayleigh–Ritz attainment of $\|T\|$ when
$T \ge 0$. Across a linear isometry $J \colon G \to H$ with $Q J = J M$ and
$\mathrm{ran}(Q) \subseteq \mathrm{ran}(J)$, self-adjointness, nonnegativity, compactness, nonzero
eigenspaces, operator norms, and Hilbert–Schmidt norms transfer between $Q$ and $M$.

## Main declarations

- `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq`,
  `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_separable`,
  `MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq`.
- `ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_sq_of_eigenbasis`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis`,
  `ContinuousLinearMap.finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top`,
  `ContinuousLinearMap.card_eigenbasis_gt_mul_sq_le_sq_hilbertSchmidtNorm`,
  `ContinuousLinearMap.card_eigenbasis_gt_mul_sq_lt_sq_hilbertSchmidtNorm`,
  `ContinuousLinearMap.finite_eigenvalues_gt_of_isCompactOperator`,
  `ContinuousLinearMap.sum_finrank_eigenspace_gt_mul_sq_le_sq_hilbertSchmidtNorm`,
  `ContinuousLinearMap.sum_finrank_eigenspace_gt_mul_sq_lt_sq_hilbertSchmidtNorm`,
  `ContinuousLinearMap.sum_finrank_eigenspace_gt_one_lt_sq_hilbertSchmidtNorm`.
- `ContinuousLinearMap.opNorm_eq_sSup_re_inner`,
  `ContinuousLinearMap.exists_eigenvector_opNorm_of_ne_zero`,
  `ContinuousLinearMap.exists_eigenvalue_gt_iff_lt_opNorm`.
- `ContinuousLinearMap.isSelfAdjoint_of_isometry_conj`,
  `ContinuousLinearMap.inner_nonneg_of_isometry_conj`,
  `ContinuousLinearMap.isCompactOperator_of_isometry_conj`,
  `ContinuousLinearMap.eigenspaceEquivOfIsometryConj`,
  `ContinuousLinearMap.eigenspaceEquivOfIsometryConj_def`,
  `ContinuousLinearMap.eigenspaceEquivOfIsometryConj_apply`,
  `ContinuousLinearMap.eigenspaceEquivOfIsometryConj_symm_apply`,
  `ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj`,
  `ContinuousLinearMap.eigenspace_ne_bot_iff_of_isometry_conj`,
  `ContinuousLinearMap.opNorm_eq_of_isometry_conj`,
  `ContinuousLinearMap.hilbertSchmidtNorm_eq_of_isometry_conj`.
- `MeasureTheory.hilbertSchmidtNorm_unitIcc_const_one`,
  `MeasureTheory.sum_finrank_eigenspace_gt_one_lt_unitIcc_two_smul`,
  `ContinuousLinearMap.exists_euclidean_fin_two_opNorm_lt_hilbertSchmidtNorm`.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Exact Hilbert–Schmidt energy and norm of $L^2$ integral operators -/

section ExactHilbertSchmidtNorm

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem enorm_sq_eq_lintegral_enorm_sq' {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} (f : Lp 𝕜 2 ρ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ := by
  have h : ‖f‖ₑ = eLpNorm f 2 ρ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private theorem tsum_enorm_sq_integral_kernel_mul {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) {f : β → 𝕜} (hf : MemLp f 2 ν) :
    ∑' i, ‖∫ y, f y * b i y ∂ν‖ₑ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν := by
  let k : Lp 𝕜 2 ν := hf.star.toLp (star f)
  have hinner : ∀ i : ι, ⟪k, b i⟫_𝕜 = ∫ y, f y * b i y ∂ν := fun i ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.star.coeFn_toLp] with y hy
    rw [hy, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  calc ∑' i, ‖∫ y, f y * b i y ∂ν‖ₑ ^ 2
      = ∑' i, ‖⟪b i, k⟫_𝕜‖ₑ ^ 2 := tsum_congr fun i ↦ by
          rw [← hinner i, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]
    _ = ‖k‖ₑ ^ 2 := b.tsum_eNorm_inner_sq k
    _ = ∫⁻ y, ‖k y‖ₑ ^ 2 ∂ν := enorm_sq_eq_lintegral_enorm_sq' k
    _ = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hf.star.coeFn_toLp] with y hy
        rw [hy, Pi.star_apply, RCLike.star_def, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

/-- **Exact Hilbert–Schmidt energy of an $L^2$ integral operator (countable basis)**. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq [SFinite ν] {ι : Type*} [Countable ι]
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b = ENNReal.ofReal (‖K‖ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hcol : ∀ i : ι, ‖hilbertSchmidtIntegralCLM K (b i)‖ₑ ^ 2 =
      ∫⁻ x, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ := fun i ↦ by
    rw [enorm_sq_eq_lintegral_enorm_sq']; refine lintegral_congr_ae ?_
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM K (b i)] with x hx; rw [hx]
  have hmeas : ∀ i : ι, AEMeasurable (fun x ↦ ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2) μ := fun i ↦
    ((memLp_integral_kernel_mul K (b i)).aestronglyMeasurable.eNorm).pow_const 2
  calc ∑' i, ‖hilbertSchmidtIntegralCLM K (b i)‖ₑ ^ 2
      = ∑' i, ∫⁻ x, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ := tsum_congr hcol
    _ = ∫⁻ x, ∑' i, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ := (lintegral_tsum hmeas).symm
    _ = ∫⁻ x, ∫⁻ y, ‖K (x, y)‖ₑ ^ 2 ∂ν ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [(Lp.memLp K).ae_memLp_prod_right] with _ hx
        exact tsum_enorm_sq_integral_kernel_mul b hx
    _ = ∫⁻ p, ‖K p‖ₑ ^ 2 ∂(μ.prod ν) :=
        (lintegral_prod _ ((Lp.aestronglyMeasurable K).eNorm.pow_const 2)).symm
    _ = ENNReal.ofReal (‖K‖ ^ 2) := by
        rw [← enorm_sq_eq_lintegral_enorm_sq' K, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Exact Hilbert–Schmidt energy of an $L^2$ integral operator (separable source)**: when
$L^2(\nu)$ is separable, $E_b(\mathcal{T}_K) = \|K\|_{L^2(\mu \otimes \nu)}^2$ for every basis. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_separable [SFinite ν]
    [TopologicalSpace.SeparableSpace (Lp 𝕜 2 ν)] {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b = ENNReal.ofReal (‖K‖ ^ 2) := by
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  have : Countable _ := b₀.orthonormal.countable_of_separableSpace
  rw [(hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy_indep b b₀]
  exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq b₀ K

/-- **Exact Hilbert–Schmidt norm of an $L^2$ integral operator**: when $L^2(\nu)$ is separable,
$\|\mathcal{T}_K\|_{\mathrm{HS}} = \|K\|_{L^2(\mu \otimes \nu)}$. -/
@[simp, grind =]
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq [SFinite ν]
    [TopologicalSpace.SeparableSpace (Lp 𝕜 2 ν)] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_separable b K,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg K)]

end ExactHilbertSchmidtNorm

end MeasureTheory

namespace ContinuousLinearMap

/-! ### Hilbert–Schmidt spectral sum and eigenvalue multiplicity bounds -/

section EigenbasisSpectralSum

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Hilbert–Schmidt energy in an orthonormal eigenbasis**: if $T b_i = \lambda_i b_i$, then
$E_b(T) = \sum_{i \in \iota} \mathrm{ofReal}(\lambda_i^2)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem hilbertSchmidtEnergy_eq_tsum_sq_of_eigenbasis (T : H →L[𝕜] H)
    (b : HilbertBasis ι 𝕜 H) (lam : ι → ℝ) (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i) :
    T.hilbertSchmidtEnergy b = ∑' i, ENNReal.ofReal ((lam i) ^ 2) := by
  rw [hilbertSchmidtEnergy_def]; refine tsum_congr fun i ↦ ?_
  have hnorm : ‖T (b i)‖ = |lam i| := by
    rw [hb i, norm_smul, RCLike.norm_ofReal, b.orthonormal.1 i, mul_one]
  rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

variable [CompleteSpace H]

/-- **Spectral trace-square identity**: if $T b_i = \lambda_i b_i$ and $E_b(T) < \infty$, then
$(\lambda_i^2)$ is summable and $\|T\|_{\mathrm{HS}}^2 = \sum_i \lambda_i^2$. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis {T : H →L[𝕜] H}
    (b : HilbertBasis ι 𝕜 H) {lam : ι → ℝ} (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i)
    (hfin : T.hilbertSchmidtEnergy b ≠ ⊤) :
    Summable (fun i ↦ (lam i) ^ 2) ∧ T.hilbertSchmidtNorm ^ 2 = ∑' i, (lam i) ^ 2 := by
  have hcol : ∀ i, ‖T (b i)‖ ^ 2 = (lam i) ^ 2 := fun i ↦ by
    rw [hb i, norm_smul, RCLike.norm_ofReal, b.orthonormal.1 i, mul_one, sq_abs]
  have hsum : Summable (fun i ↦ (lam i) ^ 2) := by
    simpa only [hcol] using (T.hilbertSchmidtEnergy_ne_top_iff_summable b).1 hfin
  exact ⟨hsum, by rw [T.sq_hilbertSchmidtNorm b,
    hilbertSchmidtEnergy_eq_tsum_sq_of_eigenbasis T b lam hb,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]⟩

/-- For $c > 0$ and $E_b(T) < \infty$, only finitely many indices satisfy $\lambda_i > c$. -/
theorem finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top {T : H →L[𝕜] H}
    (b : HilbertBasis ι 𝕜 H) {lam : ι → ℝ} (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i)
    (hfin : T.hilbertSchmidtEnergy b ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    Set.Finite {i : ι | c < lam i} := by
  have hev := (sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis b hb hfin).1
    |>.tendsto_cofinite_zero.eventually (gt_mem_nhds (sq_pos_of_pos hc))
  rw [Filter.eventually_cofinite] at hev
  exact hev.subset fun _ hi ↦ not_lt.2 (pow_lt_pow_left₀ hi hc.le two_ne_zero).le

/-- **Chebyshev eigenvalue multiplicity bound (eigenbasis form)**:
$\#\{i \mid \lambda_i > c\} \cdot c^2 \le \|T\|_{\mathrm{HS}}^2$. -/
theorem card_eigenbasis_gt_mul_sq_le_sq_hilbertSchmidtNorm {T : H →L[𝕜] H}
    (b : HilbertBasis ι 𝕜 H) {lam : ι → ℝ} (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i)
    (hfin : T.hilbertSchmidtEnergy b ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    ((finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).toFinset.card : ℝ) *
      c ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨hsum, hnorm⟩ := sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis b hb hfin
  set s := (finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).toFinset
  rw [hnorm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum fun i hi ↦
    (pow_lt_pow_left₀ (by simpa [s] using hi) hc.le two_ne_zero).le).trans
    (hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _)

/-- **Strict Chebyshev eigenvalue multiplicity bound (eigenbasis form)** when $T \neq 0$. -/
theorem card_eigenbasis_gt_mul_sq_lt_sq_hilbertSchmidtNorm {T : H →L[𝕜] H}
    (b : HilbertBasis ι 𝕜 H) {lam : ι → ℝ} (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i)
    (hfin : T.hilbertSchmidtEnergy b ≠ ⊤) (hT0 : T ≠ 0) {c : ℝ} (hc : 0 < c) :
    ((finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).toFinset.card : ℝ) *
      c ^ 2 < T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨hsum, hnorm⟩ := sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis b hb hfin
  set s := (finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).toFinset
  rw [hnorm, ← nsmul_eq_mul, ← Finset.sum_const]
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    exact (Finset.sum_lt_sum (fun i hi ↦
      (pow_lt_pow_left₀ (by simpa [s] using hi) hc.le two_ne_zero).le)
      ⟨i₀, hi₀, pow_lt_pow_left₀ (by simpa [s] using hi₀) hc.le two_ne_zero⟩).trans_le
      (hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty]
    have hex : ∃ i, lam i ≠ 0 := by
      by_contra! hall
      refine hT0 (ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_)
      rintro _ ⟨i, rfl⟩; simp [hb i, hall i]
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) (hsum.le_tsum i₀ fun _ _ ↦ sq_nonneg _)

end EigenbasisSpectralSum

section CompactSelfAdjointMultiplicity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For compact self-adjoint $T$ and $c > 0$, finitely many eigenvalues $\mu > c$ are nontrivial. -/
theorem finite_eigenvalues_gt_of_isCompactOperator {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTsa : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c) :
    Set.Finite {μ : ℝ | c < μ ∧ Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜) ≠ ⊥} := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hTsa.isSymmetric
  set E := {μ : ℝ | c < μ ∧ Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜) ≠ ⊥}
  have hfin_idx : {i : s | c ≤ ‖T (b i)‖}.Finite := b.orthonormal.finite_setOf_le_norm_apply hTc hc
  have hmap : ∀ μ : E, ∃ i : s, c ≤ ‖T (b i)‖ ∧ nu i = (μ.val : 𝕜) := by
    rintro ⟨μ, hμc, hμ_ne⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ_ne
    have hnot_all_zero : ¬ ∀ i : s, ⟪b i, v⟫_𝕜 = 0 := fun hall ↦
      hv_ne (b.repr.injective (lp.ext (funext fun i ↦ by
        rw [HilbertBasis.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, hall i])))
    push Not at hnot_all_zero; obtain ⟨i, hi_ne⟩ := hnot_all_zero
    have heq_nu : nu i = (μ : 𝕜) := by
      have hdiff := hTsa.isSymmetric.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul
        (hb_coe ▸ (hev i).apply_eq_smul) (Module.End.mem_eigenspace_iff.1 hv_mem)
      simp only [sub_self, LinearMap.zero_apply, inner_zero_right] at hdiff
      exact (mul_eq_zero.1 hdiff.symm).resolve_right hi_ne |> sub_eq_zero.1 |>.symm
    have hbi : T (b i) = (μ : 𝕜) • b i := by rw [← heq_nu, hb_coe]; exact (hev i).apply_eq_smul
    refine ⟨i, ?_, heq_nu⟩
    rw [hbi, norm_smul, RCLike.norm_ofReal, b.orthonormal.1 i, mul_one, abs_of_pos (hc.trans hμc)]
    exact hμc.le
  choose idx hidx using hmap
  have hinj : Function.Injective (fun μ : E ↦
      (⟨idx μ, (hidx μ).1⟩ : {i : s | c ≤ ‖T (b i)‖})) := fun x y hxy ↦ Subtype.ext <| by
    have hval : idx x = idx y := congrArg Subtype.val hxy
    have hx := (hidx x).2; rw [hval] at hx
    exact RCLike.ofReal_inj.1 (hx.symm.trans (hidx y).2)
  let _ : Finite {i : s | c ≤ ‖T (b i)‖} := hfin_idx.to_subtype
  have : Finite E := Finite.of_injective _ hinj
  exact Set.toFinite E

private theorem card_eigenbasis_eq_finrank_eigenspace {T : H →L[𝕜] H}
    (hTsa : IsSelfAdjoint T) {ι : Type*} (b : HilbertBasis ι 𝕜 H) {lam : ι → ℝ}
    (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i) {μ : ℝ}
    [FiniteDimensional 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜))]
    (hfin_idx : Set.Finite {i : ι | lam i = μ}) :
    hfin_idx.toFinset.card =
      Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) := by
  classical
  set Eμ := Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)
  set Iμ := {i : ι | lam i = μ}
  let _ : Fintype Iμ := hfin_idx.fintype
  let v : Iμ → Eμ := fun j ↦
    ⟨b j.val, Module.End.mem_eigenspace_iff.2
        (by rw [ContinuousLinearMap.coe_coe, hb j.val, j.property])⟩
  have hv_ortho : Orthonormal 𝕜 v :=
    ((Submodule.subtypeₗᵢ Eμ).orthonormal_comp_iff (v := v)).1
      (b.orthonormal.comp _ Subtype.val_injective)
  have hspan : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨y, hy⟩ hy_orth; ext; change y = 0
    refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
    rw [HilbertBasis.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hi : lam i = μ
    · have h0 := (Submodule.mem_orthogonal' _ ⟨y, hy⟩).1 hy_orth (v ⟨i, hi⟩)
        (Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : Iμ)))
      simpa only [v, Submodule.coe_inner, inner_eq_zero_symm] using h0
    · have hdiff := hTsa.isSymmetric.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul
        (hb i) (Module.End.mem_eigenspace_iff.1 hy)
      simp only [sub_self, LinearMap.zero_apply, inner_zero_right] at hdiff
      exact (mul_eq_zero.1 hdiff.symm).resolve_left fun hsub ↦
        hi (RCLike.ofReal_inj.1 (sub_eq_zero.1 hsub).symm)
  have htop : Submodule.span 𝕜 (Set.range v) = ⊤ := by
    have : CompleteSpace Eμ := FiniteDimensional.completeSpace 𝕜 Eμ
    have hcl := (Submodule.isClosed_of_finiteDimensional
      (Submodule.span 𝕜 (Set.range v))).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_eq_bot_iff]; simpa [hcl] using hspan
  let ob : OrthonormalBasis Iμ 𝕜 Eμ := OrthonormalBasis.mk hv_ortho htop.ge
  exact (Set.Finite.card_toFinset hfin_idx).trans (Module.finrank_eq_card_basis ob.toBasis).symm

private theorem exists_real_eigenbasis_of_isCompactOperator {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTsa : IsSelfAdjoint T) :
    ∃ (s : Set H) (b : HilbertBasis s 𝕜 H) (lam : s → ℝ),
      ∀ i : s, T (b i) = (lam i : 𝕜) • b i := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hTsa.isSymmetric
  refine ⟨s, b, fun i ↦ RCLike.re (nu i), fun i ↦ ?_⟩
  rw [RCLike.conj_eq_iff_re.1 (hTsa.isSymmetric.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector (hev i))), hb_coe]
  exact (hev i).apply_eq_smul

private theorem sum_finrank_eigenspace_gt_eq_card_eigenbasis {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTsa : IsSelfAdjoint T) {ι : Type*}
    (b : HilbertBasis ι 𝕜 H) {lam : ι → ℝ} (hb : ∀ i, T (b i) = (lam i : 𝕜) • b i)
    (hfin : T.hilbertSchmidtEnergy b ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    ∑ μ ∈ (finite_eigenvalues_gt_of_isCompactOperator hTc hTsa hc).toFinset,
      Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) =
      (finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).toFinset.card := by
  classical
  set S_eig := (finite_eigenvalues_gt_of_isCompactOperator hTc hTsa hc).toFinset
  set S_idx := (finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).toFinset
  have hmem_eig : ∀ i ∈ S_idx, lam i ∈ S_eig := fun i hi ↦ by
    rw [Set.Finite.mem_toFinset]
    refine ⟨by simpa [S_idx] using hi, fun hbot ↦ b.orthonormal.ne_zero i ?_⟩
    have hmem : b i ∈ Module.End.eigenspace (T : Module.End 𝕜 H) (lam i : 𝕜) :=
      Module.End.mem_eigenspace_iff.2 (hb i)
    rwa [hbot, Submodule.mem_bot] at hmem
  have hfiber : ∀ μ ∈ S_eig,
      ({i ∈ S_idx | lam i = μ}).card =
        Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) := fun μ hμ ↦ by
    have hμ_gt : c < μ := (by simpa [S_eig] using hμ : c < μ ∧ _).1
    have : FiniteDimensional 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) :=
      finite_dimensional_eigenspace hTc (μ : 𝕜) (by exact_mod_cast (hc.trans hμ_gt).ne')
    have hfin_μ : Set.Finite {i : ι | lam i = μ} :=
      (finite_eigenbasis_gt_of_hilbertSchmidtEnergy_ne_top b hb hfin hc).subset fun _ hi ↦ by
        simp only [Set.mem_ofPred_eq] at hi ⊢; rwa [hi]
    rw [← card_eigenbasis_eq_finrank_eigenspace hTsa b hb hfin_μ]; congr 1; ext i
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S_idx]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hμ_gt, h⟩⟩
  rw [← Finset.sum_congr rfl hfiber]
  exact (Finset.card_eq_sum_card_fiberwise hmem_eig).symm

/-- **Basis-independent eigenvalue multiplicity bound**: for compact self-adjoint $T$ of finite
Hilbert–Schmidt energy and $c > 0$,
$(\sum_{\mu > c} \dim \ker(T - \mu I)) c^2 \le \|T\|_{\mathrm{HS}}^2$. -/
theorem sum_finrank_eigenspace_gt_mul_sq_le_sq_hilbertSchmidtNorm {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTsa : IsSelfAdjoint T) {ι₀ : Type*}
    {b₀ : HilbertBasis ι₀ 𝕜 H} (hfin : T.hilbertSchmidtEnergy b₀ ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    (∑ μ ∈ (finite_eigenvalues_gt_of_isCompactOperator hTc hTsa hc).toFinset,
      (Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) : ℝ)) * c ^ 2 ≤
      T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b, _, hb⟩ := exists_real_eigenbasis_of_isCompactOperator hTc hTsa
  have hfin_b : T.hilbertSchmidtEnergy b ≠ ⊤ := by rwa [T.hilbertSchmidtEnergy_indep b b₀]
  rw [← Nat.cast_sum, sum_finrank_eigenspace_gt_eq_card_eigenbasis hTc hTsa b hb hfin_b hc]
  exact card_eigenbasis_gt_mul_sq_le_sq_hilbertSchmidtNorm b hb hfin_b hc

/-- **Strict basis-independent eigenvalue multiplicity bound** when $T \neq 0$. -/
theorem sum_finrank_eigenspace_gt_mul_sq_lt_sq_hilbertSchmidtNorm {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTsa : IsSelfAdjoint T) {ι₀ : Type*}
    {b₀ : HilbertBasis ι₀ 𝕜 H} (hfin : T.hilbertSchmidtEnergy b₀ ≠ ⊤) (hT0 : T ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    (∑ μ ∈ (finite_eigenvalues_gt_of_isCompactOperator hTc hTsa hc).toFinset,
      (Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) : ℝ)) * c ^ 2 <
      T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b, _, hb⟩ := exists_real_eigenbasis_of_isCompactOperator hTc hTsa
  have hfin_b : T.hilbertSchmidtEnergy b ≠ ⊤ := by rwa [T.hilbertSchmidtEnergy_indep b b₀]
  rw [← Nat.cast_sum, sum_finrank_eigenspace_gt_eq_card_eigenbasis hTc hTsa b hb hfin_b hc]
  exact card_eigenbasis_gt_mul_sq_lt_sq_hilbertSchmidtNorm b hb hfin_b hT0 hc

/-- Specialized $c = 1$ strict multiplicity bound when $T \neq 0$. -/
theorem sum_finrank_eigenspace_gt_one_lt_sq_hilbertSchmidtNorm {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTsa : IsSelfAdjoint T) {ι₀ : Type*}
    {b₀ : HilbertBasis ι₀ 𝕜 H} (hfin : T.hilbertSchmidtEnergy b₀ ≠ ⊤) (hT0 : T ≠ 0) :
    (∑ μ ∈ (finite_eigenvalues_gt_of_isCompactOperator hTc hTsa zero_lt_one).toFinset,
      (Module.finrank 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜)) : ℝ)) <
      T.hilbertSchmidtNorm ^ 2 := by
  simpa using
    sum_finrank_eigenspace_gt_mul_sq_lt_sq_hilbertSchmidtNorm hTc hTsa hfin hT0 zero_lt_one

end CompactSelfAdjointMultiplicity

section NonnegativeCompactRayleigh

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Rayleigh–Ritz norm formula**: for self-adjoint nonnegative $T$ on nontrivial $H$,
$\|T\| = \sup_{\|x\| = 1} \mathrm{Re}\langle x, T x \rangle$. -/
theorem opNorm_eq_sSup_re_inner [Nontrivial H] {T : H →L[𝕜] H} (hTsa : IsSelfAdjoint T)
    (hnn : ∀ x, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜) :
    ‖T‖ = sSup {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = RCLike.re ⟪x, T x⟫_𝕜} := by
  have hnonneg_rq : ∀ x : H, 0 ≤ T.rayleighQuotient x := fun x ↦ by
    rw [rayleighQuotient, reApplyInnerSelf_apply, inner_re_symm]
    exact div_nonneg (hnn x) (sq_nonneg _)
  have hbound_unit : ∀ x : H, ‖x‖ = 1 → RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖T‖ := fun x hx ↦
    (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)).trans_eq (by rw [hx]; ring)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let u₀ : H := ((‖v₀‖⁻¹ : ℝ) : 𝕜) • v₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  set S := {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = RCLike.re ⟪x, T x⟫_𝕜}
  have hSbdd : BddAbove S := ⟨‖T‖, by rintro _ ⟨x, hx, rfl⟩; exact hbound_unit x hx⟩
  refine le_antisymm ?_ (csSup_le ⟨_, u₀, hu₀, rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hbound_unit x hx))
  rw [T.norm_eq_iSup_rayleighQuotient hTsa.isSymmetric]; refine ciSup_le fun x ↦ ?_
  rw [abs_of_nonneg (hnonneg_rq x)]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [rayleighQuotient_apply_zero]; exact le_csSup_of_le hSbdd ⟨u₀, hu₀, rfl⟩ (hnn u₀)
  · have hunit : ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    have hc0 : ((‖x‖⁻¹ : ℝ) : 𝕜) ≠ 0 := by simp [hx0]
    rw [← T.rayleigh_smul x hc0, rayleighQuotient, reApplyInnerSelf_apply, inner_re_symm,
      hunit, one_pow, div_one]
    exact le_csSup hSbdd ⟨_, hunit, rfl⟩

/-- **Attainment of $\|T\|$ as an eigenvalue** for nonzero compact self-adjoint nonnegative $T$. -/
theorem exists_eigenvector_opNorm_of_ne_zero {T : H →L[𝕜] H} (hTc : IsCompactOperator T)
    (hTsa : IsSelfAdjoint T) (hnn : ∀ x, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜) (hT0 : T ≠ 0) :
    Module.End.eigenspace (T : Module.End 𝕜 H) (‖T‖ : 𝕜) ≠ ⊥ := by
  obtain ⟨s, b, lam, hb⟩ := exists_real_eigenbasis_of_isCompactOperator hTc hTsa
  have hpair : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0 := fun i j hij ↦ by
    dsimp only
    rw [hb i, hb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hpos : 0 < ‖T‖ := norm_pos_iff.2 hT0
  have hlam_nn : ∀ i : s, 0 ≤ lam i := fun i ↦ eigenvalue_nonneg_of_nonneg
    (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.orthonormal.ne_zero i⟩) hnn
  have hnorm_bi : ∀ i : s, ‖T (b i)‖ = lam i := fun i ↦ by
    rw [hb i, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hlam_nn i), b.orthonormal.1 i, mul_one]
  by_contra hbot
  have hlt_all : ∀ i : s, ‖T (b i)‖ < ‖T‖ := fun i ↦ by
    rw [hnorm_bi i]
    refine lt_of_le_of_ne (by simpa [hnorm_bi i, b.orthonormal.1 i] using T.le_opNorm (b i))
      fun heq ↦ b.orthonormal.ne_zero i ?_
    have hmem : b i ∈ Module.End.eigenspace (T : Module.End 𝕜 H) (‖T‖ : 𝕜) := by
      rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, hb i, heq]
    rwa [hbot, Submodule.mem_bot] at hmem
  set F := (b.orthonormal.finite_setOf_le_norm_apply hTc (half_pos hpos)).toFinset
  by_cases hF : F.Nonempty
  · obtain ⟨i₀, _, hmax⟩ := F.exists_max_image (fun i ↦ ‖T (b i)‖) hF
    set M := max (‖T‖ / 2) ‖T (b i₀)‖
    have hM_lt : M < ‖T‖ := max_lt (half_lt_self hpos) (hlt_all i₀)
    have hbound : ∀ i : s, ‖T (b i)‖ ≤ M := fun i ↦ by
      by_cases hiF : i ∈ F
      · exact (hmax i hiF).trans (le_max_right _ _)
      · exact (lt_of_not_ge (by simpa [F] using hiF)).le.trans (le_max_left _ _)
    exact hM_lt.not_ge <| T.opNorm_le_bound (le_max_of_le_left (by positivity)) fun _ ↦
      b.norm_apply_le_of_forall_inner_eq_zero hpair (s := ∅) (fun i _ ↦ hbound i) (by simp)
  · have hall : ∀ i : s, ‖T (b i)‖ ≤ ‖T‖ / 2 := fun i ↦ by
      have hiF : i ∉ F := by rw [Finset.not_nonempty_iff_eq_empty.1 hF]; simp
      exact (lt_of_not_ge (by simpa [F] using hiF)).le
    have hop : ‖T‖ ≤ ‖T‖ / 2 := T.opNorm_le_bound (by positivity) fun _ ↦
      b.norm_apply_le_of_forall_inner_eq_zero hpair (s := ∅) (fun i _ ↦ hall i) (by simp)
    linarith

/-- **Threshold characterization of the top eigenvalue** for $c \ge 0$. -/
theorem exists_eigenvalue_gt_iff_lt_opNorm {T : H →L[𝕜] H} (hTc : IsCompactOperator T)
    (hTsa : IsSelfAdjoint T) (hnn : ∀ x, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜) {c : ℝ} (hc : 0 ≤ c) :
    (∃ μ : ℝ, c < μ ∧ Module.End.eigenspace (T : Module.End 𝕜 H) (μ : 𝕜) ≠ ⊥) ↔ c < ‖T‖ := by
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨μ, hμc, hμ_ne⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ_ne
    have hTv : T v = (μ : 𝕜) • v := Module.End.mem_eigenspace_iff.1 hv_mem
    have hle : |μ| * ‖v‖ ≤ ‖T‖ * ‖v‖ := by
      calc |μ| * ‖v‖ = ‖(μ : 𝕜) • v‖ := by rw [norm_smul, RCLike.norm_ofReal]
        _ = ‖T v‖ := by rw [hTv]
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    exact hμc.trans_le ((le_abs_self μ).trans (le_of_mul_le_mul_right hle (norm_pos_iff.2 hv_ne)))
  · have hT0 : T ≠ 0 := by rintro rfl; rw [norm_zero] at hlt; exact hc.not_gt hlt
    exact ⟨‖T‖, hlt, exists_eigenvector_opNorm_of_ne_zero hTc hTsa hnn hT0⟩

end NonnegativeCompactRayleigh

/-! ### Isometric spectral and Hilbert–Schmidt reduction -/

section IsometricReduction

variable {𝕜 G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Nonnegativity transfers across $Q(J x) = J(M x)$ for a linear isometry $J$. -/
theorem inner_nonneg_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hQ : ∀ y : H, 0 ≤ RCLike.re ⟪y, Q y⟫_𝕜) (x : G) :
    0 ≤ RCLike.re ⟪x, M x⟫_𝕜 := by
  have heq : ⟪x, M x⟫_𝕜 = ⟪J x, Q (J x)⟫_𝕜 := by rw [hconj x, J.inner_map_map]
  rw [heq]; exact hQ (J x)

variable [CompleteSpace G]

/-- Compactness transfers from $Q$ to $M$ across $Q(J x) = J(M x)$ when $G$ is complete. -/
theorem isCompactOperator_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hQ : IsCompactOperator Q) : IsCompactOperator M := by
  obtain ⟨K, hKc, hK_mem⟩ := hQ.comp_clm J.toContinuousLinearMap
  have hclosed_emb : Topology.IsClosedEmbedding J :=
    ⟨J.isometry.isEmbedding, J.isometry.isUniformInducing.isComplete_range.isClosed⟩
  refine ⟨J ⁻¹' K, hclosed_emb.isCompact_preimage hKc, Filter.mem_of_superset hK_mem fun x hx ↦ ?_⟩
  change J (M x) ∈ K; rwa [← hconj x]

variable [CompleteSpace H]

/-- Self-adjointness transfers from $Q$ to $M$ across $Q(J x) = J(M x)$. -/
theorem isSelfAdjoint_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hQ : IsSelfAdjoint Q) : IsSelfAdjoint M := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ ?_
  calc ⟪M x, y⟫_𝕜 = ⟪J (M x), J y⟫_𝕜 := (J.inner_map_map (M x) y).symm
    _ = ⟪Q (J x), J y⟫_𝕜 := by rw [← hconj x]
    _ = ⟪J x, Q (J y)⟫_𝕜 := hQ.isSymmetric (J x) (J y)
    _ = ⟪J x, J (M y)⟫_𝕜 := by rw [hconj y]
    _ = ⟪x, M y⟫_𝕜 := J.inner_map_map x (M y)

private theorem adjoint_isometry_apply_self (J : G →ₗᵢ[𝕜] H) (x : G) :
    adjoint J.toContinuousLinearMap (J x) = x :=
  ext_inner_left 𝕜 fun z ↦ (adjoint_inner_right J.toContinuousLinearMap z (J x)).trans
    (J.inner_map_map z x)

private theorem isometry_adjoint_apply_of_eigenspace (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H}
    (hrange : Set.range Q ⊆ Set.range J) {μ : 𝕜} (hμ : μ ≠ 0)
    (y : Module.End.eigenspace (Q : Module.End 𝕜 H) μ) :
    J (adjoint J.toContinuousLinearMap y.val) = y.val := by
  have hy : Q y.val = μ • y.val := Module.End.mem_eigenspace_iff.1 y.property
  obtain ⟨z, hz⟩ := hrange ⟨μ⁻¹ • y.val, rfl⟩
  have hJy : J z = y.val := by rw [hz, map_smul, hy, inv_smul_smul₀ hμ]
  rw [← hJy, adjoint_isometry_apply_self]

/-- **Isomorphism of nonzero eigenspaces across isometric intertwining**: if $Q J = J M$ and
$\mathrm{ran}(Q) \subseteq \mathrm{ran}(J)$, then
$\ker(M - \mu I) \simeq_{\mathbb{K}} \ker(Q - \mu I)$ for every $\mu \neq 0$. -/
def eigenspaceEquivOfIsometryConj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.End.eigenspace (M : Module.End 𝕜 G) μ ≃ₗ[𝕜]
      Module.End.eigenspace (Q : Module.End 𝕜 H) μ where
  toFun x := ⟨J x.val, Module.End.mem_eigenspace_iff.2 (by
    have hxM : M x.val = μ • x.val := Module.End.mem_eigenspace_iff.1 x.property
    change Q (J x.val) = μ • J x.val; rw [hconj x.val, hxM, J.map_smul])⟩
  map_add' x₁ x₂ := Subtype.ext (J.map_add x₁.val x₂.val)
  map_smul' c x := Subtype.ext (J.map_smul c x.val)
  invFun y := ⟨adjoint J.toContinuousLinearMap y.val, Module.End.mem_eigenspace_iff.2 (by
    apply J.injective
    have hJy := isometry_adjoint_apply_of_eigenspace J hrange hμ y
    have hyQ : Q y.val = μ • y.val := Module.End.mem_eigenspace_iff.1 y.property
    change J (M (adjoint J.toContinuousLinearMap y.val)) =
      J (μ • adjoint J.toContinuousLinearMap y.val)
    rw [← hconj, hJy, J.map_smul, hJy, hyQ])⟩
  left_inv x := Subtype.ext (adjoint_isometry_apply_self J x.val)
  right_inv y := Subtype.ext (isometry_adjoint_apply_of_eigenspace J hrange hμ y)

/-- Evaluation formula for `eigenspaceEquivOfIsometryConj`. -/
theorem eigenspaceEquivOfIsometryConj_def (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    {μ : 𝕜} (hμ : μ ≠ 0) (x : Module.End.eigenspace (M : Module.End 𝕜 G) μ) :
    (eigenspaceEquivOfIsometryConj J hconj hrange hμ x : H) = J x.val := by
  rw [eigenspaceEquivOfIsometryConj]; rfl

/-- Applying `eigenspaceEquivOfIsometryConj` coerces to `J`. -/
@[simp, grind =]
theorem eigenspaceEquivOfIsometryConj_apply (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    {μ : 𝕜} (hμ : μ ≠ 0) (x : Module.End.eigenspace (M : Module.End 𝕜 G) μ) :
    (eigenspaceEquivOfIsometryConj J hconj hrange hμ x : H) = J x.val :=
  eigenspaceEquivOfIsometryConj_def J hconj hrange hμ x

/-- Applying `(eigenspaceEquivOfIsometryConj ...).symm` coerces to `adjoint J`. -/
@[simp, grind =]
theorem eigenspaceEquivOfIsometryConj_symm_apply (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    {μ : 𝕜} (hμ : μ ≠ 0) (y : Module.End.eigenspace (Q : Module.End 𝕜 H) μ) :
    ((eigenspaceEquivOfIsometryConj J hconj hrange hμ).symm y : G) =
      adjoint J.toContinuousLinearMap y.val := by
  rw [eigenspaceEquivOfIsometryConj]; rfl

/-- **Equality of nonzero eigenspace dimensions across isometric intertwining** ($\mu \neq 0$). -/
theorem finrank_eigenspace_eq_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.eigenspace (M : Module.End 𝕜 G) μ) =
      Module.finrank 𝕜 (Module.End.eigenspace (Q : Module.End 𝕜 H) μ) :=
  (eigenspaceEquivOfIsometryConj J hconj hrange hμ).finrank_eq

/-- **Equivalence of nonzero eigenvalue existence across isometric intertwining** ($\mu \neq 0$). -/
theorem eigenspace_ne_bot_iff_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.End.eigenspace (Q : Module.End 𝕜 H) μ ≠ ⊥ ↔
      Module.End.eigenspace (M : Module.End 𝕜 G) μ ≠ ⊥ := by
  let e := eigenspaceEquivOfIsometryConj J hconj hrange hμ
  rw [ne_eq, ne_eq, ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact not_congr e.toEquiv.subsingleton_congr.symm

private theorem exists_coisometry_factorization_of_isometry_conj (J : G →ₗᵢ[𝕜] H)
    {Q : H →L[𝕜] H} {M : G →L[𝕜] G} (hconj : ∀ x : G, Q (J x) = J (M x))
    (hrange : Set.range Q ⊆ Set.range J) (hQ : IsSelfAdjoint Q) :
    ∃ V : H →L[𝕜] G, Q = J.toContinuousLinearMap ∘L M ∘L V ∧
      (∀ y : H, ‖V y‖ ≤ ‖y‖) ∧ (∀ x : G, (adjoint V) x = J x) := by
  let V : H →L[𝕜] G := adjoint J.toContinuousLinearMap
  have hV_norm : ∀ y : H, ‖V y‖ ≤ ‖y‖ := fun y ↦ by
    calc ‖V y‖ ≤ ‖V‖ * ‖y‖ := V.le_opNorm y
      _ = ‖J.toContinuousLinearMap‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp) (norm_nonneg y)
      _ = ‖y‖ := one_mul _
  refine ⟨V, ContinuousLinearMap.ext fun y ↦ ext_inner_left 𝕜 fun z ↦ ?_,
    hV_norm, fun x ↦ by simp [V]⟩
  obtain ⟨w, hw⟩ := hrange ⟨z, rfl⟩
  have hw' : J w = Q z := hw
  calc ⟪z, Q y⟫_𝕜 = ⟪Q z, y⟫_𝕜 := (hQ.isSymmetric z y).symm
    _ = ⟪J w, y⟫_𝕜 := by rw [← hw']
    _ = ⟪w, V y⟫_𝕜 := (adjoint_inner_right J.toContinuousLinearMap w y).symm
    _ = ⟪J w, J (V y)⟫_𝕜 := (J.inner_map_map w (V y)).symm
    _ = ⟪Q z, J (V y)⟫_𝕜 := by rw [hw']
    _ = ⟪z, Q (J (V y))⟫_𝕜 := hQ.isSymmetric z (J (V y))
    _ = ⟪z, J (M (V y))⟫_𝕜 := by rw [hconj (V y)]

/-- **Operator norm invariance across self-adjoint isometric reduction**. -/
theorem opNorm_eq_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    (hQ : IsSelfAdjoint Q) : ‖M‖ = ‖Q‖ := by
  refine le_antisymm (M.opNorm_le_bound (norm_nonneg Q) fun x ↦ ?_) ?_
  · rw [← J.norm_map (M x), ← hconj x]
    exact (Q.le_opNorm (J x)).trans_eq (by rw [J.norm_map])
  · obtain ⟨V, hQ_eq, hV_norm, -⟩ :=
      exists_coisometry_factorization_of_isometry_conj J hconj hrange hQ
    rw [hQ_eq]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, J.norm_map]
    exact (M.le_opNorm (V y)).trans (mul_le_mul_of_nonneg_left (hV_norm y) (norm_nonneg M))

/-- **Hilbert–Schmidt norm invariance across self-adjoint isometric reduction**. -/
theorem hilbertSchmidtNorm_eq_of_isometry_conj (J : G →ₗᵢ[𝕜] H) {Q : H →L[𝕜] H} {M : G →L[𝕜] G}
    (hconj : ∀ x : G, Q (J x) = J (M x)) (hrange : Set.range Q ⊆ Set.range J)
    (hQ : IsSelfAdjoint Q) : M.hilbertSchmidtNorm = Q.hilbertSchmidtNorm := by
  obtain ⟨V, hQ_eq, -, hVJ⟩ := exists_coisometry_factorization_of_isometry_conj J hconj hrange hQ
  rw [hQ_eq]
  exact (hilbertSchmidtNorm_isometry_comp_coisometry J.toContinuousLinearMap
    (fun x ↦ J.norm_map x) M V fun x ↦ by rw [hVJ x, J.norm_map]).symm

end IsometricReduction

/-! ### Concrete finite-dimensional separation and sharpness witnesses -/

section ConcreteRankTwoWitness

/-- **Concrete rank-$2$ separation witness on $\mathbb{R}^2$ and zero-operator sharpness**: there
exists self-adjoint nonnegative $T$ on `EuclideanSpace ℝ (Fin 2)` with $\|T\| = 2 < \sqrt{5} =
\|T\|_{\mathrm{HS}}$ strictly, whereas $\|0\|_{\mathrm{HS}} = 0$. -/
theorem exists_euclidean_fin_two_opNorm_lt_hilbertSchmidtNorm :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSelfAdjoint T ∧ (∀ x, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      ‖T‖ = 2 ∧ T.hilbertSchmidtNorm = √5 ∧ ‖T‖ < T.hilbertSchmidtNorm ∧
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hilbertSchmidtNorm = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : EuclideanSpace ℝ (Fin 2) := b 0; let e₁ : EuclideanSpace ℝ (Fin 2) := b 1
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • (innerSL ℝ e₀).smulRight e₀ + (innerSL ℝ e₁).smulRight e₁
  have hTe₀ : T e₀ = (2 : ℝ) • e₀ := by
    simp [T, e₀, e₁, b.orthonormal.1 0, b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hTe₁ : T e₁ = (1 : ℝ) • e₁ := by
    simp [T, e₀, e₁, b.orthonormal.1 1, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
  have hTsa : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ by
    change ⟪(2 : ℝ) • (⟪e₀, x⟫_ℝ • e₀) + ⟪e₁, x⟫_ℝ • e₁, y⟫_ℝ =
      ⟪x, (2 : ℝ) • (⟪e₀, y⟫_ℝ • e₀) + ⟪e₁, y⟫_ℝ • e₁⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x e₀, real_inner_comm x e₁]; ring
  have hnn : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ := fun x ↦ by
    have h : ⟪x, T x⟫_ℝ = 2 * ⟪e₀, x⟫_ℝ ^ 2 + ⟪e₁, x⟫_ℝ ^ 2 := by
      change ⟪x, (2 : ℝ) • (⟪e₀, x⟫_ℝ • e₀) + ⟪e₁, x⟫_ℝ • e₁⟫_ℝ = _
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm x e₀,
        real_inner_comm x e₁]; ring
    rw [h]; positivity
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hb_eig : ∀ i : Fin 2, T (b.toHilbertBasis i) = (lam i : ℝ) • b.toHilbertBasis i := by
    intro i; fin_cases i
    · simpa [lam, e₀] using hTe₀
    · simpa [lam, e₁] using hTe₁
  have hfin : T.hilbertSchmidtEnergy b.toHilbertBasis ≠ ⊤ := by
    rw [hilbertSchmidtEnergy_eq_tsum_sq_of_eigenbasis T b.toHilbertBasis lam hb_eig, tsum_fintype]
    simp
  have hHS_sq : T.hilbertSchmidtNorm ^ 2 = 5 := by
    rw [(sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis b.toHilbertBasis hb_eig hfin).2,
      tsum_fintype, Fin.sum_univ_two]
    change (if (0 : Fin 2) = 0 then (2 : ℝ) else 1) ^ 2 +
      (if (1 : Fin 2) = 0 then (2 : ℝ) else 1) ^ 2 = 5; norm_num
  have hHS : T.hilbertSchmidtNorm = √5 := by
    rw [← Real.sqrt_sq T.hilbertSchmidtNorm_nonneg, hHS_sq]
  have hop_ge : 2 ≤ ‖T‖ := by
    have hle := T.le_opNorm e₀
    rwa [hTe₀, norm_smul, Real.norm_ofNat, b.orthonormal.1 0, mul_one, mul_one] at hle
  have hop_le : ‖T‖ ≤ 2 := T.opNorm_le_bound (by positivity) fun _ ↦ by
    have hpair : Pairwise fun i j : Fin 2 ↦
        ⟪T (b.toHilbertBasis i), T (b.toHilbertBasis j)⟫_ℝ = 0 := fun i j hij ↦ by
      dsimp only; rw [hb_eig i, hb_eig j, real_inner_smul_left, real_inner_smul_right,
        b.toHilbertBasis.orthonormal.2 hij, mul_zero, mul_zero]
    refine b.toHilbertBasis.norm_apply_le_of_forall_inner_eq_zero hpair (s := ∅)
      (fun i _ ↦ ?_) (by simp)
    rw [hb_eig i, norm_smul, b.toHilbertBasis.orthonormal.1 i, mul_one]; fin_cases i <;> simp [lam]
  have hop : ‖T‖ = 2 := le_antisymm hop_le hop_ge
  have hlt : ‖T‖ < T.hilbertSchmidtNorm := by
    rw [hop, hHS]
    have h45 : √(4 : ℝ) < √5 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
      using h45
  exact ⟨T, hTsa, hnn, hop, hHS, hlt, hilbertSchmidtNorm_zero⟩

end ConcreteRankTwoWitness

end ContinuousLinearMap

namespace MeasureTheory

/-! ### Concrete nontrivial witnesses on $L^2([0, 1])$ -/

section UnitIntervalNormWitnesses

/-- **Exact Hilbert–Schmidt norm of the constant-$1$ kernel operator on $L^2([0, 1])$**. -/
theorem hilbertSchmidtNorm_unitIcc_const_one :
    (hilbertSchmidtIntegralCLM
      (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ))).hilbertSchmidtNorm = 1 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  rw [hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq, norm_unitIcc_const_one_kernel]

/-- **Strict eigenvalue multiplicity witness on $L^2([0, 1])$**: for $S = 2\,\mathcal{T}_1$,
$1 \le \sum_{\mu > 1} \dim \ker(S - \mu I) < 4 = \|S\|_{\mathrm{HS}}^2$. -/
theorem sum_finrank_eigenspace_gt_one_lt_unitIcc_two_smul :
    let K := Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)
    let S := (2 : ℝ) • hilbertSchmidtIntegralCLM K
    ∃ (hTc : IsCompactOperator S) (hSsa : IsSelfAdjoint S),
      S.hilbertSchmidtNorm = 2 ∧
      1 ≤ (∑ μ ∈ (ContinuousLinearMap.finite_eigenvalues_gt_of_isCompactOperator
            hTc hSsa zero_lt_one).toFinset,
          (Module.finrank ℝ (Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure))
            μ) : ℝ)) ∧
      (∑ μ ∈ (ContinuousLinearMap.finite_eigenvalues_gt_of_isCompactOperator
            hTc hSsa zero_lt_one).toFinset,
          (Module.finrank ℝ (Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure))
            μ) : ℝ)) < 2 ^ 2 := by
  intro K S
  have hTc : IsCompactOperator S := by
    change IsCompactOperator ((2 : ℝ) • ⇑(hilbertSchmidtIntegralCLM K))
    exact (isCompactOperator_hilbertSchmidtIntegralCLM K).smul 2
  have hSsa : IsSelfAdjoint S := by
    have hadj : adjointKernelL2 K = K := by
      refine adjointKernelL2_eq_iff.2 ?_
      have hK := Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)
      filter_upwards [(Measure.measurePreserving_swap (μ := unitIccMeasure)
        (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp hK, hK] with q hq1 hq2
      have hq1' : K q.swap = 1 := hq1; have hq2' : K q = 1 := hq2
      simp only [hq1', hq2', map_one]
    exact (IsSelfAdjoint.all (2 : ℝ)).smul
      (isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq hadj)
  have hS_norm : S.hilbertSchmidtNorm = 2 := by
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_ofNat,
      hilbertSchmidtNorm_unitIcc_const_one, mul_one]
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have hn : S.hilbertSchmidtNorm = 0 := by rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    linarith
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 unitIccMeasure)
  have hfin_S : S.hilbertSchmidtEnergy b₀ ≠ ⊤ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b₀ K)
  have hlt := ContinuousLinearMap.sum_finrank_eigenspace_gt_one_lt_sq_hilbertSchmidtNorm
    hTc hSsa hfin_S hS_ne
  rw [hS_norm] at hlt
  set u := Lp.const 2 unitIccMeasure (1 : ℝ)
  have hKu : hilbertSchmidtIntegralCLM K u = u := by
    simpa [K, u] using hilbertSchmidtIntegralCLM_unitIcc_const (1 : ℝ) 1
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    obtain ⟨_, hu2_ne, -⟩ := exists_nontrivial_unitIcc_secondKind_solution
    refine hu2_ne ?_
    have h2u : hilbertSchmidtIntegralCLM (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (2 : ℝ)) u
        = Lp.const 2 unitIccMeasure (2 : ℝ) := by
      simpa [u] using hilbertSchmidtIntegralCLM_unitIcc_const (2 : ℝ) 1
    rw [← h2u, hu0, map_zero]
  have h2_eig : Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) (2 : ℝ) ≠ ⊥ := by
    intro hbot
    have hmem : u ∈ Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) (2 : ℝ) :=
      Module.End.mem_eigenspace_iff.2 (show S u = (2 : ℝ) • u from congrArg ((2 : ℝ) • ·) hKu)
    rw [hbot, Submodule.mem_bot] at hmem; exact hu_ne hmem
  have h2_mem : (2 : ℝ) ∈ (ContinuousLinearMap.finite_eigenvalues_gt_of_isCompactOperator
      hTc hSsa zero_lt_one).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨by norm_num, h2_eig⟩
  have : FiniteDimensional ℝ
      (Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) (2 : ℝ)) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hTc (2 : ℝ) two_ne_zero
  have : Nontrivial (Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) (2 : ℝ)) :=
    Submodule.nontrivial_iff_ne_bot.2 h2_eig
  refine ⟨hTc, hSsa, hS_norm, ?_, hlt⟩
  exact le_trans (by exact_mod_cast Module.finrank_pos) <|
    Finset.single_le_sum (fun μ _ ↦ Nat.cast_nonneg
      (Module.finrank ℝ (Module.End.eigenspace (S : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) μ)))
      h2_mem

end UnitIntervalNormWitnesses

end MeasureTheory
