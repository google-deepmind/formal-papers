module

public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity
public import PaperLib.Combinatorics.DenseGraphLimits.Spectrum.Basic
public import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Parseval Identity, Trace Moments, and Cycle Homomorphism Densities

Let $(\Omega, \mu)$ be a finite measure space and $K$ a bounded symmetric kernel
(`SymmKernel Ω μ`) with Hilbert–Schmidt integral operator $T_K$ (`SymmKernel.integralCLM`) and
nonzero spectral multiplicity function `SymmKernel.specMult`. Without assuming separability or
countability of $(\Omega, \mu)$ or $L^2(\mu)$, spectral diagonalization on $L^2(\mu)$ together
with the tensor Hilbert basis `HilbertBasis.prod b b` on $L^2(\mu \otimes \mu)$ expands $K$ and
its $L^2$ iterates `MeasureTheory.iteratedKernelL2 K.toLp n` diagonally in the eigenbasis.

Passing from the eigenbasis index set to $\mathbb{R}$ via `HasSum.tsum_fiberwise` and matching each
nonzero eigenvalue fiber cardinality with `K.specMult r` yields Parseval's identity
$$\int_{\Omega \times \Omega} K^2\,d(\mu \otimes \mu) =
  \sum_{r \in \mathbb{R}} \mathrm{mult}_K(r)\,r^2$$
and the iterated-kernel trace moment identity
$$\langle K, K^{\diamond (n + 1)} \rangle_{L^2(\mu \otimes \mu)} =
  \sum_{r \in \mathbb{R}} \mathrm{mult}_K(r)\,r^{n + 2}.$$

When $\mu$ is a probability measure, characterizing the edge set of `SimpleGraph.cycleGraph (m + 3)`
as the injective image of `Fin (m + 3)` under $i \mapsto \{i, i + 1\}$ and iterating Fubini's
theorem (`Measure.integral_pi_fin_succ_eq_integral_integral_finCons`) along the explicit
`SymmKernel.pathChain` representatives identifies the cycle homomorphism density $t(C_k, K)$ for
every $k \ge 3$ with the $k$-th eigenvalue power sum $\sum_r \mathrm{mult}_K(r)\,r^k$, giving
spectral cycle formulas for graphons and operator-norm upper bounds on cycle densities.

## Main declarations

- `SymmKernel.inner_prod_toLp_eigenbasis_self`, `SymmKernel.inner_prod_toLp_eigenbasis_of_ne`,
  `SymmKernel.inner_prod_toLp_eigenbasis`,
  `SymmKernel.inner_prod_iteratedKernelL2_eigenbasis_self`,
  `SymmKernel.inner_prod_iteratedKernelL2_eigenbasis_of_ne`,
  `SymmKernel.inner_prod_iteratedKernelL2_eigenbasis`,
  `SymmKernel.hasSum_eigenbasis_pow_iteratedKernelL2`,
  `SymmKernel.inner_toLp_iteratedKernelL2_eq_tsum_eigenbasis`, `SymmKernel.hasSum_eigenbasis_sq`,
  `SymmKernel.summable_eigenbasis_sq`, `SymmKernel.l2sq_eq_tsum_eigenbasis`,
  `SymmKernel.abs_eigenvalue_le_opNorm`, `SymmKernel.summable_eigenbasis_abs_pow`,
  `SymmKernel.summable_eigenbasis_pow`, `SymmKernel.exists_eigenbasis_integralCLM`
  (in `TauCeti.DenseGraphLimits`): eigenbasis and tensor Hilbert basis expansions without
  separability.
- `SymmKernel.finite_eigenbasis_eq`, `SymmKernel.card_eigenbasis_eq_specMult`,
  `SymmKernel.summable_specMult_mul_abs_pow`, `SymmKernel.summable_specMult_mul_pow`,
  `SymmKernel.inner_toLp_iteratedKernelL2_eq_tsum_specMult`, `SymmKernel.l2sq_eq_tsum_specMult`,
  `Graphon.l2sq_eq_tsum_specMult`, `SymmKernel.tsum_specMult_mul_pow_eq_tsum_subtype`,
  `SymmKernel.tsum_specMult_mul_abs_pow_eq_tsum_subtype`,
  `SymmKernel.tsum_specMult_mul_pow_eq_sum_add_tsum_abs_le`: Parseval's theorem, iterated-kernel
  trace formula, absolute summability, and spectral tail splitting in terms of `specMult`.
- `SimpleGraph.edgeFinset_cycleGraph`, `SimpleGraph.cycleGraph_edgeFinset_card`,
  `TauCeti.DenseGraphLimits.prod_edgeFactor_cycleGraph`,
  `SymmKernel.pathChain`, `SymmKernel.pathChain_def`, `SymmKernel.pathChain_zero`,
  `SymmKernel.pathChain_succ`, `SymmKernel.measurable_pathChain`,
  `SymmKernel.abs_pathChain_le_of_finite`, `SymmKernel.exists_bound_pathChain`,
  `SymmKernel.abs_pathChain_le`, `SymmKernel.coeFn_iteratedKernelL2_eq_pathChain`,
  `SymmKernel.pathChain_succ_right`, `SymmKernel.pathChain_symm`,
  `SymmKernel.inner_toLp_iteratedKernelL2_eq_integral_pathChain`,
  `kernelHomDensity_cycleGraph_eq_inner_iteratedKernelL2`,
  `kernelHomDensity_cycleGraph_eq_tsum_specMult`, `homDensity_cycleGraph_eq_tsum_specMult`,
  `abs_kernelHomDensity_cycleGraph_le_l2sq_mul`: cycle edge-set characterization, path-chain
  representatives, and cycle eigenvalue moment formulas.
- `DenseGraphLimits.l2sq_const_half`, `DenseGraphLimits.tsum_specMult_const_half_mul_pow`,
  `DenseGraphLimits.homDensity_cycleGraph_const_half`,
  `DenseGraphLimits.homDensity_cycleGraph_const_half_spectral`,
  `DenseGraphLimits.l2sq_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.homDensity_cycleGraph_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.homDensity_cycleGraph_three_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.homDensity_cycleGraph_four_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.l2sq_finiteGraphGraphonOnFin_top_two`,
  `DenseGraphLimits.homDensity_cycleGraph_finiteGraphGraphonOnFin_top_two`:
  concrete Parseval and cycle witnesses.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory

open scoped InnerProductSpace unitInterval

namespace TauCeti.DenseGraphLimits

/-! ### 1. Eigenbasis expansion and tensor Hilbert basis coefficients -/

namespace SymmKernel

section EigenbasisExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem inner_prodMul_left (M : Lp ℝ 2 (μ.prod μ)) (u v : Lp ℝ 2 μ) :
    ⟪MeasureTheory.Lp.prodMul u v, M⟫_ℝ =
      ⟪u, MeasureTheory.hilbertSchmidtIntegralCLM M v⟫_ℝ := by
  rw [MeasureTheory.inner_hilbertSchmidtIntegralCLM_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_prodMul u v] with p hp
  rw [hp, RCLike.inner_apply, conj_trivial]
  simp only [starRingEnd_apply, star_trivial]
  ring

private theorem pow_integralCLM_apply_eigenbasis (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) :
    ∀ (m : ℕ) (i : ι), (K.integralCLM ^ m) (b i) = (lam i ^ m) • b i
  | 0, i => by simp
  | m + 1, i => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      pow_integralCLM_apply_eigenbasis K b hb m i, map_smul, hb i, smul_smul, pow_succ]

/-- For an orthonormal eigenbasis `b` of `K.integralCLM` with eigenvalues `lam`, the diagonal
tensor basis coefficient `⟪(b.prod b) (i, i), K.toLp⟫_ℝ` equals `lam i`. -/
theorem inner_prod_toLp_eigenbasis_self (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (i : ι) :
    ⟪(b.prod b) (i, i), K.toLp⟫_ℝ = lam i := by
  rw [HilbertBasis.prod_apply, inner_prodMul_left, ← K.integralCLM_def, hb i, inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]

/-- For an orthonormal eigenbasis `b` of `K.integralCLM` with eigenvalues `lam`, the off-diagonal
tensor basis coefficient `⟪(b.prod b) (i, j), K.toLp⟫_ℝ` (`i ≠ j`) vanishes. -/
theorem inner_prod_toLp_eigenbasis_of_ne (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) {i j : ι} (hij : i ≠ j) :
    ⟪(b.prod b) (i, j), K.toLp⟫_ℝ = 0 := by
  rw [HilbertBasis.prod_apply, inner_prodMul_left, ← K.integralCLM_def, hb j, inner_smul_right,
    b.orthonormal.2 hij, mul_zero]

/-- For an orthonormal eigenbasis `b` of `K.integralCLM` with eigenvalues `lam`, the tensor
basis coefficient `⟪(b.prod b) (i, j), K.toLp⟫_ℝ` equals `lam i` on the diagonal `i = j` and `0`
off the diagonal. -/
theorem inner_prod_toLp_eigenbasis (K : SymmKernel Ω μ) {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (i j : ι) :
    ⟪(b.prod b) (i, j), K.toLp⟫_ℝ = if i = j then lam i else 0 := by
  by_cases hij : i = j
  · subst hij; simpa using K.inner_prod_toLp_eigenbasis_self b hb i
  · rw [ite_eq_right hij]; exact K.inner_prod_toLp_eigenbasis_of_ne b hb hij

/-- For an orthonormal eigenbasis `b` of `K.integralCLM` with eigenvalues `lam`, the diagonal
tensor basis coefficient `⟪(b.prod b) (i, i), iteratedKernelL2 K.toLp n⟫_ℝ` equals
`lam i ^ (n + 1)`. -/
theorem inner_prod_iteratedKernelL2_eigenbasis_self (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (n : ℕ) (i : ι) :
    ⟪(b.prod b) (i, i), MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ = lam i ^ (n + 1) := by
  rw [HilbertBasis.prod_apply, inner_prodMul_left,
    MeasureTheory.hilbertSchmidtIntegralCLM_iteratedKernelL2, ← K.integralCLM_def,
    pow_integralCLM_apply_eigenbasis K b hb (n + 1) i, inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]

/-- For an orthonormal eigenbasis `b` of `K.integralCLM` with eigenvalues `lam`, the off-diagonal
tensor basis coefficient `⟪(b.prod b) (i, j), iteratedKernelL2 K.toLp n⟫_ℝ` (`i ≠ j`) vanishes. -/
theorem inner_prod_iteratedKernelL2_eigenbasis_of_ne (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (n : ℕ) {i j : ι} (hij : i ≠ j) :
    ⟪(b.prod b) (i, j), MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ = 0 := by
  rw [HilbertBasis.prod_apply, inner_prodMul_left,
    MeasureTheory.hilbertSchmidtIntegralCLM_iteratedKernelL2, ← K.integralCLM_def,
    pow_integralCLM_apply_eigenbasis K b hb (n + 1) j, inner_smul_right,
    b.orthonormal.2 hij, mul_zero]

/-- For an orthonormal eigenbasis `b` of `K.integralCLM` with eigenvalues `lam`, the tensor
basis coefficient `⟪(b.prod b) (i, j), iteratedKernelL2 K.toLp n⟫_ℝ` equals `lam i ^ (n + 1)` on
the diagonal `i = j` and `0` off the diagonal. -/
theorem inner_prod_iteratedKernelL2_eigenbasis (K : SymmKernel Ω μ) {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (n : ℕ) (i j : ι) :
    ⟪(b.prod b) (i, j), MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ =
      if i = j then lam i ^ (n + 1) else 0 := by
  by_cases hij : i = j
  · subst hij; simpa using K.inner_prod_iteratedKernelL2_eigenbasis_self b hb n i
  · rw [ite_eq_right hij]; exact K.inner_prod_iteratedKernelL2_eigenbasis_of_ne b hb n hij

/-- Unconditional summability of `i ↦ lam i ^ (n + 2)` to
`⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ` for any orthonormal eigenbasis of
`K.integralCLM`. -/
theorem hasSum_eigenbasis_pow_iteratedKernelL2 (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (n : ℕ) :
    HasSum (fun i : ι ↦ lam i ^ (n + 2))
      ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ := by
  classical
  have hprod := (b.prod b).hasSum_inner_mul_inner K.toLp (MeasureTheory.iteratedKernelL2 K.toLp n)
  have hterm : ∀ p : ι × ι,
      ⟪K.toLp, (b.prod b) p⟫_ℝ * ⟪(b.prod b) p, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ =
        if p.1 = p.2 then lam p.1 ^ (n + 2) else 0 := by
    rintro ⟨i, j⟩
    rw [real_inner_comm ((b.prod b) (i, j)) K.toLp]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, K.inner_prod_toLp_eigenbasis_self b hb i,
        K.inner_prod_iteratedKernelL2_eigenbasis_self b hb n i, ← pow_succ']
    · rw [ite_eq_right hij, K.inner_prod_toLp_eigenbasis_of_ne b hb hij, zero_mul]
  have hdiag_inj : Function.Injective (fun i : ι ↦ (i, i)) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hcomp := (hdiag_inj.hasSum_iff fun ⟨i, j⟩ hp ↦
    ite_eq_right fun hij ↦ False.elim (hp ⟨i, Prod.ext rfl hij⟩)).2
      (hprod.congr_fun fun p ↦ (hterm p).symm)
  simpa only [Function.comp_def, ite_true] using hcomp

/-- Eigenbasis trace formula: `⟪K.toLp, iteratedKernelL2 K.toLp n⟫_ℝ = ∑' i, lam i ^ (n + 2)`. -/
theorem inner_toLp_iteratedKernelL2_eq_tsum_eigenbasis (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (n : ℕ) :
    ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ = ∑' i : ι, lam i ^ (n + 2) :=
  (hasSum_eigenbasis_pow_iteratedKernelL2 K b hb n).tsum_eq.symm

/-- Unconditional summability of `i ↦ lam i ^ 2` to `l2sq μ K` for any orthonormal eigenbasis of
`K.integralCLM`. -/
theorem hasSum_eigenbasis_sq (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) :
    HasSum (fun i : ι ↦ lam i ^ 2) (l2sq μ K) := by
  have h0 := hasSum_eigenbasis_pow_iteratedKernelL2 K b hb 0
  simpa only [MeasureTheory.iteratedKernelL2_zero, real_inner_self_eq_norm_sq,
    K.norm_toLp_sq] using h0

/-- In any orthonormal eigenbasis of `K.integralCLM`, the squared eigenvalues are summable. -/
theorem summable_eigenbasis_sq (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) :
    Summable (fun i : ι ↦ lam i ^ 2) :=
  (hasSum_eigenbasis_sq K b hb).summable

/-- Eigenbasis Parseval identity: `l2sq μ K = ∑' i, lam i ^ 2` without separability hypotheses on
$(\Omega, \mu)$. -/
theorem l2sq_eq_tsum_eigenbasis (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) :
    l2sq μ K = ∑' i : ι, lam i ^ 2 :=
  (hasSum_eigenbasis_sq K b hb).tsum_eq.symm

/-- Every eigenvalue of `K.integralCLM` satisfies `|r| ≤ ‖K.integralCLM‖`. -/
theorem abs_eigenvalue_le_opNorm (K : SymmKernel Ω μ) {v : Lp ℝ 2 μ} (hv : v ≠ 0) {r : ℝ}
    (hr : K.integralCLM v = r • v) : |r| ≤ ‖K.integralCLM‖ := by
  have hle : |r| * ‖v‖ ≤ ‖K.integralCLM‖ * ‖v‖ := by
    calc |r| * ‖v‖ = ‖r • v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖K.integralCLM v‖ := by rw [hr]
      _ ≤ ‖K.integralCLM‖ * ‖v‖ := K.integralCLM.le_opNorm v
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hv)

/-- For every `k ≥ 2`, `i ↦ |lam i| ^ k` is summable in any orthonormal eigenbasis of
`K.integralCLM`. -/
theorem summable_eigenbasis_abs_pow (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun i : ι ↦ |lam i| ^ k) := by
  have hdom : Summable (fun i : ι ↦ ‖K.integralCLM‖ ^ (k - 2) * lam i ^ 2) :=
    (summable_eigenbasis_sq K b hb).mul_left _
  refine Summable.of_nonneg_of_le (fun i ↦ pow_nonneg (abs_nonneg _) k) (fun i ↦ ?_) hdom
  have hle : |lam i| ≤ ‖K.integralCLM‖ :=
    K.abs_eigenvalue_le_opNorm (b.orthonormal.ne_zero i) (hb i)
  have hk_eq : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq, pow_add, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle (k - 2)) (sq_nonneg _)

/-- For every `k ≥ 2`, `i ↦ lam i ^ k` is summable in any orthonormal eigenbasis of
`K.integralCLM`. -/
theorem summable_eigenbasis_pow (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun i : ι ↦ lam i ^ k) := by
  refine (summable_eigenbasis_abs_pow K b hb hk).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_pow]

/-- Every bounded symmetric kernel on a finite measure space admits an orthonormal Hilbert basis of
eigenvectors of `K.integralCLM` in `L^2(\mu)`, without any separability assumption. -/
theorem exists_eigenbasis_integralCLM (K : SymmKernel Ω μ) :
    ∃ (s : Set (Lp ℝ 2 μ)) (b : HilbertBasis s ℝ (Lp ℝ 2 μ)) (lam : s → ℝ),
      ∀ i : s, K.integralCLM (b i) = lam i • b i := by
  obtain ⟨s, b, lam, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      K.isCompactOperator_integralCLM K.isSelfAdjoint_integralCLM.isSymmetric
  refine ⟨s, b, lam, fun i ↦ ?_⟩
  rw [hb_coe]
  exact (hev i).apply_eq_smul

end EigenbasisExpansion

/-! ### 2. Spectral Parseval identity and trace moments in terms of `specMult` -/

section ParsevalSpecMult

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- For every nonzero `r : ℝ`, only finitely many indices in an orthonormal eigenbasis of
`K.integralCLM` have eigenvalue `r`. -/
theorem finite_eigenbasis_eq (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) {r : ℝ} (hr : r ≠ 0) :
    Set.Finite {i : ι | lam i = r} := by
  have hev := (summable_eigenbasis_sq K b hb).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (sq_pos_of_ne_zero hr))
  rw [Filter.eventually_cofinite] at hev
  exact hev.subset fun i hi ↦ by
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [hi]
    exact lt_irrefl _

/-- For every nonzero `r : ℝ`, the number of eigenbasis vectors with eigenvalue `r` equals
`K.specMult r`. -/
theorem card_eigenbasis_eq_specMult (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) {r : ℝ} (hr : r ≠ 0) :
    (finite_eigenbasis_eq K b hb hr).toFinset.card = K.specMult r := by
  classical
  have hfin := finite_eigenbasis_eq K b hb hr
  have : FiniteDimensional ℝ
      (Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) r) :=
    K.finiteDimensional_eigenspace hr
  set Er := Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) r
  set Ir := {i : ι | lam i = r}
  let _ : Fintype Ir := hfin.fintype
  let v : Ir → Er := fun j ↦
    ⟨b j.val, Module.End.mem_eigenspace_iff.2
        (by rw [ContinuousLinearMap.coe_coe, hb j.val, j.property])⟩
  have hv_ortho : Orthonormal ℝ v :=
    ((Submodule.subtypeₗᵢ Er).orthonormal_comp_iff (v := v)).1
      (b.orthonormal.comp _ Subtype.val_injective)
  have hspan : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ hy_orth
    refine Subtype.ext ?_
    change y = 0
    refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
    rw [HilbertBasis.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hi : lam i = r
    · have h0 := (Submodule.mem_orthogonal' _ ⟨y, hy⟩).1 hy_orth (v ⟨i, hi⟩)
        (Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : Ir)))
      simpa only [v, Submodule.coe_inner, inner_eq_zero_symm] using h0
    · have hdiff :=
        K.isSelfAdjoint_integralCLM.isSymmetric.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul
          (hb i) (Module.End.mem_eigenspace_iff.1 hy)
      simp only [sub_self, LinearMap.zero_apply, inner_zero_right] at hdiff
      exact (mul_eq_zero.1 hdiff.symm).resolve_left fun hsub ↦ hi (sub_eq_zero.1 hsub).symm
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
    have : CompleteSpace Er := FiniteDimensional.completeSpace ℝ Er
    have hcl := (Submodule.isClosed_of_finiteDimensional
      (Submodule.span ℝ (Set.range v))).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_eq_bot_iff]
    simpa [hcl] using hspan
  let ob : OrthonormalBasis Ir ℝ Er := OrthonormalBasis.mk hv_ortho htop.ge
  rw [K.specMult_of_ne_zero hr]
  exact (Set.Finite.card_toFinset hfin).trans (Module.finrank_eq_card_basis ob.toBasis).symm

private theorem tsum_fiber_eigenbasis_eq (K : SymmKernel Ω μ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {lam : ι → ℝ}
    (hb : ∀ i, K.integralCLM (b i) = lam i • b i) (f : ℝ → ℝ) (hf0 : f 0 = 0) (r : ℝ) :
    (∑' i : lam ⁻¹' {r}, f (lam i)) = (K.specMult r : ℝ) * f r := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hzero : (fun i : lam ⁻¹' {0} ↦ f (lam i)) = fun _ ↦ (0 : ℝ) := by
      funext i
      have hi : lam i.val = 0 := i.property
      rw [hi, hf0]
    rw [hzero, tsum_zero, K.specMult_zero, Nat.cast_zero, zero_mul]
  · have hfin := finite_eigenbasis_eq K b hb hr
    let _ : Fintype {i : ι | lam i = r} := hfin.fintype
    change (∑' i : {i : ι | lam i = r}, f (lam i.val)) = (K.specMult r : ℝ) * f r
    rw [tsum_fintype]
    have hconst : ∑ i : {i : ι | lam i = r}, f (lam i.val) = ∑ _ : {i : ι | lam i = r}, f r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : lam i.val = r := i.property
      rw [hi]
    rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Set.Finite.card_toFinset hfin, card_eigenbasis_eq_specMult K b hb hr]

/-- For every `k ≥ 2`, the weighted eigenvalue power series `r ↦ (K.specMult r : ℝ) * |r| ^ k` is
summable over `ℝ`. -/
theorem summable_specMult_mul_abs_pow (K : SymmKernel Ω μ) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun r : ℝ ↦ (K.specMult r : ℝ) * |r| ^ k) := by
  obtain ⟨s, b, lam, hb⟩ := K.exists_eigenbasis_integralCLM
  have hsum := (summable_eigenbasis_abs_pow K b hb hk).hasSum.tsum_fiberwise lam
  refine hsum.summable.congr fun r ↦ ?_
  exact tsum_fiber_eigenbasis_eq K b hb (fun t ↦ |t| ^ k) (by simp [show k ≠ 0 by omega]) r

/-- For every `k ≥ 2`, the weighted eigenvalue power series `r ↦ (K.specMult r : ℝ) * r ^ k` is
summable over `ℝ`. -/
theorem summable_specMult_mul_pow (K : SymmKernel Ω μ) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun r : ℝ ↦ (K.specMult r : ℝ) * r ^ k) := by
  refine (K.summable_specMult_mul_abs_pow hk).of_norm_bounded fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

/-- **Iterated-kernel trace formula**: for any bounded symmetric kernel `K` on a finite measure
space,
`⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ = ∑' r : ℝ, (K.specMult r : ℝ) * r ^ (n + 2)`.
-/
theorem inner_toLp_iteratedKernelL2_eq_tsum_specMult (K : SymmKernel Ω μ) (n : ℕ) :
    ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ =
      ∑' r : ℝ, (K.specMult r : ℝ) * r ^ (n + 2) := by
  obtain ⟨s, b, lam, hb⟩ := K.exists_eigenbasis_integralCLM
  have hsum := (hasSum_eigenbasis_pow_iteratedKernelL2 K b hb n).tsum_fiberwise lam
  rw [← hsum.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  exact tsum_fiber_eigenbasis_eq K b hb (fun t ↦ t ^ (n + 2)) (by simp) r

/-- **Parseval's theorem for symmetric kernels**: for any bounded symmetric kernel `K` on a finite
measure space $(\Omega, \mu)$ (without any separability assumption),
`l2sq μ K = ∑' r : ℝ, (K.specMult r : ℝ) * r ^ 2`. -/
theorem l2sq_eq_tsum_specMult (K : SymmKernel Ω μ) :
    l2sq μ K = ∑' r : ℝ, (K.specMult r : ℝ) * r ^ 2 := by
  have h0 := K.inner_toLp_iteratedKernelL2_eq_tsum_specMult 0
  simpa only [MeasureTheory.iteratedKernelL2_zero, real_inner_self_eq_norm_sq,
    K.norm_toLp_sq] using h0

/-- Reindexing the spectral power sum over the countable subtype `{r : ℝ // K.specMult r ≠ 0}` of
nonzero eigenvalues with positive multiplicity. -/
theorem tsum_specMult_mul_pow_eq_tsum_subtype (K : SymmKernel Ω μ) (k : ℕ) :
    (∑' r : ℝ, (K.specMult r : ℝ) * r ^ k) =
      ∑' r : {r : ℝ // K.specMult r ≠ 0}, (K.specMult r.val : ℝ) * r.val ^ k := by
  refine (tsum_subtype_eq_of_support_subset
    (f := fun r : ℝ ↦ (K.specMult r : ℝ) * r ^ k)
    (s := {r : ℝ | K.specMult r ≠ 0}) fun r hr ↦ ?_).symm
  intro hzero
  exact hr (by simp [hzero])

/-- Reindexing the absolute spectral power sum over `{r : ℝ // K.specMult r ≠ 0}`. -/
theorem tsum_specMult_mul_abs_pow_eq_tsum_subtype (K : SymmKernel Ω μ) (k : ℕ) :
    (∑' r : ℝ, (K.specMult r : ℝ) * |r| ^ k) =
      ∑' r : {r : ℝ // K.specMult r ≠ 0}, (K.specMult r.val : ℝ) * |r.val| ^ k := by
  refine (tsum_subtype_eq_of_support_subset
    (f := fun r : ℝ ↦ (K.specMult r : ℝ) * |r| ^ k)
    (s := {r : ℝ | K.specMult r ≠ 0}) fun r hr ↦ ?_).symm
  intro hzero
  exact hr (by simp [hzero])

/-- Splitting the spectral `k`-th moment (`k ≥ 2`) at threshold `c > 0` into the finite sum over
nonzero eigenvalues with `c < |r|` and the summable tail over `|r| ≤ c`. -/
theorem tsum_specMult_mul_pow_eq_sum_add_tsum_abs_le (K : SymmKernel Ω μ) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 2 ≤ k) :
    (∑' r : ℝ, (K.specMult r : ℝ) * r ^ k) =
      (∑ r ∈ (K.finite_specMult_ne_zero_of_abs_gt hc).toFinset,
          (K.specMult r : ℝ) * r ^ k) +
        ∑' r : {r : ℝ // |r| ≤ c}, (K.specMult r.val : ℝ) * r.val ^ k := by
  classical
  let f : ℝ → ℝ := fun r ↦ (K.specMult r : ℝ) * r ^ k
  have hf : Summable f := K.summable_specMult_mul_pow hk
  have hsplit := (hf.tsum_subtype_add_tsum_subtype_compl {r : ℝ | c < |r|}).symm
  have hhead : (∑' r : {r : ℝ | c < |r|}, f r) =
      ∑ r ∈ (K.finite_specMult_ne_zero_of_abs_gt hc).toFinset, f r := by
    rw [← Finset.tsum_subtype', tsum_subtype, tsum_subtype]
    refine tsum_congr fun r ↦ ?_
    by_cases hr : r ∈ ((K.finite_specMult_ne_zero_of_abs_gt hc).toFinset : Set ℝ)
    · have h1 : c < |r| := (by simpa [Set.mem_ofPred_eq] using hr : c < |r| ∧ _).1
      rw [Set.indicator_of_mem (Set.mem_ofPred_eq ▸ h1), Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr]
      by_cases h1 : c < |r|
      · have h2 : K.specMult r = 0 := by simpa [Set.mem_ofPred_eq, h1] using hr
        rw [Set.indicator_of_mem (Set.mem_ofPred_eq ▸ h1)]; simp [f, h2]
      · rw [Set.indicator_of_notMem (Set.mem_ofPred_eq ▸ h1)]
  have htail : (∑' r : ↑({r : ℝ | c < |r|}ᶜ), f r) = ∑' r : {r : ℝ // |r| ≤ c}, f r := by
    let e : {r : ℝ // |r| ≤ c} ≃ ↑({r : ℝ | c < |r|}ᶜ) :=
      { toFun := fun r ↦
          ⟨r.val, by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]; exact r.property⟩
        invFun := fun r ↦
          ⟨r.val, by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using r.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq]; rfl
  rw [hsplit, hhead, htail]

end ParsevalSpecMult

end SymmKernel

section GraphonParseval

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Parseval's theorem for graphons**: for any graphon `W` on a probability space $(\Omega, \mu)$,
`l2sq μ W.toSymmKernel = ∑' r : ℝ, (W.toSymmKernel.specMult r : ℝ) * r ^ 2`. -/
theorem Graphon.l2sq_eq_tsum_specMult (W : Graphon Ω μ) :
    l2sq μ W.toSymmKernel = ∑' r : ℝ, (W.toSymmKernel.specMult r : ℝ) * r ^ 2 :=
  W.toSymmKernel.l2sq_eq_tsum_specMult

end GraphonParseval

end TauCeti.DenseGraphLimits

/-! ### 3. Cycle homomorphism densities as eigenvalue power sums -/

namespace SimpleGraph

private theorem cycleEdge_injective (n : ℕ) :
    Function.Injective (fun i : Fin (n + 3) ↦ s(i, i + 1)) := by
  intro i j hij
  rcases Sym2.eq_iff.1 hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have hstep : j + ((1 : Fin (n + 3)) + 1) = j + 0 := by
      rw [← add_assoc, ← h1, h2, add_zero]
    have hzero : ((1 : Fin (n + 3)) + 1 : Fin (n + 3)).val = (0 : Fin (n + 3)).val :=
      congrArg Fin.val (add_left_cancel hstep)
    rw [Fin.val_add, Fin.val_zero, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at hzero
    omega

/-- The edge finset of `SimpleGraph.cycleGraph (n + 3)` is the image of `Fin (n + 3)` under the
injective map `i ↦ s(i, i + 1)`. -/
theorem edgeFinset_cycleGraph (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).edgeFinset =
      Finset.univ.image (fun i : Fin (n + 3) ↦ s(i, i + 1)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.cycleGraph_adj, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · refine ⟨v, ?_⟩
        rw [sub_eq_iff_eq_add.1 h, add_comm 1 v, Sym2.eq_swap]
      · refine ⟨u, ?_⟩
        rw [sub_eq_iff_eq_add.1 h, add_comm 1 u]
    · rintro ⟨i, hi⟩
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (add_sub_cancel_left i 1)
      · exact Or.inl (add_sub_cancel_left i 1)

/-- For every `k ≥ 3`, `SimpleGraph.cycleGraph k` has `k` edges. -/
theorem cycleGraph_edgeFinset_card {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).edgeFinset.card = k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  rw [edgeFinset_cycleGraph, Finset.card_image_of_injective _ (cycleEdge_injective n),
    Finset.card_univ, Fintype.card_fin]

end SimpleGraph

namespace TauCeti.DenseGraphLimits

section CycleEdges

/-- Expanding the product of symmetric-kernel edge factors around `SimpleGraph.cycleGraph (n + 3)`
as `∏ i : Fin (n + 3), K (x i) (x (i + 1))`. -/
theorem prod_edgeFactor_cycleGraph {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : SymmKernel Ω μ) (n : ℕ) (x : Fin (n + 3) → Ω) :
    ∏ e ∈ (SimpleGraph.cycleGraph (n + 3)).edgeFinset, K.edgeFactor x e =
      ∏ i : Fin (n + 3), K (x i) (x (i + 1)) := by
  rw [SimpleGraph.edgeFinset_cycleGraph,
    Finset.prod_image (fun i _ j _ h ↦ SimpleGraph.cycleEdge_injective n h)]
  exact Finset.prod_congr rfl fun i _ ↦ K.edgeFactor_mk x i (i + 1)

end CycleEdges

namespace SymmKernel

section PathChain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Iterated pointwise path-chain integral kernel: `K.pathChain 0 x y = K x y` and
`K.pathChain (m + 1) x y = ∫ z, K x z * K.pathChain m z y ∂μ`. -/
def pathChain (K : SymmKernel Ω μ) (m : ℕ) (x y : Ω) : ℝ :=
  Nat.rec (fun x y ↦ K x y) (fun _ P x y ↦ ∫ z, K x z * P z y ∂μ) m x y

/-- Definitional unfolding of `SymmKernel.pathChain`. -/
theorem pathChain_def (K : SymmKernel Ω μ) (m : ℕ) (x y : Ω) :
    K.pathChain m x y =
      Nat.rec (fun x y ↦ K x y) (fun _ P x y ↦ ∫ z, K x z * P z y ∂μ) m x y := by
  rw [pathChain]

@[simp, grind =]
theorem pathChain_zero (K : SymmKernel Ω μ) (x y : Ω) : K.pathChain 0 x y = K x y := by
  rw [pathChain_def]
  rfl

@[simp, grind =]
theorem pathChain_succ (K : SymmKernel Ω μ) (m : ℕ) (x y : Ω) :
    K.pathChain (m + 1) x y = ∫ z, K x z * K.pathChain m z y ∂μ := by
  rw [pathChain_def]
  simp_rw [← pathChain_def]

/-- Joint measurability of `K.pathChain m` on `Ω × Ω` for any `SFinite` measure `μ`. -/
theorem measurable_pathChain [SFinite μ] (K : SymmKernel Ω μ) :
    ∀ m : ℕ, Measurable (Function.uncurry (K.pathChain m))
  | 0 => by
    have heq : Function.uncurry (K.pathChain 0) = Function.uncurry (K : Ω → Ω → ℝ) :=
      funext fun p ↦ K.pathChain_zero p.1 p.2
    rw [heq]
    exact K.measurable
  | m + 1 => by
    have ih := measurable_pathChain K m
    have heq : Function.uncurry (K.pathChain (m + 1)) =
        fun p : Ω × Ω ↦ ∫ z, K p.1 z * K.pathChain m z p.2 ∂μ :=
      funext fun p ↦ K.pathChain_succ m p.1 p.2
    rw [heq]
    have hm : Measurable (fun p : (Ω × Ω) × Ω ↦ K p.1.1 p.2 * K.pathChain m p.2 p.1.2) :=
      (K.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform bound on `K.pathChain m` on any finite measure space. -/
theorem abs_pathChain_le_of_finite [IsFiniteMeasure μ] {K : SymmKernel Ω μ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x y, |K x y| ≤ C) :
    ∀ (m : ℕ) (x y : Ω), |K.pathChain m x y| ≤ C ^ (m + 1) * (μ.real Set.univ) ^ m
  | 0, x, y => by simpa using hC x y
  | m + 1, x, y => by
    have ih := abs_pathChain_le_of_finite hC0 hC m
    have hm : Measurable (fun z ↦ K x z * K.pathChain m z y) :=
      (K.measurable.comp (measurable_const.prodMk measurable_id)).mul
        ((K.measurable_pathChain m).comp (measurable_id.prodMk measurable_const))
    have hint : Integrable (fun z ↦ K x z * K.pathChain m z y) μ := by
      refine (integrable_const (C * (C ^ (m + 1) * (μ.real Set.univ) ^ m))).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC x z) (ih z y) (abs_nonneg _) hC0
    rw [pathChain_succ]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono hint.abs
      (integrable_const (C * (C ^ (m + 1) * (μ.real Set.univ) ^ m))) fun z ↦ ?_).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (hC x z) (ih z y) (abs_nonneg _) hC0
    · simp only [integral_const, smul_eq_mul]
      ring

/-- Existence of a uniform bound on `K.pathChain m` for any finite measure `μ`. -/
theorem exists_bound_pathChain [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |K.pathChain m x y| ≤ B := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hC' : ∀ x y, |K x y| ≤ max C 0 := fun x y ↦ (hC x y).trans (le_max_left _ _)
  refine ⟨max C 0 ^ (m + 1) * (μ.real Set.univ) ^ m,
    mul_nonneg (pow_nonneg (le_max_right _ _) _) (pow_nonneg measureReal_nonneg _),
    fun x y ↦ abs_pathChain_le_of_finite (le_max_right _ _) hC' m x y⟩

/-- On a probability space, if `|K x y| ≤ C` (`0 ≤ C`), then `|K.pathChain m x y| ≤ C ^ (m + 1)`. -/
theorem abs_pathChain_le [IsProbabilityMeasure μ] {K : SymmKernel Ω μ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x y, |K x y| ≤ C) (m : ℕ) (x y : Ω) :
    |K.pathChain m x y| ≤ C ^ (m + 1) := by
  simpa using abs_pathChain_le_of_finite hC0 hC m x y

/-- `K.pathChain m` agrees `(μ.prod μ)`-almost everywhere with `iteratedKernelL2 K.toLp m`. -/
theorem coeFn_iteratedKernelL2_eq_pathChain [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ∀ m : ℕ, (MeasureTheory.iteratedKernelL2 K.toLp m : Ω × Ω → ℝ) =ᵐ[μ.prod μ]
      fun p : Ω × Ω ↦ K.pathChain m p.1 p.2
  | 0 => by simp [K.coeFn_toLp]
  | m + 1 => by
    have ih := coeFn_iteratedKernelL2_eq_pathChain K m
    have hfst : ∀ᵐ q : Ω × Ω ∂(μ.prod μ), ∀ᵐ z ∂μ, K.toLp (q.1, z) = K q.1 z :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod K.coeFn_toLp)
    have hsnd : ∀ᵐ q : Ω × Ω ∂(μ.prod μ), ∀ᵐ z ∂μ,
        MeasureTheory.iteratedKernelL2 K.toLp m (z, q.2) = K.pathChain m z q.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod <|
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp ih)
    rw [MeasureTheory.iteratedKernelL2_succ]
    filter_upwards [MeasureTheory.coeFn_compKernelL2 K.toLp
        (MeasureTheory.iteratedKernelL2 K.toLp m), hfst, hsnd] with q hq hq1 hq2
    rw [hq, pathChain_succ]
    refine integral_congr_ae ((hq1.and hq2).mono fun z ⟨hz1, hz2⟩ ↦ ?_)
    dsimp only; rw [hz1, hz2]

/-- Right-step recurrence for `SymmKernel.pathChain`: integrating `K.pathChain m x z * K z y` in
`z` equals `K.pathChain (m + 1) x y`. -/
theorem pathChain_succ_right [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ∀ (m : ℕ) (x y : Ω), ∫ z, K.pathChain m x z * K z y ∂μ = K.pathChain (m + 1) x y
  | 0, x, y => by simp
  | m + 1, x, y => by
    obtain ⟨C, hC⟩ := K.exists_bound
    obtain ⟨B, hB0, hB⟩ := K.exists_bound_pathChain m
    have hM : 0 ≤ max C 0 := le_max_right _ _
    have hint : Integrable (fun p : Ω × Ω ↦ K x p.2 * K.pathChain m p.2 p.1 * K p.1 y)
        (μ.prod μ) := by
      refine (integrable_const (max C 0 * B * max C 0)).mono'
        ((((K.measurable.comp (measurable_const.prodMk measurable_snd)).mul
          ((K.measurable_pathChain m).comp (measurable_snd.prodMk measurable_fst))).mul
          (K.measurable.comp (measurable_fst.prodMk measurable_const)))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC x p.2).trans (le_max_left _ _)) (hB p.2 p.1)
          (abs_nonneg _) hM)
        ((hC p.1 y).trans (le_max_left _ _)) (abs_nonneg _) (mul_nonneg hM hB0)
    calc ∫ b, K.pathChain (m + 1) x b * K b y ∂μ
        = ∫ b, (∫ z, K x z * K.pathChain m z b ∂μ) * K b y ∂μ := by simp_rw [pathChain_succ]
      _ = ∫ b, ∫ z, K x z * K.pathChain m z b * K b y ∂μ ∂μ :=
          integral_congr_ae (ae_of_all _ fun b ↦ (integral_mul_const _ _).symm)
      _ = ∫ p : Ω × Ω, K x p.2 * K.pathChain m p.2 p.1 * K p.1 y ∂(μ.prod μ) :=
          (integral_prod _ hint).symm
      _ = ∫ z, ∫ b, K x z * (K.pathChain m z b * K b y) ∂μ ∂μ := by
          rw [integral_prod_symm _ hint]
          exact integral_congr_ae (ae_of_all _ fun z ↦
            integral_congr_ae (ae_of_all _ fun b ↦ mul_assoc _ _ _))
      _ = ∫ z, K x z * (∫ b, K.pathChain m z b * K b y ∂μ) ∂μ :=
          integral_congr_ae (ae_of_all _ fun z ↦ integral_const_mul _ _)
      _ = ∫ z, K x z * K.pathChain (m + 1) z y ∂μ :=
          integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [pathChain_succ_right K m z y])
      _ = K.pathChain (m + 2) x y := (K.pathChain_succ (m + 1) x y).symm

/-- Symmetry of the iterated path-chain kernel: `K.pathChain m x y = K.pathChain m y x`. -/
theorem pathChain_symm [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ∀ (m : ℕ) (x y : Ω), K.pathChain m x y = K.pathChain m y x
  | 0, x, y => K.symm x y
  | m + 1, x, y => by
    rw [pathChain_succ, ← K.pathChain_succ_right m y x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [K.symm x z, pathChain_symm K m z y, mul_comm])

/-- Inner product `⟪K.toLp, iteratedKernelL2 K.toLp m⟫_ℝ` expressed as the double integral of
`K p.1 p.2 * K.pathChain m p.1 p.2`. -/
theorem inner_toLp_iteratedKernelL2_eq_integral_pathChain [IsFiniteMeasure μ]
    (K : SymmKernel Ω μ) (m : ℕ) :
    ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp m⟫_ℝ =
      ∫ p : Ω × Ω, K p.1 p.2 * K.pathChain m p.1 p.2 ∂(μ.prod μ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [K.coeFn_toLp, K.coeFn_iteratedKernelL2_eq_pathChain m] with p hp1 hp2
  rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]

end PathChain

end SymmKernel

section CycleMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def cycleChainIntegrand (K : SymmKernel Ω μ) (n m : ℕ) (w : Fin (m + 2) → Ω) : ℝ :=
  K.pathChain n (w (Fin.last (m + 1))) (w 0) * ∏ j : Fin (m + 1), K (w j.castSucc) (w j.succ)

private theorem measurable_cycleChainIntegrand (K : SymmKernel Ω μ) (n m : ℕ) :
    Measurable (cycleChainIntegrand K n m) := by
  have h1 : Measurable fun w : Fin (m + 2) → Ω ↦ K.pathChain n (w (Fin.last (m + 1))) (w 0) :=
    (K.measurable_pathChain n).comp
      (Measurable.prodMk (measurable_pi_apply (Fin.last (m + 1))) (measurable_pi_apply 0))
  have h2 : Measurable fun w : Fin (m + 2) → Ω ↦
      ∏ j : Fin (m + 1), K (w j.castSucc) (w j.succ) :=
    Finset.measurable_prod _ fun j _ ↦
      K.measurable.comp
        (Measurable.prodMk (measurable_pi_apply j.castSucc) (measurable_pi_apply j.succ))
  exact h1.mul h2

private theorem exists_bound_cycleChainIntegrand (K : SymmKernel Ω μ) (n m : ℕ) :
    ∃ M : ℝ, ∀ w, |cycleChainIntegrand K n m w| ≤ M := by
  obtain ⟨C, hC⟩ := K.exists_bound
  obtain ⟨B, hB0, hB⟩ := K.exists_bound_pathChain n
  have hM : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨B * max C 0 ^ (m + 1), fun w ↦ ?_⟩
  rw [cycleChainIntegrand, abs_mul, Finset.abs_prod]
  have hprod : (∏ j : Fin (m + 1), |K (w j.castSucc) (w j.succ)|) ≤ max C 0 ^ (m + 1) := by
    calc (∏ j : Fin (m + 1), |K (w j.castSucc) (w j.succ)|)
        ≤ ∏ _ : Fin (m + 1), max C 0 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun _ _ ↦ (hC _ _).trans (le_max_left _ _))
      _ = max C 0 ^ (m + 1) := by simp
  exact mul_le_mul (hB _ _) hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hB0

private theorem integral_cycleChainIntegrand_succ (K : SymmKernel Ω μ) (n m : ℕ) :
    (∫ w : Fin (m + 3) → Ω, cycleChainIntegrand K n (m + 1) w ∂(Measure.pi fun _ ↦ μ)) =
      ∫ w : Fin (m + 2) → Ω, cycleChainIntegrand K (n + 1) m w ∂(Measure.pi fun _ ↦ μ) := by
  obtain ⟨M, hM⟩ := exists_bound_cycleChainIntegrand K n (m + 1)
  have hint : Integrable (cycleChainIntegrand K n (m + 1)) (Measure.pi fun _ : Fin (m + 3) ↦ μ) :=
    (integrable_const M).mono' (measurable_cycleChainIntegrand K n (m + 1)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hM w)
  rw [TauCeti.integral_pi_fin_succ_eq_integral_integral_finCons (fun _ ↦ μ) hint]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hcons : ∀ a : Ω, cycleChainIntegrand K n (m + 1) (Fin.cons a w) =
      (K.pathChain n (w (Fin.last (m + 1))) a * K a (w 0)) *
        ∏ j : Fin (m + 1), K (w j.castSucc) (w j.succ) := fun a ↦ by
    dsimp only [cycleChainIntegrand]
    rw [← Fin.succ_last (m + 1), Fin.cons_succ, Fin.cons_zero, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
    rw [mul_assoc]
  simp_rw [hcons, integral_mul_const, K.pathChain_succ_right n (w (Fin.last (m + 1))) (w 0)]
  rfl

private theorem integral_cycleChainIntegrand_zero (K : SymmKernel Ω μ) (n : ℕ) :
    (∫ w : Fin 2 → Ω, cycleChainIntegrand K n 0 w ∂(Measure.pi fun _ ↦ μ)) =
      ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp n⟫_ℝ := by
  have hmp : (∫ p : Ω × Ω,
      cycleChainIntegrand K n 0 ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) ∂(μ.prod μ)) =
      ∫ w : Fin 2 → Ω, cycleChainIntegrand K n 0 w ∂(Measure.pi fun _ ↦ μ) :=
    (measurePreserving_finTwoArrow μ).symm.integral_comp' (cycleChainIntegrand K n 0)
  rw [← hmp, K.inner_toLp_iteratedKernelL2_eq_integral_pathChain n]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [cycleChainIntegrand]
  rw [Fin.prod_univ_one]
  simp only [MeasurableEquiv.finTwoArrow_symm_apply, Matrix.empty_eq finZeroElim,
    Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons, Fin.castSucc_zero,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  change K.pathChain n (![p.1, p.2] 1) p.1 * K p.1 p.2 = K p.1 p.2 * K.pathChain n p.1 p.2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [K.pathChain_symm n p.2 p.1, mul_comm]

private theorem integral_cycleChainIntegrand_eq (K : SymmKernel Ω μ) :
    ∀ (m n : ℕ),
      (∫ w : Fin (m + 2) → Ω, cycleChainIntegrand K n m w ∂(Measure.pi fun _ ↦ μ)) =
        ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp (n + m)⟫_ℝ
  | 0, n => by simpa using integral_cycleChainIntegrand_zero K n
  | m + 1, n => by
    rw [integral_cycleChainIntegrand_succ, integral_cycleChainIntegrand_eq K m (n + 1),
      Nat.add_assoc, Nat.add_comm 1 m]

private theorem fin_castSucc_add_one {n : ℕ} (j : Fin n) :
    (j.castSucc : Fin (n + 1)) + 1 = j.succ := by
  cases n with | zero => exact j.elim0 | succ _ => ext; simp

private theorem fin_last_add_one (n : ℕ) : (Fin.last n : Fin (n + 1)) + 1 = 0 := by
  cases n with | zero => decide | succ _ => ext; simp

/-- **Cycle density equals iterated-kernel inner product**: for any bounded symmetric kernel `K` on
a probability space and every `m : ℕ`,
`kernelHomDensity (SimpleGraph.cycleGraph (m + 3)) K =
  ⟪K.toLp, iteratedKernelL2 K.toLp (m + 1)⟫_ℝ`. -/
theorem kernelHomDensity_cycleGraph_eq_inner_iteratedKernelL2 (K : SymmKernel Ω μ) (m : ℕ) :
    kernelHomDensity (SimpleGraph.cycleGraph (m + 3)) K =
      ⟪K.toLp, MeasureTheory.iteratedKernelL2 K.toLp (m + 1)⟫_ℝ := by
  rw [kernelHomDensity_def]
  have hprod : ∀ x : Fin (m + 3) → Ω,
      (∏ e ∈ (SimpleGraph.cycleGraph (m + 3)).edgeFinset, K.edgeFactor x e) =
        cycleChainIntegrand K 0 (m + 1) x := by
    intro x
    rw [prod_edgeFactor_cycleGraph, Fin.prod_univ_castSucc, fin_last_add_one (m + 2), mul_comm]
    simp only [cycleChainIntegrand, SymmKernel.pathChain_zero]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [fin_castSucc_add_one j]
  simp_rw [hprod]
  simpa using integral_cycleChainIntegrand_eq K (m + 1) 0

/-- **Cycle eigenvalue moment identity (symmetric kernels)**: for every bounded symmetric kernel `K`
on a probability space $(\Omega, \mu)$ and every `k ≥ 3`,
`kernelHomDensity (SimpleGraph.cycleGraph k) K = ∑' r : ℝ, (K.specMult r : ℝ) * r ^ k`. -/
theorem kernelHomDensity_cycleGraph_eq_tsum_specMult (K : SymmKernel Ω μ) {k : ℕ}
    (hk : 3 ≤ k) :
    kernelHomDensity (SimpleGraph.cycleGraph k) K = ∑' r : ℝ, (K.specMult r : ℝ) * r ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [kernelHomDensity_cycleGraph_eq_inner_iteratedKernelL2,
    K.inner_toLp_iteratedKernelL2_eq_tsum_specMult (m + 1)]

/-- **Cycle eigenvalue moment identity (graphons)**: for every graphon `W` on a probability space
$(\Omega, \mu)$ and every `k ≥ 3`,
`homDensity (SimpleGraph.cycleGraph k) W = ∑' r : ℝ, (W.toSymmKernel.specMult r : ℝ) * r ^ k`. -/
theorem homDensity_cycleGraph_eq_tsum_specMult (W : Graphon Ω μ) {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) W =
      ∑' r : ℝ, (W.toSymmKernel.specMult r : ℝ) * r ^ k := by
  rw [← kernelHomDensity_toSymmKernel]
  exact kernelHomDensity_cycleGraph_eq_tsum_specMult W.toSymmKernel hk

/-- Operator-norm and Hilbert–Schmidt moment bound on cycle homomorphism densities:
`|kernelHomDensity (SimpleGraph.cycleGraph k) K| ≤ l2sq μ K * ‖K.integralCLM‖ ^ (k - 2)` for
`k ≥ 3`. -/
theorem abs_kernelHomDensity_cycleGraph_le_l2sq_mul (K : SymmKernel Ω μ) {k : ℕ} (hk : 3 ≤ k) :
    |kernelHomDensity (SimpleGraph.cycleGraph k) K| ≤ l2sq μ K * ‖K.integralCLM‖ ^ (k - 2) := by
  rw [kernelHomDensity_cycleGraph_eq_tsum_specMult K hk]
  have hsum_abs : Summable (fun r : ℝ ↦ ‖(K.specMult r : ℝ) * r ^ k‖) :=
    (K.summable_specMult_mul_abs_pow (by omega : 2 ≤ k)).congr fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  refine (norm_tsum_le_tsum_norm hsum_abs).trans ?_
  have hle : ∀ r : ℝ,
      ‖(K.specMult r : ℝ) * r ^ k‖ ≤ ((K.specMult r : ℝ) * r ^ 2) * ‖K.integralCLM‖ ^ (k - 2) :=
    fun r ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    by_cases hr : K.specMult r = 0
    · simp [hr]
    · have hrop : |r| ≤ ‖K.integralCLM‖ :=
        le_of_not_gt fun hlt ↦ hr (K.specMult_eq_zero_of_opNorm_lt hlt)
      rw [show |r| ^ k = r ^ 2 * |r| ^ (k - 2) by
        rw [← sq_abs r, ← pow_add, Nat.add_sub_cancel' (by omega)], mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hrop (k - 2)) (sq_nonneg r))
        (Nat.cast_nonneg _)
  refine (hsum_abs.tsum_le_tsum hle ((K.summable_specMult_mul_pow le_rfl).mul_right _)).trans_eq
    ?_
  rw [tsum_mul_right, ← K.l2sq_eq_tsum_specMult]

end CycleMoments

end TauCeti.DenseGraphLimits

/-! ### 4. Concrete Parseval and cycle spectral witnesses -/

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

section Witnesses

section ConstHalfWitness

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Spectral sum evaluation for the constant half-density graphon `Graphon.const μ (1 / 2)` on any
probability space. -/
theorem tsum_specMult_const_half_mul_pow (k : ℕ) :
    (∑' r : ℝ,
        ((Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).toSymmKernel.specMult r : ℝ) * r ^ k) =
      (1 / 2 : ℝ) ^ k := by
  have hfun : (fun r : ℝ ↦
      ((Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).toSymmKernel.specMult r : ℝ) *
        r ^ k) =
      fun r : ℝ ↦ if r = 1 / 2 then (1 / 2 : ℝ) ^ k else 0 := funext fun r ↦ by
    rw [SymmKernel.specMult_const_half]
    split_ifs with h <;> [subst h; skip] <;> simp
  rw [hfun, tsum_ite_eq]

/-- Parseval verification for the constant half-density graphon: `l2sq` equals `1 / 4`. -/
theorem l2sq_const_half :
    l2sq μ (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).toSymmKernel = 1 / 4 := by
  rw [Graphon.l2sq_eq_tsum_specMult, tsum_specMult_const_half_mul_pow]; norm_num

/-- Cycle homomorphism density of `Graphon.const μ (1 / 2)` computed directly via
`homDensity_const`. -/
theorem homDensity_cycleGraph_const_half {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩) =
      (1 / 2 : ℝ) ^ k := by
  rw [homDensity_const, SimpleGraph.cycleGraph_edgeFinset_card hk]

/-- Spectral verification of the cycle homomorphism density of `Graphon.const μ (1 / 2)` via
`homDensity_cycleGraph_eq_tsum_specMult`. -/
theorem homDensity_cycleGraph_const_half_spectral {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩) =
        ∑' r : ℝ,
          ((Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).toSymmKernel.specMult r : ℝ) *
            r ^ k ∧
      (∑' r : ℝ,
          ((Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).toSymmKernel.specMult r : ℝ) *
            r ^ k) = (1 / 2 : ℝ) ^ k :=
  ⟨homDensity_cycleGraph_eq_tsum_specMult _ hk, tsum_specMult_const_half_mul_pow μ k⟩

end ConstHalfWitness

section K2Witness

private theorem tsum_specMult_top_two_aux (spec : ℝ → ℕ)
    (hspec : ∀ r : ℝ, spec r = if r = 1 / 2 ∨ r = -(1 / 2) then 1 else 0) (f : ℝ → ℝ) :
    (∑' r : ℝ, (spec r : ℝ) * f r) = f (1 / 2) + f (-(1 / 2)) := by
  have hsupp : ∀ r : ℝ, r ∉ ({(1 / 2 : ℝ), -(1 / 2 : ℝ)} : Finset ℝ) →
      (spec r : ℝ) * f r = 0 := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hspec r, ite_eq_right (not_or.2 hr)]; simp
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by norm_num)]; simp [hspec]

/-- Parseval verification on `finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))`:
`(1 / 2)^2 + (-1 / 2)^2 = 1 / 2`. -/
theorem l2sq_finiteGraphGraphon_top_two :
    l2sq (volume : Measure I) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).toSymmKernel =
      1 / 2 := by
  rw [Graphon.l2sq_eq_tsum_specMult,
    tsum_specMult_top_two_aux _ SymmKernel.specMult_finiteGraphGraphon_top_two (fun r ↦ r ^ 2)]
  norm_num

/-- Cycle homomorphism density of `finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))` via eigenvalues:
`t(C_k, W_{K_2}) = (1 / 2)^k + (-1 / 2)^k` for all `k ≥ 3`. -/
theorem homDensity_cycleGraph_finiteGraphGraphon_top_two {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) =
      (1 / 2 : ℝ) ^ k + (-(1 / 2) : ℝ) ^ k := by
  rw [homDensity_cycleGraph_eq_tsum_specMult _ hk]
  exact tsum_specMult_top_two_aux _ SymmKernel.specMult_finiteGraphGraphon_top_two (fun r ↦ r ^ k)

/-- Odd-cycle cancellation witness: `t(C_3, W_{K_2}) = (1 / 2)^3 + (-1 / 2)^3 = 0`. -/
theorem homDensity_cycleGraph_three_finiteGraphGraphon_top_two :
    homDensity (SimpleGraph.cycleGraph 3) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) = 0 := by
  rw [homDensity_cycleGraph_finiteGraphGraphon_top_two (by decide)]; norm_num

/-- Even-cycle witness: `t(C_4, W_{K_2}) = (1 / 2)^4 + (-1 / 2)^4 = 1 / 8`. -/
theorem homDensity_cycleGraph_four_finiteGraphGraphon_top_two :
    homDensity (SimpleGraph.cycleGraph 4) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) =
      1 / 8 := by
  rw [homDensity_cycleGraph_finiteGraphGraphon_top_two (by decide)]; norm_num

/-- Parseval verification on `finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))` over the
two-point uniform probability space. -/
theorem l2sq_finiteGraphGraphonOnFin_top_two :
    l2sq (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))
        (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel =
      1 / 2 := by
  rw [Graphon.l2sq_eq_tsum_specMult,
    tsum_specMult_top_two_aux _ SymmKernel.specMult_finiteGraphGraphonOnFin_top_two (fun r ↦ r ^ 2)]
  norm_num

/-- Cycle homomorphism density of `finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))`:
`t(C_k, W_{K_2}) = (1 / 2)^k + (-1 / 2)^k` for all `k ≥ 3`. -/
theorem homDensity_cycleGraph_finiteGraphGraphonOnFin_top_two {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))) =
      (1 / 2 : ℝ) ^ k + (-(1 / 2) : ℝ) ^ k := by
  rw [homDensity_cycleGraph_eq_tsum_specMult _ hk]
  exact tsum_specMult_top_two_aux _ SymmKernel.specMult_finiteGraphGraphonOnFin_top_two
    (fun r ↦ r ^ k)

end K2Witness

end Witnesses

end DenseGraphLimits
