module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.L2
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Graphon Spectral Operators, Nonzero Multiplicity, and Isometric Invariance

Let $(\Omega, \mu)$ be a finite measure space and let $K$ be a bounded symmetric kernel
(`SymmKernel Ω μ`). Embedding $K$ into $L^2(\mu \otimes \mu)$ via `SymmKernel.toLp` produces a
self-adjoint compact Hilbert–Schmidt integral operator
$T_K \colon L^2(\mu) \to L^2(\mu)$ (`SymmKernel.integralCLM`) with
$\|T_K\| \le \|K\|_{L^2(\mu \otimes \mu)}$ and, when $L^2(\mu)$ is separable,
$\|T_K\|_{\mathrm{HS}}^2 = \int K^2\,d(\mu \otimes \mu)$.

For $\lambda \in \mathbb{R}$, `SymmKernel.specMult K lam` records the geometric multiplicity
$\dim_{\mathbb{R}} \ker(T_K - \lambda I)$ when $\lambda \neq 0$ and $0$ at $\lambda = 0$
(guarding `Module.finrank` against infinite-dimensional zero eigenspaces). Compactness and
self-adjointness give finite dimensionality of every nonzero eigenspace, finiteness of the set
of nonzero eigenvalues with $|\lambda| > c$ for every $c > 0$, countability of the nonzero
spectrum, and invariance of `specMult` under conjugation by surjective linear isometries
(`specMult_eq_of_linearIsometryEquiv_conj`, `specMult_eq_of_surjective_isometry_conj`) and under
measure-preserving pullbacks (`specMult_comap_of_measurePreserving`). Concrete examples verify
vanishing for the zero kernel, rank-one multiplicity for positive constant graphons on any
probability carrier, and a two-eigenvalue spectrum $\{+1, -1\}$ (and $\{+1/2, -1/2\}$) for $K_2$
both on `Fin 2` and on $[0, 1]$.

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.memLp_two`,
  `TauCeti.DenseGraphLimits.SymmKernel.toLp`,
  `TauCeti.DenseGraphLimits.SymmKernel.toLp_def`,
  `TauCeti.DenseGraphLimits.SymmKernel.toLp_eq_iff`,
  `TauCeti.DenseGraphLimits.SymmKernel.coeFn_toLp`,
  `TauCeti.DenseGraphLimits.SymmKernel.norm_toLp_sq`,
  `TauCeti.DenseGraphLimits.SymmKernel.inner_toLp`,
  `TauCeti.DenseGraphLimits.SymmKernel.adjointKernelL2_toLp`: $L^2(\mu \otimes \mu)$ embedding
  of symmetric kernels and adjoint invariance.
- `TauCeti.DenseGraphLimits.SymmKernel.integralCLM`,
  `TauCeti.DenseGraphLimits.SymmKernel.integralCLM_def`,
  `TauCeti.DenseGraphLimits.SymmKernel.coeFn_integralCLM`,
  `TauCeti.DenseGraphLimits.SymmKernel.integralCLM_eq_iff`,
  `TauCeti.DenseGraphLimits.SymmKernel.isCompactOperator_integralCLM`,
  `TauCeti.DenseGraphLimits.SymmKernel.isSelfAdjoint_integralCLM`,
  `TauCeti.DenseGraphLimits.SymmKernel.norm_integralCLM_le`,
  `TauCeti.DenseGraphLimits.SymmKernel.inner_integralCLM_right`,
  `TauCeti.DenseGraphLimits.SymmKernel.inner_integralCLM_left`,
  `TauCeti.DenseGraphLimits.SymmKernel.hilbertSchmidtNorm_integralCLM_le`,
  `TauCeti.DenseGraphLimits.SymmKernel.hilbertSchmidtNorm_integralCLM_eq`,
  `TauCeti.DenseGraphLimits.SymmKernel.l2sq_eq_sq_hilbertSchmidtNorm`: bundled compact
  self-adjoint Hilbert–Schmidt operator $T_K$ and Hilbert–Schmidt norm identity.
- `TauCeti.DenseGraphLimits.SymmKernel.specMult`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_def`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_zero`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_of_ne_zero`,
  `TauCeti.DenseGraphLimits.SymmKernel.finiteDimensional_eigenspace`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_pos_iff`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_eq_zero_iff`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_eq_zero_of_opNorm_lt`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_eq_zero_of_norm_toLp_lt`,
  `TauCeti.DenseGraphLimits.SymmKernel.finite_specMult_ne_zero_of_abs_gt`,
  `TauCeti.DenseGraphLimits.SymmKernel.countable_specMult_ne_zero`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_neg`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_smul`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_smul_div`: nonzero spectral multiplicity,
  finiteness, countability, and scaling symmetries.
- `TauCeti.DenseGraphLimits.SymmKernel.specMult_eq_of_linearIsometryEquiv_conj`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_eq_of_surjective_isometry_conj`,
  `TauCeti.DenseGraphLimits.SymmKernel.integralCLM_comap_compMeasurePreserving`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_comap_of_measurePreserving`: unitary and
  measure-preserving spectral invariance.
- `TauCeti.DenseGraphLimits.SymmKernel.specMult_zero_kernel`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_const`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_const_half`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_two_smul_finiteGraphGraphonOnFin_top_two`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_finiteGraphGraphonOnFin_top_two`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_finiteGraphGraphon_top_two`,
  `TauCeti.DenseGraphLimits.SymmKernel.specMult_two_smul_finiteGraphGraphon_top_two`: concrete
  zero, rank-one constant, and signed two-eigenvalue spectral examples.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory

open scoped InnerProductSpace unitInterval

namespace TauCeti.DenseGraphLimits

namespace SymmKernel

/-! ### Kernel $L^2$ embedding and Hilbert–Schmidt integral operator -/

section EmbeddingAndOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A bounded symmetric kernel on a finite measure space belongs to $L^2(\mu \otimes \mu)$. -/
theorem memLp_two (K : SymmKernel Ω μ) :
    MemLp (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact MemLp.of_bound K.measurable.aestronglyMeasurable C
    (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hC p.1 p.2)

/-- The $L^2(\mu \otimes \mu)$ equivalence class of a bounded symmetric kernel. -/
def toLp (K : SymmKernel Ω μ) : Lp ℝ 2 (μ.prod μ) :=
  K.memLp_two.toLp (fun p : Ω × Ω ↦ K p.1 p.2)

/-- Definitional unfolding of `SymmKernel.toLp`. -/
theorem toLp_def (K : SymmKernel Ω μ) :
    K.toLp = K.memLp_two.toLp (fun p : Ω × Ω ↦ K p.1 p.2) := by
  rw [toLp]

/-- Almost-everywhere representative of `K.toLp`. -/
@[simp]
theorem coeFn_toLp (K : SymmKernel Ω μ) :
    (K.toLp : Ω × Ω → ℝ) =ᵐ[μ.prod μ] fun p ↦ K p.1 p.2 := by
  rw [toLp_def]
  exact MemLp.coeFn_toLp K.memLp_two

@[simp]
theorem toLp_zero : (0 : SymmKernel Ω μ).toLp = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLp (0 : SymmKernel Ω μ), Lp.coeFn_zero ℝ 2 (μ.prod μ)] with p hp hz
  rw [hp, hz, SymmKernel.coe_zero]
  rfl

@[simp]
theorem toLp_add (K L : SymmKernel Ω μ) : (K + L).toLp = K.toLp + L.toLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLp (K + L), coeFn_toLp K, coeFn_toLp L,
    Lp.coeFn_add K.toLp L.toLp] with p hKL hK hL hadd
  rw [hKL, hadd, Pi.add_apply, hK, hL, SymmKernel.coe_add]
  rfl

@[simp]
theorem toLp_neg (K : SymmKernel Ω μ) : (-K).toLp = -K.toLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLp (-K), coeFn_toLp K, Lp.coeFn_neg K.toLp] with p hn hK hneg
  rw [hn, hneg, Pi.neg_apply, hK, SymmKernel.coe_neg]
  rfl

@[simp]
theorem toLp_sub (K L : SymmKernel Ω μ) : (K - L).toLp = K.toLp - L.toLp := by
  rw [sub_eq_add_neg, toLp_add, toLp_neg, ← sub_eq_add_neg]

@[simp]
theorem toLp_smul (c : ℝ) (K : SymmKernel Ω μ) : (c • K).toLp = c • K.toLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLp (c • K), coeFn_toLp K,
    Lp.coeFn_smul c K.toLp] with p hsmul hK hs
  rw [hsmul, hs, Pi.smul_apply, hK, SymmKernel.coe_smul]
  rfl

@[simp]
theorem norm_toLp_sq (K : SymmKernel Ω μ) : ‖K.toLp‖ ^ 2 = l2sq μ K := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, l2sq_def]
  refine integral_congr_ae ?_
  filter_upwards [K.coeFn_toLp] with p hp
  rw [hp, RCLike.inner_apply, conj_trivial, sq]

@[simp]
theorem inner_toLp (K L : SymmKernel Ω μ) : ⟪K.toLp, L.toLp⟫_ℝ = l2inner μ K L := by
  rw [L2.inner_def, l2inner_def]
  refine integral_congr_ae ?_
  filter_upwards [K.coeFn_toLp, L.coeFn_toLp] with p hpK hpL
  rw [hpK, hpL, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Almost-everywhere characterization of `K.toLp = L`. -/
theorem toLp_eq_iff (K : SymmKernel Ω μ) {L : Lp ℝ 2 (μ.prod μ)} :
    K.toLp = L ↔ (fun p : Ω × Ω ↦ K p.1 p.2) =ᵐ[μ.prod μ] L :=
  ⟨fun h ↦ h ▸ K.coeFn_toLp.symm, fun h ↦ Lp.ext (K.coeFn_toLp.trans h)⟩

/-- A symmetric kernel is invariant under the Hilbert–Schmidt kernel adjoint `adjointKernelL2`. -/
theorem adjointKernelL2_toLp (K : SymmKernel Ω μ) :
    MeasureTheory.adjointKernelL2 K.toLp = K.toLp := by
  refine MeasureTheory.adjointKernelL2_eq_iff.2 ?_
  have hswap := (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp K.coeFn_toLp
  filter_upwards [hswap, K.coeFn_toLp] with p hp1 hp2
  have hp1' : K.toLp p.swap = K p.2 p.1 := hp1
  rw [hp1', hp2, K.symm p.1 p.2, conj_trivial]

/-- The **Hilbert–Schmidt integral operator** $T_K \colon L^2(\mu) \to L^2(\mu)$ associated with
a bounded symmetric kernel $K$, defined via `MeasureTheory.hilbertSchmidtIntegralCLM K.toLp`. -/
def integralCLM (K : SymmKernel Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  MeasureTheory.hilbertSchmidtIntegralCLM K.toLp

/-- Definitional unfolding of `SymmKernel.integralCLM`. -/
theorem integralCLM_def (K : SymmKernel Ω μ) :
    K.integralCLM = MeasureTheory.hilbertSchmidtIntegralCLM K.toLp := by
  rw [integralCLM]

@[simp]
theorem integralCLM_zero : (0 : SymmKernel Ω μ).integralCLM = 0 := by
  rw [integralCLM_def, toLp_zero, map_zero]

@[simp]
theorem integralCLM_add (K L : SymmKernel Ω μ) :
    (K + L).integralCLM = K.integralCLM + L.integralCLM := by
  rw [integralCLM_def, toLp_add, map_add, ← integralCLM_def, ← integralCLM_def]

@[simp]
theorem integralCLM_neg (K : SymmKernel Ω μ) : (-K).integralCLM = -K.integralCLM := by
  rw [integralCLM_def, toLp_neg, map_neg, ← integralCLM_def]

@[simp]
theorem integralCLM_sub (K L : SymmKernel Ω μ) :
    (K - L).integralCLM = K.integralCLM - L.integralCLM := by
  rw [integralCLM_def, toLp_sub, map_sub, ← integralCLM_def, ← integralCLM_def]

@[simp]
theorem integralCLM_smul (c : ℝ) (K : SymmKernel Ω μ) :
    (c • K).integralCLM = c • K.integralCLM := by
  rw [integralCLM_def, toLp_smul, map_smul, ← integralCLM_def]

/-- `K.integralCLM u` agrees $\mu$-a.e. with $x \mapsto \int K(x, y)\,u(y)\,d\mu(y)$. -/
theorem coeFn_integralCLM (K : SymmKernel Ω μ) (u : Lp ℝ 2 μ) :
    (K.integralCLM u : Ω → ℝ) =ᵐ[μ] fun x ↦ ∫ y, K x y * u y ∂μ := by
  rw [integralCLM_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K.toLp u,
    Measure.ae_ae_of_ae_prod K.coeFn_toLp] with x hx hkx
  rw [hx]
  exact integral_congr_ae (hkx.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere characterization of `K.integralCLM u = v`. -/
theorem integralCLM_eq_iff (K : SymmKernel Ω μ) {u v : Lp ℝ 2 μ} :
    K.integralCLM u = v ↔ (fun x ↦ ∫ y, K x y * u y ∂μ) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (K.coeFn_integralCLM u).symm,
    fun h ↦ Lp.ext ((K.coeFn_integralCLM u).trans h)⟩

/-- For every bounded symmetric kernel $K$ on a finite measure space, `K.integralCLM` is a
compact operator on $L^2(\mu)$. -/
theorem isCompactOperator_integralCLM (K : SymmKernel Ω μ) :
    IsCompactOperator K.integralCLM := by
  rw [integralCLM_def]
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM K.toLp

/-- For every bounded symmetric kernel $K$ on a finite measure space, `K.integralCLM` is
self-adjoint on $L^2(\mu)$. -/
theorem isSelfAdjoint_integralCLM (K : SymmKernel Ω μ) :
    IsSelfAdjoint K.integralCLM := by
  rw [integralCLM_def]
  exact MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    K.adjointKernelL2_toLp

/-- Operator norm bound $\|T_K\| \le \|K\|_{L^2(\mu \otimes \mu)}$. -/
theorem norm_integralCLM_le (K : SymmKernel Ω μ) : ‖K.integralCLM‖ ≤ ‖K.toLp‖ := by
  rw [integralCLM_def]
  exact MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le K.toLp

/-- Right inner-product pairing
$\langle v, T_K u \rangle = \int v(x) K(x, y) u(y)\,d(\mu \otimes \mu)$. -/
theorem inner_integralCLM_right (K : SymmKernel Ω μ) (u v : Lp ℝ 2 μ) :
    ⟪v, K.integralCLM u⟫_ℝ = ∫ p, v p.1 * K p.1 p.2 * u p.2 ∂(μ.prod μ) := by
  rw [integralCLM_def, MeasureTheory.inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [K.coeFn_toLp] with p hp
  rw [hp, conj_trivial]

/-- Left inner-product pairing
$\langle T_K u, v \rangle = \int K(x, y) u(y) v(x)\,d(\mu \otimes \mu)$. -/
theorem inner_integralCLM_left (K : SymmKernel Ω μ) (u v : Lp ℝ 2 μ) :
    ⟪K.integralCLM u, v⟫_ℝ = ∫ p, K p.1 p.2 * u p.2 * v p.1 ∂(μ.prod μ) := by
  rw [integralCLM_def, MeasureTheory.inner_hilbertSchmidtIntegralCLM_left]
  refine integral_congr_ae ?_
  filter_upwards [K.coeFn_toLp] with p hp
  simp only [hp, conj_trivial]

/-- Hilbert–Schmidt norm bound $\|T_K\|_{\mathrm{HS}} \le \|K\|_{L^2(\mu \otimes \mu)}$. -/
theorem hilbertSchmidtNorm_integralCLM_le (K : SymmKernel Ω μ) :
    K.integralCLM.hilbertSchmidtNorm ≤ ‖K.toLp‖ := by
  rw [integralCLM_def]
  exact MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le K.toLp

/-- When $L^2(\mu)$ is separable, $\|T_K\|_{\mathrm{HS}} = \|K\|_{L^2(\mu \otimes \mu)}$. -/
@[simp]
theorem hilbertSchmidtNorm_integralCLM_eq (K : SymmKernel Ω μ)
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] :
    K.integralCLM.hilbertSchmidtNorm = ‖K.toLp‖ := by
  rw [integralCLM_def, MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]

/-- When $L^2(\mu)$ is separable, $\int K^2\,d(\mu \otimes \mu) = \|T_K\|_{\mathrm{HS}}^2$. -/
theorem l2sq_eq_sq_hilbertSchmidtNorm (K : SymmKernel Ω μ)
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] :
    l2sq μ K = K.integralCLM.hilbertSchmidtNorm ^ 2 := by
  rw [K.hilbertSchmidtNorm_integralCLM_eq, K.norm_toLp_sq]

end EmbeddingAndOperator

/-! ### Nonzero spectrum multiplicity and finiteness -/

section SpectrumMultiplicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Nonzero spectral multiplicity** of a symmetric kernel $K$ at $\lambda \in \mathbb{R}$:
returns $\dim_{\mathbb{R}} \ker(T_K - \lambda I)$ for $\lambda \neq 0$, and $0$ at $\lambda = 0$
to guard `Module.finrank` against infinite-dimensional zero eigenspaces. -/
def specMult (K : SymmKernel Ω μ) (lam : ℝ) : ℕ :=
  if lam = 0 then 0 else
    Module.finrank ℝ (Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam)

/-- Definitional unfolding of `SymmKernel.specMult`. -/
theorem specMult_def (K : SymmKernel Ω μ) (lam : ℝ) :
    K.specMult lam = if lam = 0 then 0 else
      Module.finrank ℝ (Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam) := by
  rw [specMult]

@[simp, grind =]
theorem specMult_zero (K : SymmKernel Ω μ) : K.specMult 0 = 0 := by
  simp [specMult_def]

/-- For $\lambda \neq 0$, `K.specMult lam` is the dimension of the $\lambda$-eigenspace of $T_K$. -/
theorem specMult_of_ne_zero (K : SymmKernel Ω μ) {lam : ℝ} (hlam : lam ≠ 0) :
    K.specMult lam =
      Module.finrank ℝ (Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam) := by
  simp [specMult_def, hlam]

/-- Every nonzero eigenspace of `K.integralCLM` is finite-dimensional. -/
theorem finiteDimensional_eigenspace (K : SymmKernel Ω μ) {lam : ℝ} (hlam : lam ≠ 0) :
    FiniteDimensional ℝ
      (Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam) :=
  ContinuousLinearMap.finite_dimensional_eigenspace K.isCompactOperator_integralCLM lam hlam

/-- `0 < K.specMult lam` if and only if $\lambda \neq 0$ and the $\lambda$-eigenspace of $T_K$
is nontrivial. -/
theorem specMult_pos_iff (K : SymmKernel Ω μ) (lam : ℝ) :
    0 < K.specMult lam ↔
      lam ≠ 0 ∧ Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam ≠ ⊥ := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · have : FiniteDimensional ℝ
        (Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam) :=
      K.finiteDimensional_eigenspace hlam
    rw [K.specMult_of_ne_zero hlam, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
    exact ⟨fun h ↦ ⟨hlam, h⟩, fun h ↦ h.2⟩

/-- `K.specMult lam = 0` if and only if $\lambda = 0$ or the $\lambda$-eigenspace of $T_K$ is
trivial. -/
theorem specMult_eq_zero_iff (K : SymmKernel Ω μ) (lam : ℝ) :
    K.specMult lam = 0 ↔
      lam = 0 ∨ Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam = ⊥ := by
  rw [← not_iff_not, not_or, ← ne_eq, ← Nat.pos_iff_ne_zero]
  exact K.specMult_pos_iff lam

/-- Any $\lambda$ with $|\lambda| > \|T_K\|$ has `K.specMult lam = 0`. -/
theorem specMult_eq_zero_of_opNorm_lt (K : SymmKernel Ω μ) {lam : ℝ}
    (hlam : ‖K.integralCLM‖ < |lam|) : K.specMult lam = 0 := by
  rw [K.specMult_eq_zero_iff]
  rcases eq_or_ne lam 0 with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr ((Submodule.eq_bot_iff _).2 fun v hv ↦ ?_)
    by_contra hv0
    have hv_eq : K.integralCLM v = lam • v := Module.End.mem_eigenspace_iff.1 hv
    have hle : |lam| * ‖v‖ ≤ ‖K.integralCLM‖ * ‖v‖ := by
      calc |lam| * ‖v‖ = ‖lam • v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖K.integralCLM v‖ := by rw [hv_eq]
        _ ≤ ‖K.integralCLM‖ * ‖v‖ := K.integralCLM.le_opNorm v
    exact hlam.not_ge (le_of_mul_le_mul_right hle (norm_pos_iff.2 hv0))

/-- Any $\lambda$ with $|\lambda| > \|K\|_{L^2(\mu \otimes \mu)}$ has `K.specMult lam = 0`. -/
theorem specMult_eq_zero_of_norm_toLp_lt (K : SymmKernel Ω μ) {lam : ℝ}
    (hlam : ‖K.toLp‖ < |lam|) : K.specMult lam = 0 :=
  K.specMult_eq_zero_of_opNorm_lt (K.norm_integralCLM_le.trans_lt hlam)

/-- Negating the kernel negates eigenvalues: `(-K).specMult lam = K.specMult (-lam)`. -/
@[simp]
theorem specMult_neg (K : SymmKernel Ω μ) (lam : ℝ) :
    (-K).specMult lam = K.specMult (-lam) := by
  have heig : Module.End.eigenspace ((-K).integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam =
      Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) (-lam) := by
    ext v
    simp only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, integralCLM_neg,
      neg_apply, neg_smul, neg_eq_iff_eq_neg]
  rw [specMult_def, specMult_def, heig]
  simp only [neg_eq_zero]

/-- Scaling the kernel by $c \neq 0$ scales eigenvalues by $c$:
`(c • K).specMult (c * lam) = K.specMult lam`. -/
theorem specMult_smul {c : ℝ} (hc : c ≠ 0) (K : SymmKernel Ω μ) (lam : ℝ) :
    (c • K).specMult (c * lam) = K.specMult lam := by
  have heig : Module.End.eigenspace ((c • K).integralCLM : Module.End ℝ (Lp ℝ 2 μ)) (c * lam) =
      Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) lam := by
    ext v
    simp only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, integralCLM_smul,
      smul_apply, mul_smul, smul_right_inj hc]
  rw [specMult_def, specMult_def, heig]
  simp only [mul_eq_zero, hc, false_or]

/-- Scaling the kernel by $c \neq 0$, divided-eigenvalue form:
`(c • K).specMult lam = K.specMult (lam / c)`. -/
theorem specMult_smul_div {c : ℝ} (hc : c ≠ 0) (K : SymmKernel Ω μ) (lam : ℝ) :
    (c • K).specMult lam = K.specMult (lam / c) := by
  simpa only [mul_div_cancel₀ _ hc] using specMult_smul hc K (lam / c)

private theorem finite_specMult_ne_zero_of_gt (K : SymmKernel Ω μ) {c : ℝ} (hc : 0 < c) :
    Set.Finite {lam : ℝ | c < lam ∧ K.specMult lam ≠ 0} := by
  refine (ContinuousLinearMap.finite_eigenvalues_gt_of_isCompactOperator
    K.isCompactOperator_integralCLM K.isSelfAdjoint_integralCLM hc).subset fun lam h ↦ ?_
  exact ⟨h.1, ((K.specMult_pos_iff lam).1 (Nat.pos_iff_ne_zero.2 h.2)).2⟩

/-- For every $c > 0$, only finitely many eigenvalues $\lambda$ with $|\lambda| > c$ have
nonzero multiplicity. -/
theorem finite_specMult_ne_zero_of_abs_gt (K : SymmKernel Ω μ) {c : ℝ} (hc : 0 < c) :
    Set.Finite {lam : ℝ | c < |lam| ∧ K.specMult lam ≠ 0} := by
  have hpos : Set.Finite {lam : ℝ | c < lam ∧ K.specMult lam ≠ 0} :=
    K.finite_specMult_ne_zero_of_gt hc
  have hneg : Set.Finite (Neg.neg '' {mu : ℝ | c < mu ∧ (-K).specMult mu ≠ 0}) :=
    ((-K).finite_specMult_ne_zero_of_gt hc).image Neg.neg
  refine (hpos.union hneg).subset fun lam ⟨hcabs, hne⟩ ↦ ?_
  rcases lt_abs.1 hcabs with hlt | hlt
  · exact Or.inl ⟨hlt, hne⟩
  · exact Or.inr ⟨-lam, ⟨hlt, by simpa [specMult_neg] using hne⟩, neg_neg lam⟩

/-- The set of eigenvalues of `K.integralCLM` with nonzero multiplicity is countable. -/
theorem countable_specMult_ne_zero (K : SymmKernel Ω μ) :
    Set.Countable {lam : ℝ | K.specMult lam ≠ 0} := by
  have hEq : {lam : ℝ | K.specMult lam ≠ 0} =
      ⋃ n : ℕ, {lam : ℝ | (1 / ((n : ℝ) + 1)) < |lam| ∧ K.specMult lam ≠ 0} := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_right]
    refine ⟨fun hne ↦ ?_, fun ⟨_, hne⟩ ↦ hne⟩
    have hlam : lam ≠ 0 := by rintro rfl; simp at hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hlam)
    exact ⟨⟨n, by simpa using hn⟩, hne⟩
  rw [hEq]
  exact Set.countable_iUnion fun n ↦
    (K.finite_specMult_ne_zero_of_abs_gt (by positivity)).countable

end SpectrumMultiplicity

/-! ### Unitary and measure-preserving spectral invariance -/

section SpectralInvariance

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- **Unitary spectral invariance (equivalence form)**: if a linear isometric equivalence
$T \colon L^2(\mu_2) \simeq_{\mathrm{li}} L^2(\mu_1)$ intertwines $K_2$ and $K_1$, then
$K_1$ and $K_2$ have identical spectral multiplicities. -/
theorem specMult_eq_of_linearIsometryEquiv_conj (K₁ : SymmKernel Ω₁ μ₁) (K₂ : SymmKernel Ω₂ μ₂)
    (T : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁)
    (hconj : (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁) ∘L K₂.integralCLM =
      K₁.integralCLM ∘L (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁)) :
    K₁.specMult = K₂.specMult := by
  funext lam
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · rw [K₁.specMult_of_ne_zero hlam, K₂.specMult_of_ne_zero hlam]
    have hconj_pt : ∀ x : Lp ℝ 2 μ₂, K₁.integralCLM (T.toLinearIsometry x) =
        T.toLinearIsometry (K₂.integralCLM x) := fun x ↦
      (DFunLike.congr_fun hconj x).symm
    have hrange : Set.range K₁.integralCLM ⊆ Set.range T.toLinearIsometry := by
      intro y _
      exact ⟨T.symm y, T.apply_symm_apply y⟩
    exact (ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj
      T.toLinearIsometry hconj_pt hrange hlam).symm

/-- **Unitary spectral invariance (surjective isometry form)**: if
$T \colon L^2(\mu_2) \to L^2(\mu_1)$ is surjective, norm-preserving, and intertwines $K_2$ and
$K_1$, then `K₁.specMult = K₂.specMult`. -/
theorem specMult_eq_of_surjective_isometry_conj (K₁ : SymmKernel Ω₁ μ₁) (K₂ : SymmKernel Ω₂ μ₂)
    (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁) (hT_surj : Function.Surjective T)
    (hT_iso : ∀ f, ‖T f‖ = ‖f‖) (hconj : T ∘L K₂.integralCLM = K₁.integralCLM ∘L T) :
    K₁.specMult = K₂.specMult := by
  let J : Lp ℝ 2 μ₂ →ₗᵢ[ℝ] Lp ℝ 2 μ₁ := ⟨T.toLinearMap, hT_iso⟩
  let U : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁ := LinearIsometryEquiv.ofSurjective J hT_surj
  have hU : (U : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁) = T := ContinuousLinearMap.ext fun _ ↦ rfl
  exact specMult_eq_of_linearIsometryEquiv_conj K₁ K₂ U (by rw [hU]; exact hconj)

end SpectralInvariance

section ComapInvariance

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure μ']

/-- Intertwining between a kernel and its measure-preserving pullback via
`Lp.compMeasurePreservingₗᵢ`. -/
theorem integralCLM_comap_compMeasurePreserving (K : SymmKernel Ω μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f μ' μ) (u : Lp ℝ 2 μ) :
    (K.comap f hf.measurable μ').integralCLM (Lp.compMeasurePreservingₗᵢ ℝ f hf u) =
      Lp.compMeasurePreservingₗᵢ ℝ f hf (K.integralCLM u) := by
  refine ((K.comap f hf.measurable μ').integralCLM_eq_iff).2 ?_
  have hKu := hf.quasiMeasurePreserving.ae_eq_comp (K.coeFn_integralCLM u)
  filter_upwards [Lp.coeFn_compMeasurePreserving (K.integralCLM u) hf, hKu] with x' hx1 hx2
  simp only [Lp.compMeasurePreservingₗᵢ_apply]
  rw [hx1, hx2]
  have hu_ae :
      (fun y' ↦ (K.comap f hf.measurable μ') x' y' * Lp.compMeasurePreserving f hf u y') =ᵐ[μ']
        fun y' ↦ K (f x') (f y') * u (f y') := by
    filter_upwards [Lp.coeFn_compMeasurePreserving u hf] with y' hy'
    rw [SymmKernel.comap_apply, hy', Function.comp_apply]
  have hm : AEStronglyMeasurable (fun y ↦ K (f x') y * u y) (Measure.map f μ') := by
    rw [hf.map_eq]
    exact (K.measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  have hint : ∫ y', K (f x') (f y') * u (f y') ∂μ' = ∫ y, K (f x') y * u y ∂μ := by
    rw [← MeasureTheory.integral_map hf.aemeasurable hm]
    congr 1
    exact hf.map_eq
  exact (integral_congr_ae hu_ae).trans hint

/-- **Measure-preserving spectral invariance**: pulling a symmetric kernel back along any
measure-preserving map leaves `specMult` unchanged. -/
theorem specMult_comap_of_measurePreserving (K : SymmKernel Ω μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f μ' μ) :
    (K.comap f hf.measurable μ').specMult = K.specMult := by
  funext lam
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · let K' := K.comap f hf.measurable μ'
    let J : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ' := Lp.compMeasurePreservingₗᵢ ℝ f hf
    have hconj : ∀ u : Lp ℝ 2 μ, K'.integralCLM (J u) = J (K.integralCLM u) :=
      fun u ↦ integralCLM_comap_compMeasurePreserving K hf u
    have hrange : Set.range K'.integralCLM ⊆ Set.range J := by
      rintro _ ⟨v, rfl⟩
      let v_mk := (Lp.aestronglyMeasurable v).mk v
      have hv_ae : v =ᵐ[μ'] v_mk := (Lp.aestronglyMeasurable v).ae_eq_mk
      let g : Ω → ℝ := fun x ↦ ∫ y', K x (f y') * v_mk y' ∂μ'
      have hg_sm : StronglyMeasurable g := by
        have hK : StronglyMeasurable (fun p : Ω × Ω' ↦ K p.1 (f p.2)) :=
          (K.measurable.comp
            (measurable_fst.prodMk (hf.measurable.comp measurable_snd))).stronglyMeasurable
        have hv_sm : StronglyMeasurable (fun p : Ω × Ω' ↦ v_mk p.2) :=
          ((Lp.aestronglyMeasurable v).stronglyMeasurable_mk.comp_measurable measurable_snd)
        exact (hK.mul hv_sm).integral_prod_right'
      have hg_comp_ae : (fun x' ↦ g (f x')) =ᵐ[μ'] K'.integralCLM v := by
        filter_upwards [K'.coeFn_integralCLM v] with x' hx'
        rw [hx']
        refine integral_congr_ae (hv_ae.symm.mono fun y' hy' ↦ ?_)
        dsimp only
        rw [K.comap_apply, hy']
      have hg_mem_comp : MemLp (fun x' ↦ g (f x')) 2 μ' :=
        (Lp.memLp (K'.integralCLM v)).ae_eq hg_comp_ae.symm
      have hg_mem : MemLp g 2 μ := by
        rw [← hf.map_eq]
        exact (memLp_map_measure_iff (hg_sm.aestronglyMeasurable) hf.aemeasurable).2 hg_mem_comp
      refine ⟨hg_mem.toLp g, Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_compMeasurePreserving (hg_mem.toLp g) hf,
        hf.quasiMeasurePreserving.ae_eq_comp hg_mem.coeFn_toLp, hg_comp_ae] with x' h1 h2 h3
      rw [Lp.compMeasurePreservingₗᵢ_apply]
      exact h1.trans (h2.trans h3)
    rw [K'.specMult_of_ne_zero hlam, K.specMult_of_ne_zero hlam]
    exact (ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj J hconj hrange hlam).symm

end ComapInvariance

/-! ### Concrete spectral examples -/

section Witnesses

section ZeroWitness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The zero symmetric kernel has zero spectral multiplicity at every $\lambda \in \mathbb{R}$. -/
theorem specMult_zero_kernel (lam : ℝ) : (0 : SymmKernel Ω μ).specMult lam = 0 := by
  by_cases h0 : lam = 0
  · subst h0; simp
  · exact (0 : SymmKernel Ω μ).specMult_eq_zero_of_opNorm_lt
      (by simpa [integralCLM_zero] using abs_pos.2 h0)

end ZeroWitness

section ConstantWitness

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A positive constant graphon $W \equiv p$ ($p > 0$) on any probability space has rank-one
spectrum: `specMult` is `1` at `(p : ℝ)` and `0` elsewhere. -/
theorem specMult_const (p : I) (hp : 0 < (p : ℝ)) (lam : ℝ) :
    (Graphon.const μ p).toSymmKernel.specMult lam = if lam = (p : ℝ) then 1 else 0 := by
  let K := (Graphon.const μ p).toSymmKernel
  let c₁ : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hc₁_inner : ⟪c₁, c₁⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hint : (fun x ↦ ⟪c₁ x, c₁ x⟫_ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
      rw [hx, Function.const_apply, real_inner_self_eq_norm_sq, norm_one, one_pow]
    rw [integral_congr_ae hint]
    simp
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hc₁_inner
    exact zero_ne_one hc₁_inner
  have hc₁_int : ∫ y, c₁ y ∂μ = 1 := by
    refine (integral_congr_ae (Lp.coeFn_const 2 μ (1 : ℝ))).trans ?_
    simp
  have haction : ∀ u : Lp ℝ 2 μ, K.integralCLM u = ((p : ℝ) * ∫ y, u y ∂μ) • c₁ := fun u ↦ by
    refine K.integralCLM_eq_iff.2 ?_
    have hint : ∀ x : Ω, ∫ y, K x y * u y ∂μ = (p : ℝ) * ∫ y, u y ∂μ := fun x ↦ by
      have hKxy : ∀ y, K x y * u y = (p : ℝ) * u y := fun y ↦ by
        simp [K, Graphon.const_apply]
      simp_rw [hKxy, integral_const_mul]
    filter_upwards [Lp.coeFn_smul ((p : ℝ) * ∫ y, u y ∂μ) c₁,
      Lp.coeFn_const 2 μ (1 : ℝ)] with x hx_smul hx_c
    rw [hint x, hx_smul, Pi.smul_apply, hx_c, Function.const_apply, smul_eq_mul, mul_one]
  have hc₁_eig : K.integralCLM c₁ = (p : ℝ) • c₁ := by
    rw [haction c₁, hc₁_int, mul_one]
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [specMult_zero, ite_eq_right]
    exact fun h ↦ hp.ne h
  · by_cases hlp : lam = (p : ℝ)
    · subst hlp
      rw [ite_eq_left rfl, K.specMult_of_ne_zero hp.ne']
      have heig : Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) (p : ℝ) =
          Submodule.span ℝ {c₁} := by
        refine le_antisymm (fun u hu ↦ ?_) ?_
        · have hu_eq : K.integralCLM u = (p : ℝ) • u := Module.End.mem_eigenspace_iff.1 hu
          rw [haction u] at hu_eq
          have hspan : u = (∫ y, u y ∂μ) • c₁ := by
            have h1 : (p : ℝ) • u = (p : ℝ) • ((∫ y, u y ∂μ) • c₁) := by
              rw [← mul_smul, hu_eq.symm]
            exact smul_right_inj hp.ne' |>.1 h1
          rw [hspan]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c₁))
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
          exact hc₁_eig
      rw [heig, finrank_span_singleton hc₁_ne]
    · rw [ite_eq_right hlp, K.specMult_eq_zero_iff]
      refine Or.inr ((Submodule.eq_bot_iff _).2 fun u hu ↦ ?_)
      have hu_eig : K.integralCLM u = lam • u := Module.End.mem_eigenspace_iff.1 hu
      have hu_eq : ((p : ℝ) * ∫ y, u y ∂μ) • c₁ = lam • u := by
        simpa only [haction u] using hu_eig
      let a : ℝ := lam⁻¹ * ((p : ℝ) * ∫ y, u y ∂μ)
      have hu_span : u = a • c₁ := by
        calc u = lam⁻¹ • (lam • u) := by rw [inv_smul_smul₀ hlam]
          _ = lam⁻¹ • (((p : ℝ) * ∫ y, u y ∂μ) • c₁) := by rw [← hu_eq]
          _ = a • c₁ := by rw [smul_smul]
      have hdiff : (a * ((p : ℝ) - lam)) • c₁ = 0 := by
        have h1 : K.integralCLM (a • c₁) = (a * (p : ℝ)) • c₁ := by
          rw [map_smul, hc₁_eig, smul_smul]
        have h2 : K.integralCLM (a • c₁) = (a * lam) • c₁ := by
          calc K.integralCLM (a • c₁) = K.integralCLM u := by rw [hu_span]
            _ = lam • u := hu_eig
            _ = lam • (a • c₁) := by rw [hu_span]
            _ = (a * lam) • c₁ := by rw [smul_smul, mul_comm lam a]
        rw [mul_sub, sub_smul, ← h1, h2, sub_self]
      rcases smul_eq_zero.1 hdiff with ha_mul | hc_zero
      · rcases mul_eq_zero.1 ha_mul with ha0 | hp_lam
        · rw [hu_span, ha0, zero_smul]
        · exact absurd (sub_eq_zero.1 hp_lam).symm hlp
      · exact absurd hc_zero hc₁_ne

/-- On any probability space, the constant graphon with parameter `1 / 2` has `specMult (1 / 2) = 1`
and `specMult lam = 0` for `lam ≠ 1 / 2`. -/
theorem specMult_const_half (lam : ℝ) :
    (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).toSymmKernel.specMult lam =
      if lam = 1 / 2 then 1 else 0 := by
  simpa using specMult_const μ ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) lam

end ConstantWitness

section TwoEigenvalueWitness

private theorem uniformOn_fin_two_singleton (i : Fin 2) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) {i} = (2 : ENNReal)⁻¹ := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  simp

private theorem uniformOn_fin_two_real_singleton (i : Fin 2) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))).real {i} = 1 / 2 := by
  simp [measureReal_def, uniformOn_fin_two_singleton]

private theorem ae_eq_iff_forall_uniformOn_fin_two {f g : Fin 2 → ℝ} :
    f =ᵐ[ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))] g ↔ ∀ i : Fin 2, f i = g i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hne
  have hle : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) {i} ≤
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) {x | ¬ f x = g x} :=
    measure_mono (Set.singleton_subset_iff.2 hne)
  rw [ae_iff.1 h, nonpos_iff_eq_zero, uniformOn_fin_two_singleton] at hle
  simp at hle

/-- On `(Fin 2, uniformOn Set.univ)`, the kernel
`2 • (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel` has eigenvalues `+1`
and `-1`, each of multiplicity `1`, and no other nonzero eigenvalues. -/
theorem specMult_two_smul_finiteGraphGraphonOnFin_top_two (lam : ℝ) :
    ((2 : ℝ) • (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel).specMult lam =
      if lam = 1 ∨ lam = -1 then 1 else 0 := by
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  let K := (2 : ℝ) • (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel
  have hK00 : K 0 0 = 0 := by simp [K]
  have hK01 : K 0 1 = 2 := by simp [K]
  have hK10 : K 1 0 = 2 := by simp [K]
  have hK11 : K 1 1 = 0 := by simp [K]
  have haction : ∀ u : Lp ℝ 2 ν,
      (K.integralCLM u : Fin 2 → ℝ) 0 = u 1 ∧ (K.integralCLM u : Fin 2 → ℝ) 1 = u 0 := by
    intro u
    have hae := ae_eq_iff_forall_uniformOn_fin_two.1 (K.coeFn_integralCLM u)
    have h0 : (K.integralCLM u : Fin 2 → ℝ) 0 = ∫ y, K 0 y * u y ∂ν := hae 0
    have h1 : (K.integralCLM u : Fin 2 → ℝ) 1 = ∫ y, K 1 y * u y ∂ν := hae 1
    rw [h0, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    rw [h1, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [ν, uniformOn_fin_two_real_singleton, smul_eq_mul, hK00, hK01, hK10, hK11]
    constructor <;> ring
  let ePlus : Lp ℝ 2 ν :=
    (MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (.of_forall fun _ ↦ by norm_num)).toLp (fun _ : Fin 2 ↦ (1 : ℝ))
  let eMinus : Lp ℝ 2 ν :=
    (MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (.of_forall fun i ↦ by fin_cases i <;> norm_num)).toLp
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
  have hePlus_coe : ∀ i : Fin 2, ePlus i = 1 :=
    ae_eq_iff_forall_uniformOn_fin_two.1 (MemLp.coeFn_toLp _)
  have heMinus_coe : ∀ i : Fin 2, eMinus i = if i = 0 then 1 else -1 :=
    ae_eq_iff_forall_uniformOn_fin_two.1 (MemLp.coeFn_toLp _)
  have hePlus_ne : ePlus ≠ 0 := fun h0 ↦ by
    have hz := ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_zero ℝ 2 ν) 0
    have he := congrArg (fun u : Lp ℝ 2 ν ↦ u 0) h0
    rw [hePlus_coe 0, hz, Pi.zero_apply] at he
    norm_num at he
  have heMinus_ne : eMinus ≠ 0 := fun h0 ↦ by
    have hz := ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_zero ℝ 2 ν) 0
    have he := congrArg (fun u : Lp ℝ 2 ν ↦ u 0) h0
    rw [heMinus_coe 0, hz, Pi.zero_apply] at he
    norm_num at he
  have hK_plus : K.integralCLM ePlus = (1 : ℝ) • ePlus := by
    refine Lp.ext (ae_eq_iff_forall_uniformOn_fin_two.2 fun i ↦ ?_)
    have h1 := (ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_smul (1 : ℝ) ePlus) i)
    rw [h1, Pi.smul_apply, smul_eq_mul, one_mul]
    fin_cases i
    · change (K.integralCLM ePlus : Fin 2 → ℝ) 0 = ePlus 0
      rw [(haction ePlus).1, hePlus_coe 1, hePlus_coe 0]
    · change (K.integralCLM ePlus : Fin 2 → ℝ) 1 = ePlus 1
      rw [(haction ePlus).2, hePlus_coe 0, hePlus_coe 1]
  have hK_minus : K.integralCLM eMinus = (-1 : ℝ) • eMinus := by
    refine Lp.ext (ae_eq_iff_forall_uniformOn_fin_two.2 fun i ↦ ?_)
    have h1 := (ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_smul (-1 : ℝ) eMinus) i)
    rw [h1, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change (K.integralCLM eMinus : Fin 2 → ℝ) 0 = -1 * eMinus 0
      rw [(haction eMinus).1, heMinus_coe 1, heMinus_coe 0]; norm_num
    · change (K.integralCLM eMinus : Fin 2 → ℝ) 1 = -1 * eMinus 1
      rw [(haction eMinus).2, heMinus_coe 0, heMinus_coe 1]; norm_num
  have heig_mem : ∀ (u : Lp ℝ 2 ν) (mu : ℝ),
      K.integralCLM u = mu • u → u 1 = mu * u 0 ∧ u 0 = mu * u 1 := by
    intro u mu hu
    have hsm := ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_smul mu u)
    have h0 := congrArg (fun w : Lp ℝ 2 ν ↦ w 0) hu
    have h1 := congrArg (fun w : Lp ℝ 2 ν ↦ w 1) hu
    rw [(haction u).1, hsm 0, Pi.smul_apply, smul_eq_mul] at h0
    rw [(haction u).2, hsm 1, Pi.smul_apply, smul_eq_mul] at h1
    exact ⟨h0, h1⟩
  by_cases h1 : lam = 1
  · subst h1
    rw [ite_eq_left (Or.inl rfl), K.specMult_of_ne_zero one_ne_zero]
    have heig : Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 ν)) 1 =
        Submodule.span ℝ {ePlus} := by
      refine le_antisymm (fun u hu ↦ ?_) ?_
      · obtain ⟨h01, _⟩ := heig_mem u 1 (Module.End.mem_eigenspace_iff.1 hu)
        have hu_eq : u = u 0 • ePlus := by
          refine Lp.ext (ae_eq_iff_forall_uniformOn_fin_two.2 fun i ↦ ?_)
          have hsm := ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_smul (u 0) ePlus) i
          rw [hsm, Pi.smul_apply, smul_eq_mul, hePlus_coe i, mul_one]
          fin_cases i
          · rfl
          · simpa using h01
        rw [hu_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ePlus))
      · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
        exact hK_plus
    rw [heig, finrank_span_singleton hePlus_ne]
  · by_cases hneg1 : lam = -1
    · subst hneg1
      rw [ite_eq_left (Or.inr rfl), K.specMult_of_ne_zero (by norm_num)]
      have heig : Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 ν)) (-1) =
          Submodule.span ℝ {eMinus} := by
        refine le_antisymm (fun u hu ↦ ?_) ?_
        · obtain ⟨h01, _⟩ := heig_mem u (-1) (Module.End.mem_eigenspace_iff.1 hu)
          have hu_eq : u = u 0 • eMinus := by
            refine Lp.ext (ae_eq_iff_forall_uniformOn_fin_two.2 fun i ↦ ?_)
            have hsm := ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_smul (u 0) eMinus) i
            rw [hsm, Pi.smul_apply, smul_eq_mul, heMinus_coe i]
            fin_cases i
            · simp
            · simpa using h01
          rw [hu_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton eMinus))
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
          exact hK_minus
      rw [heig, finrank_span_singleton heMinus_ne]
    · rw [ite_eq_right (not_or.2 ⟨h1, hneg1⟩), K.specMult_eq_zero_iff]
      refine Or.inr ((Submodule.eq_bot_iff _).2 fun u hu ↦ ?_)
      obtain ⟨h01, h10⟩ := heig_mem u lam (Module.End.mem_eigenspace_iff.1 hu)
      have hsq : lam ^ 2 - 1 ≠ 0 := by
        intro hz
        rcases sq_eq_one_iff.1 (sub_eq_zero.1 hz) with rfl | rfl <;> contradiction
      have hu0 : u 0 = 0 := by
        have hmul : (lam ^ 2 - 1) * u 0 = 0 := by
          calc (lam ^ 2 - 1) * u 0 = lam * (lam * u 0) - u 0 := by ring
            _ = lam * u 1 - u 0 := by rw [← h01]
            _ = u 0 - u 0 := by rw [← h10]
            _ = 0 := sub_self _
        exact (mul_eq_zero.1 hmul).resolve_left hsq
      have hu1 : u 1 = 0 := by rw [h01, hu0, mul_zero]
      refine Lp.ext (ae_eq_iff_forall_uniformOn_fin_two.2 fun i ↦ ?_)
      have hz := ae_eq_iff_forall_uniformOn_fin_two.1 (Lp.coeFn_zero ℝ 2 ν) i
      rw [hz, Pi.zero_apply]
      fin_cases i <;> assumption

/-- The uniform-carrier graphon of $K_2$ has eigenvalues `1 / 2` and `-(1 / 2)`, each with
multiplicity `1`, and no other nonzero eigenvalues. -/
theorem specMult_finiteGraphGraphonOnFin_top_two (lam : ℝ) :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel.specMult lam =
      if lam = 1 / 2 ∨ lam = -(1 / 2) then 1 else 0 := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [← specMult_smul h2, specMult_two_smul_finiteGraphGraphonOnFin_top_two]
  congr 1
  ext
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- The unit-interval graphon of $K_2$ on the infinite-dimensional space $L^2([0, 1])$ has the exact
same spectrum as its two-point quotient: `specMult` equals `1` at `1 / 2` and `-(1 / 2)`, and `0`
elsewhere. -/
theorem specMult_finiteGraphGraphon_top_two (lam : ℝ) :
    (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).toSymmKernel.specMult lam =
      if lam = 1 / 2 ∨ lam = -(1 / 2) then 1 else 0 := by
  have hcomap : (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).toSymmKernel =
      (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel.comap
        (TauCeti.unitInterval.cellFin 2) TauCeti.unitInterval.measurable_cellFin volume := by
    rw [finiteGraphGraphon_eq_comap, Graphon.toSymmKernel_comap]
  rw [hcomap, specMult_comap_of_measurePreserving _ TauCeti.unitInterval.measurePreserving_cellFin,
    specMult_finiteGraphGraphonOnFin_top_two]

/-- The unit-interval graphon of $K_2$ scaled by `2` on the infinite-dimensional space
$L^2([0, 1])$ has eigenvalues `+1` and `-1`, each with multiplicity `1`, and no other nonzero
eigenvalues. -/
theorem specMult_two_smul_finiteGraphGraphon_top_two (lam : ℝ) :
    ((2 : ℝ) • (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).toSymmKernel).specMult lam =
      if lam = 1 ∨ lam = -1 then 1 else 0 := by
  rw [specMult_smul_div two_ne_zero, specMult_finiteGraphGraphon_top_two]
  congr 1
  ext
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

end TwoEigenvalueWitness

end Witnesses

end SymmKernel

end TauCeti.DenseGraphLimits
