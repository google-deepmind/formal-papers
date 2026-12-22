module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Hilbert–Schmidt Integral Kernels, Kernel Composition Algebra, and $L^2$ Resolvent Kernels

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) and let $(X, \mu)$, $(Y, \nu)$,
$(Z, \rho)$ be $s$-finite measure spaces. A square-integrable scalar kernel
$K \in L^2(X \times Y, \mu \otimes \nu; \mathbb{K})$ induces a bounded Hilbert–Schmidt integral
operator $\mathcal{T}_K \colon L^2(Y, \nu; \mathbb{K}) \to L^2(X, \mu; \mathbb{K})$ sending $u$ to
the equivalence class of $x \mapsto \int_Y K(x, y)\,u(y)\,d\nu(y)$. Cauchy–Schwarz bounds
$\|\mathcal{T}_K\| \le \|K\|_{L^2}$, conjugate transposition $K^\dagger(y, x) = \overline{K(x, y)}$
realizes Hilbert-space adjoints isometrically, and kernel composition
$(K_1 \diamond K_2)(x, z) = \int_Y K_1(x, y)\,K_2(y, z)\,d\nu(y)$ equips
$L^2(X \times X, \mu \otimes \mu; \mathbb{K})$ with an associative submultiplicative product
mirroring operator composition and supporting $L^2$ Fredholm–Neumann resolvent kernels.

## Main declarations

- `MeasureTheory.ae_integrable_kernel_mul`, `MeasureTheory.eLpNorm_integral_kernel_mul_le`,
  `MeasureTheory.memLp_integral_kernel_mul`: fiberwise integrability and $L^2$ bounds.
- `MeasureTheory.hilbertSchmidtIntegralCLM`, `MeasureTheory.coeFn_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff`,
  `MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le`,
  `MeasureTheory.norm_hilbertSchmidtIntegralCLM_le`,
  `MeasureTheory.inner_hilbertSchmidtIntegralCLM_right`,
  `MeasureTheory.inner_hilbertSchmidtIntegralCLM_left`: bundled contractive linear map
  $K \mapsto \mathcal{T}_K$, a.e. action, norm bounds, and double-integral pairings.
- `MeasureTheory.adjointKernelL2`, `MeasureTheory.coeFn_adjointKernelL2`,
  `MeasureTheory.adjointKernelL2_adjointKernelL2`, `MeasureTheory.symm_adjointKernelL2`,
  `MeasureTheory.adjoint_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq`: conjugate-linear
  isometric equivalence $K \mapsto K^\dagger$, involutivity, Hilbert-space adjoint identity, and
  self-adjointness criterion.
- `MeasureTheory.compKernelL2`, `MeasureTheory.coeFn_compKernelL2`,
  `MeasureTheory.norm_compKernelL2_le`, `MeasureTheory.adjointKernelL2_compKernelL2`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_compKernelL2`, `MeasureTheory.compKernelL2_assoc`:
  bilinear kernel composition, submultiplicativity, adjoint anti-homomorphism, operator
  homomorphism, and associativity.
- `MeasureTheory.iteratedKernelL2`, `MeasureTheory.compKernelL2_iteratedKernelL2_right`,
  `MeasureTheory.compKernelL2_iteratedKernelL2`, `MeasureTheory.norm_iteratedKernelL2_le`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_iteratedKernelL2`: iterated $L^2$ kernels, semigroup
  laws, norm bounds, and operator power identity.
- `MeasureTheory.fredholmResolventKernelL2`,
  `MeasureTheory.summable_fredholmResolventKernelL2_term`,
  `MeasureTheory.norm_fredholmResolventKernelL2_le`,
  `MeasureTheory.fredholmResolventKernelL2_sub_eq_smul_compKernelL2_right`,
  `MeasureTheory.fredholmResolventKernelL2_sub_eq_smul_compKernelL2_left`,
  `MeasureTheory.existsUnique_sub_smul_hilbertSchmidtIntegralCLM_eq`: $L^2$ Fredholm resolvent
  kernel $R_{K, z}$, norm estimate, two-sided resolvent equations, unique contractive second-kind
  solvability with stability bound, and concrete nontrivial witnesses on $[0, 1]$.

## Source correspondence

-:
  `MeasureTheory.hilbertSchmidtIntegralCLM`, `MeasureTheory.adjointKernelL2`,
  `MeasureTheory.compKernelL2`, `MeasureTheory.iteratedKernelL2`,
  `MeasureTheory.fredholmResolventKernelL2`
-
  `MeasureTheory.ae_integrable_kernel_mul`, `MeasureTheory.memLp_integral_kernel_mul`,
  `MeasureTheory.eLpNorm_integral_kernel_mul_le`,
  `MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le`,
  `MeasureTheory.norm_hilbertSchmidtIntegralCLM_le`,
  `MeasureTheory.inner_hilbertSchmidtIntegralCLM_right`,
  `MeasureTheory.inner_hilbertSchmidtIntegralCLM_left`, `MeasureTheory.adjointKernelL2`,
  `MeasureTheory.adjointKernelL2_adjointKernelL2`,
  `MeasureTheory.adjoint_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq`,
  `MeasureTheory.norm_compKernelL2_le`, `MeasureTheory.hilbertSchmidtIntegralCLM_compKernelL2`,
  `MeasureTheory.compKernelL2_assoc`
- `MeasureTheory.norm_iteratedKernelL2_le`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_iteratedKernelL2`,
  `MeasureTheory.summable_fredholmResolventKernelL2_term`,
  `MeasureTheory.norm_fredholmResolventKernelL2_le`,
  `MeasureTheory.fredholmResolventKernelL2_sub_eq_smul_compKernelL2_right`,
  `MeasureTheory.fredholmResolventKernelL2_sub_eq_smul_compKernelL2_left`,
  `MeasureTheory.existsUnique_sub_smul_hilbertSchmidtIntegralCLM_eq`,
  `MeasureTheory.fredholmResolventKernelL2_unitIcc_const_one_half`,
  `MeasureTheory.exists_nontrivial_unitIcc_secondKind_solution`
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Hilbert–Schmidt integral operator and inner-product pairing -/

section Operator

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem toLp_integral_add {F₁ F₂ G : α → β → 𝕜}
    (hm₁ : MemLp (fun x ↦ ∫ y, F₁ x y ∂ν) 2 μ) (hm₂ : MemLp (fun x ↦ ∫ y, F₂ x y ∂ν) 2 μ)
    (hi₁ : ∀ᵐ x ∂μ, Integrable (F₁ x) ν) (hi₂ : ∀ᵐ x ∂μ, Integrable (F₂ x) ν)
    (hG : MemLp (fun x ↦ ∫ y, G x y ∂ν) 2 μ)
    (heq : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G x y = F₁ x y + F₂ x y) :
    hG.toLp (fun x ↦ ∫ y, G x y ∂ν) =
      hm₁.toLp (fun x ↦ ∫ y, F₁ x y ∂ν) + hm₂.toLp (fun x ↦ ∫ y, F₂ x y ∂ν) := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr hG (hm₁.add hm₂) ((hi₁.and (hi₂.and heq)).mono fun x ⟨h₁, h₂, hx⟩ ↦ ?_)
  rw [Pi.add_apply, ← integral_add h₁ h₂]
  exact integral_congr_ae hx

private theorem toLp_integral_smul (c : 𝕜) {F G : α → β → 𝕜}
    (hm : MemLp (fun x ↦ ∫ y, F x y ∂ν) 2 μ) (hG : MemLp (fun x ↦ ∫ y, G x y ∂ν) 2 μ)
    (heq : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G x y = c * F x y) :
    hG.toLp (fun x ↦ ∫ y, G x y ∂ν) = c • hm.toLp (fun x ↦ ∫ y, F x y ∂ν) := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr hG (hm.const_smul c) (heq.mono fun x hx ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae hx

private theorem enorm_integral_mul_le_eLpNorm_two (f g : β → 𝕜) :
    ‖∫ y, f y * g y ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν :=
  ((eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one).trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 2) (q := 2) zero_lt_one)

/-- For $K \in L^2(\mu \otimes \nu)$ and $u \in L^2(\nu)$ on an $s$-finite space $(Y, \nu)$, the
fiberwise product $y \mapsto K(x, y)\,u(y)$ is $\nu$-integrable for $\mu$-almost every $x$. -/
theorem ae_integrable_kernel_mul [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * u y) ν :=
  (Lp.memLp K).ae_memLp_prod_right.mono fun _ hx ↦ memLp_one_iff_integrable.1 (hx.mul (Lp.memLp u))

/-- Cauchy–Schwarz $L^2$ seminorm estimate for $x \mapsto \int_Y K(x, y)\,u(y)\,d\nu(y)$. -/
theorem eLpNorm_integral_kernel_mul_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    eLpNorm (fun x ↦ ∫ y, K (x, y) * u y ∂ν) 2 μ ≤ eLpNorm K 2 (μ.prod ν) * eLpNorm u 2 ν := by
  have hmeas_p : AEStronglyMeasurable (Function.uncurry fun x y ↦ K (x, y) * u y) (μ.prod ν) :=
    (Lp.aestronglyMeasurable K).mul (Lp.aestronglyMeasurable u).comp_snd
  have hsec : AEStronglyMeasurable (fun x ↦ eLpNorm (fun y ↦ K (x, y)) 2 ν) μ :=
    (Lp.aestronglyMeasurable K).eLpNorm_prod_right
  calc eLpNorm (fun x ↦ ∫ y, K (x, y) * u y ∂ν) 2 μ
      ≤ eLpNorm (fun x ↦ eLpNorm (fun y ↦ K (x, y)) 2 ν * eLpNorm u 2 ν) 2 μ :=
        eLpNorm_mono_eNorm hmeas_p.integral_prod_right' fun x ↦ by
          simpa only [eNorm_eq_self] using enorm_integral_mul_le_eLpNorm_two (fun y ↦ K (x, y)) u
    _ = eLpNorm (fun x ↦ eLpNorm (fun y ↦ K (x, y)) 2 ν) 2 μ * eLpNorm u 2 ν := by
        simp_rw [mul_comm _ (eLpNorm u 2 ν)]; rw [eLpNorm_const_mul_ennreal hsec, mul_comm]
    _ = eLpNorm K 2 (μ.prod ν) * eLpNorm u 2 ν := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable K)]

/-- For $K \in L^2(\mu \otimes \nu)$ and $u \in L^2(\nu)$, $x \mapsto \int_Y K(x, y)\,u(y)\,d\nu$
belongs to $L^2(\mu)$. -/
theorem memLp_integral_kernel_mul [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    MemLp (fun x ↦ ∫ y, K (x, y) * u y ∂ν) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| (eLpNorm_integral_kernel_mul_le K u).trans_lt
    (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top K) (Lp.eLpNorm_lt_top u))

private abbrev hilbertSchmidtApply [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) : Lp 𝕜 2 μ :=
  (memLp_integral_kernel_mul K u).toLp (fun x ↦ ∫ y, K (x, y) * u y ∂ν)

private theorem norm_hilbertSchmidtApply_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) :
    ‖hilbertSchmidtApply K u‖ ≤ ‖K‖ * ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top K) (Lp.eLpNorm_ne_top u))
    (eLpNorm_integral_kernel_mul_le K u)

/-- **Hilbert–Schmidt integral operator** $K \mapsto \mathcal{T}_K$ in
$\mathcal{L}(L^2(\nu), L^2(\mu))$
sending $u$ to the class of $x \mapsto \int_Y K(x, y)\,u(y)\,d\nu(y)$. -/
def hilbertSchmidtIntegralCLM [SFinite ν] :
    Lp 𝕜 2 (μ.prod ν) →L[𝕜] (Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 hilbertSchmidtApply
      (fun K₁ K₂ u ↦ toLp_integral_add _ _ (ae_integrable_kernel_mul K₁ u)
        (ae_integrable_kernel_mul K₂ u) _
        ((Measure.ae_ae_of_ae_prod (p := fun z ↦ (K₁ + K₂) z = (K₁ + K₂ : α × β → 𝕜) z)
            (Lp.coeFn_add K₁ K₂)).mono fun _ hx ↦
          hx.mono fun _ hy ↦ by simp only [hy, Pi.add_apply, add_mul]))
      (fun c K u ↦ toLp_integral_smul c _ _
        ((Measure.ae_ae_of_ae_prod (p := fun z ↦ (c • K) z = (c • K : α × β → 𝕜) z)
            (Lp.coeFn_smul c K)).mono fun _ hx ↦
          hx.mono fun _ hy ↦ by simp only [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]))
      (fun K u₁ u₂ ↦ toLp_integral_add _ _ (ae_integrable_kernel_mul K u₁)
        (ae_integrable_kernel_mul K u₂) _ (.of_forall fun _ ↦ (Lp.coeFn_add u₁ u₂).mono fun _ hy ↦
          by simp only [hy, Pi.add_apply, mul_add]))
      (fun c K u ↦ toLp_integral_smul c _ _ (.of_forall fun _ ↦ (Lp.coeFn_smul c u).mono fun _ hy ↦
        by simp only [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm])))
    1 fun K u ↦ by rw [LinearMap.mk₂_apply, one_mul]; exact norm_hilbertSchmidtApply_le K u

theorem hilbertSchmidtIntegralCLM_def [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (u : Lp 𝕜 2 ν) : hilbertSchmidtIntegralCLM K u =
      (memLp_integral_kernel_mul K u).toLp (fun x ↦ ∫ y, K (x, y) * u y ∂ν) := by
  rw [hilbertSchmidtIntegralCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

/-- `hilbertSchmidtIntegralCLM K u` agrees a.e. with $x \mapsto \int_Y K(x, y)\,u(y)\,d\nu(y)$. -/
theorem coeFn_hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (u : Lp 𝕜 2 ν) : hilbertSchmidtIntegralCLM K u =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * u y ∂ν := by
  rw [hilbertSchmidtIntegralCLM_def]; exact MemLp.coeFn_toLp (memLp_integral_kernel_mul K u)

/-- Almost-everywhere characterization of $\mathcal{T}_K u = v$. -/
theorem hilbertSchmidtIntegralCLM_eq_iff [SFinite ν] {K : Lp 𝕜 2 (μ.prod ν)}
    {u : Lp 𝕜 2 ν} {v : Lp 𝕜 2 μ} :
    hilbertSchmidtIntegralCLM K u = v ↔ (fun x ↦ ∫ y, K (x, y) * u y ∂ν) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (coeFn_hilbertSchmidtIntegralCLM K u).symm,
    fun h ↦ Lp.ext ((coeFn_hilbertSchmidtIntegralCLM K u).trans h)⟩

/-- The operator norm of $K \mapsto \mathcal{T}_K$ is at most $1$. -/
theorem norm_hilbertSchmidtIntegralCLM_le [SFinite ν] :
    ‖hilbertSchmidtIntegralCLM (𝕜 := 𝕜) (μ := μ) (ν := ν)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- **Hilbert–Schmidt operator norm bound**: $\|\mathcal{T}_K\| \le \|K\|_{L^2}$. -/
theorem norm_hilbertSchmidtIntegralCLM_apply_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    ‖hilbertSchmidtIntegralCLM K‖ ≤ ‖K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun u ↦ by
    rw [hilbertSchmidtIntegralCLM_def]; exact norm_hilbertSchmidtApply_le K u

/-- Pointwise bound $\|\mathcal{T}_K u\|_{L^2(\mu)} \le \|K\|_{L^2}\,\|u\|_{L^2(\nu)}$. -/
theorem norm_hilbertSchmidtIntegralCLM_apply_apply_le [SFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) : ‖hilbertSchmidtIntegralCLM K u‖ ≤ ‖K‖ * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm (hilbertSchmidtIntegralCLM K) u).trans
    (mul_le_mul_of_nonneg_right (norm_hilbertSchmidtIntegralCLM_apply_le K) (norm_nonneg u))

/-- For $K \in L^2(\mu \otimes \nu)$, $u \in L^2(\nu)$, and $v \in L^2(\mu)$, the scalar pairing
integrand $(x, y) \mapsto \overline{v(x)}\,K(x, y)\,u(y)$ is integrable on $\mu \otimes \nu$. -/
theorem integrable_conj_mul_kernel_mul (K : Lp 𝕜 2 (μ.prod ν)) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 μ) :
    Integrable (fun p : α × β ↦ starRingEnd 𝕜 (v p.1) * K p * u p.2) (μ.prod ν) := by
  have hvu : MemLp (fun p : α × β ↦ starRingEnd 𝕜 (v p.1) * u p.2) 2 (μ.prod ν) :=
    ((Lp.memLp v).star).mul_prod (Lp.memLp u)
  exact (memLp_one_iff_integrable.1 ((Lp.memLp K).mul hvu)).congr
    (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)

/-- **Hilbert–Schmidt inner-product pairing (right)**: $\langle v, \mathcal{T}_K u \rangle_{L^2} =
\int \overline{v(x)}\,K(x, y)\,u(y)\,d(\mu \otimes \nu)$. -/
theorem inner_hilbertSchmidtIntegralCLM_right [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 μ) : ⟪v, hilbertSchmidtIntegralCLM K u⟫_𝕜 =
      ∫ p, starRingEnd 𝕜 (v p.1) * K p * u p.2 ∂(μ.prod ν) := by
  rw [L2.inner_def, integral_prod _ (integrable_conj_mul_kernel_mul K u v)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM K u] with x hx
  rw [hx, RCLike.inner_apply, mul_comm _ (conj (v x)), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- **Hilbert–Schmidt inner-product pairing (left)**: $\langle \mathcal{T}_K u, v \rangle_{L^2} =
\int \overline{K(x, y)}\,\overline{u(y)}\,v(x)\,d(\mu \otimes \nu)$. -/
theorem inner_hilbertSchmidtIntegralCLM_left [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 μ) : ⟪hilbertSchmidtIntegralCLM K u, v⟫_𝕜 =
      ∫ p, starRingEnd 𝕜 (K p) * starRingEnd 𝕜 (u p.2) * v p.1 ∂(μ.prod ν) := by
  rw [← inner_conj_symm, inner_hilbertSchmidtIntegralCLM_right, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring)

end Operator

/-! ### Adjoint kernel conjugate-linear isometric equivalence -/

section AdjointKernel

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- **Adjoint kernel** conjugate-linear isometric equivalence $K \mapsto K^\dagger$ sending $K$
to the class of $(y, x) \mapsto \overline{K(x, y)}$. -/
def adjointKernelL2 : Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ⋆[𝕜] Lp 𝕜 2 (ν.prod μ) :=
  (Lp.compMeasurePreservingₗᵢEquiv 𝕜 (Measure.measurePreserving_swap (μ := ν) (ν := μ))
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)) (.of_eq rfl)).trans (starₗᵢ 𝕜)

theorem adjointKernelL2_def (K : Lp 𝕜 2 (μ.prod ν)) : adjointKernelL2 K =
    star (Lp.compMeasurePreserving Prod.swap
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)) K) := by
  rw [adjointKernelL2, LinearIsometryEquiv.trans_apply, starₗᵢ_apply,
    Lp.compMeasurePreservingₗᵢEquiv_apply]

/-- `adjointKernelL2 K` agrees a.e. with $q \mapsto \overline{K(q.\mathrm{swap})}$. -/
theorem coeFn_adjointKernelL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    adjointKernelL2 K =ᵐ[ν.prod μ] fun q : β × α ↦ starRingEnd 𝕜 (K q.swap) := by
  rw [adjointKernelL2_def]
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Prod.swap
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)) K),
    Lp.coeFn_compMeasurePreserving K (Measure.measurePreserving_swap (μ := ν) (ν := μ))]
    with q hstar hswap
  rw [hstar, Pi.star_apply, hswap, Function.comp_apply, RCLike.star_def]

/-- Almost-everywhere characterization of $K^\dagger = L$. -/
theorem adjointKernelL2_eq_iff {K : Lp 𝕜 2 (μ.prod ν)} {L : Lp 𝕜 2 (ν.prod μ)} :
    adjointKernelL2 K = L ↔ (fun q : β × α ↦ starRingEnd 𝕜 (K q.swap)) =ᵐ[ν.prod μ] L :=
  ⟨fun h ↦ h ▸ (coeFn_adjointKernelL2 K).symm,
    fun h ↦ Lp.ext ((coeFn_adjointKernelL2 K).trans h)⟩

/-- **Involutivity of the adjoint kernel**: $(K^\dagger)^\dagger = K$. -/
@[simp, grind =]
theorem adjointKernelL2_adjointKernelL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    adjointKernelL2 (adjointKernelL2 K) = K := by
  refine adjointKernelL2_eq_iff.2 ?_
  filter_upwards [(Measure.measurePreserving_swap (μ := μ)
    (ν := ν)).quasiMeasurePreserving.ae_eq_comp (coeFn_adjointKernelL2 K)] with p hp
  change starRingEnd 𝕜 (adjointKernelL2 K p.swap) = K p
  have hp' : adjointKernelL2 K p.swap = starRingEnd 𝕜 (K p.swap.swap) := hp
  rw [hp', Prod.swap_swap, RingHomCompTriple.comp_apply, RingHom.id_apply]

@[simp, grind =]
theorem symm_adjointKernelL2 : (adjointKernelL2 (𝕜 := 𝕜) (μ := μ) (ν := ν)).symm =
    adjointKernelL2 (𝕜 := 𝕜) (μ := ν) (ν := μ) := by
  refine LinearIsometryEquiv.ext fun L ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, adjointKernelL2_adjointKernelL2]

/-- **Hilbert-space adjoint of a Hilbert–Schmidt integral operator**:
$(\mathcal{T}_K)^* = \mathcal{T}_{K^\dagger}$. -/
@[simp, grind =]
theorem adjoint_hilbertSchmidtIntegralCLM (K : Lp 𝕜 2 (μ.prod ν)) :
    ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM K) =
      hilbertSchmidtIntegralCLM (adjointKernelL2 K) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  rw [inner_hilbertSchmidtIntegralCLM_left, inner_hilbertSchmidtIntegralCLM_right]
  symm; rw [← integral_prod_swap]; refine integral_congr_ae ?_
  filter_upwards [coeFn_adjointKernelL2 K] with q hq; rw [hq]
  simp only [Prod.fst_swap, Prod.snd_swap, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
end AdjointKernel

section SelfAdjointKernel

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- On a single $s$-finite measure space $(X, \mu)$, if $K^\dagger = K$ in $L^2(\mu \otimes \mu)$
then the Hilbert–Schmidt integral operator $\mathcal{T}_K$ is self-adjoint on $L^2(\mu)$. -/
theorem isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : adjointKernelL2 K = K) : IsSelfAdjoint (hilbertSchmidtIntegralCLM K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_hilbertSchmidtIntegralCLM, hK]

/-- On $(X, \mu)$, $\mathcal{T}_K$ is self-adjoint iff $\mathcal{T}_{K^\dagger} = \mathcal{T}_K$. -/
theorem isSelfAdjoint_hilbertSchmidtIntegralCLM_iff (K : Lp 𝕜 2 (μ.prod μ)) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM K) ↔
      hilbertSchmidtIntegralCLM (adjointKernelL2 K) = hilbertSchmidtIntegralCLM K := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_hilbertSchmidtIntegralCLM]

end SelfAdjointKernel

/-! ### Composed $L^2$ kernels: submultiplicativity, homomorphism, and associativity -/

section Composition

variable {α β γ 𝕜 : Type*} [RCLike 𝕜]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

private theorem eLpNorm_two_mul_prod_ennreal [SFinite ρ] {f : α → ℝ≥0∞} {g : γ → ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ρ) :
    eLpNorm (fun q : α × γ ↦ f q.1 * g q.2) 2 (μ.prod ρ) = eLpNorm f 2 μ * eLpNorm g 2 ρ := by
  have hm : AEStronglyMeasurable (fun q : α × γ ↦ f q.1 * g q.2) (μ.prod ρ) :=
    (hf.aemeasurable.comp_fst.fun_mul hg.aemeasurable.comp_snd).aestronglyMeasurable
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hm]
  simp_rw [eLpNorm_const_mul_ennreal hg, mul_comm _ (eLpNorm g 2 ρ)]
  rw [eLpNorm_const_mul_ennreal hf, mul_comm]

private theorem aestronglyMeasurable_compKernel_integrand [SFinite μ] [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    AEStronglyMeasurable (Function.uncurry fun (q : α × γ) (y : β) ↦ K₁ (q.1, y) * K₂ (y, q.2))
      ((μ.prod ρ).prod ν) := by
  have hm2 : AEStronglyMeasurable (fun p : (α × γ) × β ↦ K₂ (p.2, p.1.2)) ((μ.prod ρ).prod ν) :=
    ((Lp.aestronglyMeasurable K₂).prod_swap.comp_snd (μ := μ)).comp_measurePreserving
      (measurePreserving_prodAssoc μ ρ ν)
  have hm1 : AEStronglyMeasurable (fun p : (α × γ) × β ↦ K₁ (p.1.1, p.2)) ((μ.prod ρ).prod ν) :=
    (((Lp.aestronglyMeasurable K₁).comp_fst (ν := ρ)).comp_measurePreserving
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ))).comp_measurePreserving
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ρ ν))
  exact hm1.mul hm2

private theorem ae_eq_prod_fst_slice {ε : Type*} [SFinite ν] {f g : α × β → ε}
    (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ q : α × γ ∂(μ.prod ρ), ∀ᵐ y ∂ν, f (q.1, y) = g (q.1, y) :=
  (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ρ)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod h)

private theorem ae_eq_prod_snd_slice {ε : Type*} [SFinite ν] [SFinite ρ] {f g : β × γ → ε}
    (h : f =ᵐ[ν.prod ρ] g) :
    ∀ᵐ q : α × γ ∂(μ.prod ρ), ∀ᵐ y ∂ν, f (y, q.2) = g (y, q.2) :=
  (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ρ)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := ρ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp h)

/-- For $K_2 \in L^2(\nu \otimes \rho)$, the column slice $y \mapsto K_2(y, z)$ belongs to
$L^2(\nu)$ for $\rho$-almost every $z$. -/
theorem ae_memLp_kernel_snd [SFinite ν] [SFinite ρ] (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    ∀ᵐ z ∂ρ, MemLp (fun y ↦ K₂ (y, z)) 2 ν := ((Lp.memLp K₂).comp_measurePreserving
  (Measure.measurePreserving_swap (μ := ρ) (ν := ν))).ae_memLp_prod_right

/-- For $K_1 \in L^2(\mu \otimes \nu)$ and $K_2 \in L^2(\nu \otimes \rho)$, the composition
integrand $y \mapsto K_1(x, y)\,K_2(y, z)$ is $\nu$-integrable for $(\mu \otimes \rho)$-almost
every $(x, z)$. -/
theorem ae_integrable_compKernel [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    ∀ᵐ q : α × γ ∂(μ.prod ρ), Integrable (fun y ↦ K₁ (q.1, y) * K₂ (y, q.2)) ν := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ρ)).tendsto_ae.eventually
      (Lp.memLp K₁).ae_memLp_prod_right,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ρ)).tendsto_ae.eventually
      (ae_memLp_kernel_snd K₂)] with q hq1 hq2
  exact memLp_one_iff_integrable.1 (hq1.mul hq2)

/-- Submultiplicative $L^2(\mu \otimes \rho)$ seminorm estimate for the composed kernel
$(x, z) \mapsto \int_Y K_1(x, y)\,K_2(y, z)\,d\nu(y)$. -/
theorem eLpNorm_integral_compKernel_le [SFinite μ] [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    eLpNorm (fun q : α × γ ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν) 2 (μ.prod ρ) ≤
      eLpNorm K₁ 2 (μ.prod ν) * eLpNorm K₂ 2 (ν.prod ρ) := by
  have hmeas_int : AEStronglyMeasurable (fun q : α × γ ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν)
      (μ.prod ρ) := (aestronglyMeasurable_compKernel_integrand K₁ K₂).integral_prod_right'
  have hK₂_swap : AEStronglyMeasurable (⇑K₂ ∘ Prod.swap) (ρ.prod ν) :=
    (Lp.aestronglyMeasurable K₂).prod_swap
  calc eLpNorm (fun q : α × γ ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν) 2 (μ.prod ρ)
      ≤ eLpNorm (fun q : α × γ ↦
          eLpNorm (fun y ↦ K₁ (q.1, y)) 2 ν * eLpNorm (fun y ↦ K₂ (y, q.2)) 2 ν) 2 (μ.prod ρ) :=
        eLpNorm_mono_eNorm hmeas_int fun q ↦ by
          simpa only [eNorm_eq_self] using
            enorm_integral_mul_le_eLpNorm_two (fun y ↦ K₁ (q.1, y)) (fun y ↦ K₂ (y, q.2))
    _ = eLpNorm (fun x ↦ eLpNorm (fun y ↦ K₁ (x, y)) 2 ν) 2 μ *
          eLpNorm (fun z ↦ eLpNorm (fun y ↦ K₂ (y, z)) 2 ν) 2 ρ :=
        eLpNorm_two_mul_prod_ennreal (Lp.aestronglyMeasurable K₁).eLpNorm_prod_right
          hK₂_swap.eLpNorm_prod_right
    _ = eLpNorm K₁ 2 (μ.prod ν) * eLpNorm K₂ 2 (ν.prod ρ) := by
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable K₁),
          ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable K₂)
              (Measure.measurePreserving_swap (μ := ρ) (ν := ν)),
          TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hK₂_swap]
        rfl

/-- For $K_1 \in L^2(\mu \otimes \nu)$ and $K_2 \in L^2(\nu \otimes \rho)$, the composed kernel
$(x, z) \mapsto \int_Y K_1(x, y)\,K_2(y, z)\,d\nu(y)$ belongs to $L^2(\mu \otimes \rho)$. -/
theorem memLp_integral_compKernel [SFinite μ] [SFinite ν] [SFinite ρ] (K₁ : Lp 𝕜 2 (μ.prod ν))
    (K₂ : Lp 𝕜 2 (ν.prod ρ)) : MemLp (fun q ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν) 2 (μ.prod ρ) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_integral_compKernel_le K₁ K₂).trans_lt
      (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top K₁) (Lp.eLpNorm_lt_top K₂))

private abbrev compKernelApply [SFinite μ] [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) : Lp 𝕜 2 (μ.prod ρ) :=
  (memLp_integral_compKernel K₁ K₂).toLp (fun q : α × γ ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν)

private theorem norm_compKernelApply_le [SFinite μ] [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    ‖compKernelApply K₁ K₂‖ ≤ ‖K₁‖ * ‖K₂‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top K₁) (Lp.eLpNorm_ne_top K₂))
    (eLpNorm_integral_compKernel_le K₁ K₂)

/-- **Composed $L^2$ kernel** $(K_1, K_2) \mapsto K_1 \diamond K_2$ sending $(K_1, K_2)$ to the
class of $(x, z) \mapsto \int_Y K_1(x, y)\,K_2(y, z)\,d\nu(y)$. -/
def compKernelL2 [SFinite μ] [SFinite ν] [SFinite ρ] :
    Lp 𝕜 2 (μ.prod ν) →L[𝕜] Lp 𝕜 2 (ν.prod ρ) →L[𝕜] Lp 𝕜 2 (μ.prod ρ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 compKernelApply
      (fun K₁ K₁' K₂ ↦ toLp_integral_add _ _ (ae_integrable_compKernel K₁ K₂)
        (ae_integrable_compKernel K₁' K₂) _
        ((ae_eq_prod_fst_slice (ρ := ρ) (Lp.coeFn_add K₁ K₁')).mono fun _ hq ↦
          hq.mono fun _ hy ↦ by simp only [hy, Pi.add_apply, add_mul]))
      (fun c K₁ K₂ ↦ toLp_integral_smul c _ _
        ((ae_eq_prod_fst_slice (ρ := ρ) (Lp.coeFn_smul c K₁)).mono fun _ hq ↦
          hq.mono fun _ hy ↦ by simp only [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]))
      (fun K₁ K₂ K₂' ↦ toLp_integral_add _ _ (ae_integrable_compKernel K₁ K₂)
        (ae_integrable_compKernel K₁ K₂') _
        ((ae_eq_prod_snd_slice (α := α) (μ := μ) (Lp.coeFn_add K₂ K₂')).mono fun _ hq ↦
          hq.mono fun _ hy ↦ by simp only [hy, Pi.add_apply, mul_add]))
      (fun c K₁ K₂ ↦ toLp_integral_smul c _ _
        ((ae_eq_prod_snd_slice (α := α) (μ := μ) (Lp.coeFn_smul c K₂)).mono fun _ hq ↦
          hq.mono fun _ hy ↦ by simp only [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm])))
    1 fun K₁ K₂ ↦ by rw [LinearMap.mk₂_apply, one_mul]; exact norm_compKernelApply_le K₁ K₂

theorem compKernelL2_def [SFinite μ] [SFinite ν] [SFinite ρ] (K₁ : Lp 𝕜 2 (μ.prod ν))
    (K₂ : Lp 𝕜 2 (ν.prod ρ)) : compKernelL2 K₁ K₂ =
      (memLp_integral_compKernel K₁ K₂).toLp (fun q ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν) := by
  rw [compKernelL2, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

/-- `compKernelL2 K₁ K₂` agrees a.e. with $(x, z) \mapsto \int_Y K_1(x, y)\,K_2(y, z)\,d\nu(y)$. -/
theorem coeFn_compKernelL2 [SFinite μ] [SFinite ν] [SFinite ρ] (K₁ : Lp 𝕜 2 (μ.prod ν))
    (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    compKernelL2 K₁ K₂ =ᵐ[μ.prod ρ] fun q : α × γ ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν := by
  rw [compKernelL2_def]; exact MemLp.coeFn_toLp (memLp_integral_compKernel K₁ K₂)

/-- Almost-everywhere characterization of $K_1 \diamond K_2 = M$. -/
theorem compKernelL2_eq_iff [SFinite μ] [SFinite ν] [SFinite ρ] {K₁ : Lp 𝕜 2 (μ.prod ν)}
    {K₂ : Lp 𝕜 2 (ν.prod ρ)} {M : Lp 𝕜 2 (μ.prod ρ)} :
    compKernelL2 K₁ K₂ = M ↔ (fun q ↦ ∫ y, K₁ (q.1, y) * K₂ (y, q.2) ∂ν) =ᵐ[μ.prod ρ] M :=
  ⟨fun h ↦ h ▸ (coeFn_compKernelL2 K₁ K₂).symm,
    fun h ↦ Lp.ext ((coeFn_compKernelL2 K₁ K₂).trans h)⟩

/-- **Submultiplicativity of $L^2$ kernel composition**:
$\|K_1 \diamond K_2\|_{L^2(\mu \otimes \rho)} \le \|K_1\|_{L^2}\,\|K_2\|_{L^2}$. -/
theorem norm_compKernelL2_le [SFinite μ] [SFinite ν] [SFinite ρ] (K₁ : Lp 𝕜 2 (μ.prod ν))
    (K₂ : Lp 𝕜 2 (ν.prod ρ)) : ‖compKernelL2 K₁ K₂‖ ≤ ‖K₁‖ * ‖K₂‖ := by
  rw [compKernelL2_def]; exact norm_compKernelApply_le K₁ K₂

/-- Operator norm bound for the bilinear composition map `compKernelL2`. -/
theorem norm_compKernelL2_op_le [SFinite μ] [SFinite ν] [SFinite ρ] :
    ‖compKernelL2 (𝕜 := 𝕜) (μ := μ) (ν := ν) (ρ := ρ)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- **Adjoint anti-homomorphism of $L^2$ kernel composition**:
$(K_1 \diamond K_2)^\dagger = K_2^\dagger \diamond K_1^\dagger$. -/
@[simp, grind =]
theorem adjointKernelL2_compKernelL2 [SFinite μ] [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    adjointKernelL2 (compKernelL2 K₁ K₂) =
      compKernelL2 (adjointKernelL2 K₂) (adjointKernelL2 K₁) := by
  refine (compKernelL2_eq_iff.2 ?_).symm
  have hswap := (Measure.measurePreserving_swap (μ := ρ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_compKernelL2 K₁ K₂)
  filter_upwards [coeFn_adjointKernelL2 (compKernelL2 K₁ K₂), hswap,
    ae_eq_prod_snd_slice (α := γ) (μ := ρ) (coeFn_adjointKernelL2 K₁),
    ae_eq_prod_fst_slice (ρ := μ) (coeFn_adjointKernelL2 K₂)] with r h_lhs h_comp h1 h2
  have h_comp' : compKernelL2 K₁ K₂ r.swap = ∫ y, K₁ (r.2, y) * K₂ (y, r.1) ∂ν := h_comp
  rw [h_lhs, h_comp', ← integral_conj]
  refine integral_congr_ae ((h1.and h2).mono fun y ⟨hy1, hy2⟩ ↦ ?_)
  dsimp only [Prod.swap_prod_mk] at hy1 hy2 ⊢
  rw [hy1, hy2, map_mul, mul_comm]

private theorem integral_compKernel_mul_eq_swap [SFinite ν] [SFinite ρ]
    {f : β → 𝕜} (K₂ : Lp 𝕜 2 (ν.prod ρ)) {g : γ → 𝕜} (hf : MemLp f 2 ν) (hg : MemLp g 2 ρ) :
    ∫ z, (∫ y, f y * K₂ (y, z) ∂ν) * g z ∂ρ = ∫ y, f y * (∫ z, K₂ (y, z) * g z ∂ρ) ∂ν := by
  have hprod : Integrable (fun p : β × γ ↦ f p.1 * K₂ p * g p.2) (ν.prod ρ) :=
    (memLp_one_iff_integrable.1 ((Lp.memLp K₂).mul (hf.mul_prod hg))).congr
      (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
  calc ∫ z, (∫ y, f y * K₂ (y, z) ∂ν) * g z ∂ρ
      = ∫ z, ∫ y, f y * K₂ (y, z) * g z ∂ν ∂ρ :=
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [← integral_mul_const])
    _ = ∫ y, ∫ z, f y * K₂ (y, z) * g z ∂ρ ∂ν := (integral_integral_swap hprod).symm
    _ = ∫ y, f y * (∫ z, K₂ (y, z) * g z ∂ρ) ∂ν :=
        integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only; simp_rw [mul_assoc]; rw [integral_const_mul])

/-- **Operator composition homomorphism**:
$\mathcal{T}_{K_1 \diamond K_2} = \mathcal{T}_{K_1} \circ \mathcal{T}_{K_2}$. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_compKernelL2 [SFinite μ] [SFinite ν] [SFinite ρ]
    (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    hilbertSchmidtIntegralCLM (compKernelL2 K₁ K₂) =
      (hilbertSchmidtIntegralCLM K₁).comp (hilbertSchmidtIntegralCLM K₂) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [(Lp.memLp K₁).ae_memLp_prod_right,
    Measure.ae_ae_of_ae_prod (coeFn_compKernelL2 K₁ K₂),
    coeFn_hilbertSchmidtIntegralCLM K₁ (hilbertSchmidtIntegralCLM K₂ u)] with x hx hcomp hT1
  rw [hT1]
  have h1 : ∫ z, compKernelL2 K₁ K₂ (x, z) * u z ∂ρ =
      ∫ z, (∫ y, K₁ (x, y) * K₂ (y, z) ∂ν) * u z ∂ρ :=
    integral_congr_ae (hcomp.mono fun z hz ↦ by dsimp only; rw [hz])
  have h2 : ∫ y, K₁ (x, y) * (∫ z, K₂ (y, z) * u z ∂ρ) ∂ν =
      ∫ y, K₁ (x, y) * hilbertSchmidtIntegralCLM K₂ u y ∂ν :=
    integral_congr_ae ((coeFn_hilbertSchmidtIntegralCLM K₂ u).mono fun y hy ↦ by
      dsimp only; rw [hy])
  exact h1.trans ((integral_compKernel_mul_eq_swap K₂ hx (Lp.memLp u)).trans h2)
end Composition

section Associativity

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- **Associativity of $L^2$ kernel composition** on a single $s$-finite measure space $(X, \mu)$:
$(K_1 \diamond K_2) \diamond K_3 = K_1 \diamond (K_2 \diamond K_3)$. -/
theorem compKernelL2_assoc (K₁ K₂ K₃ : Lp 𝕜 2 (μ.prod μ)) :
    compKernelL2 (compKernelL2 K₁ K₂) K₃ = compKernelL2 K₁ (compKernelL2 K₂ K₃) := by
  refine compKernelL2_eq_iff.2 ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
      (Lp.memLp K₁).ae_memLp_prod_right,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
      (ae_memLp_kernel_snd K₃),
    ae_eq_prod_fst_slice (ρ := μ) (coeFn_compKernelL2 K₁ K₂),
    ae_eq_prod_snd_slice (α := α) (μ := μ) (coeFn_compKernelL2 K₂ K₃),
    coeFn_compKernelL2 K₁ (compKernelL2 K₂ K₃)] with q hq1 hq3 hq12 hq23 hrhs
  rw [hrhs]
  have hlhs : ∫ z, compKernelL2 K₁ K₂ (q.1, z) * K₃ (z, q.2) ∂μ =
      ∫ z, (∫ y, K₁ (q.1, y) * K₂ (y, z) ∂μ) * K₃ (z, q.2) ∂μ :=
    integral_congr_ae (hq12.mono fun z hz ↦ by dsimp only; rw [hz])
  have hmid : ∫ y, K₁ (q.1, y) * (∫ z, K₂ (y, z) * K₃ (z, q.2) ∂μ) ∂μ =
      ∫ y, K₁ (q.1, y) * compKernelL2 K₂ K₃ (y, q.2) ∂μ :=
    integral_congr_ae (hq23.mono fun y hy ↦ by dsimp only; rw [hy])
  exact hlhs.trans ((integral_compKernel_mul_eq_swap K₂ hq1 hq3).trans hmid)

end Associativity

/-! ### Iterated $L^2$ kernels and $L^2$ Fredholm–Neumann resolvent kernel -/

section FredholmNeumann

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- **Iterated $L^2$ kernels** $K^{\diamond (n + 1)} \in L^2(\mu \otimes \mu)$ (`0 => K`,
`n + 1 => compKernelL2 K (iteratedKernelL2 K n)`). -/
@[expose]
def iteratedKernelL2 (K : Lp 𝕜 2 (μ.prod μ)) : ℕ → Lp 𝕜 2 (μ.prod μ)
  | 0 => K
  | n + 1 => compKernelL2 K (iteratedKernelL2 K n)

theorem iteratedKernelL2_def (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ n : ℕ, iteratedKernelL2 K n = Nat.rec K (fun _ Kn ↦ compKernelL2 K Kn) n
  | 0 => rfl
  | n + 1 => by dsimp only [iteratedKernelL2]; rw [iteratedKernelL2_def K n]

@[simp, grind =]
theorem iteratedKernelL2_zero (K : Lp 𝕜 2 (μ.prod μ)) : iteratedKernelL2 K 0 = K := rfl

@[simp, grind =]
theorem iteratedKernelL2_succ (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    iteratedKernelL2 K (n + 1) = compKernelL2 K (iteratedKernelL2 K n) := rfl

@[simp, grind =]
theorem iteratedKernelL2_zero_kernel : ∀ n : ℕ, iteratedKernelL2 (0 : Lp 𝕜 2 (μ.prod μ)) n = 0
  | 0 => rfl
  | n + 1 => by simp [iteratedKernelL2_succ]

/-- Right-multiplication commutation for iterated $L^2$ kernels:
$K^{\diamond (n + 1)} \diamond K = K^{\diamond (n + 2)}$. -/
@[simp, grind =]
theorem compKernelL2_iteratedKernelL2_right (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ n : ℕ, compKernelL2 (iteratedKernelL2 K n) K = iteratedKernelL2 K (n + 1)
  | 0 => rfl
  | n + 1 => by
      rw [iteratedKernelL2_succ, compKernelL2_assoc, compKernelL2_iteratedKernelL2_right K n,
        ← iteratedKernelL2_succ]

/-- Semigroup law for iterated $L^2$ kernels:
$K^{\diamond (m + 1)} \diamond K^{\diamond (n + 1)} = K^{\diamond (m + n + 2)}$. -/
@[simp, grind =]
theorem compKernelL2_iteratedKernelL2 (K : Lp 𝕜 2 (μ.prod μ)) (m : ℕ) :
    ∀ n : ℕ, compKernelL2 (iteratedKernelL2 K m) (iteratedKernelL2 K n) =
      iteratedKernelL2 K (m + n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [iteratedKernelL2_succ K n, ← compKernelL2_assoc, compKernelL2_iteratedKernelL2_right,
        compKernelL2_iteratedKernelL2 K (m + 1) n]
      congr 1; omega

/-- Adjoint equivariance of iterated $L^2$ kernels:
$(K^{\diamond (n + 1)})^\dagger = (K^\dagger)^{\diamond (n + 1)}$. -/
@[simp, grind =]
theorem adjointKernelL2_iteratedKernelL2 (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ n : ℕ, adjointKernelL2 (iteratedKernelL2 K n) = iteratedKernelL2 (adjointKernelL2 K) n
  | 0 => rfl
  | n + 1 => by
      rw [iteratedKernelL2_succ, adjointKernelL2_compKernelL2,
        adjointKernelL2_iteratedKernelL2 K n, compKernelL2_iteratedKernelL2_right]

/-- **Submultiplicative $L^2$ norm bound for iterated kernels**:
$\|K^{\diamond (n + 1)}\|_{L^2(\mu \otimes \mu)} \le \|K\|_{L^2(\mu \otimes \mu)}^{n + 1}$. -/
theorem norm_iteratedKernelL2_le (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ n : ℕ, ‖iteratedKernelL2 K n‖ ≤ ‖K‖ ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [iteratedKernelL2_succ, pow_succ']
      exact (norm_compKernelL2_le K (iteratedKernelL2 K n)).trans
        (mul_le_mul_of_nonneg_left (norm_iteratedKernelL2_le K n) (norm_nonneg K))

/-- **Operator power identity for iterated $L^2$ kernels**:
$\mathcal{T}_{K^{\diamond (n + 1)}} = (\mathcal{T}_K)^{n + 1}$. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_iteratedKernelL2 (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ n : ℕ, hilbertSchmidtIntegralCLM (iteratedKernelL2 K n) =
      (hilbertSchmidtIntegralCLM K) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [iteratedKernelL2_succ, hilbertSchmidtIntegralCLM_compKernelL2,
        hilbertSchmidtIntegralCLM_iteratedKernelL2 K n, pow_succ' _ (n + 1),
        ContinuousLinearMap.mul_def]

/-- The **$L^2$ Fredholm resolvent kernel**
$R_{K, z} := \sum_{n = 0}^\infty z^n K^{\diamond (n + 1)} \in L^2(\mu \otimes \mu)$. -/
@[expose]
def fredholmResolventKernelL2 (K : Lp 𝕜 2 (μ.prod μ)) (z : 𝕜) : Lp 𝕜 2 (μ.prod μ) :=
  ∑' n : ℕ, z ^ n • iteratedKernelL2 K n

theorem fredholmResolventKernelL2_def (K : Lp 𝕜 2 (μ.prod μ)) (z : 𝕜) :
    fredholmResolventKernelL2 K z = ∑' n : ℕ, z ^ n • iteratedKernelL2 K n := rfl

@[simp, grind =]
theorem fredholmResolventKernelL2_zero_right (K : Lp 𝕜 2 (μ.prod μ)) :
    fredholmResolventKernelL2 K 0 = K := by
  rw [fredholmResolventKernelL2_def, tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn])]; simp

@[simp, grind =]
theorem fredholmResolventKernelL2_zero_left (z : 𝕜) :
    fredholmResolventKernelL2 (0 : Lp 𝕜 2 (μ.prod μ)) z = 0 := by
  simp [fredholmResolventKernelL2_def]

private theorem norm_smul_iteratedKernelL2_le (K : Lp 𝕜 2 (μ.prod μ)) (z : 𝕜) (n : ℕ) :
    ‖z ^ n • iteratedKernelL2 K n‖ ≤ ‖K‖ * (‖z‖ * ‖K‖) ^ n := by
  rw [norm_smul, norm_pow]
  calc ‖z‖ ^ n * ‖iteratedKernelL2 K n‖ ≤ ‖z‖ ^ n * ‖K‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (norm_iteratedKernelL2_le K n) (by positivity)
    _ = ‖K‖ * (‖z‖ * ‖K‖) ^ n := by rw [pow_succ, mul_pow]; ring

private theorem summable_norm_fredholmResolventKernelL2_term
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) :
    Summable (fun n : ℕ ↦ ‖z ^ n • iteratedKernelL2 K n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_smul_iteratedKernelL2_le K z)
    ((summable_geometric_of_lt_one (by positivity) hz).mul_left ‖K‖)

/-- Under $|z|\,\|K\|_{L^2(\mu \otimes \mu)} < 1$, $\sum_{n = 0}^\infty z^n K^{\diamond (n + 1)}$
converges unconditionally in $L^2(\mu \otimes \mu)$. -/
theorem summable_fredholmResolventKernelL2_term {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜}
    (hz : ‖z‖ * ‖K‖ < 1) : Summable (fun n : ℕ ↦ z ^ n • iteratedKernelL2 K n) :=
  (summable_norm_fredholmResolventKernelL2_term hz).of_norm

/-- **$L^2$ norm bound for the Fredholm resolvent kernel**: when $|z|\,\|K\|_{L^2} < 1$,
$\|R_{K, z}\|_{L^2(\mu \otimes \mu)} \le \|K\|_{L^2(\mu \otimes \mu)} / (1 - |z|\,\|K\|_{L^2})$. -/
theorem norm_fredholmResolventKernelL2_le {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) :
    ‖fredholmResolventKernelL2 K z‖ ≤ ‖K‖ / (1 - ‖z‖ * ‖K‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖K‖ * (‖z‖ * ‖K‖) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hz).mul_left ‖K‖
  calc ‖fredholmResolventKernelL2 K z‖
      ≤ ∑' n : ℕ, ‖z ^ n • iteratedKernelL2 K n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_fredholmResolventKernelL2_term hz)
    _ ≤ ∑' n : ℕ, ‖K‖ * (‖z‖ * ‖K‖) ^ n :=
        (summable_norm_fredholmResolventKernelL2_term hz).tsum_le_tsum
          (norm_smul_iteratedKernelL2_le K z) hgeom
    _ = ‖K‖ * (1 - ‖z‖ * ‖K‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hz]
    _ = ‖K‖ / (1 - ‖z‖ * ‖K‖) := (div_eq_mul_inv _ _).symm

/-- **Left $L^2$ Fredholm resolvent equation**:
$R_{K, z} - K = z\,(K \diamond R_{K, z})$ whenever $|z|\,\|K\|_{L^2(\mu \otimes \mu)} < 1$. -/
theorem fredholmResolventKernelL2_sub_eq_smul_compKernelL2_right
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) :
    fredholmResolventKernelL2 K z - K = z • compKernelL2 K (fredholmResolventKernelL2 K z) := by
  have hsum := summable_fredholmResolventKernelL2_term hz
  have hhead : fredholmResolventKernelL2 K z - K =
      ∑' n : ℕ, z ^ (n + 1) • iteratedKernelL2 K (n + 1) := by
    rw [fredholmResolventKernelL2_def, hsum.tsum_eq_zero_add, pow_zero, one_smul,
      iteratedKernelL2_zero, add_sub_cancel_left]
  rw [hhead, (show (∑' n : ℕ, z ^ (n + 1) • iteratedKernelL2 K (n + 1)) =
      ∑' n : ℕ, z • compKernelL2 K (z ^ n • iteratedKernelL2 K n) from
      tsum_congr fun n ↦ by rw [map_smul, smul_smul, ← pow_succ', iteratedKernelL2_succ]),
    ((compKernelL2 K).summable hsum).tsum_const_smul z, ← (compKernelL2 K).map_tsum hsum,
    ← fredholmResolventKernelL2_def]

/-- **Right $L^2$ Fredholm resolvent equation**:
$R_{K, z} - K = z\,(R_{K, z} \diamond K)$ whenever $|z|\,\|K\|_{L^2(\mu \otimes \mu)} < 1$. -/
theorem fredholmResolventKernelL2_sub_eq_smul_compKernelL2_left
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) :
    fredholmResolventKernelL2 K z - K = z • compKernelL2 (fredholmResolventKernelL2 K z) K := by
  have hsum := summable_fredholmResolventKernelL2_term hz
  let R : Lp 𝕜 2 (μ.prod μ) →L[𝕜] Lp 𝕜 2 (μ.prod μ) := compKernelL2.flip K
  have hhead : fredholmResolventKernelL2 K z - K =
      ∑' n : ℕ, z ^ (n + 1) • iteratedKernelL2 K (n + 1) := by
    rw [fredholmResolventKernelL2_def, hsum.tsum_eq_zero_add, pow_zero, one_smul,
      iteratedKernelL2_zero, add_sub_cancel_left]
  rw [hhead, (show (∑' n : ℕ, z ^ (n + 1) • iteratedKernelL2 K (n + 1)) =
      ∑' n : ℕ, z • R (z ^ n • iteratedKernelL2 K n) from tsum_congr fun n ↦ by
        change z ^ (n + 1) • iteratedKernelL2 K (n + 1) =
          z • compKernelL2 (z ^ n • iteratedKernelL2 K n) K
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← pow_succ',
          compKernelL2_iteratedKernelL2_right]),
    (R.summable hsum).tsum_const_smul z, ← R.map_tsum hsum, ← fredholmResolventKernelL2_def]
  rfl

private theorem sub_smul_hilbertSchmidtIntegralCLM_resolvent_right
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) (f : Lp 𝕜 2 μ) :
    (f + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f) -
      z • hilbertSchmidtIntegralCLM K
        (f + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f) = f := by
  have h := congrArg (fun L ↦ hilbertSchmidtIntegralCLM L f)
    (fredholmResolventKernelL2_sub_eq_smul_compKernelL2_right hz)
  simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    hilbertSchmidtIntegralCLM_compKernelL2, ContinuousLinearMap.comp_apply] at h
  rw [map_add, map_smul, smul_add, smul_comm z z, ← h, smul_sub]; abel

private theorem add_smul_hilbertSchmidtIntegralCLM_resolvent_left
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) (u : Lp 𝕜 2 μ) :
    (u - z • hilbertSchmidtIntegralCLM K u) +
      z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z)
        (u - z • hilbertSchmidtIntegralCLM K u) = u := by
  have h := congrArg (fun L ↦ hilbertSchmidtIntegralCLM L u)
    (fredholmResolventKernelL2_sub_eq_smul_compKernelL2_left hz)
  simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    hilbertSchmidtIntegralCLM_compKernelL2, ContinuousLinearMap.comp_apply] at h
  rw [map_sub, map_smul, smul_sub, smul_comm z z, ← h, smul_sub]; abel

/-- Stability bound $\|f + z \mathcal{T}_{R_{K, z}} f\|_{L^2} \le (1 - |z|\,\|K\|_{L^2})^{-1}
\|f\|_{L^2}$ under $|z|\,\|K\|_{L^2(\mu \otimes \mu)} < 1$. -/
theorem norm_add_smul_hilbertSchmidtIntegralCLM_fredholmResolventKernelL2_le
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) (f : Lp 𝕜 2 μ) :
    ‖f + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f‖ ≤
      (1 - ‖z‖ * ‖K‖)⁻¹ * ‖f‖ := by
  have hden : 0 < 1 - ‖z‖ * ‖K‖ := sub_pos.2 hz
  calc ‖f + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f‖
      ≤ ‖f‖ + ‖z‖ * ‖hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ ‖f‖ + ‖z‖ * ((‖K‖ / (1 - ‖z‖ * ‖K‖)) * ‖f‖) := by
        gcongr
        exact (norm_hilbertSchmidtIntegralCLM_apply_apply_le _ f).trans
          (mul_le_mul_of_nonneg_right (norm_fredholmResolventKernelL2_le hz) (norm_nonneg f))
    _ = (1 - ‖z‖ * ‖K‖)⁻¹ * ‖f‖ := by field_simp [hden.ne']; ring

/-- **Unique contractive second-kind Fredholm solvability in $L^2(\mu)$**: under
$|z|\,\|K\|_{L^2} < 1$, $u - z \mathcal{T}_K u = f$ has unique solution
$u = f + z \mathcal{T}_{R_{K, z}} f$. -/
theorem existsUnique_sub_smul_hilbertSchmidtIntegralCLM_eq
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) (f : Lp 𝕜 2 μ) :
    ∃! u : Lp 𝕜 2 μ, u - z • hilbertSchmidtIntegralCLM K u = f :=
  ⟨f + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f,
    sub_smul_hilbertSchmidtIntegralCLM_resolvent_right hz f, fun u hu ↦
      (add_smul_hilbertSchmidtIntegralCLM_resolvent_left hz u).symm.trans
        (congrArg (fun w ↦ w + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) w) hu)⟩

/-- Characterization of second-kind Fredholm solutions under $|z|\,\|K\|_{L^2} < 1$:
$u - z \mathcal{T}_K u = f$ holds if and only if $u = f + z \mathcal{T}_{R_{K, z}} f$. -/
theorem sub_smul_hilbertSchmidtIntegralCLM_eq_iff
    {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜} (hz : ‖z‖ * ‖K‖ < 1) {u f : Lp 𝕜 2 μ} :
    u - z • hilbertSchmidtIntegralCLM K u = f ↔
      u = f + z • hilbertSchmidtIntegralCLM (fredholmResolventKernelL2 K z) f :=
  ⟨fun hu ↦ (existsUnique_sub_smul_hilbertSchmidtIntegralCLM_eq hz f).unique hu
      (sub_smul_hilbertSchmidtIntegralCLM_resolvent_right hz f),
    fun hu ↦ hu ▸ sub_smul_hilbertSchmidtIntegralCLM_resolvent_right hz f⟩

/-- Stability bound for any solution $u \in L^2(\mu)$ of $u - z \mathcal{T}_K u = f$ under
$|z|\,\|K\|_{L^2} < 1$. -/
theorem norm_le_of_sub_smul_hilbertSchmidtIntegralCLM_eq {K : Lp 𝕜 2 (μ.prod μ)} {z : 𝕜}
    (hz : ‖z‖ * ‖K‖ < 1) {u f : Lp 𝕜 2 μ} (hu : u - z • hilbertSchmidtIntegralCLM K u = f) :
    ‖u‖ ≤ (1 - ‖z‖ * ‖K‖)⁻¹ * ‖f‖ :=
  (sub_smul_hilbertSchmidtIntegralCLM_eq_iff hz).1 hu ▸
    norm_add_smul_hilbertSchmidtIntegralCLM_fredholmResolventKernelL2_le hz f

end FredholmNeumann

/-! ### Concrete nontrivial witnesses on $[0, 1]$ with Lebesgue measure -/

section UnitIntervalWitnesses

/-- Restricted Lebesgue measure on $[0, 1] \subset \mathbb{R}$. -/
abbrev unitIccMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem unitIccMeasure_real_univ : unitIccMeasure.real Set.univ = 1 := by
  simp [Measure.real, unitIccMeasure, Real.volume_Icc]

private theorem unitIccMeasure_prod_real_univ :
    (unitIccMeasure.prod unitIccMeasure).real Set.univ = 1 := by
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [unitIccMeasure, Real.volume_Icc]

private theorem norm_unitIcc_const (c : ℝ) : ‖Lp.const 2 unitIccMeasure c‖ = |c| := by
  rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, unitIccMeasure_real_univ,
    Real.one_rpow, mul_one, Real.norm_eq_abs]

private theorem norm_unitIcc_prod_const (c : ℝ) :
    ‖Lp.const 2 (unitIccMeasure.prod unitIccMeasure) c‖ = |c| := by
  rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, unitIccMeasure_prod_real_univ,
    Real.one_rpow, mul_one, Real.norm_eq_abs]

/-- Non-vacuity witness: $L^2([0, 1], dx; \mathbb{R})$ is nontrivial. -/
instance instNontrivialLpUnitIccMeasure : Nontrivial (Lp ℝ 2 unitIccMeasure) :=
  ⟨⟨Lp.const 2 unitIccMeasure 1, 0, fun h ↦ by
    have hn : ‖Lp.const 2 unitIccMeasure (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
    rw [norm_unitIcc_const] at hn; norm_num at hn⟩⟩

/-- Non-vacuity witness: $L^2([0, 1]^2, dx \otimes dy; \mathbb{R})$ is nontrivial. -/
instance instNontrivialLpUnitIccProdMeasure :
    Nontrivial (Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure)) :=
  ⟨⟨Lp.const 2 (unitIccMeasure.prod unitIccMeasure) 1, 0, fun h ↦ by
    have hn : ‖Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
    rw [norm_unitIcc_prod_const] at hn; norm_num at hn⟩⟩

/-- The constant kernel $K \equiv 1$ in $L^2([0, 1]^2, dx \otimes dy; \mathbb{R})$ has norm $1$. -/
theorem norm_unitIcc_const_one_kernel :
    ‖Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)‖ = 1 := by
  rw [norm_unitIcc_prod_const]; norm_num

/-- On $[0, 1]$ with Lebesgue measure, composing constant kernels multiplies their values. -/
theorem compKernelL2_unitIcc_const (a b : ℝ) :
    compKernelL2 (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) a)
      (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) b) =
      Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (a * b) := by
  refine compKernelL2_eq_iff.2 ?_
  filter_upwards [ae_eq_prod_fst_slice (ρ := unitIccMeasure)
      (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) a),
    ae_eq_prod_snd_slice (α := ℝ) (μ := unitIccMeasure)
      (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) b),
    Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (a * b)] with q hqa hqb hqab
  rw [hqab, Function.const_apply]
  have hint : ∫ y, Lp.const 2 (unitIccMeasure.prod unitIccMeasure) a (q.1, y) *
      Lp.const 2 (unitIccMeasure.prod unitIccMeasure) b (y, q.2) ∂unitIccMeasure =
      ∫ _ : ℝ, a * b ∂unitIccMeasure :=
    integral_congr_ae ((hqa.and hqb).mono fun y ⟨hya, hyb⟩ ↦ by
      simp only [hya, hyb, Function.const_apply])
  rw [hint, integral_const, unitIccMeasure_real_univ, one_smul]

/-- On $[0, 1]$, every iterate of the constant-$1$ kernel equals the constant-$1$ kernel. -/
theorem iteratedKernelL2_unitIcc_const_one : ∀ n : ℕ,
    iteratedKernelL2 (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)) n =
      Lp.const 2 (unitIccMeasure.prod unitIccMeasure) 1
  | 0 => rfl
  | n + 1 => by
      rw [iteratedKernelL2_succ, iteratedKernelL2_unitIcc_const_one n,
        compKernelL2_unitIcc_const, one_mul]

/-- Action of a constant kernel $K \equiv c$ on a constant function $u \equiv d$ on $[0, 1]$. -/
theorem hilbertSchmidtIntegralCLM_unitIcc_const (c d : ℝ) :
    hilbertSchmidtIntegralCLM (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) c)
      (Lp.const 2 unitIccMeasure d) = Lp.const 2 unitIccMeasure (c * d) := by
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
      (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) c),
    Lp.coeFn_const 2 unitIccMeasure (c * d)] with x hxc hxcd
  rw [hxcd, Function.const_apply]
  have hint : ∫ y, Lp.const 2 (unitIccMeasure.prod unitIccMeasure) c (x, y) *
      Lp.const 2 unitIccMeasure d y ∂unitIccMeasure = ∫ _ : ℝ, c * d ∂unitIccMeasure :=
    integral_congr_ae ((hxc.and (Lp.coeFn_const 2 unitIccMeasure d)).mono fun y ⟨hyc, hyd⟩ ↦ by
      simp only [hyc, hyd, Function.const_apply])
  rw [hint, integral_const, unitIccMeasure_real_univ, one_smul]

/-- **Concrete $L^2$ Fredholm resolvent kernel on $[0, 1]$**: for $K \equiv 1$ at $z = 1/2$,
$|z|\,\|K\|_{L^2} = 1/2 < 1$ and $R_{K, 1/2} \equiv 2$ in $L^2([0, 1]^2)$. -/
theorem fredholmResolventKernelL2_unitIcc_const_one_half :
    fredholmResolventKernelL2 (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ))
      (1 / 2 : ℝ) = Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (2 : ℝ) := by
  let K₁ := Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)
  have h1 : fredholmResolventKernelL2 K₁ (1 / 2 : ℝ) = (2 : ℝ) • K₁ := by
    rw [fredholmResolventKernelL2_def, (show (∑' n : ℕ, ((1 / 2 : ℝ) ^ n) • iteratedKernelL2 K₁ n) =
        ∑' n : ℕ, ((1 / 2 : ℝ) ^ n) • K₁ from
        tsum_congr fun n ↦ by rw [iteratedKernelL2_unitIcc_const_one]),
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).tsum_smul_const,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine h1.trans ?_
  change (2 : ℝ) • Lp.constL 2 (unitIccMeasure.prod unitIccMeasure) ℝ 1 =
    Lp.constL 2 (unitIccMeasure.prod unitIccMeasure) ℝ 2
  rw [← map_smul, smul_eq_mul, mul_one]

/-- **Concrete positive and negative second-kind witnesses on $[0, 1]$**: for $K \equiv 1$ and
$f \equiv 1$, $z = 1/2$ yields unique nonzero solution $u \equiv 2$ ($f$ is not a solution), while
resonant $z = 1$ admits no solution in $L^2([0, 1])$. -/
theorem exists_nontrivial_unitIcc_secondKind_solution :
    let K := Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)
    let f := Lp.const 2 unitIccMeasure (1 : ℝ)
    let u := Lp.const 2 unitIccMeasure (2 : ℝ)
    ‖(1 / 2 : ℝ)‖ * ‖K‖ < 1 ∧ u ≠ 0 ∧
      u - (1 / 2 : ℝ) • hilbertSchmidtIntegralCLM K u = f ∧
      f - (1 / 2 : ℝ) • hilbertSchmidtIntegralCLM K f ≠ f ∧
      ¬ ∃ w : Lp ℝ 2 unitIccMeasure, w - (1 : ℝ) • hilbertSchmidtIntegralCLM K w = f := by
  intro K f u
  have hlt : ‖(1 / 2 : ℝ)‖ * ‖K‖ < 1 := by rw [norm_unitIcc_prod_const]; norm_num
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hn : ‖u‖ = 0 := by rw [h0, norm_zero]
    rw [norm_unitIcc_const] at hn; norm_num at hn
  have hu_sol : u - (1 / 2 : ℝ) • hilbertSchmidtIntegralCLM K u = f := by
    rw [sub_smul_hilbertSchmidtIntegralCLM_eq_iff hlt,
      fredholmResolventKernelL2_unitIcc_const_one_half, hilbertSchmidtIntegralCLM_unitIcc_const]
    change Lp.constL 2 unitIccMeasure ℝ 2 =
      Lp.constL 2 unitIccMeasure ℝ 1 + (1 / 2 : ℝ) • Lp.constL 2 unitIccMeasure ℝ (2 * 1)
    rw [← map_smul, ← map_add]; congr 1; norm_num
  have hf_not_sol : f - (1 / 2 : ℝ) • hilbertSchmidtIntegralCLM K f ≠ f := fun hf_eq ↦ by
    have huniq := (existsUnique_sub_smul_hilbertSchmidtIntegralCLM_eq hlt f).unique hf_eq hu_sol
    have hn : ‖f - u‖ = 0 := by simp [huniq]
    have hfu : f - u = Lp.const 2 unitIccMeasure (-1 : ℝ) := by
      change Lp.constL 2 unitIccMeasure ℝ 1 - Lp.constL 2 unitIccMeasure ℝ 2 =
        Lp.constL 2 unitIccMeasure ℝ (-1)
      rw [← map_sub]; congr 1; norm_num
    rw [hfu, norm_unitIcc_const] at hn; norm_num at hn
  have hno_res :
      ¬ ∃ w : Lp ℝ 2 unitIccMeasure, w - (1 : ℝ) • hilbertSchmidtIntegralCLM K w = f := by
    rintro ⟨w, hw⟩
    have hinner : ⟪f, w - (1 : ℝ) • hilbertSchmidtIntegralCLM K w⟫_ℝ = ⟪f, f⟫_ℝ :=
      congrArg (fun g ↦ ⟪f, g⟫_ℝ) hw
    have hadj : adjointKernelL2 K = K := by
      refine adjointKernelL2_eq_iff.2 ?_
      have hK := Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : ℝ)
      filter_upwards [(Measure.measurePreserving_swap (μ := unitIccMeasure)
        (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp hK, hK] with q hq1 hq2
      have hq1' : K q.swap = 1 := hq1
      have hq2' : K q = 1 := hq2
      simp only [hq1', hq2', map_one]
    have hTf : hilbertSchmidtIntegralCLM K f = f := by
      simpa only [one_mul] using hilbertSchmidtIntegralCLM_unitIcc_const 1 1
    rw [one_smul, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left (hilbertSchmidtIntegralCLM K),
      adjoint_hilbertSchmidtIntegralCLM, hadj, hTf, sub_self, real_inner_self_eq_norm_sq] at hinner
    have hfnorm : ‖f‖ = 1 := by rw [norm_unitIcc_const]; norm_num
    rw [hfnorm] at hinner; norm_num at hinner
  exact ⟨hlt, hu_ne, hu_sol, hf_not_sol, hno_res⟩

end UnitIntervalWitnesses

end MeasureTheory
