module

public import PaperLib.Analysis.LiebThirring.CoulombBallIdentity
public import PaperLib.Analysis.LiebThirring.SpinDensityMatrix
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

import PaperLib.Analysis.PDE.CoulombEigenfunction.HardyEigenfunction

/-!
# Coulomb Exchange Energy, Hilbert–Schmidt Kernels, and Ball-Localized Spectral Identity

Operator-kernel and exchange-energy foundations on spin-position $L^2$ spaces:
1. **Complex 3D $W^{1,2}$ Hardy and Young–Hardy bounds** on $W^{1,2}(\mathbb{R}^3; \mathbb{C})$.
2. **Canonical Hilbert–Schmidt kernel `hilbertSchmidtKernel`** in $L^2(\mu \otimes \mu)$,
   linearity, isometry, rank-one evaluation, and $L^2(\mu \otimes \mu)$ spectral convergence.
3. **Coulomb exchange energy and Fefferman–de la Llave ball-localized spectral identity** on
   $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$.

## Main declarations

* Hardy bounds: `LiebThirring.hardy_ineq_w12Complex_three_sub`,
  `LiebThirring.integrable_and_integral_div_norm_w12Complex_le`.
* Hilbert–Schmidt kernel: `LiebThirring.hilbertSchmidtKernel`,
  `LiebThirring.hilbertSchmidtIntegralCLM_hilbertSchmidtKernel`,
  `LiebThirring.eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq`,
  `LiebThirring.norm_hilbertSchmidtKernel`, `LiebThirring.hilbertSchmidtKernel_rankOne`,
  `LiebThirring.coeFn_hilbertSchmidtKernel_rankOne`,
  `LiebThirring.summable_sq_of_isHilbertSchmidt_hasSum`,
  `LiebThirring.hasSum_hilbertSchmidtKernel_of_hasSum`.
* Coulomb exchange energy: `LiebThirring.exchangeEnergyENorm`, `LiebThirring.exchangeEnergy`,
  `LiebThirring.exchangeEnergyENorm_eq_ballIndicator_lintegral`,
  `LiebThirring.lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum`,
  `LiebThirring.exchangeEnergyENorm_rankOne_self`.

## References

* C. Fefferman and R. de la Llave, *Relativistic stability of matter. I*, Rev. Mat. Iberoam.
  **2** (1986), no. 1–2, 119–213.
* V. Bach, *Error bound for the Hartree–Fock energy of atoms and molecules*, Comm. Math. Phys.
  **147** (1992), no. 3, 527–548.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set TopologicalSpace Topology InnerProductSpace
open ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace LiebThirring

/-! ### 1. Complex Three-Dimensional $W^{1,2}$ Hardy and Young–Hardy Inequalities -/

section HardyComplex

private lemma volume_restrict_top_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_of_restrict_top_three {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))), P x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), P x := by
  rwa [volume_restrict_top_three] at h

private lemma ae_norm_sq_w12ToL2_three
    (u : TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ‖w12ToL2 u x‖ ^ 2 =
        (TauCeti.W1p.value u.re x) ^ 2 + (TauCeti.W1p.value u.im x) ^ 2 := by
  filter_upwards [w12ToL2_apply_ae u,
    ae_of_restrict_top_three (TauCeti.W12Complex.value_apply_ae u)] with x hx1 hx2
  rw [hx1, hx2, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma integral_norm_sq_lp_three
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (g x)).symm

private lemma mul_inv_le_mul_div_sq_add {α t r : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    t / r ≤ α * (t / r ^ 2) + (1 / (4 * α)) * t := by
  by_cases hr0 : r = 0
  · simp only [hr0, div_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]; positivity
  · by_cases hr_neg : r ≤ 0
    · exact (div_nonpos_of_nonneg_of_nonpos ht hr_neg).trans (by positivity)
    · push Not at hr_neg
      have hinv : 1 / r ≤ α / r ^ 2 + 1 / (4 * α) := by
        rw [div_add_div _ _ (pow_ne_zero 2 hr0) (by positivity),
          div_le_div_iff₀ hr_neg (by positivity)]
        nlinarith [sq_nonneg (2 * α - r)]
      calc t / r = t * (1 / r) := by rw [div_eq_mul_one_div]
        _ ≤ t * (α / r ^ 2 + 1 / (4 * α)) := mul_le_mul_of_nonneg_left hinv ht
        _ = α * (t / r ^ 2) + (1 / (4 * α)) * t := by ring

/-- **Complex three-dimensional $W^{1,2}$ Hardy inequality**: for every pole $a \in \mathbb{R}^3$
and $u \in W^{1,2}(\mathbb{R}^3; \mathbb{C})$, the inverse-square weighted density
$x \mapsto \|u(x)\|^2 / \|x - a\|^2$ is Lebesgue integrable on $\mathbb{R}^3$ and bounded by
$4 \int_{\mathbb{R}^3} |\nabla u|^2\,dx$. -/
theorem hardy_ineq_w12Complex_three_sub (a : EuclideanSpace ℝ (Fin 3))
    (u : TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤) :
    Integrable (fun x ↦ ‖w12ToL2 u x‖ ^ 2 / ‖x - a‖ ^ 2) volume ∧
      ∫ x, ‖w12ToL2 u x‖ ^ 2 / ‖x - a‖ ^ 2 ≤ 4 * dirichletEnergy u := by
  obtain ⟨hre_int, hre_le⟩ := CoulombEigenfunction.hardy_ineq_w1p_three_sub a u.re
  obtain ⟨him_int, him_le⟩ := CoulombEigenfunction.hardy_ineq_w1p_three_sub a u.im
  have hae : (fun x ↦ (TauCeti.W1p.value u.re x) ^ 2 / ‖x - a‖ ^ 2 +
      (TauCeti.W1p.value u.im x) ^ 2 / ‖x - a‖ ^ 2) =ᵐ[volume]
      fun x ↦ ‖w12ToL2 u x‖ ^ 2 / ‖x - a‖ ^ 2 :=
    (ae_norm_sq_w12ToL2_three u).mono fun _ hx ↦ by dsimp only; rw [hx, add_div]
  refine ⟨(hre_int.add him_int).congr hae, ?_⟩
  have hgrad_re : ∫ x : EuclideanSpace ℝ (Fin 3), ‖TauCeti.W1p.gradient u.re x‖ ^ 2 =
      ‖TauCeti.W12Complex.gradRe u‖ ^ 2 := by
    rw [TauCeti.W12Complex.gradRe_def,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.re]
    exact congrArg (integral · _) volume_restrict_top_three.symm
  have hgrad_im : ∫ x : EuclideanSpace ℝ (Fin 3), ‖TauCeti.W1p.gradient u.im x‖ ^ 2 =
      ‖TauCeti.W12Complex.gradIm u‖ ^ 2 := by
    rw [TauCeti.W12Complex.gradIm_def,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.im]
    exact congrArg (integral · _) volume_restrict_top_three.symm
  rw [← integral_congr_ae hae, integral_add hre_int him_int, dirichletEnergy_def,
    ← hgrad_re, ← hgrad_im]
  linarith

private lemma integrable_and_integral_div_le_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g r : X → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hr_nn : ∀ x, 0 ≤ r x)
    (hg_meas : AEMeasurable g μ) (hr_meas : AEMeasurable r μ)
    (hg_int : Integrable g μ) (hsq_int : Integrable (fun x ↦ g x / r x ^ 2) μ)
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun x ↦ g x / r x) μ ∧
      ∫ x, g x / r x ∂μ ≤ α * (∫ x, g x / r x ^ 2 ∂μ) + (1 / (4 * α)) * ∫ x, g x ∂μ := by
  have h1 : Integrable (fun x ↦ α * (g x / r x ^ 2)) μ := hsq_int.const_mul α
  have h2 : Integrable (fun x ↦ (1 / (4 * α)) * g x) μ := hg_int.const_mul (1 / (4 * α))
  have hdom : Integrable (fun x ↦ α * (g x / r x ^ 2) + (1 / (4 * α)) * g x) μ := h1.add h2
  have hpt (x : X) : g x / r x ≤ α * (g x / r x ^ 2) + (1 / (4 * α)) * g x :=
    mul_inv_le_mul_div_sq_add hα (hg_nn x)
  have hmeas : AEStronglyMeasurable (fun x ↦ g x / r x) μ :=
    (hg_meas.div hr_meas).aestronglyMeasurable
  have hint : Integrable (fun x ↦ g x / r x) μ :=
    hdom.mono' hmeas (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (hg_nn x) (hr_nn x))]; exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x, g x / r x ∂μ
      ≤ ∫ x, (α * (g x / r x ^ 2) + (1 / (4 * α)) * g x) ∂μ := integral_mono hint hdom hpt
    _ = α * (∫ x, g x / r x ^ 2 ∂μ) + (1 / (4 * α)) * ∫ x, g x ∂μ := by
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

private lemma integrable_and_integral_div_norm_lp_le (a : EuclideanSpace ℝ (Fin 3))
    {α d : ℝ} (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hh_int : Integrable (fun x ↦ ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) volume)
    (hh_le : ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ^ 2 ≤ 4 * d) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 / ‖x - a‖) volume ∧
      ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ≤ 4 * α * d + (1 / (4 * α)) * ‖f‖ ^ 2 := by
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ 2) volume := (Lp.memLp f).norm.integrable_sq
  have hf_meas : AEMeasurable (fun x ↦ ‖f x‖ ^ 2) volume :=
    (Lp.memLp f).aestronglyMeasurable.aemeasurable.norm.pow_const 2
  have hr_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - a‖) volume :=
    ((continuous_id.sub continuous_const).norm).measurable.aemeasurable
  obtain ⟨hint, hle⟩ := integrable_and_integral_div_le_of_sq
    (g := fun x ↦ ‖f x‖ ^ 2) (r := fun x ↦ ‖x - a‖)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _) hf_meas hr_meas hf_int hh_int hα
  refine ⟨hint, hle.trans ?_⟩
  rw [integral_norm_sq_lp_three f]
  have hmul : α * ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ^ 2 ≤ 4 * α * d :=
    (mul_le_mul_of_nonneg_left hh_le hα.le).trans_eq
      ((mul_left_comm α 4 d).trans (mul_assoc 4 α d).symm)
  exact add_le_add_left hmul _

/-- **Shifted Coulomb Young–Hardy inequality on $W^{1,2}(\mathbb{R}^3; \mathbb{C})$**: for every
pole $a \in \mathbb{R}^3$, parameter $\alpha > 0$, and $u \in W^{1,2}(\mathbb{R}^3; \mathbb{C})$,
the Coulomb-weighted density $x \mapsto \|u(x)\|^2 / \|x - a\|$ is integrable and satisfies
$\int \|u(x)\|^2 / \|x - a\|\,dx \le 4\alpha\,\mathcal{D}(u) + (4\alpha)^{-1} \|u\|_{L^2}^2$. -/
theorem integrable_and_integral_div_norm_w12Complex_le (a : EuclideanSpace ℝ (Fin 3))
    {α : ℝ} (hα : 0 < α)
    (u : TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤) :
    Integrable (fun x ↦ ‖w12ToL2 u x‖ ^ 2 / ‖x - a‖) volume ∧
      ∫ x, ‖w12ToL2 u x‖ ^ 2 / ‖x - a‖ ≤
        4 * α * dirichletEnergy u + (1 / (4 * α)) * ‖w12ToL2 u‖ ^ 2 :=
  let ⟨hh_int, hh_le⟩ := hardy_ineq_w12Complex_three_sub a u
  integrable_and_integral_div_norm_lp_le a hα (w12ToL2 u) hh_int hh_le

end HardyComplex

/-! ### 2. Canonical Hilbert–Schmidt Integral Kernel -/

section HilbertSchmidtKernel

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

omit [SigmaFinite μ] in
private theorem inner_star_star_lp (u v : Lp ℂ 2 μ) : ⟪star u, star v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

omit [SigmaFinite μ] in
private theorem norm_star_lp (u : Lp ℂ 2 μ) : ‖star u‖ = ‖u‖ := by
  have hsq : ‖star u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← RCLike.ofReal_inj (K := ℂ)]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, inner_star_star_lp, inner_self_eq_norm_sq_to_K]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical $L^2(\mu \otimes \mu; \mathbb{C})$ integral kernel associated to a bounded linear
operator $A$ on $L^2(\mu; \mathbb{C})$: equals the unique kernel $K$ satisfying
$\mathcal{T}_K = A$ when $A$ is Hilbert–Schmidt, and $0$ otherwise. -/
def hilbertSchmidtKernel (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 (μ.prod μ) := by
  classical
  exact if hA : A.IsHilbertSchmidt then
    (PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq
      (exists_hilbertBasis ℂ (Lp ℂ 2 μ)).choose_spec.choose A
      (hA.hilbertSchmidtEnergy_ne_top _)).exists.choose
  else 0

/-- Outside the Hilbert–Schmidt class, `hilbertSchmidtKernel` vanishes by convention. -/
theorem hilbertSchmidtKernel_of_not_isHilbertSchmidt {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : ¬ A.IsHilbertSchmidt) : hilbertSchmidtKernel A = 0 := by
  unfold hilbertSchmidtKernel
  exact dite_eq_right_of_eq_false (eq_false hA)

/-- For every Hilbert–Schmidt operator $A$ on $L^2(\mu; \mathbb{C})$, the integral operator with
kernel `hilbertSchmidtKernel A` equals $A$. -/
theorem hilbertSchmidtIntegralCLM_hilbertSchmidtKernel {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : A.IsHilbertSchmidt) :
    MeasureTheory.hilbertSchmidtIntegralCLM (hilbertSchmidtKernel A) = A := by
  have hdef : hilbertSchmidtKernel A =
      (PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq
        (exists_hilbertBasis ℂ (Lp ℂ 2 μ)).choose_spec.choose A
        (hA.hilbertSchmidtEnergy_ne_top _)).exists.choose := by
    unfold hilbertSchmidtKernel
    exact dite_eq_left_of_eq_true (eq_true hA)
  rw [hdef]
  exact (PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq
    (exists_hilbertBasis ℂ (Lp ℂ 2 μ)).choose_spec.choose A
    (hA.hilbertSchmidtEnergy_ne_top _)).exists.choose_spec

/-- Uniqueness of the Hilbert–Schmidt kernel: if $\mathcal{T}_K = A$, then
$K = \mathrm{hilbertSchmidtKernel}(A)$. -/
theorem eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq
    {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : Lp ℂ 2 (μ.prod μ)}
    (hK : MeasureTheory.hilbertSchmidtIntegralCLM K = A) :
    K = hilbertSchmidtKernel A := by
  have hA : A.IsHilbertSchmidt :=
    hK ▸ PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K
  exact PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective
    (hK.trans (hilbertSchmidtIntegralCLM_hilbertSchmidtKernel hA).symm)

@[simp, grind =]
theorem hilbertSchmidtKernel_hilbertSchmidtIntegralCLM (K : Lp ℂ 2 (μ.prod μ)) :
    hilbertSchmidtKernel (MeasureTheory.hilbertSchmidtIntegralCLM K) = K :=
  (eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq rfl).symm

/-- Isometric identity $\|K_A\|_{L^2(\mu \otimes \mu)} = \|A\|_{\mathfrak{S}_2}$ for every
Hilbert–Schmidt operator $A$ on $L^2(\mu; \mathbb{C})$. -/
theorem norm_hilbertSchmidtKernel {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hA : A.IsHilbertSchmidt) :
    ‖hilbertSchmidtKernel A‖ = A.hilbertSchmidtNorm := by
  rw [← PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM
      (hilbertSchmidtKernel A),
    hilbertSchmidtIntegralCLM_hilbertSchmidtKernel hA]

@[simp, grind =]
theorem hilbertSchmidtKernel_zero :
    hilbertSchmidtKernel (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 0 :=
  (eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq (map_zero _)).symm

/-- Additivity of `hilbertSchmidtKernel` on Hilbert–Schmidt operators. -/
theorem hilbertSchmidtKernel_add {A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    hilbertSchmidtKernel (A + B) = hilbertSchmidtKernel A + hilbertSchmidtKernel B := by
  refine (eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq ?_).symm
  rw [map_add, hilbertSchmidtIntegralCLM_hilbertSchmidtKernel hA,
    hilbertSchmidtIntegralCLM_hilbertSchmidtKernel hB]

/-- Scalar homogeneity of `hilbertSchmidtKernel` on $L^2(\mu; \mathbb{C})$. -/
theorem hilbertSchmidtKernel_smul (c : ℂ) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    hilbertSchmidtKernel (c • A) = c • hilbertSchmidtKernel A := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_smul, hilbertSchmidtKernel_zero]
  · by_cases hA : A.IsHilbertSchmidt
    · refine (eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq ?_).symm
      rw [map_smul, hilbertSchmidtIntegralCLM_hilbertSchmidtKernel hA]
    · have hcA : ¬ (c • A).IsHilbertSchmidt := fun h ↦
        hA (by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹)
      rw [hilbertSchmidtKernel_of_not_isHilbertSchmidt hcA,
        hilbertSchmidtKernel_of_not_isHilbertSchmidt hA, smul_zero]

private theorem hilbertSchmidtIntegralCLM_prodMul_star (u v : Lp ℂ 2 μ) :
    MeasureTheory.hilbertSchmidtIntegralCLM (Lp.prodMul u (star v)) = rankOne ℂ u v := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [MeasureTheory.inner_hilbertSchmidtIntegralCLM_right, rankOne_apply, inner_smul_right]
  have hprod : ⟪Lp.prodMul φ (star ψ), Lp.prodMul u (star v)⟫_ℂ =
      ∫ p, starRingEnd ℂ (φ p.1) * (Lp.prodMul u (star v)) p * ψ p.2 ∂(μ.prod μ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_prodMul φ (star ψ),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star ψ)] with p hp hst
    dsimp only [Function.comp_apply] at hst
    rw [hp, hst, Pi.star_apply, RCLike.star_def, RCLike.inner_apply, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [← hprod, Lp.inner_prodMul, inner_star_star_lp, mul_comm]

/-- The canonical Hilbert–Schmidt kernel of `InnerProductSpace.rankOne ℂ u v` (which sends
$\psi \mapsto \langle v, \psi \rangle u$) is the tensor product `Lp.prodMul u (star v)`. -/
theorem hilbertSchmidtKernel_rankOne (u v : Lp ℂ 2 μ) :
    hilbertSchmidtKernel (rankOne ℂ u v) = Lp.prodMul u (star v) :=
  (eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq
    (hilbertSchmidtIntegralCLM_prodMul_star u v)).symm

/-- Almost-everywhere evaluation of the kernel of `InnerProductSpace.rankOne ℂ u v`:
$K_{|u\rangle\langle v|}(x, y) = u(x)\,\overline{v(y)}$ for $(\mu \otimes \mu)$-almost every
$(x, y)$. -/
theorem coeFn_hilbertSchmidtKernel_rankOne (u v : Lp ℂ 2 μ) :
    (hilbertSchmidtKernel (rankOne ℂ u v) : α × α → ℂ) =ᵐ[μ.prod μ]
      fun p ↦ u p.1 * star (v p.2) := by
  rw [hilbertSchmidtKernel_rankOne]
  filter_upwards [Lp.coeFn_prodMul u (star v),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star v)] with p hp hst
  dsimp only [Function.comp_apply] at hst
  rw [hp, hst, Pi.star_apply]

private theorem norm_sum_sq_of_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℕ → H} (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0)
    (s : Finset ℕ) : ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih]
    have h0 : ⟪f a, ∑ n ∈ u, f n⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun n hn ↦ horth a n (fun h ↦ ha (h ▸ hn))
    rw [h0, map_zero, mul_zero, add_zero]

private theorem summable_of_orthogonal_summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℕ → H}
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) (hsq : Summable (fun n ↦ ‖f n‖ ^ 2)) :
    Summable f := by
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ :=
    cauchySeq_finset_iff_vanishing_norm.mp hsq.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have h1 := hs t hts
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← norm_sum_sq_of_orthogonal horth t] at h1
  nlinarith [norm_nonneg (∑ i ∈ t, f i)]

private lemma rankOne_kernel_orth_and_norm_sq {ξ : ℕ → Lp ℂ 2 μ} {c : ℕ → ℝ}
    (hξ_norm : ∀ n, c n ≠ 0 → ‖ξ n‖ = 1) (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0) :
    (∀ i j, i ≠ j →
        ⟪(c i : ℂ) • Lp.prodMul (ξ i) (star (ξ i)),
          (c j : ℂ) • Lp.prodMul (ξ j) (star (ξ j))⟫_ℂ = 0) ∧
      (∀ n, ‖(c n : ℂ) • Lp.prodMul (ξ n) (star (ξ n))‖ ^ 2 = c n ^ 2) := by
  refine ⟨fun i j hij ↦ by
      rw [inner_smul_left, inner_smul_right, Lp.inner_prodMul, hξ_orth i j hij, zero_mul,
        mul_zero, mul_zero], fun n ↦ ?_⟩
  by_cases hc0 : c n = 0
  · simp [hc0]
  · rw [norm_smul, Lp.norm_prodMul, norm_star_lp, hξ_norm n hc0, Complex.norm_real,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs]

/-- **Square-summability of diagonal coefficients of a Hilbert–Schmidt operator**: if $A$ is
Hilbert–Schmidt on $L^2(\mu; \mathbb{C})$ and $A\psi = \sum_n c_n \langle \xi_n, \psi \rangle \xi_n$
for a pairwise orthogonal normalized family $(\xi_n)$, then $\sum_n c_n^2 < \infty$. -/
theorem summable_sq_of_isHilbertSchmidt_hasSum
    {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hA : A.IsHilbertSchmidt)
    {ξ : ℕ → Lp ℂ 2 μ} {c : ℕ → ℝ} (hξ_norm : ∀ n, c n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hsum : ∀ ψ, HasSum (fun n ↦ ((c n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (A ψ)) :
    Summable (fun n ↦ c n ^ 2) := by
  let K : ℕ → Lp ℂ 2 (μ.prod μ) := fun n ↦ (c n : ℂ) • Lp.prodMul (ξ n) (star (ξ n))
  obtain ⟨hK_orth, hK_norm⟩ := rankOne_kernel_orth_and_norm_sq hξ_norm hξ_orth
  have hK_inner (n : ℕ) : ⟪K n, hilbertSchmidtKernel A⟫_ℂ = ((c n ^ 2 : ℝ) : ℂ) := by
    by_cases hc0 : c n = 0
    · dsimp only [K]; simp [hc0]
    · have hAeig : A (ξ n) = (c n : ℂ) • ξ n := by
        refine (hsum (ξ n)).unique ?_
        classical
        convert hasSum_ite_eq n ((c n : ℂ) • ξ n) with m
        rcases eq_or_ne m n with rfl | hmn
        · simp [inner_self_eq_norm_sq_to_K, hξ_norm m hc0]
        · simp [hmn, hξ_orth m n hmn]
      have hKA := hilbertSchmidtIntegralCLM_hilbertSchmidtKernel hA
      have hpair : ⟪Lp.prodMul (ξ n) (star (ξ n)), hilbertSchmidtKernel A⟫_ℂ =
          ⟪ξ n, A (ξ n)⟫_ℂ := by
        conv_rhs => rw [← hKA]
        rw [MeasureTheory.inner_hilbertSchmidtIntegralCLM_right, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_prodMul (ξ n) (star (ξ n)),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star (ξ n))] with p hp hst
        dsimp only [Function.comp_apply] at hst
        rw [hp, hst, Pi.star_apply, RCLike.star_def, RCLike.inner_apply, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      dsimp only [K]
      rw [inner_smul_left, hpair, hAeig, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hξ_norm n hc0]; simp [sq]
  refine summable_of_sum_le (c := ‖hilbertSchmidtKernel A‖ ^ 2) (fun n ↦ sq_nonneg (c n)) fun t ↦ ?_
  have hsub : 0 ≤ ‖hilbertSchmidtKernel A - ∑ n ∈ t, K n‖ ^ 2 := sq_nonneg _
  have hinner_sum : ⟪hilbertSchmidtKernel A, ∑ n ∈ t, K n⟫_ℂ = ((∑ n ∈ t, c n ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← inner_conj_symm, hK_inner n, Complex.conj_ofReal]
  have hsum_eq : (∑ n ∈ t, ‖K n‖ ^ 2) = ∑ n ∈ t, c n ^ 2 := Finset.sum_congr rfl fun n _ ↦ hK_norm n
  rw [norm_sub_sq (𝕜 := ℂ), hinner_sum, RCLike.re_to_complex, Complex.ofReal_re,
    norm_sum_sq_of_orthogonal hK_orth t, hsum_eq] at hsub
  linarith

/-- **$L^2(\mu \otimes \mu)$ spectral series expansion of `hilbertSchmidtKernel`**: if $A$ is
Hilbert–Schmidt on $L^2(\mu; \mathbb{C})$ and $A\psi = \sum_n c_n \langle \xi_n, \psi \rangle \xi_n$
for a pairwise orthogonal normalized family $(\xi_n)$, then the rank-one kernels
$K_{c_n |\xi_n\rangle\langle\xi_n|}$ sum unconditionally in $L^2(\mu \otimes \mu; \mathbb{C})$ to
`hilbertSchmidtKernel A`. -/
theorem hasSum_hilbertSchmidtKernel_of_hasSum
    {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hA : A.IsHilbertSchmidt)
    {ξ : ℕ → Lp ℂ 2 μ} {c : ℕ → ℝ} (hξ_norm : ∀ n, c n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hsum : ∀ ψ, HasSum (fun n ↦ ((c n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (A ψ)) :
    HasSum (fun n ↦ hilbertSchmidtKernel ((c n : ℂ) • rankOne ℂ (ξ n) (ξ n)))
      (hilbertSchmidtKernel A) := by
  have hc_sq := summable_sq_of_isHilbertSchmidt_hasSum hA hξ_norm hξ_orth hsum
  obtain ⟨h0_orth, h0_norm⟩ := rankOne_kernel_orth_and_norm_sq hξ_norm hξ_orth
  let K : ℕ → Lp ℂ 2 (μ.prod μ) :=
    fun n ↦ hilbertSchmidtKernel ((c n : ℂ) • rankOne ℂ (ξ n) (ξ n))
  have hK_eq (n : ℕ) : K n = (c n : ℂ) • Lp.prodMul (ξ n) (star (ξ n)) := by
    dsimp only [K]; rw [hilbertSchmidtKernel_smul, hilbertSchmidtKernel_rankOne]
  have hK_orth : ∀ i j, i ≠ j → ⟪K i, K j⟫_ℂ = 0 := fun i j hij ↦ by
    rw [hK_eq i, hK_eq j]; exact h0_orth i j hij
  have hK_sum : Summable K := summable_of_orthogonal_summable_norm_sq hK_orth
    (hc_sq.congr fun n ↦ by rw [hK_eq n, h0_norm n])
  have hT_eq : MeasureTheory.hilbertSchmidtIntegralCLM (∑' n, K n) = A := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    let evalCLM : Lp ℂ 2 (μ.prod μ) →L[ℂ] Lp ℂ 2 μ :=
      (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) ψ).comp MeasureTheory.hilbertSchmidtIntegralCLM
    refine ((hK_sum.hasSum.mapL evalCLM).congr_fun fun n ↦ ?_).unique (hsum ψ)
    dsimp only [evalCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hK_eq n, map_smul, hilbertSchmidtIntegralCLM_prodMul_star, smul_apply, rankOne_apply,
      smul_smul]
  rw [← eq_hilbertSchmidtKernel_of_hilbertSchmidtIntegralCLM_eq hT_eq]
  exact hK_sum.hasSum

end HilbertSchmidtKernel

/-! ### 3. Coulomb Exchange Energy and Ball-Localized Spectral Identity -/

section ExchangeEnergy

private lemma unitRealMul_memLp {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {χ : β → ℝ} (hχ : Measurable χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (K : Lp ℂ 2 ν) : MemLp (fun p ↦ (χ p : ℂ) * K p) 2 ν := by
  refine MemLp.mono' (Lp.memLp K).norm
    (((Complex.continuous_ofReal.measurable.comp hχ).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable K))
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 p)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 p)

private def unitRealMulCLM {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (χ : β → ℝ) (hχ : Measurable χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun K ↦ (unitRealMul_memLp hχ h0 h1 K).toLp (fun p ↦ (χ p : ℂ) * K p)
      map_add' := fun K₁ K₂ ↦ Lp.ext <| by
        filter_upwards [(unitRealMul_memLp hχ h0 h1 (K₁ + K₂)).coeFn_toLp,
          Lp.coeFn_add ((unitRealMul_memLp hχ h0 h1 K₁).toLp _)
            ((unitRealMul_memLp hχ h0 h1 K₂).toLp _),
          (unitRealMul_memLp hχ h0 h1 K₁).coeFn_toLp,
          (unitRealMul_memLp hχ h0 h1 K₂).coeFn_toLp, Lp.coeFn_add K₁ K₂] with p a1 a2 a3 a4 a5
        rw [a1, a2, Pi.add_apply, a3, a4, a5, Pi.add_apply, mul_add]
      map_smul' := fun c K ↦ Lp.ext <| by
        filter_upwards [(unitRealMul_memLp hχ h0 h1 (c • K)).coeFn_toLp,
          Lp.coeFn_smul c ((unitRealMul_memLp hχ h0 h1 K).toLp _),
          (unitRealMul_memLp hχ h0 h1 K).coeFn_toLp, Lp.coeFn_smul c K] with p a1 a2 a3 a4
        rw [RingHom.id_apply, a1, a2, Pi.smul_apply, a3, a4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    1 fun K ↦ by
      rw [one_mul]
      change ‖(unitRealMul_memLp hχ h0 h1 K).toLp (fun p ↦ (χ p : ℂ) * K p)‖ ≤ ‖K‖
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(unitRealMul_memLp hχ h0 h1 K).coeFn_toLp] with p hp
      rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 p)]
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 p)

private theorem coeFn_unitRealMulCLM {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (χ : β → ℝ) (hχ : Measurable χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (K : Lp ℂ 2 ν) :
    (unitRealMulCLM χ hχ h0 h1 K : β → ℂ) =ᵐ[ν] fun p ↦ (χ p : ℂ) * K p :=
  (unitRealMul_memLp hχ h0 h1 K).coeFn_toLp

/-- Extended-real Coulomb exchange integral
$\frac{1}{2} \iint \|K_A(x, y)\|^2 \|x_{\mathrm{sp}} - y_{\mathrm{sp}}\|^{-1}$
of an operator $A$ on $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$. -/
def exchangeEnergyENorm {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) *
    ∫⁻ p, ENNReal.ofReal (‖hilbertSchmidtKernel A p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖
      ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)

/-- Definitional unfolding of `LiebThirring.exchangeEnergyENorm`. -/
theorem exchangeEnergyENorm_def {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    exchangeEnergyENorm A =
      (1 / 2 : ℝ≥0∞) *
        ∫⁻ p, ENNReal.ofReal (‖hilbertSchmidtKernel A p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  unfold exchangeEnergyENorm; rfl

/-- Real-valued Coulomb exchange energy `(exchangeEnergyENorm A).toReal`. -/
def exchangeEnergy {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  (exchangeEnergyENorm A).toReal

/-- Definitional unfolding of `LiebThirring.exchangeEnergy`. -/
theorem exchangeEnergy_def {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    exchangeEnergy A = (exchangeEnergyENorm A).toReal := by
  unfold exchangeEnergy; rfl

@[simp, grind =]
theorem exchangeEnergyENorm_zero {q : ℕ} :
    exchangeEnergyENorm
      (0 : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) = 0 := by
  let ν := (spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
    (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)
  rw [exchangeEnergyENorm_def, hilbertSchmidtKernel_zero]
  have hae : (fun p ↦ ENNReal.ofReal (‖(0 : Lp ℂ 2 ν) p‖ ^ 2) /
      ENNReal.ofReal ‖p.1.1 - p.2.1‖) =ᵐ[ν] 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with p hp
    rw [hp, Pi.zero_apply]; simp
  rw [lintegral_congr_ae hae]; simp

@[simp, grind =]
theorem exchangeEnergy_zero {q : ℕ} :
    exchangeEnergy
      (0 : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) = 0 := by
  rw [exchangeEnergy_def, exchangeEnergyENorm_zero, ENNReal.toReal_zero]

/-- Nonnegativity of the real-valued Coulomb exchange energy. -/
theorem exchangeEnergy_nonneg {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    0 ≤ exchangeEnergy A := by
  rw [exchangeEnergy_def]; exact ENNReal.toReal_nonneg

/-- **Fefferman–de la Llave Tonelli representation of `exchangeEnergyENorm`**: for every operator
$A$ on $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$, the Coulomb exchange integral
rewrites without diagonal truncation as a positive superposition over radii $r > 0$ and centers
$z \in \mathbb{R}^3$ of ball-localized kernel norms. -/
theorem exchangeEnergyENorm_eq_ballIndicator_lintegral {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    exchangeEnergyENorm A =
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ∫⁻ p,
              ENNReal.ofReal
                (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel A p‖ ^ 2 *
                  ballIndicator r z p.2.1)
              ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
                (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Γq := SpinSpace R3 q
  let ν := (spinMeasure R3 q).prod (spinMeasure R3 q)
  let K := hilbertSchmidtKernel A
  have hK_aem : AEMeasurable (fun p ↦ ‖K p‖ ^ 2) ν :=
    ((Lp.aestronglyMeasurable K).norm.pow 2).aemeasurable
  let w : Γq × Γq → ℝ := fun p ↦ max 0 (hK_aem.mk (fun p ↦ ‖K p‖ ^ 2) p)
  have hw_meas : Measurable w := measurable_const.max hK_aem.measurable_mk
  have hw_nn : ∀ p, 0 ≤ w p := fun _ ↦ le_max_left _ _
  have hw_ae : (fun p ↦ ‖K p‖ ^ 2) =ᵐ[ν] w := by
    filter_upwards [hK_aem.ae_eq_mk] with p hp
    dsimp only [w]; rw [← hp, max_eq_right (sq_nonneg _)]
  have hpt (p : Γq × Γq) :
      ENNReal.ofReal (w p) / ENNReal.ofReal ‖p.1.1 - p.2.1‖ =
        (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
            ∫⁻ z : R3,
              ENNReal.ofReal (ballIndicator r z p.1.1 * w p * ballIndicator r z p.2.1) := by
    have hen : ENNReal.ofReal ‖p.1.1 - p.2.1‖ = ‖p.1.1 - p.2.1‖ₑ := by
      rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    rw [div_eq_mul_inv, hen, ← feffermanDeLaLlave_ennreal p.1.1 p.2.1, mul_left_comm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; refine lintegral_congr fun r ↦ ?_
    rw [mul_left_comm (ENNReal.ofReal (w p)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (hw_nn p)]; congr 1; ring
  have hm_rzp : Measurable (fun q0 : ℝ × R3 × (Γq × Γq) ↦
      ENNReal.ofReal
        (ballIndicator q0.1 q0.2.1 q0.2.2.1.1 * w q0.2.2 *
          ballIndicator q0.1 q0.2.1 q0.2.2.2.1)) := by
    have hb1 : Measurable (fun q0 : ℝ × R3 × (Γq × Γq) ↦ ballIndicator q0.1 q0.2.1 q0.2.2.1.1) :=
      measurable_ballIndicator_uncurry.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst.fst))
    have hb2 : Measurable (fun q0 : ℝ × R3 × (Γq × Γq) ↦ ballIndicator q0.1 q0.2.1 q0.2.2.2.1) :=
      measurable_ballIndicator_uncurry.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd.fst))
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hb1.mul (hw_meas.comp measurable_snd.snd)).mul hb2)
  have hm_rp : Measurable (fun rp : (Γq × Γq) × ℝ ↦
      ENNReal.ofReal (1 / rp.2 ^ 5) *
        ∫⁻ z : R3, ENNReal.ofReal
          (ballIndicator rp.2 z rp.1.1.1 * w rp.1 * ballIndicator rp.2 z rp.1.2.1)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.div (measurable_snd.pow_const 5))).mul
      (Measurable.lintegral_prod_right'
        (hm_rzp.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))))
  rw [exchangeEnergyENorm_def]
  have hcongr1 : (∫⁻ p, ENNReal.ofReal (‖K p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) =
      ∫⁻ p, ENNReal.ofReal (w p) / ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν :=
    lintegral_congr_ae (hw_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  rw [hcongr1]; simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'),
    lintegral_lintegral_swap hm_rp.aemeasurable, ← mul_assoc]
  have hconst :
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal Real.pi)⁻¹ = ENNReal.ofReal (1 / (2 * Real.pi)) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ENNReal.mul_inv (by simp) (by simp)]
  rw [hconst]; congr 1; refine lintegral_congr fun r ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
  have hm_pz : Measurable (fun pz : (Γq × Γq) × R3 ↦
      ENNReal.ofReal (ballIndicator r pz.2 pz.1.1.1 * w pz.1 * ballIndicator r pz.2 pz.1.2.1)) :=
    hm_rzp.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hm_pz.aemeasurable]
  exact lintegral_congr fun z ↦ lintegral_congr_ae
    (hw_ae.mono fun p hp ↦ by dsimp only [K] at hp ⊢; rw [← hp])

/-- **Ball-localized spectral sum identity**: for any Hilbert–Schmidt operator $A$ on
$L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$ with diagonal spectral expansion
$A\psi = \sum_n c_n \langle \xi_n, \psi \rangle \xi_n$ ($c_n \ge 0$), every ball-localized kernel
integral expands as a nonnegative double series of squared overlap moduli. -/
theorem lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum {q : ℕ}
    {A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hA : A.IsHilbertSchmidt)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} {c : ℕ → ℝ}
    (hc_nn : ∀ n, 0 ≤ c n) (hξ_norm : ∀ n, c n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hsum : ∀ ψ, HasSum (fun n ↦ ((c n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (A ψ))
    (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel A p‖ ^ 2 * ballIndicator r z p.2.1)
        ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
          (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) =
      ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (c m * c n *
        ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x))
          ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q‖ ^ 2) := by
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let ν := μq.prod μq
  let χ : SpinSpace (EuclideanSpace ℝ (Fin 3)) q × SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℝ :=
    fun p ↦ ballIndicator r z p.1.1 * ballIndicator r z p.2.1
  have hχ_meas : Measurable χ :=
    ((measurable_ballIndicator r z).comp measurable_fst.fst).mul
      ((measurable_ballIndicator r z).comp measurable_snd.fst)
  have hχ0 (p) : 0 ≤ χ p :=
    mul_nonneg (ballIndicator_nonneg r z p.1.1) (ballIndicator_nonneg r z p.2.1)
  have hχ1 (p) : χ p ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (ballIndicator_le_one r z p.1.1)
      (ballIndicator_le_one r z p.2.1) (ballIndicator_nonneg r z p.2.1) zero_le_one
  let M := unitRealMulCLM (ν := ν) χ hχ_meas hχ0 hχ1
  let B := spinSpatialMulCLM (E := EuclideanSpace ℝ (Fin 3)) (q := q) (ballIndicator r z)
    (measurable_ballIndicator r z) 1 fun x ↦ by
      rw [abs_of_nonneg (ballIndicator_nonneg r z x)]; exact ballIndicator_le_one r z x
  let S := M (hilbertSchmidtKernel A)
  have hS_lint : (∫⁻ p, ENNReal.ofReal
      (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel A p‖ ^ 2 * ballIndicator r z p.2.1) ∂ν) =
      ENNReal.ofReal (‖S‖ ^ 2) := by
    have hnorm_S : ‖S‖ ^ 2 = ∫ p, ‖S p‖ ^ 2 ∂ν := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) S, L2.inner_def, ← integral_re (L2.integrable_inner S S)]
      exact integral_congr_ae (.of_forall fun p ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (S p))
    rw [hnorm_S, ofReal_integral_eq_lintegral_ofReal (Lp.memLp S).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_unitRealMulCLM χ hχ_meas hχ0 hχ1 (hilbertSchmidtKernel A)] with p hp
    congr 1; rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 p)]
    dsimp only [χ]; rw [mul_pow, mul_pow, ballIndicator_sq, ballIndicator_sq]; ring
  let Km : ℕ → Lp ℂ 2 ν := fun m ↦ hilbertSchmidtKernel ((c m : ℂ) • rankOne ℂ (ξ m) (ξ m))
  have hMK_eq (m : ℕ) : M (Km m) = (c m : ℂ) • Lp.prodMul (B (ξ m)) (star (B (ξ m))) := by
    have hKm : Km m = (c m : ℂ) • Lp.prodMul (ξ m) (star (ξ m)) := by
      dsimp only [Km]; rw [hilbertSchmidtKernel_smul, hilbertSchmidtKernel_rankOne]
    rw [hKm, map_smul]; congr 1; refine Lp.ext ?_
    filter_upwards [coeFn_unitRealMulCLM χ hχ_meas hχ0 hχ1 (Lp.prodMul (ξ m) (star (ξ m))),
      Lp.coeFn_prodMul (ξ m) (star (ξ m)), Lp.coeFn_prodMul (B (ξ m)) (star (B (ξ m))),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_spinSpatialMulCLM _ _ _ _ (ξ m)),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star (ξ m)),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star (B (ξ m))),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_spinSpatialMulCLM _ _ _ _ (ξ m))]
      with p h1 h2 h3 h4 h5 h6 h7
    dsimp only [Function.comp_apply, χ] at h1 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, h6, Pi.star_apply, Pi.star_apply, h7, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  have hB_inner (m n : ℕ) : ‖⟪B (ξ m), B (ξ n)⟫_ℂ‖ ^ 2 =
      ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2 := by
    have hconj : starRingEnd ℂ ⟪B (ξ m), B (ξ n)⟫_ℂ =
        ∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq := by
      rw [L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
      filter_upwards [coeFn_spinSpatialMulCLM _ _ _ _ (ξ m),
        coeFn_spinSpatialMulCLM _ _ _ _ (ξ n)] with x hxm hxn
      rw [hxm, hxn, RCLike.inner_apply, map_mul, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal, RCLike.star_def]
      have hsq : ((ballIndicator r z x.1 : ℂ) * (ballIndicator r z x.1 : ℂ)) =
          (ballIndicator r z x.1 : ℂ) := by
        norm_cast; linear_combination ballIndicator_sq r z x.1
      calc (ballIndicator r z x.1 : ℂ) * starRingEnd ℂ (ξ n x) *
            ((ballIndicator r z x.1 : ℂ) * ξ m x)
          = ((ballIndicator r z x.1 : ℂ) * (ballIndicator r z x.1 : ℂ)) *
              (ξ m x * starRingEnd ℂ (ξ n x)) := by ring
        _ = (ballIndicator r z x.1 : ℂ) * (ξ m x * starRingEnd ℂ (ξ n x)) := by rw [hsq]
    rw [← hconj, RCLike.norm_conj]
  have hMK_inner (m n : ℕ) : (⟪M (Km m), M (Km n)⟫_ℂ).re =
      c m * c n * ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2 := by
    rw [hMK_eq m, hMK_eq n, inner_smul_left, inner_smul_right, Lp.inner_prodMul,
      inner_star_star_lp, ← inner_conj_symm (B (ξ n)) (B (ξ m)),
      mul_comm ⟪B (ξ m), B (ξ n)⟫_ℂ _, Complex.conj_mul',
      ← Complex.ofReal_pow, hB_inner m n, Complex.conj_ofReal]
    norm_cast; ring
  have hhasSum_M : HasSum (fun m ↦ M (Km m)) S :=
    (hasSum_hilbertSchmidtKernel_of_hasSum hA hξ_norm hξ_orth hsum).mapL M
  have hrow (m : ℕ) : HasSum (fun n ↦ c m * c n *
      ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2)
      (⟪M (Km m), S⟫_ℂ).re := by
    refine ((hhasSum_M.mapL (innerSL ℂ (M (Km m)))).mapL Complex.reCLM).congr_fun fun n ↦ ?_
    simpa only [Complex.reCLM_apply, innerSL_apply_apply] using (hMK_inner m n).symm
  have hcol : HasSum (fun m ↦ (⟪M (Km m), S⟫_ℂ).re) (‖S‖ ^ 2) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) S]
    refine ((hhasSum_M.mapL (innerSL ℂ S)).mapL Complex.reCLM).congr_fun fun m ↦ ?_
    simp only [Complex.reCLM_apply, innerSL_apply_apply]
    rw [← inner_conj_symm (M (Km m)) S, Complex.conj_re]
  have hterm_nn (m n : ℕ) :
      0 ≤ c m * c n * ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hc_nn m) (hc_nn n)) (sq_nonneg _)
  have hrow_nn (m : ℕ) : 0 ≤ (⟪M (Km m), S⟫_ℂ).re :=
    (hrow m).tsum_eq ▸ tsum_nonneg (hterm_nn m)
  rw [hS_lint, ← hcol.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hrow_nn hcol.summable]
  refine tsum_congr fun m ↦ ?_
  rw [← (hrow m).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hterm_nn m) (hrow m).summable]

/-- For any spinor $\psi \in L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$, the Coulomb
exchange energy of the rank-one operator $|\psi\rangle\langle\psi|$ equals the self-interaction
integral
$\frac{1}{2} \iint \|\psi(x)\|^2 \|\psi(y)\|^2 \|x_{\mathrm{sp}} - y_{\mathrm{sp}}\|^{-1}$. -/
theorem exchangeEnergyENorm_rankOne_self {q : ℕ}
    (ψ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    exchangeEnergyENorm (rankOne ℂ ψ ψ) =
      (1 / 2 : ℝ≥0∞) *
        ∫⁻ p, ENNReal.ofReal (‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  rw [exchangeEnergyENorm_def]; congr 1; refine lintegral_congr_ae ?_
  filter_upwards [coeFn_hilbertSchmidtKernel_rankOne ψ ψ] with p hp
  rw [hp, norm_mul, norm_star, mul_pow]

end ExchangeEnergy

end LiebThirring

end
