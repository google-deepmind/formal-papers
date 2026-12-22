module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum
public import PaperLib.Analysis.PDE.BoxSteklov
public import PaperLib.Analysis.PDE.DirichletSpectrum

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-!
# Smooth Dirichlet Laplacian Eigenbasis, $C_c^\infty$ Bounds, and Trace-Class Summability

For any nonempty smooth bounded domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$), this module
constructs a complete orthonormal Hilbert basis of $L^2(\Omega)$ consisting of Dirichlet Laplacian
eigenfunctions lying in $H^1_0(\Omega) \cap C_c^\infty(\mathbb{R}^n)$, with nondecreasing
positive eigenvalues diverging to $+\infty$, classical PDE and boundary vanishing on
$\overline{\Omega}$ and $\partial\Omega$, uniform polynomial $C^j(\mathbb{R}^n)$ bounds, and
trace-class inverse-power summability.

## Main declarations

* `PDE.DirichletEigenbasis`: complete Dirichlet spectral resolution on a nonempty smooth
  bounded domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$).
* `PDE.exists_dirichletEigenbasis` and
  `PDE.exists_dirichletEigenbasis_of_isSmoothConnectedDomain`: existence of
  `DirichletEigenbasis` on smooth bounded nonempty (and smooth connected) domains.
* `PDE.DirichletEigenbasis.eigfunWkp`,
  `PDE.DirichletEigenbasis.laplacianL_eigfunWkp`: arbitrary-order
  $W^{m,2}(\Omega)$ Sobolev lifts of every eigenfunction solving $-\Delta_w \varphi_k = \lambda_k
  \varphi_k$.
* `PDE.DirichletEigenbasis.hasSum_mul_inner_mul_inner_gradient`,
  `PDE.DirichletEigenbasis.tsum_mul_inner_sq_eq_norm_gradient_sq`: $H^1_0(\Omega)$
  Parseval gradient identities and induced orthonormal Hilbert basis of $W^{1,2}_0(\Omega)$.
* `PDE.DirichletEigenbasis.summable_eigval_inv_pow`,
  `PDE.DirichletEigenbasis.summable_poly_exp`,
  `PDE.DirichletEigenbasis.summable_eigval_pow_exp`: trace-class inverse-power and
  polynomial-exponential spectral summability.
* `PDE.DirichletEigenbasis.boxSteklovConst_le_eigval_zero`,
  `PDE.DirichletEigenbasis.norm_modalParabolicSemigroup_apply_le`: comparison with the
  coordinate-box Steklov constant and sharp $e^{-t\lambda_0}$ semigroup decay.
* Positive and negative unit-ball / smooth-domain witnesses:
  `PDE.exists_dirichletEigenbasis_unitBall`,
  `PDE.exists_dirichletEigenbasis_twoDisjointBalls_fin2`,
  `PDE.isEmpty_hilbertBasis_nat_empty`,
  `PDE.not_isDirichletEigenvalue_laplacian_zero`,
  `PDE.not_isDirichletEigenvalue_laplacian_unitBall_of_lt`,
  `PDE.not_exists_nonzero_const_vanishing_frontier`.

## References

* N. A. Larkin, *Global Regular Solutions for the Multi-dimensional Kuramoto-Sivashinsky
  Equation posed on Smooth Domains*, arXiv:2203.14739 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real ZeroAtInfty

namespace PDE

/-! ### Section 1: Bundled Smooth Dirichlet Eigenbasis Structure -/

/-- Complete orthonormal spectral resolution of the Dirichlet Laplacian `-Δ` on a nonempty smooth
bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), bundling an `ℕ`-indexed orthonormal Hilbert basis of
`L²(Ω)`, `H¹₀(Ω)` Sobolev lifts, smooth compactly supported global `C^∞(ℝⁿ)` representatives,
monotone positive eigenvalues `0 < λ₀ ≤ λ₁ ≤ ⋯ → ∞` with optimal Poincaré constant `λ₀`,
classical PDE and boundary conditions, polynomial `C^j(ℝⁿ)` bounds, and trace-class
summability. -/
structure DirichletEigenbasis {n : ℕ} (hn : 2 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) where
  /-- Orthonormal Hilbert basis of `L²(Ω)` consisting of Dirichlet eigenfunctions. -/
  basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  /-- Nondecreasing sequence of positive Dirichlet eigenvalues `0 < λ₀ ≤ λ₁ ≤ ⋯`. -/
  eigval : ℕ → ℝ
  /-- `W^{1,2}_0(Ω)` lifts of the eigenfunctions. -/
  eigfunW1 : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2
  /-- Smooth compactly supported global `C^∞(ℝⁿ)` representatives `φ_k`. -/
  eigfun : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Strict positivity of the principal Dirichlet eigenvalue `λ₀ > 0`. -/
  eigval_zero_pos : 0 < eigval 0
  /-- Monotonicity `j ≤ k → λ_j ≤ λ_k`. -/
  eigval_mono : Monotone eigval
  /-- Divergence `λ_k → ∞` as `k → ∞`. -/
  eigval_tendsto : Tendsto eigval atTop atTop
  /-- Optimal Poincaré constant characterization of `λ₀` on `H¹₀(Ω)`. -/
  eigval_zero_isGreatest :
    IsGreatest {C : ℝ | ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
        C * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 ≤
          energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Ω 2) (v : W1p volume Ω 2)}
      (eigval 0)
  /-- Exhaustiveness of `(λ_k)` for the Dirichlet spectrum of `-Δ` on `Ω`. -/
  eigval_exhaustive :
    ∀ kappa : ℝ, IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 kappa ↔ ∃ k, eigval k = kappa
  /-- Compatibility between `W1p.value (eigfunW1 k)` and `basis k`. -/
  basis_val : ∀ k, W1p.value (eigfunW1 k : W1p volume Ω 2) = basis k
  /-- Global `C^∞(ℝⁿ)` smoothness of each eigenfunction representative `φ_k`. -/
  eigfun_contDiff : ∀ k, ContDiff ℝ ∞ (eigfun k)
  /-- Global compact support in `ℝⁿ` of each eigenfunction representative `φ_k`. -/
  eigfun_compactSupport : ∀ k, HasCompactSupport (eigfun k)
  /-- Almost-everywhere agreement on `Ω` of `basis k` and `φ_k`. -/
  eigfun_ae : ∀ k, (basis k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
    (Ω : Set (EuclideanSpace ℝ (Fin n)))] eigfun k
  /-- Weak Dirichlet eigenfunction equation on `H¹₀(Ω)`. -/
  eigfun_weak : ∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2),
    ∫ x in (Ω : Set _), ⟪W1p.gradient (eigfunW1 k : W1p volume Ω 2) x,
        W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
      eigval k * ∫ x in (Ω : Set _), basis k x * W1p.value (v : W1p volume Ω 2) x
  /-- Classical eigenvalue equation `-Δ φ_k = λ_k φ_k` on `closure Ω`. -/
  eigfun_laplacian : ∀ k, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
    Laplacian.laplacian (eigfun k) x = -(eigval k) * eigfun k x
  /-- Classical homogeneous Dirichlet boundary condition `φ_k = 0` on `frontier Ω`. -/
  eigfun_dirichlet : ∀ k, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
    eigfun k x = 0
  /-- Constant `C_j ≥ 0` in the polynomial `C^j(ℝⁿ)` eigenfunction bound. -/
  polyBoundC : ℕ → ℝ
  /-- Polynomial exponent `d_j` in the `C^j(ℝⁿ)` eigenfunction bound. -/
  polyBoundDeg : ℕ → ℕ
  polyBoundC_nonneg : ∀ j, 0 ≤ polyBoundC j
  eigfun_iteratedFDeriv_le : ∀ (j k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
    ‖iteratedFDeriv ℝ j (eigfun k) x‖ ≤ polyBoundC j * (1 + eigval k) ^ (polyBoundDeg j)
  /-- Trace-class summability exponent `N` with `∑_k (1 + λ_k)^{-N} < ∞`. -/
  traceOrder : ℕ
  summable_inv_pow : Summable (fun k : ℕ ↦ (1 + eigval k)⁻¹ ^ traceOrder)

/-! ### Section 2: Construction via Dirichlet Elliptic Bootstrap and Sobolev Embedding -/

section Construction

private theorem eq_zero_lp_of_forall_value_inner_eq_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hg : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      ⟪g, W1p.value (v : W1p volume Ω 2)⟫_ℝ = 0) :
    g = 0 := by
  have hker : ∀ y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪g, y⟫_ℝ = 0 := by
    have hclosed : IsClosed
        {y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) | ⟪g, y⟫_ℝ = 0} :=
      isClosed_eq (innerSL ℝ g).continuous continuous_const
    intro y
    have hmem : y ∈ closure (Set.range (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))) := by
      rw [(W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).closure_eq]
      exact Set.mem_univ y
    refine (closure_minimal ?_ hclosed) hmem
    rintro _ ⟨v, rfl⟩
    rw [Set.mem_ofPred_eq, W1p0.valueL_apply]
    exact hg v
  exact inner_self_eq_zero.mp (hker g)

private theorem eq_zero_w1p0_of_laplacian_energy_zero {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2}
    (hw : energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2) = 0) :
    w = 0 := by
  let _ : NormedAddCommGroup (W1p0 volume Ω 2) := W1p0.instNormedAddCommGroup
  let _ : InnerProductSpace ℝ (W1p0 volume Ω 2) := W1p0.instInnerProductSpace
  refine (exists_isCoercive_laplacian_of_isBounded hΩ).elim fun hcoeff hcoercive ↦ ?_
  obtain ⟨γ, hγ, hlow⟩ := hcoercive
  have hle : γ * ‖w‖ * ‖w‖ ≤ 0 := by
    have h1 := hlow w
    rw [energyFormH1L0_apply, hw] at h1
    exact h1
  have hnorm0 : ‖w‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    exact (mul_pos (mul_pos hγ hp) hp).not_ge hle
  exact norm_eq_zero.mp hnorm0

/-- Classical PDE `-Δg = λg` on `closure Ω` and Dirichlet boundary vanishing `g = 0` on
`frontier Ω` deduced from the weak `H¹₀(Ω)` eigenfunction equation and `C^∞` regularity. -/
private theorem classical_dirichlet_eigenfun_of_weak {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑Ω] g)
    {lam : ℝ}
    (hweak : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Laplacian.laplacian g x = -lam * g x) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g x = 0) := by
  have hΔ_cont : Continuous (Laplacian.laplacian g) :=
    (hg_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_laplacian
  have hΔ_mem : MemLp (Laplacian.laplacian g) 2 (volume.restrict (Ω : Set _)) :=
    hΔ_cont.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hg_mem : MemLp g 2 (volume.restrict (Ω : Set _)) :=
    hg_cd.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  let f_err : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    -(hΔ_mem.toLp (Laplacian.laplacian g)) - lam • hg_mem.toLp g
  have hf_err_ae : (f_err : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ -Laplacian.laplacian g x - lam * g x := by
    filter_upwards [Lp.coeFn_sub (-(hΔ_mem.toLp (Laplacian.laplacian g))) (lam • hg_mem.toLp g),
      Lp.coeFn_neg (hΔ_mem.toLp (Laplacian.laplacian g)),
      Lp.coeFn_smul lam (hg_mem.toLp g),
      hΔ_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hsub hneg hsmul hΔx hgx
    rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul, hΔx, hgx]
  have hf_err0 : f_err = 0 := by
    refine eq_zero_lp_of_forall_value_inner_eq_zero fun v ↦ ?_
    rw [L2.inner_def]
    have hlhs : ∫ x in (Ω : Set _), ⟪f_err x, W1p.value (v : W1p volume Ω 2) x⟫_ℝ =
        ∫ x in (Ω : Set _), -Laplacian.laplacian g x * W1p.value (v : W1p volume Ω 2) x -
          lam * (g x * W1p.value (v : W1p volume Ω 2) x) := by
      refine integral_congr_ae (hf_err_ae.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, hx]
      ring
    have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      ((hg_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn) hug hΔ_mem v
    have hweak_int : energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ∫ x in (Ω : Set _), g x * W1p.value (v : W1p volume Ω 2) x := by
      rw [hweak v, L2.inner_def]
      congr 1
      refine integral_congr_ae (hug.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have hi1 : IntegrableOn
        (fun x ↦ -Laplacian.laplacian g x * W1p.value (v : W1p volume Ω 2) x) (Ω : Set _) :=
      L2.integrable_inner (-(hΔ_mem.toLp (Laplacian.laplacian g)))
        (W1p.value (v : W1p volume Ω 2)) |>.congr (by
          filter_upwards [Lp.coeFn_neg (hΔ_mem.toLp (Laplacian.laplacian g)),
            hΔ_mem.coeFn_toLp] with x hn1 hn2
          simp only [RCLike.inner_apply, conj_trivial, hn1, Pi.neg_apply, hn2]
          ring)
    have hi2 : IntegrableOn
        (fun x ↦ lam * (g x * W1p.value (v : W1p volume Ω 2) x)) (Ω : Set _) :=
      L2.integrable_inner (lam • hg_mem.toLp g) (W1p.value (v : W1p volume Ω 2)) |>.congr (by
        filter_upwards [Lp.coeFn_smul lam (hg_mem.toLp g), hg_mem.coeFn_toLp] with x hs1 hs2
        simp only [RCLike.inner_apply, conj_trivial, hs1, Pi.smul_apply, smul_eq_mul, hs2]
        ring)
    rw [hlhs, integral_sub hi1 hi2, ← hgreen, hweak_int, integral_const_mul, sub_self]
  have hzero_ae :
      (fun x ↦ Laplacian.laplacian g x - (-lam * g x)) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    have h0 : (f_err : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [hf_err0]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hf_err_ae, h0] with x hx1 hx2
    have : -Laplacian.laplacian g x - lam * g x = 0 := hx1.symm.trans hx2
    linarith
  have hΩ_eq : EqOn (Laplacian.laplacian g) (fun x ↦ -lam * g x) (Ω : Set _) :=
    Measure.eqOn_open_of_ae_eq (hzero_ae.mono fun x hx ↦ sub_eq_zero.mp hx) Ω.isOpen
      hΔ_cont.continuousOn (continuous_const.mul hg_cd.continuous).continuousOn
  have hcl : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Laplacian.laplacian g x = -lam * g x :=
    closure_minimal hΩ_eq (isClosed_eq hΔ_cont (continuous_const.mul hg_cd.continuous))
  refine ⟨hcl, fun x₀ hx₀ ↦ ?_⟩
  have htr0 : smoothDomainTrace hn hΩ (u : W1p volume Ω 2) = 0 :=
    (mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ _).mp u.property
  have htr_g : (smoothDomainTrace hn hΩ (u : W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[surfaceMeasure (Ω : Set _)] g :=
    smoothDomainTrace_ae_eq_of_continuousOn hn hΩ hg_cd.continuous.continuousOn hug
  have hg_ae0 : g =ᵐ[surfaceMeasure (Ω : Set _)] 0 := by
    filter_upwards [htr_g,
      (by rw [htr0]; exact Lp.coeFn_zero ℝ 2 _ :
        (smoothDomainTrace hn hΩ (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          surfaceMeasure (Ω : Set _)] 0)] with x h1 h2
    exact h1.symm.trans h2
  by_contra hne
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} :=
    isClosed_eq hg_cd.continuous continuous_const |>.isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x₀ hne
  have hpos : 0 < surfaceMeasure (Ω : Set _) (Metric.ball x₀ r) :=
    surfaceMeasure_ball_pos hn hΩ hx₀ hr
  have hnull : surfaceMeasure (Ω : Set _) {x | g x ≠ 0} = 0 := ae_iff.mp hg_ae0
  have hzero : surfaceMeasure (Ω : Set _) (Metric.ball x₀ r) = 0 :=
    measure_mono_null hsub hnull
  exact hpos.ne' hzero

/-- Pointwise Bessel trace-class bound: if `S : L²(Ω) →L[ℝ] C₀(ℝⁿ)` satisfies
`S (b k) = w_k * φ_k` on `Ω` for continuous `φ_k =ᵐ b_k`, then `∑_k w_k^2 ≤ |Ω| * ‖S‖^2`. -/
private theorem summable_sq_of_compact_eval {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (w : ℕ → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_cont : ∀ k, Continuous (φ k))
    (hφ_ae : ∀ k, (b k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] φ k)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      C₀(EuclideanSpace ℝ (Fin n), ℝ))
    (hS : ∀ k, ∀ x ∈ (Ω : Set _), S (b k) x = w k * φ k x) :
    Summable (fun k : ℕ ↦ w k ^ 2) := by
  have hpt_bessel : ∀ (F : Finset ℕ), ∀ x ∈ (Ω : Set _),
      ∑ k ∈ F, (w k * φ k x) ^ 2 ≤ ‖S‖ ^ 2 := by
    intro F x hxΩ
    let evPt : C₀(EuclideanSpace ℝ (Fin n), ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun f ↦ by
          rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact f.toBCF.norm_coe_le_norm x
    let ev_x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] ℝ :=
      evPt.comp S
    let Kx : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (InnerProductSpace.toDual ℝ _).symm ev_x
    have hKx_norm : ‖Kx‖ ≤ ‖S‖ := by
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun h ↦ ?_
      change |S h x| ≤ ‖S‖ * ‖h‖
      rw [← Real.norm_eq_abs]
      calc ‖S h x‖ ≤ ‖S h‖ := by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact (S h).toBCF.norm_coe_le_norm x
        _ ≤ ‖S‖ * ‖h‖ := S.le_opNorm h
    have hKx_inner : ∀ k : ℕ, ⟪Kx, b k⟫_ℝ = w k * φ k x := fun k ↦ by
      have h1 : ⟪Kx, b k⟫_ℝ = ev_x (b k) := InnerProductSpace.toDual_symm_apply
      rw [h1]
      exact hS k x hxΩ
    have hsum := b.hasSum_inner_mul_inner Kx Kx
    have hle : ∑ k ∈ F, ⟪Kx, b k⟫_ℝ * ⟪b k, Kx⟫_ℝ ≤ ⟪Kx, Kx⟫_ℝ :=
      sum_le_hasSum F (fun k _ ↦ by
        rw [real_inner_comm Kx (b k)]; exact mul_self_nonneg _) hsum
    have hlhs : ∑ k ∈ F, (w k * φ k x) ^ 2 = ∑ k ∈ F, ⟪Kx, b k⟫_ℝ * ⟪b k, Kx⟫_ℝ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_comm Kx (b k), hKx_inner k, sq]
    rw [hlhs]
    refine hle.trans ?_
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hKx_norm 2
  refine summable_of_sum_le (fun k ↦ sq_nonneg (w k))
    (c := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖S‖ ^ 2) fun F ↦ ?_
  have hphi_int : ∀ k : ℕ, ∫ x in (Ω : Set _), (φ k x) ^ 2 = 1 := fun k ↦ by
    have hbk_norm : ‖b k‖ = 1 := b.orthonormal.1 k
    have hsq : ∫ x in (Ω : Set _), (b k x) ^ 2 = 1 := by
      have h : ⟪b k, b k⟫_ℝ = ∫ x in (Ω : Set _), ⟪b k x, b k x⟫_ℝ := L2.inner_def (b k) (b k)
      rw [real_inner_self_eq_norm_sq, hbk_norm, one_pow] at h
      rw [h]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    rw [← hsq]
    exact integral_congr_ae ((hφ_ae k).mono fun x hx ↦ by dsimp only; rw [← hx])
  have hint_term : ∀ k : ℕ, IntegrableOn (fun x ↦ (w k * φ k x) ^ 2) (Ω : Set _) := fun k ↦
    (((continuous_const.mul (hφ_cont k)).pow 2).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hlhs : ∑ k ∈ F, w k ^ 2 = ∫ x in (Ω : Set _), ∑ k ∈ F, (w k * φ k x) ^ 2 := by
    rw [integral_finsetSum F fun k _ ↦ hint_term k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun x ↦ (w k * φ k x) ^ 2) = fun x ↦ w k ^ 2 * (φ k x) ^ 2 := funext fun x ↦ by
      ring
    rw [hmul, integral_const_mul, hphi_int k, mul_one]
  rw [hlhs]
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ ‖S‖ ^ 2) (Ω : Set _) :=
    integrableOn_const hΩ.isBounded.measure_lt_top.ne
  calc ∫ x in (Ω : Set _), ∑ k ∈ F, (w k * φ k x) ^ 2
      ≤ ∫ _ in (Ω : Set _), ‖S‖ ^ 2 :=
        setIntegral_mono_on (integrable_finsetSum F fun k _ ↦ hint_term k) hconst_int
          Ω.isOpen.measurableSet fun x hx ↦ hpt_bessel F x hx
    _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖S‖ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]

private def eigenLiftEven {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2))
    (b₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (lam₀ : ℝ) : (q : ℕ) → Wkp volume Ω 2 (2 * q)
  | 0 => b₀
  | q + 1 => R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)

private def prodLiftNorm {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2)) : ℕ → ℝ
  | 0 => 1
  | q + 1 => ‖R (2 * q)‖ * prodLiftNorm R q

private def iterPoissonLift {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2)) :
    (q : ℕ) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        Wkp volume Ω 2 (2 * q)
  | 0 => ContinuousLinearMap.id ℝ _
  | q + 1 => (R (2 * q)).comp (iterPoissonLift R q)

private lemma eq_w1p0_of_eq_energyFormH1_laplacian {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {w₁ u₀ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2}
    (hw : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (w₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2)) :
    w₁ = u₀ := by
  refine (exists_isCoercive_laplacian_of_isBounded hΩ).elim fun hcoeff _ ↦ ?_
  refine sub_eq_zero.mp (eq_zero_w1p0_of_laplacian_energy_zero hΩ ?_)
  let z : W1p0 volume Ω 2 := w₁ - u₀
  have hz : (z : W1p volume Ω 2) = (w₁ : W1p volume Ω 2) - (u₀ : W1p volume Ω 2) := rfl
  have hz_eq := hw z
  rw [hz, energyFormH1_sub_left hcoeff]
  change energyFormH1 (fun _ ↦ 1) 0 0 (w₁ : W1p volume Ω 2) (z : W1p volume Ω 2) -
    energyFormH1 (fun _ ↦ 1) 0 0 (u₀ : W1p volume Ω 2) (z : W1p volume Ω 2) = 0
  linarith

private theorem value_eigenLiftEven {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2))
    (hR : ∀ (k : ℕ) (f : Wkp volume Ω 2 k),
      Wkp.firstOrder (k + 1) (R k f) ∈ w1p0Submodule volume Ω 2 ∧
      -Wkp.laplacianL k (R k f) = f ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0
          (Wkp.firstOrder (k + 1) (R k f) : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          Wkp.value k f x * W1p.value (v : W1p volume Ω 2) x)
    (b₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (u₀ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2)
    (hval₀ : W1p.value (u₀ : W1p volume Ω 2) = b₀) (lam₀ : ℝ)
    (hweak₀ : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam₀ * ⟪W1p.value (u₀ : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (q : ℕ) :
    Wkp.value (2 * q) (eigenLiftEven R b₀ lam₀ q) = b₀ := by
  have hweak_b : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam₀ * ∫ x in (Ω : Set _), b₀ x * W1p.value (v : W1p volume Ω 2) x := fun v ↦ by
    have hv := hweak₀ v
    rw [hval₀, L2.inner_def] at hv
    refine hv.trans (congrArg (lam₀ * ·) (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  induction q with
  | zero => exact Wkp.value_zero b₀
  | succ q ih =>
    have hweak_next : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0
          (Wkp.firstOrder (2 * q + 1) (R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)) :
            W1p volume Ω 2)
          (v : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (u₀ : W1p volume Ω 2) (v : W1p volume Ω 2) := fun v ↦ by
      have hval_smul : Wkp.value (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q) = lam₀ • b₀ := by
        rw [Wkp.value_smul, ih]
      have h1 : energyFormH1 (fun _ ↦ 1) 0 0
          (Wkp.firstOrder (2 * q + 1) (R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)) :
            W1p volume Ω 2)
          (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set _), (lam₀ • b₀) x * W1p.value (v : W1p volume Ω 2) x :=
        ((hR (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)).2.2 v).trans
          (congrArg (fun z : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) ↦
            ∫ x in (Ω : Set _), z x * W1p.value (v : W1p volume Ω 2) x) hval_smul)
      have h12 : ∫ x in (Ω : Set _), (lam₀ • b₀) x * W1p.value (v : W1p volume Ω 2) x =
          lam₀ * ∫ x in (Ω : Set _), b₀ x * W1p.value (v : W1p volume Ω 2) x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul lam₀ b₀] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact h1.trans (h12.trans (hweak_b v).symm)
    let w₁ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2 :=
      ⟨Wkp.firstOrder (2 * q + 1) (R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)),
        (hR (2 * q) _).1⟩
    have hwu : w₁ = u₀ := eq_w1p0_of_eq_energyFormH1_laplacian hΩ.isBounded hweak_next
    have hval_lift : Wkp.value (2 * (q + 1)) (eigenLiftEven R b₀ lam₀ (q + 1)) =
        W1p.value (w₁ : W1p volume Ω 2) :=
      (Wkp.value_firstOrder (2 * q + 1) (R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q))).symm
    exact hval_lift.trans ((congrArg (fun z : W1p0 volume Ω 2 ↦
      W1p.value (z : W1p volume Ω 2)) hwu).trans hval₀)

private lemma prodLiftNorm_nonneg {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2)) (q : ℕ) :
    0 ≤ prodLiftNorm R q := by
  induction q with
  | zero => exact zero_le_one
  | succ q ih => exact mul_nonneg (norm_nonneg _) ih

private lemma norm_eigenLiftEven_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2))
    {b₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} (hb : ‖b₀‖ = 1)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (q : ℕ) :
    ‖eigenLiftEven R b₀ lam₀ q‖ ≤ prodLiftNorm R q * (1 + lam₀) ^ q := by
  induction q with
  | zero =>
    rw [eigenLiftEven, prodLiftNorm, pow_zero, mul_one]
    exact hb.le
  | succ q ih =>
    rw [eigenLiftEven, prodLiftNorm]
    calc ‖R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)‖
        ≤ ‖R (2 * q)‖ * ‖lam₀ • eigenLiftEven R b₀ lam₀ q‖ := (R (2 * q)).le_opNorm _
      _ = ‖R (2 * q)‖ * (lam₀ * ‖eigenLiftEven R b₀ lam₀ q‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      _ ≤ ‖R (2 * q)‖ * ((1 + lam₀) * (prodLiftNorm R q * (1 + lam₀) ^ q)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) ih (norm_nonneg _)
            (by linarith)) (norm_nonneg _)
      _ = (‖R (2 * q)‖ * prodLiftNorm R q) * (1 + lam₀) ^ (q + 1) := by rw [pow_succ']; ring

private lemma iterPoissonLift_apply_eigen {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (R : (k : ℕ) → Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2))
    (b₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam₀ : ℝ} (hne : lam₀ ≠ 0) (q : ℕ) :
    iterPoissonLift R q b₀ = lam₀⁻¹ ^ q • eigenLiftEven R b₀ lam₀ q := by
  induction q with
  | zero => simp [iterPoissonLift, eigenLiftEven]
  | succ q ih =>
    calc iterPoissonLift R (q + 1) b₀
        = R (2 * q) (iterPoissonLift R q b₀) := rfl
      _ = R (2 * q) (lam₀⁻¹ ^ q • eigenLiftEven R b₀ lam₀ q) := by rw [ih]
      _ = lam₀⁻¹ ^ q • R (2 * q) (eigenLiftEven R b₀ lam₀ q) := (R (2 * q)).map_smul _ _
      _ = lam₀⁻¹ ^ q • R (2 * q) ((lam₀⁻¹ * lam₀) • eigenLiftEven R b₀ lam₀ q) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = lam₀⁻¹ ^ q • (lam₀⁻¹ • R (2 * q) (lam₀ • eigenLiftEven R b₀ lam₀ q)) := by
          rw [mul_smul, (R (2 * q)).map_smul]
      _ = lam₀⁻¹ ^ (q + 1) • eigenLiftEven R b₀ lam₀ (q + 1) := by
          rw [smul_smul, ← pow_succ]
          rfl

/-- All-order elliptic Sobolev bootstrap of Dirichlet eigenfunctions, yielding compactly supported
`C^∞(ℝⁿ)` representatives with polynomial `C^j` bounds and trace-class summability. -/
private theorem exists_dirichlet_smooth_reps_and_trace {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))))
    (lam : ℕ → ℝ) (u : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2)
    (hlam_pos : ∀ k, 0 < lam k)
    (hval_u : ∀ k, W1p.value (u k : W1p volume Ω 2) = b k)
    (hweak : ∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ (φ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (polyC : ℕ → ℝ) (polyDeg : ℕ → ℕ),
      (∀ j, 0 ≤ polyC j) ∧
      (∀ k, ContDiff ℝ ∞ (φ k)) ∧
      (∀ k, HasCompactSupport (φ k)) ∧
      (∀ k, (b k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] φ k) ∧
      (∀ (j k : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))),
        ‖iteratedFDeriv ℝ j (φ k) x‖ ≤ polyC j * (1 + lam k) ^ (polyDeg j)) ∧
      Summable (fun k : ℕ ↦ (1 + lam k)⁻¹ ^ (2 * ((m + 1) / 4 + 1))) := by
  choose R hR using exists_dirichletPoissonWkpLift hm hΩ
  let liftEven : ℕ → (q : ℕ) → Wkp volume Ω 2 (2 * q) :=
    fun k q ↦ eigenLiftEven R (b k) (lam k) q
  have hlift_val : ∀ k q, Wkp.value (2 * q) (liftEven k q) = b k := fun k q ↦
    value_eigenLiftEven hΩ R hR (b k) (u k) (hval_u k) (lam k) (hweak k) q
  let prodR : ℕ → ℝ := prodLiftNorm R
  have hprodR_nn : ∀ q, 0 ≤ prodR q := prodLiftNorm_nonneg R
  have hlift_norm : ∀ k q, ‖liftEven k q‖ ≤ prodR q * (1 + lam k) ^ q := fun k q ↦
    norm_eigenLiftEven_le R (b.orthonormal.1 k) (hlam_pos k) q
  let w : ℕ → (r : ℕ) → Wkp volume Ω 2 r := fun k r ↦
    Wkp.toOrderL (by omega : r ≤ 2 * ((r + 1) / 2)) (liftEven k ((r + 1) / 2))
  have hw_ae : ∀ k r, (Wkp.value r (w k r) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] b k := fun k r ↦ by
    dsimp only [w]
    rw [Wkp.value_toOrderL, hlift_val]
  have hw_norm : ∀ k r, ‖w k r‖ ≤ prodR ((r + 1) / 2) * (1 + lam k) ^ ((r + 1) / 2) :=
    fun k r ↦ (Wkp.norm_toOrderL_le _ _).trans (hlift_norm k ((r + 1) / 2))
  obtain ⟨Csob, hCsob_nn, hglob⟩ := exists_globalCompactSmooth_sobolev_bounds hm hΩ
  choose φ hφ_cd hφ_cs hφ_ae hφ_bd using fun k : ℕ ↦ hglob (b k) (w k) (hw_ae k)
  let M : ℕ := (m + 1) / 4 + 1
  let D_iter := iterPoissonLift R
  have hD_iter : ∀ q k, D_iter q (b k) = (lam k)⁻¹ ^ q • liftEven k q := fun q k ↦
    iterPoissonLift_apply_eigen R (b k) (hlam_pos k).ne' q
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension hm hΩ
  have hk_emb : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) < 2 * (2 * M) := by
    rw [finrank_euclideanSpace_fin]; dsimp only [M]; omega
  let S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) →L[ℝ]
      C₀(EuclideanSpace ℝ (Fin (m + 1)), ℝ) :=
    (Wkp.toZeroAtInfty hk_emb).comp ((E (2 * M)).comp (D_iter M))
  have hS_eig : ∀ k, ∀ x ∈ (Ω : Set _), S (b k) x = (lam k)⁻¹ ^ M * φ k x := by
    intro k
    have hae : (S (b k) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ (lam k)⁻¹ ^ M * φ k x := by
      have h1 := ae_restrict_of_ae (μ := volume) (s := (Ω : Set _))
        (Wkp.value_ae_eq_toZeroAtInfty hk_emb (E (2 * M) (D_iter M (b k))))
      have h2 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) (2 * M) (E (2 * M) (D_iter M (b k)))
      have hval_D : Wkp.value (2 * M) (D_iter M (b k)) = (lam k)⁻¹ ^ M • b k := by
        rw [hD_iter M k, Wkp.value_smul, hlift_val]
      rw [hres (2 * M) (D_iter M (b k)), hval_D] at h2
      filter_upwards [h1, h2, Lp.coeFn_smul ((lam k)⁻¹ ^ M) (b k), hφ_ae k]
        with x hx1 hx2 hs hφx
      dsimp only [S]
      simp only [ContinuousLinearMap.comp_apply]
      rw [← hx1, ← hx2, hs, Pi.smul_apply, smul_eq_mul, hφx]
    exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen (S (b k)).continuous.continuousOn
      (continuous_const.mul (hφ_cd k).continuous).continuousOn
  have hsum_lam : Summable (fun k : ℕ ↦ (lam k)⁻¹ ^ (2 * M)) := by
    have hsq := summable_sq_of_compact_eval hΩ b (fun k ↦ (lam k)⁻¹ ^ M) φ
      (fun k ↦ (hφ_cd k).continuous) hφ_ae S hS_eig
    refine hsq.congr fun k ↦ ?_
    rw [← pow_mul, mul_comm M 2]
  have hsum_one_add : Summable (fun k : ℕ ↦ (1 + lam k)⁻¹ ^ (2 * M)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by have := hlam_pos k; positivity)
      (fun k ↦ ?_) hsum_lam
    have hle : (1 + lam k)⁻¹ ≤ (lam k)⁻¹ :=
      inv_anti₀ (hlam_pos k) (by linarith)
    exact pow_le_pow_left₀ (by have := hlam_pos k; positivity) hle (2 * M)
  let deg : ℕ → ℕ := fun j ↦ (((m + 1) / 2 + 1 + j) + 1) / 2
  let polyC : ℕ → ℝ := fun j ↦ Csob j * prodR (deg j)
  refine ⟨φ, polyC, deg, fun j ↦ mul_nonneg (hCsob_nn j) (hprodR_nn (deg j)),
    hφ_cd, hφ_cs, hφ_ae, fun j k x ↦ ?_, hsum_one_add⟩
  refine (hφ_bd k j x).trans ?_
  calc Csob j * ‖w k ((m + 1) / 2 + 1 + j)‖
      ≤ Csob j * (prodR (deg j) * (1 + lam k) ^ (deg j)) :=
        mul_le_mul_of_nonneg_left (hw_norm k ((m + 1) / 2 + 1 + j)) (hCsob_nn j)
    _ = polyC j * (1 + lam k) ^ (deg j) := by dsimp only [polyC]; ring

private theorem eigfun_weak_integral_of_energyFormH1 {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (b : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (lam : ℕ → ℝ) (u : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2)
    (hval_u : ∀ k, W1p.value (u k : W1p volume Ω 2) = b k)
    (hweak_en : ∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∀ (k : ℕ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω 2),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (u k : W1p volume Ω 2) x,
          W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
        lam k * ∫ x in (Ω : Set _), b k x * W1p.value (v : W1p volume Ω 2) x := by
  intro k v
  have h1 : ∫ x in (Ω : Set _), ⟪W1p.gradient (u k : W1p volume Ω 2) x,
      W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
      lam k * ⟪b k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
    rw [← energyFormH1_one_eq_integral_inner_gradient, hweak_en k v, hval_u k]
  have h2 : ⟪b k, W1p.value (v : W1p volume Ω 2)⟫_ℝ =
      ∫ x in (Ω : Set _), b k x * W1p.value (v : W1p volume Ω 2) x := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [h1, h2]

private theorem exists_dirichletEigenbasis_succ {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty) :
    Nonempty (DirichletEigenbasis hm Ω hΩ hΩ_ne) := by
  obtain ⟨b, lam, u, hlam0, hmono, htend, hgreat, hval_u, hweak_en, heig_iff⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hΩ.isBounded hΩ_ne
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ lt_of_lt_of_le hlam0 (hmono (Nat.zero_le k))
  obtain ⟨φ, polyC, polyDeg, hpolyC_nn, hφ_cd, hφ_cs, hφ_ae, hφ_bd, htrace⟩ :=
    exists_dirichlet_smooth_reps_and_trace hm hΩ b lam u hlam_pos hval_u hweak_en
  have hclass : ∀ k : ℕ,
      (∀ x ∈ closure (Ω : Set _), Laplacian.laplacian (φ k) x = -(lam k) * φ k x) ∧
      (∀ x ∈ frontier (Ω : Set _), φ k x = 0) := fun k ↦
    classical_dirichlet_eigenfun_of_weak hm hΩ (hφ_cd k)
      (by rw [hval_u k]; exact hφ_ae k) (hweak_en k)
  have hweak_int := eigfun_weak_integral_of_energyFormH1 b lam u hval_u hweak_en
  exact ⟨{
    basis := b,
    eigval := lam,
    eigfunW1 := u,
    eigfun := φ,
    eigval_zero_pos := hlam0,
    eigval_mono := hmono,
    eigval_tendsto := htend,
    eigval_zero_isGreatest := hgreat,
    eigval_exhaustive := heig_iff,
    basis_val := hval_u,
    eigfun_contDiff := hφ_cd,
    eigfun_compactSupport := hφ_cs,
    eigfun_ae := hφ_ae,
    eigfun_weak := hweak_int,
    eigfun_laplacian := fun k ↦ (hclass k).1,
    eigfun_dirichlet := fun k ↦ (hclass k).2,
    polyBoundC := polyC,
    polyBoundDeg := polyDeg,
    polyBoundC_nonneg := hpolyC_nn,
    eigfun_iteratedFDeriv_le := hφ_bd,
    traceOrder := 2 * ((m + 1) / 4 + 1),
    summable_inv_pow := htrace
  }⟩

/-- **Existence of a smooth Dirichlet Laplacian eigenbasis** on any nonempty smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem exists_dirichletEigenbasis {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Nonempty (DirichletEigenbasis hn Ω hΩ hΩ_ne) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => exact exists_dirichletEigenbasis_succ hn hΩ hΩ_ne

/-- Convenience specialization: every smooth connected domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits a
`DirichletEigenbasis`. -/
theorem exists_dirichletEigenbasis_of_isSmoothConnectedDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Nonempty (DirichletEigenbasis hn Ω hΩ.isSmoothBoundedDomain hΩ.nonempty) :=
  exists_dirichletEigenbasis hn hΩ.isSmoothBoundedDomain hΩ.nonempty

end Construction

/-! ### Section 3: Spectral, Sobolev, Parseval, and Summability API -/

namespace DirichletEigenbasis

section CoreAPI

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
  (D : DirichletEigenbasis hn Ω hΩ hΩ_ne)

/-- Every Dirichlet eigenvalue `λ_k` is at least `λ₀`. -/
theorem eigval_ge_zero_mode (k : ℕ) : D.eigval 0 ≤ D.eigval k :=
  D.eigval_mono (Nat.zero_le k)

/-- Every Dirichlet eigenvalue `λ_k` is strictly positive. -/
theorem eigval_pos (k : ℕ) : 0 < D.eigval k :=
  lt_of_lt_of_le D.eigval_zero_pos (D.eigval_ge_zero_mode k)

/-- Every Dirichlet eigenvalue `λ_k` is nonzero. -/
theorem eigval_ne_zero (k : ℕ) : D.eigval k ≠ 0 :=
  (D.eigval_pos k).ne'

/-- Weak eigenfunction identity in `L²(Ω)` inner-product form. -/
theorem eigfun_weak_inner (k : ℕ)
    (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    ⟪W1p.gradient (D.eigfunW1 k : W1p volume Ω 2),
        W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      D.eigval k * ⟪D.basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, D.eigfun_weak k v]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Weak eigenfunction identity in `energyFormH1 (fun _ ↦ 1) 0 0` form. -/
theorem eigfun_energyFormH1 (k : ℕ)
    (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 (D.eigfunW1 k : W1p volume Ω 2) (v : W1p volume Ω 2) =
      D.eigval k * ⟪W1p.value (D.eigfunW1 k : W1p volume Ω 2),
        W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rw [energyFormH1_one_zero_zero_eq_inner, D.basis_val k]
  exact D.eigfun_weak_inner k v

/-- Every `D.eigval k` is a Dirichlet eigenvalue of `-Δ` on `Ω`. -/
theorem isDirichletEigenvalue_eigval (k : ℕ) :
    IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 (D.eigval k) :=
  (D.eigval_exhaustive (D.eigval k)).2 ⟨k, rfl⟩

/-- `L²(Ω)` normalization `∫_Ω (φ_k)² = 1`. -/
theorem eigfun_inner_self (k : ℕ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), D.eigfun k x * D.eigfun k x = 1 := by
  have h1 : ∫ x in (Ω : Set _), D.eigfun k x * D.eigfun k x = ⟪D.basis k, D.basis k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [D.eigfun_ae k] with x hx
    rw [hx]; simp [sq]
  rw [h1, real_inner_self_eq_norm_sq, D.basis.orthonormal.1 k, one_pow]

/-- `L²(Ω)` orthogonality `∫_Ω φ_j φ_k = 0` for `j ≠ k`. -/
theorem eigfun_inner_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), D.eigfun j x * D.eigfun k x = 0 := by
  have h1 : ∫ x in (Ω : Set _), D.eigfun j x * D.eigfun k x = ⟪D.basis j, D.basis k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [D.eigfun_ae j, D.eigfun_ae k] with x h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
  rw [h1]
  exact D.basis.orthonormal.2 hjk

/-- The weak gradient of `D.eigfunW1 k` agrees almost everywhere on `Ω` with `∇(D.eigfun k)`. -/
theorem eigfun_weak_gradient (k : ℕ) :
    (W1p.gradient (D.eigfunW1 k : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      gradient (D.eigfun k) := by
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk (D.eigfun k) (D.eigfun_contDiff k) (D.eigfun_compactSupport k)
      (subset_univ _)
  have hu : (D.eigfunW1 k : W1p volume Ω 2) =
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [D.basis_val k]
    exact (D.eigfun_ae k).trans
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : Ω ≤ ⊤) ψ).symm
  rw [hu]
  refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
  rw [W1p.gradient_ofTestFunctionₗ]
  exact ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤)
    (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ)

/-- Classical gradient pairing identity `∫_Ω ⟨∇φ_j, ∇φ_k⟩ = if j = k then λ_j else 0`. -/
theorem setIntegral_gradient_eigfun_eq (j k : ℕ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪gradient (D.eigfun j) x, gradient (D.eigfun k) x⟫_ℝ =
      if j = k then D.eigval j else 0 := by
  have hlhs : ∫ x in (Ω : Set _), ⟪gradient (D.eigfun j) x, gradient (D.eigfun k) x⟫_ℝ =
      ⟪W1p.gradient (D.eigfunW1 j : W1p volume Ω 2),
        W1p.gradient (D.eigfunW1 k : W1p volume Ω 2)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [D.eigfun_weak_gradient j, D.eigfun_weak_gradient k] with x hj hk
    rw [hj, hk]
  rw [hlhs, D.eigfun_weak_inner j (D.eigfunW1 k), D.basis_val k]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, D.basis.orthonormal.1 j, one_pow, mul_one]
  · simp only [hjk, ↓reduceIte]
    rw [D.basis.orthonormal.2 hjk, mul_zero]

/-- Classical Dirichlet energy of the `k`-th eigenfunction: `∫_Ω ‖∇φ_k‖² = λ_k`. -/
theorem setIntegral_norm_gradient_eigfun_sq (k : ℕ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient (D.eigfun k) x‖ ^ 2 = D.eigval k := by
  have h := D.setIntegral_gradient_eigfun_eq k k
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
  exact h

/-- Optimal Poincaré inequality on `H¹₀(Ω)` with principal Dirichlet eigenvalue `λ₀`:
`λ₀ ‖u‖²_{L²(Ω)} ≤ ∫_Ω ‖∇u‖²`. -/
theorem poincare_ineq (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    D.eigval 0 * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient (v : W1p volume Ω 2) x‖ ^ 2 := by
  have h := D.eigval_zero_isGreatest.1 v
  rwa [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at h

/-- Link with `TauCeti.PDE.firstDirichletEigenvalue`: `D.eigval 0` equals the canonical first
Dirichlet eigenvalue for any coercivity witness of `-Δ` on `Ω`. -/
theorem eigval_zero_eq_firstDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
        ((0 : EuclideanSpace ℝ (Fin n) → ℝ) x)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    D.eigval 0 = firstDirichletEigenvalue hcoeff hcoercive := by
  have hsymm : ∀ u v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Ω 2) (u : W1p volume Ω 2) :=
    fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have hgreat := isGreatest_firstDirichletEigenvalue hcoeff hcoercive hsymm hΩ_ne
  exact le_antisymm (hgreat.2 D.eigval_zero_isGreatest.1) (D.eigval_zero_isGreatest.2 hgreat.1)

/-- Link with `PDE.boxSteklovConst`: if `Ω ⊆ openBox l₀ l₁`, then every Dirichlet
eigenvalue satisfies `boxSteklovConst l₀ l₁ ≤ D.eigval 0 ≤ D.eigval k`. -/
theorem boxSteklovConst_le_eigval_zero {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    (hsub : Ω ≤ openBox l₀ l₁) :
    boxSteklovConst l₀ l₁ ≤ D.eigval 0 := by
  have hbox := boxSteklovConst_mul_norm_value_sq_le (by omega : 0 < n) hl hsub (D.eigfunW1 0)
  rw [D.basis_val 0, D.basis.orthonormal.1 0, one_pow, mul_one,
    ← real_inner_self_eq_norm_sq, D.eigfun_weak_inner 0 (D.eigfunW1 0), D.basis_val 0,
    real_inner_self_eq_norm_sq, D.basis.orthonormal.1 0, one_pow, mul_one] at hbox
  exact hbox

/-- Every Dirichlet eigenvalue on `Ω ⊆ openBox l₀ l₁` is bounded below by `boxSteklovConst`. -/
theorem boxSteklovConst_le_eigval {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    (hsub : Ω ≤ openBox l₀ l₁) (k : ℕ) :
    boxSteklovConst l₀ l₁ ≤ D.eigval k :=
  (D.boxSteklovConst_le_eigval_zero hl hsub).trans (D.eigval_ge_zero_mode k)

/-- Canonical `W^{m,2}(Ω)` Sobolev lift of the `k`-th Dirichlet eigenfunction `D.eigfun k`,
defined by restricting the global test function `D.eigfun k ∈ C_c^∞(ℝⁿ)` to `Ω`. -/
def eigfunWkp (m k : ℕ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m :=
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk (D.eigfun k) (D.eigfun_contDiff k) (D.eigfun_compactSupport k)
      (subset_univ _)
  Wkp.restrictL (le_top : Ω ≤ ⊤) m (Wkp.ofTestFunctionₗ m ψ)

/-- The `L²(Ω)` value component of `D.eigfunWkp m k` is `D.basis k`. -/
@[simp]
theorem value_eigfunWkp (m k : ℕ) :
    Wkp.value m (D.eigfunWkp m k) = D.basis k := by
  refine Lp.ext ?_
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk (D.eigfun k) (D.eigfun_contDiff k) (D.eigfun_compactSupport k)
      (subset_univ _)
  have h1 : (Wkp.value m (D.eigfunWkp m k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m ψ) :=
    Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) m _
  have h2 : (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m ψ) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] D.eigfun k := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤)
      (testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ)
  exact (h1.trans h2).trans (D.eigfun_ae k).symm

/-- Lowering the Sobolev order of `D.eigfunWkp (m + 1) k` gives `D.eigfunWkp m k`. -/
theorem lowerOrder_eigfunWkp (m k : ℕ) :
    Wkp.lowerOrder m (D.eigfunWkp (m + 1) k) = D.eigfunWkp m k := by
  apply Wkp.ext m
  rw [← Wkp.value_succ, D.value_eigfunWkp, D.value_eigfunWkp]

/-- The first-order projection of `D.eigfunWkp (m + 1) k` is `(D.eigfunW1 k : W1p volume Ω 2)`. -/
theorem firstOrder_eigfunWkp (m k : ℕ) :
    Wkp.firstOrder m (D.eigfunWkp (m + 1) k) = (D.eigfunW1 k : W1p volume Ω 2) := by
  apply W1p.ext_value
  rw [Wkp.value_firstOrder, D.value_eigfunWkp, D.basis_val k]

/-- Every higher-order eigenfunction lift satisfies the homogeneous Dirichlet boundary condition
`Wkp.firstOrder m (D.eigfunWkp (m + 1) k) ∈ w1p0Submodule volume Ω 2`. -/
theorem firstOrder_eigfunWkp_mem_w1p0 (m k : ℕ) :
    Wkp.firstOrder m (D.eigfunWkp (m + 1) k) ∈ w1p0Submodule volume Ω 2 := by
  rw [D.firstOrder_eigfunWkp m k]
  exact (D.eigfunW1 k).property

/-- Higher-order weak Laplacian eigenfunction equation:
`Wkp.laplacianL m (D.eigfunWkp (m + 2) k) = -(D.eigval k) • D.eigfunWkp m k`. -/
theorem laplacianL_eigfunWkp (m k : ℕ) :
    Wkp.laplacianL m (D.eigfunWkp (m + 2) k) = -(D.eigval k) • D.eigfunWkp m k := by
  apply Wkp.ext m
  rw [value_laplacianL, ← Wkp.valueL_apply, map_smul, Wkp.valueL_apply,
    D.value_eigfunWkp]
  let u₂ := Wkp.toOrderL (by omega : 2 ≤ m + 2) (D.eigfunWkp (m + 2) k)
  have hu₂_fo : Wkp.lowerOrder 1 u₂ = (D.eigfunW1 k : W1p volume Ω 2) := by
    apply W1p.ext_value
    rw [Wkp.value_lowerOrder_one, Wkp.value_toOrderL, D.value_eigfunWkp, D.basis_val k]
  rw [← sub_eq_zero]
  refine eq_zero_lp_of_forall_value_inner_eq_zero fun v ↦ ?_
  rw [inner_sub_left, inner_laplacianL_value_eq_neg_inner_gradient u₂ v, hu₂_fo,
    D.eigfun_weak_inner k v, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

end CoreAPI

/-! #### Induced `W^{1,2}_0(Ω)` Hilbert basis and Parseval gradient identities -/

section W1p0Parseval

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
  (D : DirichletEigenbasis hn Ω hΩ hΩ_ne)

private lemma inner_w1p0_eq (u v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    ⟪u, v⟫_ℝ =
      ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ +
        ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ :=
  W1p.inner_eq_inner_value_add_inner_gradient (u : W1p volume Ω 2) (v : W1p volume Ω 2)

private lemma inner_eigfunW1_eq (k : ℕ)
    (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    ⟪D.eigfunW1 k, v⟫_ℝ = (1 + D.eigval k) * ⟪D.basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rw [inner_w1p0_eq, D.eigfun_weak_inner k v, D.basis_val k]
  ring

private lemma orthonormal_rescaled_eigfunW1 :
    Orthonormal ℝ (fun k : ℕ ↦ (Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k) := by
  have hpos : ∀ k, 0 < 1 + D.eigval k := fun k ↦ by linarith [D.eigval_pos k]
  have hsqpos : ∀ k, 0 < Real.sqrt (1 + D.eigval k) := fun k ↦ Real.sqrt_pos.mpr (hpos k)
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hnorm_sq : ‖(Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        D.inner_eigfunW1_eq k (D.eigfunW1 k), D.basis_val k, real_inner_self_eq_norm_sq,
        D.basis.orthonormal.1 k, one_pow, mul_one]
      have hsq : Real.sqrt (1 + D.eigval k) ^ 2 = 1 + D.eigval k := Real.sq_sqrt (hpos k).le
      field_simp [(hsqpos k).ne']
      exact hsq.symm
    nlinarith [norm_nonneg ((Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k)]
  · simp only [real_inner_smul_left, real_inner_smul_right,
      D.inner_eigfunW1_eq j (D.eigfunW1 k), D.basis_val k, D.basis.orthonormal.2 hjk, mul_zero]

private lemma top_le_span_rescaled_eigfunW1 :
    ⊤ ≤ (Submodule.span ℝ (Set.range fun k : ℕ ↦
      (Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k)).topologicalClosure := by
  have hpos : ∀ k, 0 < 1 + D.eigval k := fun k ↦ by linarith [D.eigval_pos k]
  have hsqpos : ∀ k, 0 < Real.sqrt (1 + D.eigval k) := fun k ↦ Real.sqrt_pos.mpr (hpos k)
  suffices h : (Submodule.span ℝ (Set.range fun k : ℕ ↦
      (Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k)).topologicalClosure = ⊤ from h.ge
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have hb0 : ∀ k, ⟪D.basis k, W1p.value (w : W1p volume Ω 2)⟫_ℝ = 0 := fun k ↦ by
    have hfw : ⟪(Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ w).mp hw _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [real_inner_smul_left, D.inner_eigfunW1_eq k w] at hfw
    have hne : (Real.sqrt (1 + D.eigval k))⁻¹ * (1 + D.eigval k) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hsqpos k).ne') (hpos k).ne'
    exact (mul_eq_zero.mp (by rwa [← mul_assoc] at hfw)).resolve_left hne
  have hval0 : W1p.value (w : W1p volume Ω 2) = 0 := by
    apply D.basis.repr.injective
    ext k
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply, D.basis.repr_apply_apply, hb0 k]
  have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
  exact Subtype.ext (W1p.ext_value (hval0.trans hv0.symm))

private theorem exists_hilbertBasisW1p0 :
    ∃ b : HilbertBasis ℕ ℝ (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2),
      ∀ k : ℕ, b k = (Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k :=
  ⟨HilbertBasis.mk D.orthonormal_rescaled_eigfunW1 D.top_le_span_rescaled_eigfunW1,
    fun k ↦ by rw [HilbertBasis.coe_mk]⟩

/-- Orthonormal Hilbert basis `(1 + λ_k)^{-1/2} u_k` of `W^{1,2}_0(Ω)` induced by `D`. -/
def hilbertBasisW1p0 :
    HilbertBasis ℕ ℝ (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :=
  Classical.choose D.exists_hilbertBasisW1p0

@[simp]
theorem hilbertBasisW1p0_apply (k : ℕ) :
    D.hilbertBasisW1p0 k = (Real.sqrt (1 + D.eigval k))⁻¹ • D.eigfunW1 k :=
  Classical.choose_spec D.exists_hilbertBasisW1p0 k

@[simp]
theorem hilbertBasisW1p0_repr_apply
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) (k : ℕ) :
    D.hilbertBasisW1p0.repr u k =
      Real.sqrt (1 + D.eigval k) * ⟪W1p.value (u : W1p volume Ω 2), D.basis k⟫_ℝ := by
  have hpos : 0 < 1 + D.eigval k := by linarith [D.eigval_pos k]
  have hsqpos : 0 < Real.sqrt (1 + D.eigval k) := Real.sqrt_pos.mpr hpos
  rw [HilbertBasis.repr_apply_apply, D.hilbertBasisW1p0_apply, real_inner_smul_left,
    D.inner_eigfunW1_eq k u, real_inner_comm (D.basis k) (W1p.value (u : W1p volume Ω 2))]
  have hsq : Real.sqrt (1 + D.eigval k) ^ 2 = 1 + D.eigval k := Real.sq_sqrt hpos.le
  field_simp [hsqpos.ne']
  rw [hsq]

private lemma hasSum_sub_hilbertBasis {ι : Type*}
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (bE : HilbertBasis ι ℝ E) (bH : HilbertBasis ι ℝ H) (xE yE : E) (xH yH : H)
    (lam : ι → ℝ)
    (hEx : ∀ i, bE.repr xE i = Real.sqrt (1 + lam i) * bH.repr xH i)
    (hEy : ∀ i, bE.repr yE i = Real.sqrt (1 + lam i) * bH.repr yH i)
    (hpos : ∀ i, 0 ≤ 1 + lam i) :
    HasSum (fun i ↦ lam i * ⟪xH, bH i⟫_ℝ * ⟪yH, bH i⟫_ℝ) (⟪xE, yE⟫_ℝ - ⟪xH, yH⟫_ℝ) := by
  refine ((bE.hasSum_inner_mul_inner xE yE).sub
    (bH.hasSum_inner_mul_inner xH yH)).congr_fun fun i ↦ ?_
  have h1 : ⟪xE, bE i⟫_ℝ = Real.sqrt (1 + lam i) * ⟪xH, bH i⟫_ℝ := by
    rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, hEx i,
      HilbertBasis.repr_apply_apply, real_inner_comm]
  have h2 : ⟪bE i, yE⟫_ℝ = Real.sqrt (1 + lam i) * ⟪yH, bH i⟫_ℝ := by
    rw [← HilbertBasis.repr_apply_apply, hEy i, HilbertBasis.repr_apply_apply, real_inner_comm]
  have hcomm : ⟪bH i, yH⟫_ℝ = ⟪yH, bH i⟫_ℝ := real_inner_comm _ _
  have hsq : Real.sqrt (1 + lam i) * Real.sqrt (1 + lam i) = 1 + lam i :=
    Real.mul_self_sqrt (hpos i)
  rw [h1, h2, hcomm]
  linear_combination -(⟪xH, bH i⟫_ℝ * ⟪yH, bH i⟫_ℝ) * hsq

/-- **Bilinear Parseval gradient identity** on `H¹₀(Ω)`:
`∑' k, λ_k ⟪u, e_k⟫ ⟪v, e_k⟫ = ⟪∇u, ∇v⟫_{L²}`. -/
theorem hasSum_mul_inner_mul_inner_gradient
    (u v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    HasSum (fun k : ℕ ↦ D.eigval k * ⟪W1p.value (u : W1p volume Ω 2), D.basis k⟫_ℝ *
        ⟪W1p.value (v : W1p volume Ω 2), D.basis k⟫_ℝ)
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  have hval_sum : ⟪u, v⟫_ℝ -
      ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
    rw [inner_w1p0_eq]; ring
  rw [← hval_sum]
  exact hasSum_sub_hilbertBasis D.hilbertBasisW1p0 D.basis u v
    (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2)) D.eigval
    (fun k ↦ by
      rw [D.hilbertBasisW1p0_repr_apply, HilbertBasis.repr_apply_apply, real_inner_comm])
    (fun k ↦ by
      rw [D.hilbertBasisW1p0_repr_apply, HilbertBasis.repr_apply_apply, real_inner_comm])
    (fun k ↦ by linarith [D.eigval_pos k])

end W1p0Parseval

section ParsevalAndSummability

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
  (D : DirichletEigenbasis hn Ω hΩ hΩ_ne)

/-- **Quadratic Parseval gradient identity** on `H¹₀(Ω)`:
`HasSum (fun k ↦ λ_k * ⟪u, e_k⟫²) ‖∇u‖_{L²}²`. -/
theorem hasSum_mul_inner_sq_norm_gradient_sq
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    HasSum (fun k : ℕ ↦ D.eigval k * ⟪W1p.value (u : W1p volume Ω 2), D.basis k⟫_ℝ ^ 2)
      (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (D.hasSum_mul_inner_mul_inner_gradient u u).congr_fun fun k ↦ by ring

/-- **Series form of the Parseval gradient identity** on `H¹₀(Ω)`:
`∑' k, λ_k * ⟪u, e_k⟫² = ‖∇u‖_{L²}²`. -/
theorem tsum_mul_inner_sq_eq_norm_gradient_sq
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    ∑' k : ℕ, D.eigval k * ⟪W1p.value (u : W1p volume Ω 2), D.basis k⟫_ℝ ^ 2 =
      ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 :=
  (D.hasSum_mul_inner_sq_norm_gradient_sq u).tsum_eq

/-- The trace-class summability exponent `D.traceOrder` is strictly positive. -/
theorem traceOrder_pos : 0 < D.traceOrder := by
  by_contra h0
  have hz : D.traceOrder = 0 := Nat.eq_zero_of_not_pos h0
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [hz] using D.summable_inv_pow
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Trace-class inverse-power summability in raw eigenvalues: `∑_k λ_k^{-N} < ∞`. -/
theorem summable_eigval_inv_pow :
    Summable (fun k : ℕ ↦ (D.eigval k)⁻¹ ^ D.traceOrder) := by
  let C : ℝ := (1 + (D.eigval 0)⁻¹) ^ D.traceOrder
  refine Summable.of_nonneg_of_le (fun k ↦ by have := D.eigval_pos k; positivity)
    (fun k ↦ ?_) (D.summable_inv_pow.mul_left C)
  have h0 : 0 < D.eigval 0 := D.eigval_zero_pos
  have hk : 0 < D.eigval k := D.eigval_pos k
  have hle0 : D.eigval 0 ≤ D.eigval k := D.eigval_ge_zero_mode k
  have hinv_le : (D.eigval k)⁻¹ ≤ (D.eigval 0)⁻¹ := inv_anti₀ h0 hle0
  have h1 : 1 + D.eigval k ≤ (1 + (D.eigval 0)⁻¹) * D.eigval k := by
    have hmul : 1 ≤ (D.eigval 0)⁻¹ * D.eigval k := by
      calc (1 : ℝ) = (D.eigval k)⁻¹ * D.eigval k := (inv_mul_cancel₀ hk.ne').symm
        _ ≤ (D.eigval 0)⁻¹ * D.eigval k := mul_le_mul_of_nonneg_right hinv_le hk.le
    linarith
  have hinv : (D.eigval k)⁻¹ ≤ (1 + (D.eigval 0)⁻¹) * (1 + D.eigval k)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + D.eigval k)]
    calc (D.eigval k)⁻¹ * (1 + D.eigval k)
        ≤ (D.eigval k)⁻¹ * ((1 + (D.eigval 0)⁻¹) * D.eigval k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + (D.eigval 0)⁻¹) * ((D.eigval k)⁻¹ * D.eigval k) := by ring
      _ = 1 + (D.eigval 0)⁻¹ := by rw [inv_mul_cancel₀ hk.ne', mul_one]
  calc (D.eigval k)⁻¹ ^ D.traceOrder
      ≤ ((1 + (D.eigval 0)⁻¹) * (1 + D.eigval k)⁻¹) ^ D.traceOrder :=
        pow_le_pow_left₀ (by positivity) hinv D.traceOrder
    _ = C * (1 + D.eigval k)⁻¹ ^ D.traceOrder := by rw [mul_pow]

/-- For every polynomial degree `d : ℕ` and `t > 0`, the weighted spectral series
`∑_k (1 + λ_k)^d exp(-λ_k t)` is summable. -/
theorem summable_poly_exp (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ (1 + D.eigval k) ^ d * Real.exp (-(D.eigval k) * t)) := by
  let M : ℕ := d + D.traceOrder
  let K : ℝ := ((Nat.factorial M : ℝ) / t ^ M) * Real.exp t
  refine Summable.of_nonneg_of_le (fun k ↦ by have := D.eigval_pos k; positivity) (fun k ↦ ?_)
    (D.summable_inv_pow.mul_left K)
  have h1 : 0 < 1 + D.eigval k := by linarith [D.eigval_pos k]
  have heq : (1 + D.eigval k) ^ d * Real.exp (-(D.eigval k) * t) =
      ((1 + D.eigval k) ^ M * Real.exp (-(D.eigval k) * t)) *
        (1 + D.eigval k)⁻¹ ^ D.traceOrder := by
    dsimp only [M]; rw [pow_add, inv_pow]; field_simp [h1.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (NeumannEigenbasis.pow_mul_exp_neg_le M ht (D.eigval_pos k).le) (by positivity)

/-- For every polynomial degree `d : ℕ` and `t > 0`, `∑_k λ_k^d exp(-λ_k t)` is summable. -/
theorem summable_eigval_pow_exp (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ D.eigval k ^ d * Real.exp (-(D.eigval k) * t)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by have := D.eigval_pos k; positivity)
    (fun k ↦ ?_) (D.summable_poly_exp d ht)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (D.eigval_pos k).le (by linarith) d) (Real.exp_nonneg _)

/-- Sharp spectral-gap contraction bound for the modal Dirichlet heat semigroup:
`‖modalParabolicSemigroup D.basis D.eigval t f‖ ≤ exp(-t * λ₀) * ‖f‖`. -/
theorem norm_modalParabolicSemigroup_apply_le (t : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖modalParabolicSemigroup D.basis D.eigval t f‖ ≤ Real.exp (-t * D.eigval 0) * ‖f‖ :=
  TauCeti.PDE.norm_modalParabolicSemigroup_apply_le D.basis D.eigval t f

/-- Exact operator norm `‖modalParabolicSemigroup D.basis D.eigval t‖ = exp(-t * λ₀)`
for `t ≥ 0`. -/
theorem norm_modalParabolicSemigroup_eq {t : ℝ} (ht : 0 ≤ t) :
    ‖modalParabolicSemigroup D.basis D.eigval t‖ = Real.exp (-t * D.eigval 0) :=
  TauCeti.PDE.norm_modalParabolicSemigroup D.basis D.eigval_mono ht

end ParsevalAndSummability

end DirichletEigenbasis

/-! ### Section 4: Positive and Negative Unit-Ball and Smooth-Domain Witnesses -/

section Witnesses

/-- **Positive witness 1 (Unit ball)**: for every `n ≥ 2`, the open unit ball `Metric.ball 0 1`
in `ℝⁿ` admits a `DirichletEigenbasis`, and every Dirichlet eigenvalue satisfies the explicit
lower bound `n * (π / 2)^2 ≤ D.eigval 0 ≤ D.eigval k`. -/
theorem exists_dirichletEigenbasis_unitBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ D : DirichletEigenbasis hn
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
      (isSmoothBoundedDomain_ball 0 zero_lt_one)
      (Metric.nonempty_ball.mpr zero_lt_one),
      (n : ℝ) * (π / 2) ^ 2 ≤ D.eigval 0 ∧
      ∀ k : ℕ, (n : ℝ) * (π / 2) ^ 2 ≤ D.eigval k := by
  let B : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
  obtain ⟨D⟩ := exists_dirichletEigenbasis hn (Ω := B)
    (isSmoothBoundedDomain_ball 0 zero_lt_one) (Metric.nonempty_ball.mpr zero_lt_one)
  have hsub : B ≤ openBox (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    intro x hx
    rw [mem_openBox_iff]
    intro i
    have h1 : ‖x‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hi : |x i| < 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i :
      |x i| ≤ ‖x‖).trans_lt h1
    exact abs_lt.mp hi
  have hbox : boxSteklovConst (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ ↦ 1) =
      (n : ℝ) * (π / 2) ^ 2 := by
    rw [boxSteklovConst_def]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  refine ⟨D, ?_, fun k ↦ ?_⟩
  · rw [← hbox]
    exact D.boxSteklovConst_le_eigval_zero (fun _ ↦ by norm_num) hsub
  · rw [← hbox]
    exact D.boxSteklovConst_le_eigval (fun _ ↦ by norm_num) hsub k

/-- **Positive witness 2 (Disconnected smooth bounded domain)**: the union of two disjoint open
unit disks in `ℝ²` admits a `DirichletEigenbasis`, showing connectedness is not needed. -/
theorem exists_dirichletEigenbasis_twoDisjointBalls_fin2 :
    Nonempty (DirichletEigenbasis (n := 2) le_rfl
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
          Metric.ball (EuclideanSpace.single (0 : Fin 2) 4) 1,
        Metric.isOpen_ball.union Metric.isOpen_ball⟩
      isSmoothBoundedDomain_twoDisjointBalls_fin2
      ⟨0, Or.inl (Metric.mem_ball_self zero_lt_one)⟩) :=
  exists_dirichletEigenbasis le_rfl isSmoothBoundedDomain_twoDisjointBalls_fin2
    ⟨0, Or.inl (Metric.mem_ball_self zero_lt_one)⟩

/-- **Negative witness 1 (Sharpness of nonemptiness)**: although `∅` satisfies
`IsSmoothBoundedDomain ∅`, no `ℕ`-indexed orthonormal `HilbertBasis` of
`L²(∅)` exists because `L²(∅)` is trivial. -/
theorem isEmpty_hilbertBasis_nat_empty (n : ℕ) :
    IsSmoothBoundedDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) ∧
    IsEmpty (HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (∅ : Set (EuclideanSpace ℝ (Fin n)))))) := by
  refine ⟨isSmoothBoundedDomain_iff.mpr ⟨isOpen_empty, Bornology.isBounded_empty,
      by simp [frontier_empty]⟩, ⟨fun b ↦ ?_⟩⟩
  have h1 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have h0 : b 0 = 0 := by
    apply Lp.ext
    exact ae_iff.mpr (measure_mono_null (Set.subset_univ _) (by simp))
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- **Negative witness 2 (No zero Dirichlet eigenvalue on bounded open sets)**: `0` is never a
Dirichlet eigenvalue of `-Δ` on any bounded open set `Ω ⊆ ℝⁿ` (`1 ≤ n`), contrasting with the
Neumann zero mode. -/
theorem not_isDirichletEigenvalue_laplacian_zero {n : ℕ} (hn : 1 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ¬ IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro h0
  obtain ⟨R, hball⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hpos := pos_of_isDirichletEigenvalue_laplacian_of_subset_ball hball h0
  exact lt_irrefl 0 hpos

/-- **Negative witness 3 (Unit-ball spectral gap lower-bound exclusion)**: on `Metric.ball 0 1` in
`ℝⁿ` (`n ≥ 2`), no `κ < n * (π / 2)^2` (in particular `κ = 1` in dimension `n = 2`) is a
Dirichlet eigenvalue of `-Δ`. -/
theorem not_isDirichletEigenvalue_laplacian_unitBall_of_lt {n : ℕ} (hn : 2 ≤ n)
    {κ : ℝ} (hκ : κ < (n : ℝ) * (π / 2) ^ 2) :
    ¬ IsDirichletEigenvalue volume
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
      (fun _ ↦ 1) 0 0 κ := by
  intro heig
  obtain ⟨D, hD0, _⟩ := exists_dirichletEigenbasis_unitBall hn
  obtain ⟨k, hk⟩ := (D.eigval_exhaustive κ).1 heig
  have hle : (n : ℝ) * (π / 2) ^ 2 ≤ D.eigval k := hD0.trans (D.eigval_ge_zero_mode k)
  linarith

/-- **Negative witness 4 (No nonzero constant Dirichlet mode)**: on any nonempty bounded open
set `Ω ⊆ ℝⁿ` (`1 ≤ n`), no nonzero constant function vanishes on `frontier Ω`. -/
theorem not_exists_nonzero_const_vanishing_frontier {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ ∀ x ∈ frontier Ω, (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  intro h
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen Ω := by
      have h1 : closure Ω = interior Ω := by
        have hdiff : closure Ω \ interior Ω = ∅ := hempty
        exact subset_antisymm (Set.sdiff_eq_empty.mp hdiff) interior_subset_closure
      exact ⟨isClosed_of_closure_subset (h1 ▸ interior_subset),
        interior_eq_iff_isOpen.mp (subset_antisymm interior_subset
          (h1 ▸ subset_closure))⟩
    have h_univ := (isClopen_iff.mp hclopen).resolve_left hΩ_ne.ne_empty
    rw [h_univ] at hΩ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hnot : ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      let y : EuclideanSpace ℝ (Fin (m + 1)) :=
        EuclideanSpace.single 0 (max R 0 + 1)
      have hy : dist y 0 ≤ R := hR (Set.mem_univ y)
      rw [dist_zero_right] at hy
      have hyn : ‖y‖ = max R 0 + 1 := by
        simp [y, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
      linarith [le_max_left R 0]
    exact hnot hΩ
  obtain ⟨x, hx⟩ := hfr_ne
  exact hc (h x hx)

end Witnesses

end PDE

end
