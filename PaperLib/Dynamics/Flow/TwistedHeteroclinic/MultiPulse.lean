module

public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sandstede Existence, Return-Time Asymptotics, and Spectral Stability of Multi-Pulses

Building on `PaperLib.Dynamics.Flow.TwistedHeteroclinic.Defs`, this module states Sandstede's
Evans-function spectral asymptotics pillar for $N$-fronts bifurcating from a twisted heteroclinic
loop and deduces Sandstede's Lin's method existence, local uniqueness, and return-time asymptotics
theorem as a `@[megatheorem_corollary]` via a smooth bump-localized rank-one mass-operator
construction, together with `@[megatheorem_corollary]` consequences for $N$-backs, odd-to-even
return-time ratios, and left-half-plane spectral stability:

1. **Sandstede's $N$-front spectral asymptotics theorem
   (`PaperLib.Dynamics.sandstede_nFront_spectral_asymptotics`)**: when a $C^3$ mass/perturbation
   operator family $\mathcal{B} \colon \Omega \times W \to \mathcal{L}(\mathbb{R}^3, \mathbb{R}^3)$
   has integrable, nonzero primary Melnikov-Evans integrals $M_f \neq 0$ and $M_b \neq 0$, there
   exists a spectral radius $\delta_* > 0$ independent of $N$ such that inside $U_{\delta_*}(0) =
   \{\lambda \in \mathbb{C} \mid \|\lambda\| < \delta_*\}$ the $N$-front admits $2N + 1$
   generalized eigenpairs $(\lambda_i(\rho), Y_i(\rho))$
   (`PaperLib.Dynamics.IsSandstedeSpectralBranch`, with $\lambda_{2N}(\rho) = 0$ translational,
   $\lambda_{2k}(\rho) / \rho \to a_{\mathrm{odd}}(k)$ with $a_{\mathrm{odd}}(k) M_b > 0$, and
   $\lambda_{2k+1}(\rho) / \rho^{\beta_2 + \eta_{k+1}} \to a_{\mathrm{even}}(k)$ with
   $a_{\mathrm{even}}(k) M_f > 0$) exhausting all bounded generalized eigenpairs in
   $U_{\delta_*}(0)$.
2. **Sandstede's $N$-front existence, uniqueness, and return-time asymptotics
   (`PaperLib.Dynamics.sandstede_nFront_existence_and_return_asymptotics`)**: deduced from
   `PaperLib.Dynamics.sandstede_nFront_spectral_asymptotics` by constructing a smooth localized mass
   operator $\mathcal{B}(x, \omega) = \varphi_f(x) A_f + \varphi_b(x) A_b$ satisfying
   `PaperLib.Dynamics.IsSandstedeNonzeroMassOperator`; for any three-dimensional two-parameter
   vector field satisfying `Dynamics.IsSandstedeTwistedLoop`, there exist disjoint local orthogonal
   Poincaré sections $\Sigma_f, \Sigma_b \subseteq U_{\mathrm{loop}} \subseteq \Omega$
   (`PaperLib.Dynamics.IsTransverseLoopSections`) such that for every $N \ge 1$ there is a locally
   unique $C^1$ parameter curve $\tilde{\omega}(\rho) \to \omega^*$ carrying $N$-fronts
   $\gamma_{\mathrm{multi}}(\rho)$ whose even and odd inter-crossing flight times obey Sandstede's
   exact logarithmic asymptotics (`PaperLib.Dynamics.IsSandstedeNFrontBranch`).
3. **Corollaries (`PaperLib.Dynamics.sandstede_nBack_existence_and_return_asymptotics`,
   `PaperLib.Dynamics.sandstede_nFront_return_ratio_tendsto`,
   `PaperLib.Dynamics.sandstede_nFront_spectral_stability`,
   `PaperLib.Dynamics.sandstede_nBack_spectral_stability`)**: $N$-back existence and uniqueness via
   equilibrium/pulse-swap symmetry, convergence of odd-to-even return-time ratios $\Delta t_{2k+1}
   / \Delta t_{2k} \to \sigma_{2k+1}$, and open-left-half-plane spectral stability
   $\mathrm{Re}\,\lambda_i(\rho) < 0$ ($i < 2N$) when $M_f < 0$ and $M_b < 0$.

## Main declarations

* `PaperLib.Dynamics.localOrthoSection`: local orthogonal Poincaré section
  $\Sigma^{\perp}(p, n) \cap B_\delta(p)$.
* `PaperLib.Dynamics.sandstedeEta_odd_factor_eq`,
  `PaperLib.Dynamics.sandstedeReturnRatio_eq_sub_div`: algebraic identities relating
  $(\beta_2 + \eta_{k+1}) / (-\lambda_2^1)$, $(\eta_k + 1) / \lambda_3^1$, and
  `Dynamics.sandstedeReturnRatio`.
* `PaperLib.Dynamics.IsSandstedeNonzeroMassOperator`,
  `PaperLib.Dynamics.IsSandstedeStableMassOperator`: Sandstede's Hypothesis `(H7)`
  ($M_f \neq 0, M_b \neq 0$) and its stable specialization ($M_f < 0, M_b < 0$).
* `PaperLib.Dynamics.IsTransverseLoopSections`, `PaperLib.Dynamics.IsSandstedeNFrontBranch`,
  `PaperLib.Dynamics.IsSandstedeSpectralBranch`: transverse loop-section, $N$-front branch, and
  spectral branch predicates.
* `PaperLib.Dynamics.sandstede_nFront_spectral_asymptotics` (`megatheorem`):
  Sandstede (1998), Theorem 2.
* `PaperLib.Dynamics.sandstede_nFront_existence_and_return_asymptotics`
  (`@[megatheorem_corollary]`): Sandstede (1998), Theorem 1, deduced from
  `PaperLib.Dynamics.sandstede_nFront_spectral_asymptotics`.
* `PaperLib.Dynamics.sandstede_nBack_existence_and_return_asymptotics`
  (`@[megatheorem_corollary]`): $N$-back existence, local uniqueness, and return-time asymptotics.
* `PaperLib.Dynamics.sandstede_nFront_return_ratio_tendsto` (`@[megatheorem_corollary]`):
  convergence of odd-to-even inter-crossing time ratios to `Dynamics.sandstedeReturnRatio`.
* `PaperLib.Dynamics.sandstede_nFront_spectral_stability` (`@[megatheorem_corollary]`):
  left-half-plane spectral stability inside $U_{\delta_*}(0)$ when $M_f < 0$ and $M_b < 0$.
* `PaperLib.Dynamics.sandstede_nBack_spectral_stability` (`@[megatheorem_corollary]`): $N$-back
  spectral asymptotics and left-half-plane stability inside $U_{\delta_*}(0)$.

## References

* Christian Kuehn, Pascal Sedlmeier, *Stability of N-front and N-back solutions in the Barkley
  model*, arXiv:2502.08349 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Local orthogonal Poincaré sections and return-exponent identities -/

/-- Local orthogonal Poincaré section $\Sigma^{\perp}(p, n) \cap B_\delta(p)$ of radius $\delta$
centered at basepoint $p$ with normal $n$. -/
@[expose] def localOrthoSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : E) (δ : ℝ) : Set E :=
  orthoSection p n ∩ Metric.ball p δ

/-- Definitional equality for `PaperLib.Dynamics.localOrthoSection`. -/
lemma localOrthoSection_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : E) (δ : ℝ) :
    localOrthoSection p n δ = orthoSection p n ∩ Metric.ball p δ := rfl

/-- Membership characterization for `PaperLib.Dynamics.localOrthoSection`. -/
@[simp, grind =]
theorem mem_localOrthoSection_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p n x : E} {δ : ℝ} :
    x ∈ localOrthoSection p n δ ↔ ⟪n, x - p⟫ = 0 ∧ dist x p < δ := Iff.rfl

/-- For $\delta > 0$, `localOrthoSection p n δ` contains its basepoint $p$. -/
theorem self_mem_localOrthoSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : E) {δ : ℝ} (hδ : 0 < δ) : p ∈ localOrthoSection p n δ :=
  ⟨self_mem_orthoSection p n, Metric.mem_ball_self hδ⟩

/-- Inclusion of `localOrthoSection` in `orthoSection`. -/
theorem localOrthoSection_subset_orthoSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p n : E) (δ : ℝ) :
    localOrthoSection p n δ ⊆ orthoSection p n :=
  Set.inter_subset_left

/-- Equivalence of Sandstede's two odd flight-time prefactor formulas:
$\frac{(-\lambda_3^2 / \lambda_2^2) + \eta_{k + 1}}{-\lambda_2^1} = \frac{\eta_k + 1}{\lambda_3^1}$
for $k < N$ when $\lambda_2^1 \neq 0$ and $\lambda_3^1 \neq 0$. -/
theorem sandstedeEta_odd_factor_eq {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ}
    (h2₁ : lam2₁ ≠ 0) (h3₁ : lam3₁ ≠ 0) {N k : ℕ} (hk : k < N) :
    ((-lam3₂ / lam2₂) + sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N (k + 1)) / (-lam2₁) =
      (sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N k + 1) / lam3₁ := by
  rw [sandstedeEta_of_lt _ _ hk]
  set ηNext := sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N (k + 1)
  field_simp [h2₁, h3₁]
  ring

/-- Equivalence of `sandstedeReturnRatio` with the expanded quotient
$\frac{-\lambda_3^2 + \eta_{k + 1} \lambda_2^2}{\lambda_2^1}$ for $k < N$. -/
theorem sandstedeReturnRatio_eq_sub_div {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ}
    (h2₁ : lam2₁ ≠ 0) (h3₁ : lam3₁ ≠ 0) (h2₂ : lam2₂ ≠ 0) {N k : ℕ} (hk : k < N) :
    sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k =
      (-lam3₂ + sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N (k + 1) * lam2₂) / lam2₁ := by
  rw [sandstedeReturnRatio_apply, sandstedeEta_of_lt _ _ hk]
  set ηNext := sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N (k + 1)
  field_simp [h2₁, h3₁, h2₂]
  ring

/-! ### Sandstede mass-operator hypotheses (H7) -/

/-- **Sandstede's Nonzero Melnikov-Evans Integral Hypothesis (H7)** on a $C^3$ operator family
$\mathcal{B} \colon \mathbb{R}^3 \times (\mathbb{R} \times \mathbb{R}) \to
\mathcal{L}(\mathbb{R}^3, \mathbb{R}^3)$ along a twisted heteroclinic loop at $\omega^*$:
$\mathcal{B}$ is $C^3$ on $\Omega \times W$, and the primary front and back Melnikov-Evans integrals
$M_f, M_b$ are Lebesgue integrable and nonzero. -/
@[expose] def IsSandstedeNonzeroMassOperator
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ 3 B (Ω ×ˢ W) ∧
    Integrable (fun ξ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
    Integrable (fun ξ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
    ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ ≠ 0 ∧
    ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ ≠ 0

/-- Definitional equality for `PaperLib.Dynamics.IsSandstedeNonzeroMassOperator`. -/
lemma isSandstedeNonzeroMassOperator_def
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsSandstedeNonzeroMassOperator Ω W ωStar γf γb ψf ψb B =
      (ContDiffOn ℝ 3 B (Ω ×ˢ W) ∧
        Integrable (fun ξ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
        Integrable (fun ξ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
        ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ ≠ 0 ∧
        ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ ≠ 0) := rfl

/-- Characterization of `PaperLib.Dynamics.IsSandstedeNonzeroMassOperator`. -/
@[grind =]
theorem isSandstedeNonzeroMassOperator_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} :
    IsSandstedeNonzeroMassOperator Ω W ωStar γf γb ψf ψb B ↔
      ContDiffOn ℝ 3 B (Ω ×ˢ W) ∧
        Integrable (fun ξ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
        Integrable (fun ξ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
        ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ ≠ 0 ∧
        ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ ≠ 0 := Iff.rfl

/-- Symmetry of `PaperLib.Dynamics.IsSandstedeNonzeroMassOperator` under exchanging
$(\gamma_f, \psi_f) \leftrightarrow (\gamma_b, \psi_b)$. -/
theorem IsSandstedeNonzeroMassOperator.symm
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : IsSandstedeNonzeroMassOperator Ω W ωStar γf γb ψf ψb B) :
    IsSandstedeNonzeroMassOperator Ω W ωStar γb γf ψb ψf B := by
  rcases h with ⟨hB, hintf, hintb, hMf, hMb⟩
  exact ⟨hB, hintb, hintf, hMb, hMf⟩

/-- **Sandstede's Stable Mass-Operator Hypothesis** ($M_f < 0$ and $M_b < 0$): $\mathcal{B}$ is
$C^3$ on $\Omega \times W$ and both primary Melnikov-Evans integrals along $(\gamma_f, \psi_f)$ and
$(\gamma_b, \psi_b)$ are Lebesgue integrable and strictly negative. -/
@[expose] def IsSandstedeStableMassOperator
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ 3 B (Ω ×ˢ W) ∧
    Integrable (fun ξ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
    Integrable (fun ξ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
    ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ < 0 ∧
    ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ < 0

/-- Definitional equality for `PaperLib.Dynamics.IsSandstedeStableMassOperator`. -/
lemma isSandstedeStableMassOperator_def
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsSandstedeStableMassOperator Ω W ωStar γf γb ψf ψb B =
      (ContDiffOn ℝ 3 B (Ω ×ˢ W) ∧
        Integrable (fun ξ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
        Integrable (fun ξ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
        ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ < 0 ∧
        ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ < 0) := rfl

/-- Characterization of `PaperLib.Dynamics.IsSandstedeStableMassOperator`. -/
@[grind =]
theorem isSandstedeStableMassOperator_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} :
    IsSandstedeStableMassOperator Ω W ωStar γf γb ψf ψb B ↔
      ContDiffOn ℝ 3 B (Ω ×ˢ W) ∧
        Integrable (fun ξ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
        Integrable (fun ξ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
        ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ < 0 ∧
        ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ < 0 := Iff.rfl

/-- Every stable Sandstede mass operator satisfies `IsSandstedeNonzeroMassOperator`. -/
theorem IsSandstedeStableMassOperator.toNonzero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : IsSandstedeStableMassOperator Ω W ωStar γf γb ψf ψb B) :
    IsSandstedeNonzeroMassOperator Ω W ωStar γf γb ψf ψb B := by
  rcases h with ⟨hB, hintf, hintb, hMf, hMb⟩
  exact ⟨hB, hintf, hintb, hMf.ne, hMb.ne⟩

/-- Symmetry of `PaperLib.Dynamics.IsSandstedeStableMassOperator` under exchanging
$(\gamma_f, \psi_f) \leftrightarrow (\gamma_b, \psi_b)$. -/
theorem IsSandstedeStableMassOperator.symm
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : IsSandstedeStableMassOperator Ω W ωStar γf γb ψf ψb B) :
    IsSandstedeStableMassOperator Ω W ωStar γb γf ψb ψf B := by
  rcases h with ⟨hB, hintf, hintb, hMf, hMb⟩
  exact ⟨hB, hintb, hintf, hMb, hMf⟩

/-! ### Transverse loop sections, multi-pulse branches, and spectral branch predicates -/

/-- Transverse local orthogonal Poincaré-section geometry for a twisted heteroclinic loop of
$x \mapsto \mathcal{F}(x, \omega^*)$ on $\Omega$: $\delta_{\mathrm{sec}} > 0$, $U_{\mathrm{loop}}
\subseteq \Omega$ is open and contains $\mathrm{range}\,\gamma_f \cup \mathrm{range}\,\gamma_b$
together with the local sections $\Sigma_f = \Sigma^{\perp}_{\delta_{\mathrm{sec}}}(\gamma_f(0),
\dot{\gamma}_f(0))$ and $\Sigma_b = \Sigma^{\perp}_{\delta_{\mathrm{sec}}}(\gamma_b(0),
\dot{\gamma}_b(0))$, the two sections are disjoint, and $\mathcal{F}(\cdot, \omega^*)$ crosses
both sections transversely in the forward direction. -/
@[expose] def IsTransverseLoopSections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Type*}
    (Ω : Set E) (F : E × P → E) (ωStar : P) (γf γb : ℝ → E)
    (δSec : ℝ) (Uloop : Set E) : Prop :=
  0 < δSec ∧ IsOpen Uloop ∧ Uloop ⊆ Ω ∧
    Set.range γf ⊆ Uloop ∧ Set.range γb ⊆ Uloop ∧
    localOrthoSection (γf 0) (deriv γf 0) δSec ⊆ Uloop ∧
    localOrthoSection (γb 0) (deriv γb 0) δSec ⊆ Uloop ∧
    Disjoint (localOrthoSection (γf 0) (deriv γf 0) δSec)
      (localOrthoSection (γb 0) (deriv γb 0) δSec) ∧
    (∀ x ∈ localOrthoSection (γf 0) (deriv γf 0) δSec, 0 < ⟪deriv γf 0, F (x, ωStar)⟫) ∧
    (∀ x ∈ localOrthoSection (γb 0) (deriv γb 0) δSec, 0 < ⟪deriv γb 0, F (x, ωStar)⟫)

/-- Definitional equality for `PaperLib.Dynamics.IsTransverseLoopSections`. -/
lemma isTransverseLoopSections_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Type*}
    (Ω : Set E) (F : E × P → E) (ωStar : P) (γf γb : ℝ → E)
    (δSec : ℝ) (Uloop : Set E) :
    IsTransverseLoopSections Ω F ωStar γf γb δSec Uloop =
      (0 < δSec ∧ IsOpen Uloop ∧ Uloop ⊆ Ω ∧
        Set.range γf ⊆ Uloop ∧ Set.range γb ⊆ Uloop ∧
        localOrthoSection (γf 0) (deriv γf 0) δSec ⊆ Uloop ∧
        localOrthoSection (γb 0) (deriv γb 0) δSec ⊆ Uloop ∧
        Disjoint (localOrthoSection (γf 0) (deriv γf 0) δSec)
          (localOrthoSection (γb 0) (deriv γb 0) δSec) ∧
        (∀ x ∈ localOrthoSection (γf 0) (deriv γf 0) δSec, 0 < ⟪deriv γf 0, F (x, ωStar)⟫) ∧
        (∀ x ∈ localOrthoSection (γb 0) (deriv γb 0) δSec, 0 < ⟪deriv γb 0, F (x, ωStar)⟫)) := rfl

/-- Characterization of `PaperLib.Dynamics.IsTransverseLoopSections`. -/
@[grind =]
theorem isTransverseLoopSections_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Type*}
    {Ω : Set E} {F : E × P → E} {ωStar : P} {γf γb : ℝ → E}
    {δSec : ℝ} {Uloop : Set E} :
    IsTransverseLoopSections Ω F ωStar γf γb δSec Uloop ↔
      0 < δSec ∧ IsOpen Uloop ∧ Uloop ⊆ Ω ∧
        Set.range γf ⊆ Uloop ∧ Set.range γb ⊆ Uloop ∧
        localOrthoSection (γf 0) (deriv γf 0) δSec ⊆ Uloop ∧
        localOrthoSection (γb 0) (deriv γb 0) δSec ⊆ Uloop ∧
        Disjoint (localOrthoSection (γf 0) (deriv γf 0) δSec)
          (localOrthoSection (γb 0) (deriv γb 0) δSec) ∧
        (∀ x ∈ localOrthoSection (γf 0) (deriv γf 0) δSec, 0 < ⟪deriv γf 0, F (x, ωStar)⟫) ∧
        (∀ x ∈ localOrthoSection (γb 0) (deriv γb 0) δSec,
          0 < ⟪deriv γb 0, F (x, ωStar)⟫) := Iff.rfl

/-- Symmetry of `PaperLib.Dynamics.IsTransverseLoopSections` under swapping
$(\gamma_f, \gamma_b)$. -/
theorem IsTransverseLoopSections.symm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Type*}
    {Ω : Set E} {F : E × P → E} {ωStar : P} {γf γb : ℝ → E}
    {δSec : ℝ} {Uloop : Set E}
    (h : IsTransverseLoopSections Ω F ωStar γf γb δSec Uloop) :
    IsTransverseLoopSections Ω F ωStar γb γf δSec Uloop := by
  rcases h with ⟨hδ, hU_open, hU_sub, hγf, hγb, hSf, hSb, hdisj, htf, htb⟩
  exact ⟨hδ, hU_open, hU_sub, hγb, hγf, hSb, hSf, hdisj.symm, htb, htf⟩

/-- Bifurcating $N$-front branch predicate of Sandstede's Lin's-method theorem: on an open
parameter neighborhood $W_N \subseteq W$ of $\omega^*$, the $C^1$ curve $\tilde{\omega} \colon
(0, r_0) \to W_N$ satisfies $\tilde{\omega}(r) \to \omega^*$ as $r \to 0^+$, carries $N$-fronts
$\gamma_{\mathrm{multi}}(r)$ inside $U_{\mathrm{loop}}$ normalized by $t_{\mathrm{cross}}(r)_0 =
0$, uniquely parameterizes (up to time shift) every $N$-front in $U_{\mathrm{loop}}$ for $\omega
\in W_N$, and obeys Sandstede's even and odd logarithmic return-time asymptotics. -/
@[expose] def IsSandstedeNFrontBranch
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ω : Set E) (W : Set P) (ωStar : P) (F : E × P → E) (X₁ X₂ : P → E)
    (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ) (γf γb : ℝ → E) (δSec : ℝ) (Uloop : Set E)
    (N : ℕ) (r₀ : ℝ) (W_N : Set P) (ωTilde : ℝ → P)
    (γMulti : ℝ → ℝ → E) (tCross : ℝ → Fin (2 * N + 1) → ℝ) : Prop :=
  0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ∈ W_N ∧
    ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
    Tendsto ωTilde (𝓝[>] 0) (𝓝 ωStar) ∧
    (∀ r ∈ Ioo 0 r₀,
      ωTilde r ∈ W_N ∧
      Set.range (γMulti r) ⊆ Uloop ∧
      tCross r 0 = 0 ∧
      IsNFrontBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
        (localOrthoSection (γf 0) (deriv γf 0) δSec)
        (localOrthoSection (γb 0) (deriv γb 0) δSec)
        N (γMulti r) (tCross r)) ∧
    (∀ (ω : P) (γ : ℝ → E) (t : Fin (2 * N + 1) → ℝ),
      ω ∈ W_N → Set.range γ ⊆ Uloop →
      IsNFrontBetween (fun x ↦ F (x, ω)) Ω (X₁ ω) (X₂ ω)
        (localOrthoSection (γf 0) (deriv γf 0) δSec)
        (localOrthoSection (γb 0) (deriv γb 0) δSec) N γ t →
      ∃! r : ℝ, r ∈ Ioo 0 r₀ ∧ ω = ωTilde r ∧
        ∀ ξ : ℝ, γ ξ = γMulti r (ξ - t 0)) ∧
    ∀ k : Fin N,
      Tendsto
        (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ), by omega⟩ / (-Real.log r))
        (𝓝[>] 0)
        (𝓝 (1 / (-lam2₂))) ∧
      Tendsto
        (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ) + 1, by omega⟩ / (-Real.log r))
        (𝓝[>] 0)
        (𝓝 (((-lam3₂ / lam2₂) +
          sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) / (-lam2₁)))

/-- Definitional equality for `PaperLib.Dynamics.IsSandstedeNFrontBranch`. -/
lemma isSandstedeNFrontBranch_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ω : Set E) (W : Set P) (ωStar : P) (F : E × P → E) (X₁ X₂ : P → E)
    (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ) (γf γb : ℝ → E) (δSec : ℝ) (Uloop : Set E)
    (N : ℕ) (r₀ : ℝ) (W_N : Set P) (ωTilde : ℝ → P)
    (γMulti : ℝ → ℝ → E) (tCross : ℝ → Fin (2 * N + 1) → ℝ) :
    IsSandstedeNFrontBranch Ω W ωStar F X₁ X₂ lam2₁ lam3₁ lam2₂ lam3₂
        γf γb δSec Uloop N r₀ W_N ωTilde γMulti tCross =
      (0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ∈ W_N ∧
        ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
        Tendsto ωTilde (𝓝[>] 0) (𝓝 ωStar) ∧
        (∀ r ∈ Ioo 0 r₀,
          ωTilde r ∈ W_N ∧
          Set.range (γMulti r) ⊆ Uloop ∧
          tCross r 0 = 0 ∧
          IsNFrontBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
            (localOrthoSection (γf 0) (deriv γf 0) δSec)
            (localOrthoSection (γb 0) (deriv γb 0) δSec)
            N (γMulti r) (tCross r)) ∧
        (∀ (ω : P) (γ : ℝ → E) (t : Fin (2 * N + 1) → ℝ),
          ω ∈ W_N → Set.range γ ⊆ Uloop →
          IsNFrontBetween (fun x ↦ F (x, ω)) Ω (X₁ ω) (X₂ ω)
            (localOrthoSection (γf 0) (deriv γf 0) δSec)
            (localOrthoSection (γb 0) (deriv γb 0) δSec) N γ t →
          ∃! r : ℝ, r ∈ Ioo 0 r₀ ∧ ω = ωTilde r ∧
            ∀ ξ : ℝ, γ ξ = γMulti r (ξ - t 0)) ∧
        ∀ k : Fin N,
          Tendsto
            (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ), by omega⟩ / (-Real.log r))
            (𝓝[>] 0)
            (𝓝 (1 / (-lam2₂))) ∧
          Tendsto
            (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ) + 1, by omega⟩ / (-Real.log r))
            (𝓝[>] 0)
            (𝓝 (((-lam3₂ / lam2₂) +
              sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) / (-lam2₁)))) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsSandstedeNFrontBranch`. -/
@[grind =]
theorem isSandstedeNFrontBranch_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ω : Set E} {W : Set P} {ωStar : P} {F : E × P → E} {X₁ X₂ : P → E}
    {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ} {γf γb : ℝ → E} {δSec : ℝ} {Uloop : Set E}
    {N : ℕ} {r₀ : ℝ} {W_N : Set P} {ωTilde : ℝ → P}
    {γMulti : ℝ → ℝ → E} {tCross : ℝ → Fin (2 * N + 1) → ℝ} :
    IsSandstedeNFrontBranch Ω W ωStar F X₁ X₂ lam2₁ lam3₁ lam2₂ lam3₂
        γf γb δSec Uloop N r₀ W_N ωTilde γMulti tCross ↔
      0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ∈ W_N ∧
        ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
        Tendsto ωTilde (𝓝[>] 0) (𝓝 ωStar) ∧
        (∀ r ∈ Ioo 0 r₀,
          ωTilde r ∈ W_N ∧
          Set.range (γMulti r) ⊆ Uloop ∧
          tCross r 0 = 0 ∧
          IsNFrontBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
            (localOrthoSection (γf 0) (deriv γf 0) δSec)
            (localOrthoSection (γb 0) (deriv γb 0) δSec)
            N (γMulti r) (tCross r)) ∧
        (∀ (ω : P) (γ : ℝ → E) (t : Fin (2 * N + 1) → ℝ),
          ω ∈ W_N → Set.range γ ⊆ Uloop →
          IsNFrontBetween (fun x ↦ F (x, ω)) Ω (X₁ ω) (X₂ ω)
            (localOrthoSection (γf 0) (deriv γf 0) δSec)
            (localOrthoSection (γb 0) (deriv γb 0) δSec) N γ t →
          ∃! r : ℝ, r ∈ Ioo 0 r₀ ∧ ω = ωTilde r ∧
            ∀ ξ : ℝ, γ ξ = γMulti r (ξ - t 0)) ∧
        ∀ k : Fin N,
          Tendsto
            (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ), by omega⟩ / (-Real.log r))
            (𝓝[>] 0)
            (𝓝 (1 / (-lam2₂))) ∧
          Tendsto
            (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ) + 1, by omega⟩ / (-Real.log r))
            (𝓝[>] 0)
            (𝓝 (((-lam3₂ / lam2₂) +
              sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) / (-lam2₁))) :=
  Iff.rfl

/-- For a swapped $N$-front branch connecting $X_2$ to $X_1$ relative to $(\Sigma_b, \Sigma_f)$,
every profile $\gamma_{\mathrm{multi}}(r)$ ($r \in (0, r_0)$) is an $N$-back between $X_1$ and
$X_2$ relative to $(\Sigma_f, \Sigma_b)$. -/
theorem IsSandstedeNFrontBranch.isNBackBetween_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ω : Set E} {W : Set P} {ωStar : P} {F : E × P → E} {X₁ X₂ : P → E}
    {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ} {γf γb : ℝ → E} {δSec : ℝ} {Uloop : Set E}
    {N : ℕ} {r₀ : ℝ} {W_N : Set P} {ωTilde : ℝ → P}
    {γMulti : ℝ → ℝ → E} {tCross : ℝ → Fin (2 * N + 1) → ℝ}
    (h : IsSandstedeNFrontBranch Ω W ωStar F X₂ X₁ lam2₂ lam3₂ lam2₁ lam3₁
      γb γf δSec Uloop N r₀ W_N ωTilde γMulti tCross)
    {r : ℝ} (hr : r ∈ Ioo 0 r₀) :
    IsNBackBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
      (localOrthoSection (γf 0) (deriv γf 0) δSec)
      (localOrthoSection (γb 0) (deriv γb 0) δSec)
      N (γMulti r) (tCross r) := by
  rcases h with ⟨_, _, _, _, _, _, hFront, _, _⟩
  exact isNBackBetween_iff.mpr (hFront r hr).2.2.2

/-- Spectral asymptotics and exhaustion predicate along a Sandstede $N$-front branch inside
$U_{\delta_*}(0) = \{\lambda \in \mathbb{C} \mid \|\lambda\| < \delta_*\}$: $a_{\mathrm{odd}}(k)$
and $a_{\mathrm{even}}(k)$ share the signs of $M_b$ and $M_f$ respectively, $\lambda_{2k}(r)/r
\to a_{\mathrm{odd}}(k)$, $\lambda_{2k+1}(r)/r^{\beta_2 + \eta_{k+1}} \to a_{\mathrm{even}}(k)$,
$\lambda_{2N}(r) = 0$ is the geometrically simple translational eigenmode, all $2N$ interaction
eigenvalues are nonzero, and every bounded $C^1$ generalized eigenpair in $U_{\delta_*}(0)$
coincides with one of the $2N + 1$ eigenvalues. -/
@[expose] def IsSandstedeSpectralBranch
    (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (lam2₁ lam3₁ lam2₂ lam3₂ δStar : ℝ) (N : ℕ) (r₀ : ℝ)
    (ωTilde : ℝ → ℝ × ℝ) (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (aOdd aEven : Fin N → ℝ)
    (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
    (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)) : Prop :=
  (∀ k : Fin N,
    0 < aOdd k * (∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
    0 < aEven k * (∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
    Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ), by omega⟩ / (r : ℂ))
      (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
    Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ) + 1, by omega⟩ /
      (((r ^ ((-lam3₂ / lam2₂) +
        sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
  ∀ r ∈ Ioo 0 r₀,
    lamEig r ⟨2 * N, by omega⟩ = 0 ∧
    YEig r ⟨2 * N, by omega⟩ = realToComplexThree ∘ deriv (γMulti r) ∧
    (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → lamEig r i ≠ 0) ∧
    (∀ i : Fin (2 * N + 1),
      ‖lamEig r i‖ < δStar ∧
      IsBoundedGenEigenpair
        (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
        (fun ξ ↦ B (γMulti r ξ, ωTilde r))
        (lamEig r i) (YEig r i)) ∧
    ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
      ‖lam‖ < δStar →
      IsBoundedGenEigenpair
        (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
        (fun ξ ↦ B (γMulti r ξ, ωTilde r)) lam Y →
      (∃ i : Fin (2 * N + 1), lam = lamEig r i) ∧
        (lam = 0 → ∃ c : ℂ, Y = fun ξ ↦ c • realToComplexThree (deriv (γMulti r) ξ))

/-- Definitional equality for `PaperLib.Dynamics.IsSandstedeSpectralBranch`. -/
lemma isSandstedeSpectralBranch_def
    (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (lam2₁ lam3₁ lam2₂ lam3₂ δStar : ℝ) (N : ℕ) (r₀ : ℝ)
    (ωTilde : ℝ → ℝ × ℝ) (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (aOdd aEven : Fin N → ℝ)
    (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
    (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)) :
    IsSandstedeSpectralBranch ωStar F γf γb ψf ψb B lam2₁ lam3₁ lam2₂ lam3₂ δStar
        N r₀ ωTilde γMulti aOdd aEven lamEig YEig =
      ((∀ k : Fin N,
        0 < aOdd k * (∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
        0 < aEven k * (∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
        Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ), by omega⟩ / (r : ℂ))
          (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
        Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ) + 1, by omega⟩ /
          (((r ^ ((-lam3₂ / lam2₂) +
            sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
      ∀ r ∈ Ioo 0 r₀,
        lamEig r ⟨2 * N, by omega⟩ = 0 ∧
        YEig r ⟨2 * N, by omega⟩ = realToComplexThree ∘ deriv (γMulti r) ∧
        (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → lamEig r i ≠ 0) ∧
        (∀ i : Fin (2 * N + 1),
          ‖lamEig r i‖ < δStar ∧
          IsBoundedGenEigenpair
            (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
            (fun ξ ↦ B (γMulti r ξ, ωTilde r))
            (lamEig r i) (YEig r i)) ∧
        ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
          ‖lam‖ < δStar →
          IsBoundedGenEigenpair
            (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
            (fun ξ ↦ B (γMulti r ξ, ωTilde r)) lam Y →
          (∃ i : Fin (2 * N + 1), lam = lamEig r i) ∧
            (lam = 0 →
              ∃ c : ℂ, Y = fun ξ ↦ c • realToComplexThree (deriv (γMulti r) ξ))) := rfl

/-- Characterization of `PaperLib.Dynamics.IsSandstedeSpectralBranch`. -/
@[grind =]
theorem isSandstedeSpectralBranch_iff
    {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {lam2₁ lam3₁ lam2₂ lam3₂ δStar : ℝ} {N : ℕ} {r₀ : ℝ}
    {ωTilde : ℝ → ℝ × ℝ} {γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {aOdd aEven : Fin N → ℝ}
    {lamEig : ℝ → Fin (2 * N + 1) → ℂ}
    {YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)} :
    IsSandstedeSpectralBranch ωStar F γf γb ψf ψb B lam2₁ lam3₁ lam2₂ lam3₂ δStar
        N r₀ ωTilde γMulti aOdd aEven lamEig YEig ↔
      (∀ k : Fin N,
        0 < aOdd k * (∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) ∧
        0 < aEven k * (∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) ∧
        Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ), by omega⟩ / (r : ℂ))
          (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
        Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ) + 1, by omega⟩ /
          (((r ^ ((-lam3₂ / lam2₂) +
            sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
      ∀ r ∈ Ioo 0 r₀,
        lamEig r ⟨2 * N, by omega⟩ = 0 ∧
        YEig r ⟨2 * N, by omega⟩ = realToComplexThree ∘ deriv (γMulti r) ∧
        (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → lamEig r i ≠ 0) ∧
        (∀ i : Fin (2 * N + 1),
          ‖lamEig r i‖ < δStar ∧
          IsBoundedGenEigenpair
            (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
            (fun ξ ↦ B (γMulti r ξ, ωTilde r))
            (lamEig r i) (YEig r i)) ∧
        ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
          ‖lam‖ < δStar →
          IsBoundedGenEigenpair
            (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
            (fun ξ ↦ B (γMulti r ξ, ωTilde r)) lam Y →
          (∃ i : Fin (2 * N + 1), lam = lamEig r i) ∧
            (lam = 0 → ∃ c : ℂ, Y = fun ξ ↦ c • realToComplexThree (deriv (γMulti r) ξ)) :=
  Iff.rfl

/-! ### Sandstede existence, spectral asymptotics, and stability pillars -/

/-- **Sandstede's Spectral Asymptotics Theorem for $N$-Fronts** (Sandstede 1998, *SIAM J. Math.
Anal.* **29**(1), 183–207, Theorem 2):

Under `IsSandstedeTwistedLoop` and `IsSandstedeNonzeroMassOperator` ($M_f \neq 0, M_b \neq 0$),
there exist a spectral radius $\delta_* > 0$ independent of $N$ and transverse sections
(`IsTransverseLoopSections`) such that for every integer $N \ge 1$ the bifurcating $N$-front branch
(`IsSandstedeNFrontBranch`) admits $2N + 1$ generalized eigenpairs inside $U_{\delta_*}(0)$
satisfying `IsSandstedeSpectralBranch`. -/
megatheorem sandstede_nFront_spectral_asymptotics
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus)
    (hMass : IsSandstedeNonzeroMassOperator Ω W ωStar γf γb ψf ψb B) :
    ∃ (δSec δStar : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
      0 < δStar ∧
      IsTransverseLoopSections Ω F ωStar γf γb δSec Uloop ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin (2 * N + 1) → ℝ)
          (aOdd aEven : Fin N → ℝ)
          (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
          (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)),
          IsSandstedeNFrontBranch Ω W ωStar F X₁ X₂ lam2₁ lam3₁ lam2₂ lam3₂
            γf γb δSec Uloop N r₀ W_N ωTilde γMulti tCross ∧
          IsSandstedeSpectralBranch ωStar F γf γb ψf ψb B lam2₁ lam3₁ lam2₂ lam3₂ δStar
            N r₀ ωTilde γMulti aOdd aEven lamEig YEig

private lemma locallyLipschitzOn_of_contDiffOn_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    LocallyLipschitzOn Ω v := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hlip := (hv.mono hball).locallyLipschitzOn (convex_ball x r) (Metric.mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)] at hlip
  obtain ⟨K, t, ht, hK⟩ := hlip
  exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

private lemma isODEIntegralCurveOn_eq_of_eq_at {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {γ₁ γ₂ : ℝ → E} {t₀ : ℝ}
    (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hγ₁ : IsODEIntegralCurveOn v Ω γ₁) (hγ₂ : IsODEIntegralCurveOn v Ω γ₂)
    (h₀ : γ₁ t₀ = γ₂ t₀) (t : ℝ) : γ₁ t = γ₂ t := by
  let a : ℝ := min t₀ t - 1
  let b : ℝ := max t₀ t + 1
  have ht₀ : t₀ ∈ Ioo a b := ⟨by grind, by grind⟩
  have ht : t ∈ Icc a b := ⟨by grind, by grind⟩
  let S : Set E := γ₁ '' Icc a b ∪ γ₂ '' Icc a b
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image hγ₁.continuous).union (isCompact_Icc.image hγ₂.continuous)
  have hS_sub : S ⊆ Ω := by
    rintro x (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩)
    · exact hγ₁.1 s
    · exact hγ₂.1 s
  obtain ⟨K, hK⟩ :=
    ((locallyLipschitzOn_of_contDiffOn_isOpen hΩ hv).mono hS_sub).exists_lipschitzOnWith_of_compact
      hS_comp
  have heq : EqOn γ₁ γ₂ (Icc a b) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ ↦ v) (s := fun _ ↦ S) (K := K)
      (fun _ _ ↦ hK) ht₀ hγ₁.continuous.continuousOn (fun s _ ↦ hγ₁.2 s)
      (fun s hs ↦ Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩) hγ₂.continuous.continuousOn
      (fun s _ ↦ hγ₂.2 s) (fun s hs ↦ Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩) h₀
  exact heq ht

private lemma isHeteroclinicConnectionOn_props {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {xMinus xPlus : E} {γ : ℝ → E}
    (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    (∀ ξ : ℝ, deriv γ ξ ≠ 0) ∧ (∀ ξ : ℝ, γ ξ ≠ xMinus ∧ γ ξ ≠ xPlus) ∧ Injective γ := by
  have hderiv_ne : ∀ ξ : ℝ, deriv γ ξ ≠ 0 := by
    intro ξ hzero
    have hv₀ : v (γ ξ) = 0 := by
      rw [← hγ.isODEIntegralCurveOn.deriv_eq ξ]
      exact hzero
    have hconst : IsODEIntegralCurveOn v Ω (fun _ : ℝ ↦ γ ξ) :=
      ⟨fun _ ↦ hγ.isODEIntegralCurveOn.1 ξ, fun t ↦ by
        rw [hv₀]
        exact hasDerivAt_const t (γ ξ)⟩
    have hγ_eq : ∀ t : ℝ, γ t = γ ξ :=
      isODEIntegralCurveOn_eq_of_eq_at (t₀ := ξ) hΩ hv hγ.isODEIntegralCurveOn hconst rfl
    have hderiv_zero : deriv γ = 0 := by
      funext t
      have hfun : γ = fun _ : ℝ ↦ γ ξ := funext hγ_eq
      rw [hfun, deriv_const]
      rfl
    exact hγ.deriv_ne_zero hderiv_zero
  have hend_zero : v xMinus = 0 ∧ v xPlus = 0 := hγ.eq_zero_endpoints hv.continuousOn
  have hne_end : ∀ ξ : ℝ, γ ξ ≠ xMinus ∧ γ ξ ≠ xPlus := by
    intro ξ
    refine ⟨fun h ↦ hderiv_ne ξ ?_, fun h ↦ hderiv_ne ξ ?_⟩
    · rw [hγ.isODEIntegralCurveOn.deriv_eq ξ, h, hend_zero.1]
    · rw [hγ.isODEIntegralCurveOn.deriv_eq ξ, h, hend_zero.2]
  have hinj : Injective γ := by
    intro ξ₁ ξ₂ hEq
    by_contra hne
    have hper : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, γ (t + T) = γ t := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨ξ₂ - ξ₁, sub_pos.mpr hlt, isODEIntegralCurveOn_eq_of_eq_at (t₀ := ξ₁) hΩ hv
          (hγ.isODEIntegralCurveOn.shift (ξ₂ - ξ₁)) hγ.isODEIntegralCurveOn ?_⟩
        simpa [add_sub_cancel] using hEq.symm
      · refine ⟨ξ₁ - ξ₂, sub_pos.mpr hgt, isODEIntegralCurveOn_eq_of_eq_at (t₀ := ξ₂) hΩ hv
          (hγ.isODEIntegralCurveOn.shift (ξ₁ - ξ₂)) hγ.isODEIntegralCurveOn ?_⟩
        simpa [add_sub_cancel] using hEq
    obtain ⟨T, hT_pos, hT⟩ := hper
    have hiter : ∀ n : ℕ, γ ((n : ℝ) * T) = γ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        rw [add_mul, one_mul, hT, ih]
    have hlim : Tendsto (fun n : ℕ ↦ γ ((n : ℝ) * T)) atTop (𝓝 xPlus) :=
      hγ.2.2.2.2.2.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos)
    have hconst_lim : Tendsto (fun _ : ℕ ↦ γ 0) atTop (𝓝 xPlus) := hlim.congr hiter
    exact (hne_end 0).2 (tendsto_nhds_unique tendsto_const_nhds hconst_lim)
  exact ⟨hderiv_ne, hne_end, hinj⟩

private lemma exists_ball_avoiding_tail_and_other {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {xMinus xPlus : E} {γ γ' : ℝ → E} {ξ₀ δ : ℝ}
    (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ)
    (hγ' : IsHeteroclinicConnectionOn v Ω xPlus xMinus γ')
    (hdisj : Disjoint (Set.range γ) (Set.range γ')) (hinj : Injective γ)
    (hne : γ ξ₀ ≠ xMinus ∧ γ ξ₀ ≠ xPlus) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ ξ : ℝ, γ ξ ∈ Metric.ball (γ ξ₀) R → ξ ∈ Ioo (ξ₀ - δ) (ξ₀ + δ)) ∧
      (∀ ξ : ℝ, γ' ξ ∉ Metric.ball (γ ξ₀) R) := by
  set dM : ℝ := dist xMinus (γ ξ₀) / 2 with hdM_def
  set dP : ℝ := dist xPlus (γ ξ₀) / 2 with hdP_def
  have hdM : 0 < dM := half_pos (dist_pos.mpr hne.1.symm)
  have hdP : 0 < dP := half_pos (dist_pos.mpr hne.2.symm)
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atBot.mp (hγ.2.2.2.2.1.eventually (Metric.ball_mem_nhds xMinus hdM))
  obtain ⟨M₂, hM₂⟩ :=
    eventually_atTop.mp (hγ.2.2.2.2.2.eventually (Metric.ball_mem_nhds xPlus hdP))
  let I_mid : Set ℝ := Icc (min M₁ (ξ₀ - δ)) (ξ₀ - δ) ∪ Icc (ξ₀ + δ) (max M₂ (ξ₀ + δ))
  let K_mid : Set E := γ '' I_mid
  have hK_closed : IsClosed K_mid :=
    ((isCompact_Icc.union isCompact_Icc).image hγ.isODEIntegralCurveOn.continuous).isClosed
  have hnot_K : γ ξ₀ ∉ K_mid := by
    rintro ⟨ξ, hξ, hEq⟩
    have hξ_eq : ξ = ξ₀ := hinj hEq
    subst hξ_eq
    rcases hξ with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  have hnot_other : γ ξ₀ ∉ closure (Set.range γ') := by
    rw [hγ'.closure_range_eq]
    rintro (hr | (hP | hM))
    · exact Set.disjoint_left.mp hdisj ⟨ξ₀, rfl⟩ hr
    · exact hne.2 hP
    · exact hne.1 hM
  have hopen : IsOpen (K_mid ∪ closure (Set.range γ'))ᶜ :=
    (hK_closed.union isClosed_closure).isOpen_compl
  have hmem_open : γ ξ₀ ∈ (K_mid ∪ closure (Set.range γ'))ᶜ := fun h ↦ by
    rcases h with hK | hC
    · exact hnot_K hK
    · exact hnot_other hC
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hopen (γ ξ₀) hmem_open
  refine ⟨min r₁ (min dM dP), lt_min hr₁ (lt_min hdM hdP), ?_, ?_⟩
  · intro ξ hball
    have hdist : dist (γ ξ) (γ ξ₀) < min r₁ (min dM dP) := hball
    have hr₁_lt : γ ξ ∈ Metric.ball (γ ξ₀) r₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))
    have hdM_lt : dist (γ ξ) (γ ξ₀) < dM :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hdP_lt : dist (γ ξ) (γ ξ₀) < dP :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor
    · by_contra hle
      push Not at hle
      by_cases hM : ξ ≤ M₁
      · have htri : dist xMinus (γ ξ₀) ≤ dist xMinus (γ ξ) + dist (γ ξ) (γ ξ₀) :=
          dist_triangle _ _ _
        have hlt : dist xMinus (γ ξ) < dM := by
          rw [dist_comm]
          exact hM₁ ξ hM
        linarith [hdM_def]
      · have hmemK : γ ξ ∈ K_mid :=
          ⟨ξ, Or.inl ⟨le_trans (min_le_left _ _) (le_of_not_ge hM), hle⟩, rfl⟩
        exact hball₁ hr₁_lt (Or.inl hmemK)
    · by_contra hge
      push Not at hge
      by_cases hM : M₂ ≤ ξ
      · have htri : dist xPlus (γ ξ₀) ≤ dist xPlus (γ ξ) + dist (γ ξ) (γ ξ₀) :=
          dist_triangle _ _ _
        have hlt : dist xPlus (γ ξ) < dP := by
          rw [dist_comm]
          exact hM₂ ξ hM
        linarith [hdP_def]
      · have hmemK : γ ξ ∈ K_mid :=
          ⟨ξ, Or.inr ⟨hge, le_trans (le_of_not_ge hM) (le_max_left _ _)⟩, rfl⟩
        exact hball₁ hr₁_lt (Or.inl hmemK)
  · intro ξ hball
    have hr₁_lt : γ' ξ ∈ Metric.ball (γ ξ₀) r₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hball) (min_le_left _ _))
    exact hball₁ hr₁_lt (Or.inr (subset_closure ⟨ξ, rfl⟩))

private lemma exists_smooth_localized_rankOne_op {v : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3)} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {xMinus xPlus : EuclideanSpace ℝ (Fin 3)} {γ γ' ψ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ)
    (hγ' : IsHeteroclinicConnectionOn v Ω xPlus xMinus γ')
    (hdisj : Disjoint (Set.range γ) (Set.range γ'))
    (hψ_ne : ψ ≠ 0) (hψ_cont : Continuous ψ) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 3 L ∧
      (∀ ξ : ℝ, L (γ' ξ) = 0) ∧
      Integrable (fun ξ : ℝ ↦ ⟪ψ ξ, L (γ ξ) (deriv γ ξ)⟫) ∧
      0 < ∫ ξ : ℝ, ⟪ψ ξ, L (γ ξ) (deriv γ ξ)⟫ := by
  obtain ⟨hderiv_ne, hne_end, hinj⟩ := isHeteroclinicConnectionOn_props hΩ hv hγ
  obtain ⟨ξ₀, hψ₀⟩ : ∃ ξ₀ : ℝ, ψ ξ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ_ne (funext h)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (innerSL ℝ (deriv γ ξ₀)).smulRight (ψ ξ₀)
  let g : ℝ → ℝ := fun ξ ↦ ⟪ψ ξ, A (deriv γ ξ)⟫
  have hderiv_cont : Continuous (deriv γ) := by
    have hEq : deriv γ = fun ξ ↦ v (γ ξ) := funext hγ.isODEIntegralCurveOn.deriv_eq
    rw [hEq]
    exact hv.continuousOn.comp_continuous hγ.isODEIntegralCurveOn.continuous
      hγ.isODEIntegralCurveOn.1
  have hg_cont : Continuous g := hψ_cont.inner (A.continuous.comp hderiv_cont)
  have hg₀ : 0 < g ξ₀ := by
    change 0 < ⟪ψ ξ₀, ⟪deriv γ ξ₀, deriv γ ξ₀⟫ • ψ ξ₀⟫
    rw [inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (hderiv_ne ξ₀)))
      (sq_pos_of_pos (norm_pos_iff.mpr hψ₀))
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg_cont) ξ₀ hg₀
  obtain ⟨R, hR, hball_in, hball_out⟩ :=
    exists_ball_avoiding_tail_and_other hγ hγ' hdisj hinj (hne_end ξ₀) hδ
  let φ : ContDiffBump (γ ξ₀) := ⟨R / 2, R, by linarith, by linarith⟩
  let L : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x ↦ φ x • A
  have hL_smooth : ContDiff ℝ 3 L := (φ.contDiff (n := (3 : ℕ))).smul contDiff_const
  have hL_zero : ∀ ξ : ℝ, L (γ' ξ) = 0 := by
    intro ξ
    have hnot_supp : γ' ξ ∉ Function.support φ := by
      rw [φ.support_eq]
      exact hball_out ξ
    have hφ0 : φ (γ' ξ) = 0 := by simpa [Function.mem_support] using hnot_supp
    simp [L, hφ0]
  let h : ℝ → ℝ := fun ξ ↦ ⟪ψ ξ, L (γ ξ) (deriv γ ξ)⟫
  have hh_eq : ∀ ξ : ℝ, h ξ = φ (γ ξ) * g ξ := by
    intro ξ
    change ⟪ψ ξ, (φ (γ ξ) • A) (deriv γ ξ)⟫ = φ (γ ξ) * ⟪ψ ξ, A (deriv γ ξ)⟫
    rw [smul_apply, inner_smul_right]
  have hh_cont : Continuous h := by
    rw [show h = fun ξ ↦ φ (γ ξ) * g ξ from funext hh_eq]
    exact (φ.continuous.comp hγ.isODEIntegralCurveOn.continuous).mul hg_cont
  have hh_nonneg : 0 ≤ h := by
    intro ξ
    rw [Pi.zero_apply, hh_eq ξ]
    by_cases hmem : γ ξ ∈ Metric.ball (γ ξ₀) R
    · have hIoo : ξ ∈ Ioo (ξ₀ - δ) (ξ₀ + δ) := hball_in ξ hmem
      have hdist : dist ξ ξ₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
      exact mul_nonneg φ.nonneg (le_of_lt (hδ_pos hdist))
    · have hφ0 : φ (γ ξ) = 0 := by
        have hnot : γ ξ ∉ Function.support φ := by
          rw [φ.support_eq]
          exact hmem
        simpa [Function.mem_support] using hnot
      simp [hφ0]
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ξ₀ - δ) (b := ξ₀ + δ))
      ?_
    intro ξ hξ
    rw [Function.mem_support, hh_eq ξ] at hξ
    have hφ_ne : φ (γ ξ) ≠ 0 := left_ne_zero_of_mul hξ
    have hmem : γ ξ ∈ Metric.ball (γ ξ₀) R := by
      rw [← φ.support_eq]
      exact hφ_ne
    exact Ioo_subset_Icc_self (hball_in ξ hmem)
  have hh_int : Integrable h := hh_cont.integrable_of_hasCompactSupport hh_supp
  have hh₀_pos : 0 < h ξ₀ := by
    rw [hh_eq ξ₀, φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), one_mul]
    exact hg₀
  have hh_int_pos : 0 < ∫ ξ : ℝ, h ξ :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hh_cont hh_int hh_nonneg
      (ne_of_gt hh₀_pos)
  exact ⟨L, hL_smooth, hL_zero, hh_int, hh_int_pos⟩

private lemma exists_isSandstedeNonzeroMassOperator_of_twistedLoop
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)}
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus) :
    ∃ B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      IsSandstedeNonzeroMassOperator Ω W ωStar γf γb ψf ψb B := by
  rcases hLoop with ⟨hΩ, _, hωStar, hF, _, _, _, _, _, hγf, hγb, hdisj,
    hψf_ne, _, hψf_adj, hψb_ne, _, hψb_adj, _, _⟩
  have hv : ContDiffOn ℝ 1 (fun x ↦ F (x, ωStar)) Ω :=
    (hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx ↦ ⟨hx, hωStar⟩)).of_le
      (by norm_num)
  have hψf_cont : Continuous ψf := by
    rcases hψf_adj with ⟨ψf', hψf', _⟩
    exact continuous_iff_continuousAt.mpr fun ξ ↦ (hψf' ξ).continuousAt
  have hψb_cont : Continuous ψb := by
    rcases hψb_adj with ⟨ψb', hψb', _⟩
    exact continuous_iff_continuousAt.mpr fun ξ ↦ (hψb' ξ).continuousAt
  obtain ⟨Lf, hLf_smooth, hLf_zero_b, hLf_int, hLf_pos⟩ :=
    exists_smooth_localized_rankOne_op hΩ hv hγf hγb hdisj hψf_ne hψf_cont
  obtain ⟨Lb, hLb_smooth, hLb_zero_f, hLb_int, hLb_pos⟩ :=
    exists_smooth_localized_rankOne_op hΩ hv hγb hγf hdisj.symm hψb_ne hψb_cont
  let B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun p ↦ Lf p.1 + Lb p.1
  have hB_smooth : ContDiffOn ℝ 3 B (Ω ×ˢ W) :=
    ((hLf_smooth.comp contDiff_fst).add (hLb_smooth.comp contDiff_fst)).contDiffOn
  have hf_eq : (fun ξ : ℝ ↦ ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫) =
      fun ξ : ℝ ↦ ⟪ψf ξ, Lf (γf ξ) (deriv γf ξ)⟫ := by
    funext ξ
    simp [B, hLb_zero_f ξ]
  have hb_eq : (fun ξ : ℝ ↦ ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫) =
      fun ξ : ℝ ↦ ⟪ψb ξ, Lb (γb ξ) (deriv γb ξ)⟫ := by
    funext ξ
    simp [B, hLf_zero_b ξ]
  refine ⟨B, hB_smooth, ?_, ?_, ?_, ?_⟩
  · rw [hf_eq]
    exact hLf_int
  · rw [hb_eq]
    exact hLb_int
  · rw [hf_eq]
    exact ne_of_gt hLf_pos
  · rw [hb_eq]
    exact ne_of_gt hLb_pos

/-- **Sandstede's $N$-Front Existence, Local Uniqueness, and Return-Time Asymptotics Theorem**
(Sandstede 1998, *SIAM J. Math. Anal.* **29**(1), 183–207, Theorem 1):

Given a three-dimensional two-parameter vector field satisfying `IsSandstedeTwistedLoop`, there
exist a section radius $\delta_{\mathrm{sec}} > 0$ and an open loop neighborhood $U_{\mathrm{loop}}
\subseteq \Omega$ supporting disjoint, transverse local orthogonal Poincaré sections $\Sigma_f,
\Sigma_b \subseteq U_{\mathrm{loop}}$ (`IsTransverseLoopSections`) such that for every integer $N
\ge 1$ there exists a bifurcating $N$-front branch (`IsSandstedeNFrontBranch`) uniquely
parameterizing (up to time shift) all $N$-fronts in $U_{\mathrm{loop}}$ near $\omega^*$ and
obeying Sandstede's even and odd logarithmic return-time asymptotics. Deduced directly from
`sandstede_nFront_spectral_asymptotics` via an auxiliary bump-localized mass operator satisfying
`IsSandstedeNonzeroMassOperator`. -/
@[megatheorem_corollary]
theorem sandstede_nFront_existence_and_return_asymptotics
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3))
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus) :
    ∃ (δSec : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
      IsTransverseLoopSections Ω F ωStar γf γb δSec Uloop ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin (2 * N + 1) → ℝ),
          IsSandstedeNFrontBranch Ω W ωStar F X₁ X₂ lam2₁ lam3₁ lam2₂ lam3₂
            γf γb δSec Uloop N r₀ W_N ωTilde γMulti tCross := by
  obtain ⟨B, hMass⟩ := exists_isSandstedeNonzeroMassOperator_of_twistedLoop hLoop
  obtain ⟨δSec, _, Uloop, _, hSec, hBranch⟩ :=
    sandstede_nFront_spectral_asymptotics Ω W ωStar F X₁ X₂
      lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ γf γb ψf ψb
      vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus B hLoop hMass
  refine ⟨δSec, Uloop, hSec, fun N hN ↦ ?_⟩
  obtain ⟨r₀, W_N, ωTilde, γMulti, tCross, _, _, _, _, hNF, _⟩ := hBranch N hN
  exact ⟨r₀, W_N, ωTilde, γMulti, tCross, hNF⟩

/-- **$N$-Back Existence, Local Uniqueness, and Return-Time Asymptotics**: applying equilibrium- and
pulse-swap symmetry (`IsSandstedeTwistedLoop.symm`) to
`sandstede_nFront_existence_and_return_asymptotics` yields transverse loop sections and locally
unique $C^1$ parameter curves of $N$-backs between $X_1$ and $X_2$ with swapped Shilnikov
return-time asymptotics. -/
@[megatheorem_corollary]
theorem sandstede_nBack_existence_and_return_asymptotics
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3))
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus) :
    ∃ (δSec : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
      IsTransverseLoopSections Ω F ωStar γb γf δSec Uloop ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin (2 * N + 1) → ℝ),
          IsSandstedeNFrontBranch Ω W ωStar F X₂ X₁ lam2₂ lam3₂ lam2₁ lam3₁
            γb γf δSec Uloop N r₀ W_N ωTilde γMulti tCross :=
  sandstede_nFront_existence_and_return_asymptotics Ω W ωStar F X₂ X₁
    lam1₂ lam2₂ lam3₂ lam1₁ lam2₁ lam3₁ γb γf ψb ψf
    vbMinus vfPlus vfMinus vbPlus wbPlus wfMinus wfPlus wbMinus hLoop.symm

/-- **Odd-to-Even Return-Time Ratio Asymptotics for $N$-Fronts**: along the $N$-front family of
`sandstede_nFront_existence_and_return_asymptotics`, the ratio of the $(2k + 1)$-st to the $2k$-th
inter-crossing flight time converges as $r \to 0^+$ to `sandstedeReturnRatio lam2₁ lam3₁ lam2₂
lam3₂ N k`, which is strictly positive and strictly decreasing in $k$. -/
@[megatheorem_corollary]
theorem sandstede_nFront_return_ratio_tendsto
    (N : ℕ) (hN : 1 ≤ N)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3))
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus) :
    ∃ (δSec r₀ : ℝ) (ωTilde : ℝ → ℝ × ℝ)
      (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
      (tCross : ℝ → Fin (2 * N + 1) → ℝ),
      0 < δSec ∧ 0 < r₀ ∧
      (∀ r ∈ Ioo 0 r₀, ωTilde r ∈ W ∧
        IsNFrontBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
          (localOrthoSection (γf 0) (deriv γf 0) δSec)
          (localOrthoSection (γb 0) (deriv γb 0) δSec)
          N (γMulti r) (tCross r)) ∧
      StrictAntiOn (sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N) (Set.Iio N) ∧
      ∀ k : Fin N,
        0 < sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k ∧
        Tendsto
          (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ) + 1, by omega⟩ /
            interCrossingTime (tCross r) ⟨2 * (k : ℕ), by omega⟩)
          (𝓝[>] 0)
          (𝓝 (sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k)) := by
  obtain ⟨δSec, Uloop, hSec, hAll⟩ :=
    sandstede_nFront_existence_and_return_asymptotics Ω W ωStar F X₁ X₂
      lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ γf γb ψf ψb
      vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus hLoop
  obtain ⟨r₀, W_N, ωTilde, γMulti, tCross, hBranch⟩ := hAll N hN
  rcases hSec with ⟨hδSec, _⟩
  rcases hBranch with ⟨hr₀, _, hWN_sub, _, _, _, hFront, _, hTimes⟩
  have hS₁ := hLoop.2.2.2.2.2.2.2.1
  have hS₂ := hLoop.2.2.2.2.2.2.2.2.1
  have h2₁ : lam2₁ < 0 := hS₁.2.1
  have h3₁ : 0 < lam3₁ := hS₁.2.2.1
  have hdom₁ : -lam2₁ < lam3₁ := hS₁.2.2.2.1
  have h2₂ : lam2₂ < 0 := hS₂.2.1
  have hdom₂ : -lam2₂ < lam3₂ := hS₂.2.2.2.1
  refine ⟨δSec, r₀, ωTilde, γMulti, tCross, hδSec, hr₀,
    fun r hr ↦ ⟨hWN_sub (hFront r hr).1, (hFront r hr).2.2.2⟩,
    strictAntiOn_sandstedeReturnRatio h2₁ hdom₁ h2₂ hdom₂ N, fun k ↦ ?_⟩
  refine ⟨sandstedeReturnRatio_pos h2₁ hdom₁ h2₂ hdom₂ k.isLt, ?_⟩
  rcases hTimes k with ⟨heven, hodd⟩
  rw [sandstedeEta_odd_factor_eq h2₁.ne h3₁.ne' k.isLt] at hodd
  have hden_ne : 1 / (-lam2₂) ≠ 0 := (div_pos zero_lt_one (neg_pos.mpr h2₂)).ne'
  have hquot := hodd.div heven hden_ne
  have hval : ((sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N k + 1) / lam3₁) /
      (1 / (-lam2₂)) = sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k := by
    rw [sandstedeReturnRatio_apply]
    have hne1 : lam3₁ ≠ 0 := h3₁.ne'
    have hne2 : -lam2₂ ≠ 0 := (neg_pos.mpr h2₂).ne'
    field_simp [hne1, hne2]
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hlog_neg : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hneg_log_ne : -Real.log r ≠ 0 := (neg_pos.mpr hlog_neg).ne'
  exact div_div_div_cancel_right₀ hneg_log_ne _ _

private lemma eventually_re_neg_of_tendsto_div_pos
    {f : ℝ → ℂ} {φ : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hφ : ∀ r > 0, 0 < φ r)
    (hlim : Tendsto (fun r : ℝ ↦ f r / (φ r : ℂ)) (𝓝[>] 0) (𝓝 (a : ℂ))) :
    ∀ᶠ r in 𝓝[>] 0, (f r).re < 0 := by
  have hre : Tendsto (fun r : ℝ ↦ (f r / (φ r : ℂ)).re) (𝓝[>] 0) (𝓝 a) :=
    ((Complex.continuous_re.tendsto (a : ℂ)).comp hlim).congr fun _ ↦ rfl
  filter_upwards [self_mem_nhdsWithin, hre.eventually (Iio_mem_nhds ha)] with r hr hlt
  have hr_pos : 0 < r := hr
  rw [Complex.div_ofReal_re] at hlt
  have hpos : 0 < φ r := hφ r hr_pos
  have := mul_lt_mul_of_pos_right hlt hpos
  rwa [div_mul_cancel₀ _ hpos.ne', zero_mul] at this

/-- **Spectral Stability Theorem for $N$-Fronts** ($M_f < 0$ and $M_b < 0$): under
`IsSandstedeTwistedLoop` and `IsSandstedeStableMassOperator`, there exists $\delta_* > 0$
independent of $N$ such that for every integer $N \ge 1$ and sufficiently small $r_0 > 0$:
* all $2N$ nontrivial asymptotic coefficients satisfy $a_{\mathrm{odd}}(k) < 0$ and
  $a_{\mathrm{even}}(k) < 0$;
* for every $r \in (0, r_0)$, all $2N$ nontrivial interaction eigenvalues $\lambda_i(r)$ ($i < 2N$)
  satisfy $\mathrm{Re}\,\lambda_i(r) < 0$, while $\lambda_{2N}(r) = 0$ is the translational mode;
* every bounded $C^1$ generalized eigenpair $(Y, \lambda)$ in $U_{\delta_*}(0)$ satisfies either
  $\lambda = 0$ (as a scalar multiple of
  $\iota_{\mathbb{C}} \circ \dot{\gamma}_{\mathrm{multi}}(r)$) or $\mathrm{Re}\,\lambda < 0$. -/
@[megatheorem_corollary]
theorem sandstede_nFront_spectral_stability
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus)
    (hMass : IsSandstedeStableMassOperator Ω W ωStar γf γb ψf ψb B) :
    ∃ (δSec δStar : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
      0 < δStar ∧
      IsTransverseLoopSections Ω F ωStar γf γb δSec Uloop ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin (2 * N + 1) → ℝ)
          (aOdd aEven : Fin N → ℝ)
          (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
          (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)),
          0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ∈ W_N ∧
          ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
          Tendsto ωTilde (𝓝[>] 0) (𝓝 ωStar) ∧
          (∀ r ∈ Ioo 0 r₀,
            ωTilde r ∈ W_N ∧
            Set.range (γMulti r) ⊆ Uloop ∧
            tCross r 0 = 0 ∧
            IsNFrontBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
              (localOrthoSection (γf 0) (deriv γf 0) δSec)
              (localOrthoSection (γb 0) (deriv γb 0) δSec)
              N (γMulti r) (tCross r)) ∧
          (∀ k : Fin N,
            Tendsto
              (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ), by omega⟩ / (-Real.log r))
              (𝓝[>] 0)
              (𝓝 (1 / (-lam2₂))) ∧
            Tendsto
              (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ) + 1, by omega⟩ / (-Real.log r))
              (𝓝[>] 0)
              (𝓝 (((-lam3₂ / lam2₂) +
                sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) / (-lam2₁)))) ∧
          (∀ k : Fin N,
            aOdd k < 0 ∧ aEven k < 0 ∧
            Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ), by omega⟩ / (r : ℂ))
              (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
            Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ) + 1, by omega⟩ /
              (((r ^ ((-lam3₂ / lam2₂) +
                sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N ((k : ℕ) + 1)) : ℝ) : ℂ)))
              (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
          ∀ r ∈ Ioo 0 r₀,
            lamEig r ⟨2 * N, by omega⟩ = 0 ∧
            YEig r ⟨2 * N, by omega⟩ = realToComplexThree ∘ deriv (γMulti r) ∧
            (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → (lamEig r i).re < 0) ∧
            (∀ i : Fin (2 * N + 1),
              ‖lamEig r i‖ < δStar ∧
              IsBoundedGenEigenpair
                (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
                (fun ξ ↦ B (γMulti r ξ, ωTilde r))
                (lamEig r i) (YEig r i)) ∧
            ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
              ‖lam‖ < δStar →
              IsBoundedGenEigenpair
                (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
                (fun ξ ↦ B (γMulti r ξ, ωTilde r)) lam Y →
              (∃ i : Fin (2 * N + 1), lam = lamEig r i) ∧
                ((lam = 0 ∧ ∃ c : ℂ, Y = fun ξ ↦ c • realToComplexThree (deriv (γMulti r) ξ)) ∨
                  lam.re < 0) := by
  obtain ⟨δSec, δStar, Uloop, hδStar, hSec, hAll⟩ :=
    sandstede_nFront_spectral_asymptotics Ω W ωStar F X₁ X₂
      lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ γf γb ψf ψb
      vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus B hLoop hMass.toNonzero
  have hMf_neg : ∫ ξ : ℝ, ⟪ψf ξ, B (γf ξ, ωStar) (deriv γf ξ)⟫ < 0 := hMass.2.2.2.1
  have hMb_neg : ∫ ξ : ℝ, ⟪ψb ξ, B (γb ξ, ωStar) (deriv γb ξ)⟫ < 0 := hMass.2.2.2.2
  refine ⟨δSec, δStar, Uloop, hδStar, hSec, fun N hN ↦ ?_⟩
  obtain ⟨r₀, W_N, ωTilde, γMulti, tCross, aOdd, aEven, lamEig, YEig,
    hFrontBranch, hSpecBranch⟩ := hAll N hN
  rcases hFrontBranch with ⟨hr₀, hWN_open, hWN_sub, hω_mem, hω_cd, hω_lim, hFront, _, hTimes⟩
  rcases hSpecBranch with ⟨hAsym, hSpec⟩
  have haOdd_neg : ∀ k : Fin N, aOdd k < 0 := fun k ↦ by
    have hprod := (hAsym k).1
    nlinarith
  have haEven_neg : ∀ k : Fin N, aEven k < 0 := fun k ↦ by
    have hprod := (hAsym k).2.1
    nlinarith
  have hev_all : ∀ᶠ r in 𝓝[>] 0, ∀ k : Fin N,
      (lamEig r ⟨2 * (k : ℕ), by omega⟩).re < 0 ∧
      (lamEig r ⟨2 * (k : ℕ) + 1, by omega⟩).re < 0 := by
    rw [eventually_all]
    intro k
    refine Filter.Eventually.and ?_ ?_
    · exact eventually_re_neg_of_tendsto_div_pos (haOdd_neg k) (fun _ hr ↦ hr) (hAsym k).2.2.1
    · exact eventually_re_neg_of_tendsto_div_pos (haEven_neg k)
        (fun _ hr ↦ Real.rpow_pos_of_pos hr _) (hAsym k).2.2.2
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_all
  obtain ⟨δr, hδr_pos, hδr⟩ := hev_all
  set r₁ : ℝ := min r₀ δr
  have hr₁_pos : 0 < r₁ := lt_min hr₀ hδr_pos
  have hr₁_le : r₁ ≤ r₀ := min_le_left r₀ δr
  refine ⟨r₁, W_N, ωTilde, γMulti, tCross, aOdd, aEven, lamEig, YEig,
    hr₁_pos, hWN_open, hWN_sub, hω_mem,
    hω_cd.mono (Ioo_subset_Ioo_right hr₁_le), hω_lim,
    fun r hr ↦ hFront r ⟨hr.1, lt_of_lt_of_le hr.2 hr₁_le⟩,
    hTimes,
    fun k ↦ ⟨haOdd_neg k, haEven_neg k, (hAsym k).2.2.1, (hAsym k).2.2.2⟩,
    fun r hr ↦ ?_⟩
  have hr₀_mem : r ∈ Ioo 0 r₀ := ⟨hr.1, lt_of_lt_of_le hr.2 hr₁_le⟩
  have hr_δr : r ∈ Metric.ball 0 δr ∩ Ioi 0 := by
    refine ⟨?_, hr.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact lt_of_lt_of_le hr.2 (min_le_right r₀ δr)
  have hk_neg := hδr hr_δr
  rcases hSpec r hr₀_mem with ⟨h0_lam, h0_Y, _, hEig_i, hComp⟩
  have hi_neg : ∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → (lamEig r i).re < 0 := by
    intro ⟨m, hm⟩ hlt
    change m < 2 * N at hlt
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k < N := by omega
      have := (hk_neg ⟨k, hk⟩).1
      simpa [two_mul] using this
    · have hk : k < N := by omega
      exact (hk_neg ⟨k, hk⟩).2
  refine ⟨h0_lam, h0_Y, hi_neg, hEig_i, fun lam Y hnorm hGen ↦ ?_⟩
  rcases hComp lam Y hnorm hGen with ⟨⟨i, rfl⟩, hzero⟩
  refine ⟨⟨i, rfl⟩, ?_⟩
  rcases eq_or_lt_of_le (show (i : ℕ) ≤ 2 * N by omega) with heq | hlt
  · have hi_eq : i = ⟨2 * N, Nat.lt_succ_self (2 * N)⟩ := Fin.ext heq
    have hlam0 : lamEig r i = 0 := hi_eq ▸ h0_lam
    exact Or.inl ⟨hlam0, hzero hlam0⟩
  · exact Or.inr (hi_neg i hlt)

/-- **Spectral Asymptotics and Stability of $N$-Backs**: applying equilibrium- and pulse-swap
symmetry (`IsSandstedeTwistedLoop.symm`, `IsSandstedeStableMassOperator.symm`) to
`sandstede_nFront_spectral_stability` yields existence, return-time asymptotics, $2N + 1$
eigenvalue asymptotics, and left-half-plane spectral stability inside $U_{\delta_*}(0)$ for
$N$-backs between $X_1$ and $X_2$. -/
@[megatheorem_corollary]
theorem sandstede_nBack_spectral_stability
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hLoop : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus)
    (hMass : IsSandstedeStableMassOperator Ω W ωStar γf γb ψf ψb B) :
    ∃ (δSec δStar : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
      0 < δStar ∧
      IsTransverseLoopSections Ω F ωStar γb γf δSec Uloop ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin (2 * N + 1) → ℝ)
          (aOdd aEven : Fin N → ℝ)
          (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
          (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)),
          0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ∈ W_N ∧
          ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
          Tendsto ωTilde (𝓝[>] 0) (𝓝 ωStar) ∧
          (∀ r ∈ Ioo 0 r₀,
            ωTilde r ∈ W_N ∧
            Set.range (γMulti r) ⊆ Uloop ∧
            tCross r 0 = 0 ∧
            IsNBackBetween (fun x ↦ F (x, ωTilde r)) Ω (X₁ (ωTilde r)) (X₂ (ωTilde r))
              (localOrthoSection (γf 0) (deriv γf 0) δSec)
              (localOrthoSection (γb 0) (deriv γb 0) δSec)
              N (γMulti r) (tCross r)) ∧
          (∀ k : Fin N,
            Tendsto
              (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ), by omega⟩ / (-Real.log r))
              (𝓝[>] 0)
              (𝓝 (1 / (-lam2₁))) ∧
            Tendsto
              (fun r ↦ interCrossingTime (tCross r) ⟨2 * (k : ℕ) + 1, by omega⟩ / (-Real.log r))
              (𝓝[>] 0)
              (𝓝 (((-lam3₁ / lam2₁) +
                sandstedeEta (-lam3₂ / lam2₂) (-lam3₁ / lam2₁) N ((k : ℕ) + 1)) / (-lam2₂)))) ∧
          (∀ k : Fin N,
            aOdd k < 0 ∧ aEven k < 0 ∧
            Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ), by omega⟩ / (r : ℂ))
              (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
            Tendsto (fun r : ℝ ↦ lamEig r ⟨2 * (k : ℕ) + 1, by omega⟩ /
              (((r ^ ((-lam3₁ / lam2₁) +
                sandstedeEta (-lam3₂ / lam2₂) (-lam3₁ / lam2₁) N ((k : ℕ) + 1)) : ℝ) : ℂ)))
              (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
          ∀ r ∈ Ioo 0 r₀,
            lamEig r ⟨2 * N, by omega⟩ = 0 ∧
            YEig r ⟨2 * N, by omega⟩ = realToComplexThree ∘ deriv (γMulti r) ∧
            (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → (lamEig r i).re < 0) ∧
            (∀ i : Fin (2 * N + 1),
              ‖lamEig r i‖ < δStar ∧
              IsBoundedGenEigenpair
                (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
                (fun ξ ↦ B (γMulti r ξ, ωTilde r))
                (lamEig r i) (YEig r i)) ∧
            ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
              ‖lam‖ < δStar →
              IsBoundedGenEigenpair
                (fun ξ ↦ sandstedeLinOp F (ωTilde r) (γMulti r ξ))
                (fun ξ ↦ B (γMulti r ξ, ωTilde r)) lam Y →
              (∃ i : Fin (2 * N + 1), lam = lamEig r i) ∧
                ((lam = 0 ∧ ∃ c : ℂ, Y = fun ξ ↦ c • realToComplexThree (deriv (γMulti r) ξ)) ∨
                  lam.re < 0) :=
  sandstede_nFront_spectral_stability Ω W ωStar F X₂ X₁
    lam1₂ lam2₂ lam3₂ lam1₁ lam2₁ lam3₁ γb γf ψb ψf
    vbMinus vfPlus vfMinus vbPlus wbPlus wfMinus wfPlus wbMinus B hLoop.symm hMass.symm

end PaperLib.Dynamics
