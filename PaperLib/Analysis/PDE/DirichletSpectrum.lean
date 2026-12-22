module

public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.PDE.Spectrum.Sequence

import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis

/-!
# Variational Comparison, Domain Monotonicity, and Spectral Semigroup Decay for Elliptic Operators

This module develops subdomain zero-extension invariance, Rayleigh domain monotonicity, quadratic
form and potential comparison, constant potential shifts, and the modal parabolic semigroup with
sharp spectral-gap exponential decay for divergence-form second-order elliptic operators
$L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u$ on $H^1_0(\Omega, \mu)$ and
abstract Hilbert spaces.

## Main declarations

* `TauCeti.PDE.memLp_energyIntegrand_mono`, `TauCeti.PDE.energyFormH1L0_extendByZeroL`:
  restriction of essentially bounded jet integrands to open subdomains $\Omega_1 \subseteq
  \Omega_2$ and zero-extension invariance of the bundled $H^1_0$ energy form.
* `TauCeti.PDE.energyFormH1_comm_mono`:
  inheritance of symmetry on $H^1_0(\Omega_1, \mu)$ from $H^1_0(\Omega_2, \mu)$ via isometric zero
  extension.
* `TauCeti.PDE.firstDirichletEigenvalue_le_of_le`,
  `TauCeti.PDE.firstDirichletEigenvalue_anti_domain`: domain monotonicity
  $\lambda_1(\Omega_2; a, b, c) \le \lambda_1(\Omega_1; a, b, c)$ for $\Omega_1 \subseteq
  \Omega_2$ with $\Omega_1 \ne \emptyset$.
* `TauCeti.PDE.firstDirichletEigenvalue_mono_form`,
  `TauCeti.PDE.energyFormH1_self_le_of_ae_le`,
  `TauCeti.PDE.firstDirichletEigenvalue_mono_potential`: quadratic-form and almost-everywhere
  potential monotonicity of the principal Dirichlet eigenvalue.
* `TauCeti.PDE.energyFormH1_add_const_potential`,
  `TauCeti.PDE.isDirichletEigenvalue_add_const_iff`,
  `TauCeti.PDE.isCoercive_energyFormH1L0_add_nonneg_const`,
  `TauCeti.PDE.firstDirichletEigenvalue_add_const`: constant potential shift calculus for
  Dirichlet eigenvalues and $\lambda_1(\Omega; a, b, c + \sigma) = \lambda_1(\Omega; a, b, c) +
  \sigma$, together with an explicit Sturm–Liouville witness on $(0, 1) \subset \mathbb{R}$.
* `TauCeti.PDE.modalParabolicSemigroup`: modal parabolic semigroup
  $P_t f = \sum_{k=0}^\infty e^{-t \kappa_k} \langle e_k, f \rangle e_k$ on a real Hilbert space,
  with unconditional series expansion, diagonal action, semigroup law, self-adjointness, and sharp
  operator-norm bound $\|P_t\| = e^{-t \kappa_0}$.
* `TauCeti.PDE.exists_dirichletEigenbasis_modalParabolicSemigroup_decay`: synthesis of an
  orthonormal Dirichlet eigenbasis on $L^2(\Omega, \mu)$ and sharp $e^{-t \lambda_1}$ decay of its
  modal parabolic semigroup on nonempty bounded open domains in positive dimension.

## References

* Weijie Lu, Manuel Pinto, Y. H Xia, *Higher regularity of homeomorphisms in the Hartman-Grobman
  theorem for semilinear evolution equations*, arXiv:2201.13337 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real

/-! ### Zero-extension invariance and subdomain restriction of divergence-form energy -/

section SubdomainIntegrand

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}

/-- Essential boundedness of the pointwise jet integrand restricts from $\Omega_2$ to any open
subdomain $\Omega_1 \subseteq \Omega_2$. -/
theorem memLp_energyIntegrand_mono {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hsub : Omega₁ ≤ Omega₂)
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega₂)) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega₁) :=
  hcoeff₂.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub) le_rfl)

/-- Adding a constant $\sigma \in \mathbb{R}$ to the potential $c$ preserves essential boundedness
of the pointwise jet integrand on $\Omega$. -/
theorem memLp_energyIntegrand_mass_add_const {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (σ : ℝ) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x + σ)) ⊤ (mu.restrict Omega) := by
  simpa [sub_neg_eq_add] using memLp_energyIntegrand_mass_sub_const hcoeff (-σ)

end SubdomainIntegrand

section VariationalComparison

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Bundled zero-extension energy invariance.** For open sets $\Omega_1 \subseteq \Omega_2$ and
$u, v \in H^1_0(\Omega_1, \mu)$, evaluating the bundled energy form on $\Omega_2$ at the zero
extensions of $u$ and $v$ equals the restricted bundled energy form on $\Omega_1$. -/
theorem energyFormH1L0_extendByZeroL {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hsub : Omega₁ ≤ Omega₂)
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega₂))
    (u v : W1p0 mu Omega₁ 2) :
    energyFormH1L0 hcoeff₂ (W1p0.extendByZeroL hsub u) (W1p0.extendByZeroL hsub v) =
      energyFormH1L0 (memLp_energyIntegrand_mono hsub hcoeff₂) u v := by
  rw [energyFormH1L0_apply, energyFormH1L0_apply, energyFormH1_extendByZeroL]

/-- **Subdomain inheritance of symmetry.** If the divergence-form energy is symmetric on
$H^1_0(\Omega_2, \mu)$, then it is symmetric on $H^1_0(\Omega_1, \mu)$ for every open
$\Omega_1 \subseteq \Omega_2$. -/
theorem energyFormH1_comm_mono {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hsub : Omega₁ ≤ Omega₂)
    (hsymm₂ : ∀ u v : W1p0 mu Omega₂ 2,
      energyFormH1 a b c (u : W1p mu Omega₂ 2) (v : W1p mu Omega₂ 2) =
        energyFormH1 a b c (v : W1p mu Omega₂ 2) (u : W1p mu Omega₂ 2))
    (u v : W1p0 mu Omega₁ 2) :
    energyFormH1 a b c (u : W1p mu Omega₁ 2) (v : W1p mu Omega₁ 2) =
      energyFormH1 a b c (v : W1p mu Omega₁ 2) (u : W1p mu Omega₁ 2) := by
  rw [← energyFormH1_extendByZeroL a b c hsub u v,
    ← energyFormH1_extendByZeroL a b c hsub v u]
  exact hsymm₂ (W1p0.extendByZeroL hsub u) (W1p0.extendByZeroL hsub v)

/-! ### Domain monotonicity, form comparison, and constant potential shifts -/

/-- **Domain monotonicity of the principal Dirichlet eigenvalue** (with independent boundedness and
coercivity witnesses on $\Omega_1$ and $\Omega_2$). For open sets
$\Omega_1 \subseteq \Omega_2 \subseteq \mathbb{R}^n$ with $\Omega_1 \ne \emptyset$ and a symmetric
coercive energy form on $H^1_0(\Omega_2, \mu)$, one has
$\lambda_1(\Omega_2; a, b, c) \le \lambda_1(\Omega_1; a, b, c)$. -/
theorem firstDirichletEigenvalue_le_of_le {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hsub : Omega₁ ≤ Omega₂)
    (hne₁ : (Omega₁ : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega₁))
    (hcoercive₁ : IsCoercive (energyFormH1L0 hcoeff₁))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega₂))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (hsymm₂ : ∀ u v : W1p0 mu Omega₂ 2,
      energyFormH1 a b c (u : W1p mu Omega₂ 2) (v : W1p mu Omega₂ 2) =
        energyFormH1 a b c (v : W1p mu Omega₂ 2) (u : W1p mu Omega₂ 2)) :
    firstDirichletEigenvalue hcoeff₂ hcoercive₂ ≤
      firstDirichletEigenvalue hcoeff₁ hcoercive₁ := by
  have hsymm₁ := energyFormH1_comm_mono hsub hsymm₂
  refine (isGreatest_firstDirichletEigenvalue hcoeff₁ hcoercive₁ hsymm₁ hne₁).2 fun u ↦ ?_
  rw [← W1p0.norm_value_extendByZeroL hsub u, ← energyFormH1_extendByZeroL a b c hsub u u]
  exact firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff₂ hcoercive₂ hsymm₂
    (W1p0.extendByZeroL hsub u)

/-- **Domain monotonicity of the principal Dirichlet eigenvalue** using the canonically restricted
subdomain boundedness and coercivity witnesses. -/
theorem firstDirichletEigenvalue_anti_domain {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hsub : Omega₁ ≤ Omega₂)
    (hne₁ : (Omega₁ : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega₂))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (hsymm₂ : ∀ u v : W1p0 mu Omega₂ 2,
      energyFormH1 a b c (u : W1p mu Omega₂ 2) (v : W1p mu Omega₂ 2) =
        energyFormH1 a b c (v : W1p mu Omega₂ 2) (u : W1p mu Omega₂ 2)) :
    firstDirichletEigenvalue hcoeff₂ hcoercive₂ ≤
      firstDirichletEigenvalue (memLp_energyIntegrand_mono hsub hcoeff₂)
        (isCoercive_energyFormH1L0_of_domain_le hsub hcoeff₂ hcoercive₂) :=
  firstDirichletEigenvalue_le_of_le hsub hne₁
    (memLp_energyIntegrand_mono hsub hcoeff₂)
    (isCoercive_energyFormH1L0_of_domain_le hsub hcoeff₂ hcoercive₂)
    hcoeff₂ hcoercive₂ hsymm₂

/-- **Quadratic-form comparison for the principal Dirichlet eigenvalue.** On a nonempty open set
$\Omega$, if $\mathcal{A}_{\Omega, 1}(u, u) \le \mathcal{A}_{\Omega, 2}(u, u)$ for every
$u \in H^1_0(\Omega, \mu)$ between two symmetric coercive energy forms, then
$\lambda_1(\Omega; a_1, b_1, c_1) \le \lambda_1(\Omega; a_2, b_2, c_2)$. -/
theorem firstDirichletEigenvalue_mono_form {Omega : Opens (EuclideanSpace ℝ ι)}
    {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b₁ b₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c₁ c₂ : EuclideanSpace ℝ ι → ℝ}
    (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a₁ x) (b₁ x) (c₁ x)) ⊤ (mu.restrict Omega))
    (hcoercive₁ : IsCoercive (energyFormH1L0 hcoeff₁))
    (hsymm₁ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₁ b₁ c₁ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₁ b₁ c₁ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a₂ x) (b₂ x) (c₂ x)) ⊤ (mu.restrict Omega))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (hsymm₂ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₂ b₂ c₂ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₂ b₂ c₂ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hle : ∀ u : W1p0 mu Omega 2,
      energyFormH1 a₁ b₁ c₁ (u : W1p mu Omega 2) (u : W1p mu Omega 2) ≤
        energyFormH1 a₂ b₂ c₂ (u : W1p mu Omega 2) (u : W1p mu Omega 2)) :
    firstDirichletEigenvalue hcoeff₁ hcoercive₁ ≤
      firstDirichletEigenvalue hcoeff₂ hcoercive₂ :=
  (isGreatest_firstDirichletEigenvalue hcoeff₂ hcoercive₂ hsymm₂ hne).2 fun u ↦
    (firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff₁ hcoercive₁ hsymm₁ u).trans (hle u)

/-- **Potential monotonicity of the diagonal energy form.** If $c_1 \le c_2$ almost everywhere on
$\Omega$ with respect to $\mu\rvert_\Omega$ and both triples have essentially bounded jet
integrands, then $\mathcal{A}_{\Omega, c_1}(u, u) \le \mathcal{A}_{\Omega, c_2}(u, u)$ for all
$u \in H^1(\Omega, \mu)$. -/
theorem energyFormH1_self_le_of_ae_le {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c₁ c₂ : EuclideanSpace ℝ ι → ℝ}
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c₁ x)) ⊤ (mu.restrict Omega))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c₂ x)) ⊤ (mu.restrict Omega))
    (hc : ∀ᵐ x ∂(mu.restrict Omega), c₁ x ≤ c₂ x)
    (u : W1p mu Omega 2) :
    energyFormH1 a b c₁ u u ≤ energyFormH1 a b c₂ u u := by
  rw [energyFormH1_def, energyFormH1_def]
  refine integral_mono_ae (integrable_energyIntegrand_jetField hcoeff₁ u u)
    (integrable_energyIntegrand_jetField hcoeff₂ u u) ?_
  filter_upwards [hc] with x hx
  simp only [energyIntegrand_apply, massForm_apply, jetField_apply]
  have hsq : 0 ≤ W1p.value u x * W1p.value u x := mul_self_nonneg _
  nlinarith

/-- **Potential monotonicity of the principal Dirichlet eigenvalue.** On a nonempty open set
$\Omega$, if $c_1 \le c_2$ almost everywhere with respect to $\mu\rvert_\Omega$ and both
$(a, b, c_1)$ and $(a, b, c_2)$ have symmetric coercive energy forms on $H^1_0(\Omega, \mu)$, then
$\lambda_1(\Omega; a, b, c_1) \le \lambda_1(\Omega; a, b, c_2)$. -/
theorem firstDirichletEigenvalue_mono_potential {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c₁ c₂ : EuclideanSpace ℝ ι → ℝ}
    (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hcoeff₁ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c₁ x)) ⊤ (mu.restrict Omega))
    (hcoercive₁ : IsCoercive (energyFormH1L0 hcoeff₁))
    (hsymm₁ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c₁ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c₁ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hcoeff₂ : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c₂ x)) ⊤ (mu.restrict Omega))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (hsymm₂ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c₂ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c₂ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hc : ∀ᵐ x ∂(mu.restrict Omega), c₁ x ≤ c₂ x) :
    firstDirichletEigenvalue hcoeff₁ hcoercive₁ ≤
      firstDirichletEigenvalue hcoeff₂ hcoercive₂ :=
  firstDirichletEigenvalue_mono_form hne hcoeff₁ hcoercive₁ hsymm₁ hcoeff₂ hcoercive₂ hsymm₂
    fun u ↦ energyFormH1_self_le_of_ae_le hcoeff₁ hcoeff₂ hc (u : W1p mu Omega 2)

/-- Adding a constant $\sigma \in \mathbb{R}$ to the potential $c$ shifts the Sobolev energy form
by $\sigma \langle u, v \rangle_{L^2(\Omega, \mu)}$. -/
theorem energyFormH1_add_const_potential {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (σ : ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 a b (fun x ↦ c x + σ) u v =
      energyFormH1 a b c u v + σ * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simpa [sub_neg_eq_add] using energyFormH1_mass_sub_const hcoeff (-σ) u v

/-- **Constant potential shift of Dirichlet eigenvalues.** For essentially bounded coefficients
$(a, b, c)$ on $\Omega$ and $\sigma, \kappa \in \mathbb{R}$, $\kappa + \sigma$ is a Dirichlet
eigenvalue of $(a, b, c + \sigma)$ if and only if $\kappa$ is a Dirichlet eigenvalue of
$(a, b, c)$. -/
theorem isDirichletEigenvalue_add_const_iff {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (σ κ : ℝ) :
    IsDirichletEigenvalue mu Omega a b (fun x ↦ c x + σ) (κ + σ) ↔
      IsDirichletEigenvalue mu Omega a b c κ := by
  rw [isDirichletEigenvalue_iff, isDirichletEigenvalue_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [energyFormH1_add_const_potential hcoeff σ, add_mul]
  constructor <;> intro h <;> linarith

/-- Adding a nonnegative constant $\sigma \ge 0$ to the potential preserves coercivity of the
bundled $H^1_0(\Omega, \mu)$ energy form. -/
theorem isCoercive_energyFormH1L0_add_nonneg_const {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    IsCoercive (energyFormH1L0 (memLp_energyIntegrand_mass_add_const hcoeff σ)) := by
  obtain ⟨γ, hγ, hlow⟩ := hcoercive
  refine ⟨γ, hγ, fun u ↦ (hlow u).trans ?_⟩
  rw [energyFormH1L0_apply, energyFormH1L0_apply,
    energyFormH1_add_const_potential hcoeff σ, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖W1p.value (u : W1p mu Omega 2)‖]

/-- **Constant potential shift of the principal Dirichlet eigenvalue.** On a nonempty open set
$\Omega$, shifting the potential by a constant $\sigma \in \mathbb{R}$ shifts the first Dirichlet
eigenvalue by $\sigma$: $\lambda_1(\Omega; a, b, c + \sigma) = \lambda_1(\Omega; a, b, c) +
\sigma$. -/
theorem firstDirichletEigenvalue_add_const {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) {σ : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hcoeff_shift : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x + σ)) ⊤ (mu.restrict Omega))
    (hcoercive_shift : IsCoercive (energyFormH1L0 hcoeff_shift)) :
    firstDirichletEigenvalue hcoeff_shift hcoercive_shift =
      firstDirichletEigenvalue hcoeff hcoercive + σ := by
  have hsymm_shift : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b (fun x ↦ c x + σ) (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b (fun x ↦ c x + σ) (v : W1p mu Omega 2) (u : W1p mu Omega 2) :=
    fun u v ↦ by
      rw [energyFormH1_add_const_potential hcoeff σ, energyFormH1_add_const_potential hcoeff σ,
        hsymm u v, real_inner_comm]
  have h1 := isGreatest_firstDirichletEigenvalue hcoeff hcoercive hsymm hne
  have h2 := isGreatest_firstDirichletEigenvalue hcoeff_shift hcoercive_shift hsymm_shift hne
  refine le_antisymm ?_ ?_
  · have hmem : firstDirichletEigenvalue hcoeff_shift hcoercive_shift - σ ∈
        {C : ℝ | ∀ u : W1p0 mu Omega 2,
          C * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
            energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2)} := fun u ↦ by
      have hu := h2.1 u
      rw [energyFormH1_add_const_potential hcoeff σ, real_inner_self_eq_norm_sq] at hu
      linarith
    linarith [h1.2 hmem]
  · have hmem : firstDirichletEigenvalue hcoeff hcoercive + σ ∈
        {C : ℝ | ∀ u : W1p0 mu Omega 2,
          C * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
            energyFormH1 a b (fun x ↦ c x + σ) (u : W1p mu Omega 2) (u : W1p mu Omega 2)} :=
      fun u ↦ by
        have hu := h1.1 u
        rw [energyFormH1_add_const_potential hcoeff σ, real_inner_self_eq_norm_sq]
        linarith
    exact h2.2 hmem

/-- Active Sturm–Liouville witness on $(0, 1) \subset \mathbb{R}$: there exists a nonempty bounded
open domain $\Omega \subset \mathbb{R}^1$ on which, for every $\sigma \ge 0$, the shifted
Laplacian $-\Delta + \sigma$ has essentially bounded coercive symmetric energy form with explicit
first Dirichlet eigenvalue $\pi^2 + \sigma$. -/
theorem exists_shifted_laplacian_firstDirichletEigenvalue {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 1)))
      (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((fun x : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x + σ) x)) ⊤
        (volume.restrict Omega))
      (hcoercive : IsCoercive (energyFormH1L0 hcoeff)),
      (Omega : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0
        (fun x ↦ (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x + σ) (π ^ 2 + σ) ∧
      firstDirichletEigenvalue hcoeff hcoercive = π ^ 2 + σ := by
  let Omega := intervalDomain 0 1
  have hne : (Omega : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr zero_lt_one
  have hbdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_intervalDomain
  refine (exists_isCoercive_laplacian_of_isBounded (n := 0) hbdd).elim fun hcoeff₀ hcoercive₀ ↦ ?_
  have hfirst₀ : firstDirichletEigenvalue hcoeff₀ hcoercive₀ = π ^ 2 := by
    simpa using firstDirichletEigenvalue_laplacian_intervalDomain zero_lt_one hcoeff₀ hcoercive₀
  have hsymm₀ : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2) :=
    fun u v ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have heig₀ : IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 (π ^ 2) := by
    simpa using (isLeast_isDirichletEigenvalue_laplacian_intervalDomain zero_lt_one).1
  refine ⟨Omega, memLp_energyIntegrand_mass_add_const hcoeff₀ σ,
    isCoercive_energyFormH1L0_add_nonneg_const hσ hcoeff₀ hcoercive₀, hne, hbdd,
    (isDirichletEigenvalue_add_const_iff hcoeff₀ σ (π ^ 2)).mpr heig₀, ?_⟩
  rw [firstDirichletEigenvalue_add_const hne hcoeff₀ hcoercive₀ hsymm₀, hfirst₀]

end VariationalComparison

/-! ### Modal parabolic semigroup and sharp spectral-gap decay in a Hilbert eigenbasis -/

section ModalParabolicSemigroup

private def modalFactor (κ : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  if 0 ≤ t ∧ κ 0 ≤ κ k then Real.exp (-t * κ k) else 0

private lemma abs_modalFactor_le (κ : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    |modalFactor κ t k| ≤ Real.exp (-t * κ 0) := by
  dsimp [modalFactor]
  split_ifs with h
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [h.1, h.2])
  · rw [abs_zero]
    exact (Real.exp_pos _).le

private lemma modalFactor_of_monotone {κ : ℕ → ℝ} (hmono : Monotone κ) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) :
    modalFactor κ t k = Real.exp (-t * κ k) := by
  dsimp [modalFactor]
  rw [ite_eq_left_of_eq_true]
  exact eq_true ⟨ht, hmono (Nat.zero_le k)⟩

private lemma memℓp_modalFactor_mul (κ : ℕ → ℝ) (t : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ modalFactor κ t k * c k) 2 := by
  refine (Real.exp (-t * κ 0) • c).memℓp.mono' fun k ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_modalFactor_le κ t k) (abs_nonneg _)

private lemma norm_modalFactor_mul_le (κ : ℕ → ℝ) (t : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨fun k ↦ modalFactor κ t k * c k, memℓp_modalFactor_mul κ t c⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤
      Real.exp (-t * κ 0) * ‖c‖ := by
  calc ‖(⟨fun k ↦ modalFactor κ t k * c k, memℓp_modalFactor_mul κ t c⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖
      ≤ ‖Real.exp (-t * κ 0) • c‖ := lp.norm_mono two_ne_zero fun k ↦ by
        simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (abs_modalFactor_le κ t k) (abs_nonneg _)
    _ = Real.exp (-t * κ 0) * ‖c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private def modalCoordCLM (κ : ℕ → ℝ) (t : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun k ↦ modalFactor κ t k * c k, memℓp_modalFactor_mul κ t c⟩
      map_add' := fun c d ↦ lp.ext (funext fun k ↦ mul_add (modalFactor κ t k) (c k) (d k))
      map_smul' := fun r c ↦ lp.ext (funext fun k ↦ mul_left_comm (modalFactor κ t k) r (c k)) }
    (Real.exp (-t * κ 0))
    (norm_modalFactor_mul_le κ t)

private lemma modalCoordCLM_apply_apply (κ : ℕ → ℝ) (t : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    modalCoordCLM κ t c k = modalFactor κ t k * c k := rfl

/-- **Modal parabolic semigroup** $P_t : H \to_L H$ associated with a Hilbert basis
$(e_k)_{k \in \mathbb{N}}$ of $H$ and modal rates $(\kappa_k)_{k \in \mathbb{N}}$. For $t \ge 0$
and nondecreasing $\kappa$, $P_t f = \sum_{k=0}^\infty e^{-t \kappa_k} \langle e_k, f \rangle
e_k$ (totalized by zero on modes or times violating $t \ge 0 \wedge \kappa_0 \le \kappa_k$ so the
bounded operator is globally defined without junk divergence). -/
def modalParabolicSemigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) (κ : ℕ → ℝ) (t : ℝ) : H →L[ℝ] H :=
  basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((modalCoordCLM κ t).comp basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma modalParabolicSemigroup_eq_repr_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) (κ : ℕ → ℝ) (t : ℝ) (f : H) :
    modalParabolicSemigroup basis κ t f =
      basis.repr.symm (modalCoordCLM κ t (basis.repr f)) :=
  rfl

/-- Unconditional orthogonal series convergence
$P_t f = \sum_{k=0}^\infty e^{-t \kappa_k} \langle e_k, f \rangle e_k$ for $t \ge 0$ and
nondecreasing $(\kappa_k)$. -/
theorem hasSum_modalParabolicSemigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    HasSum (fun k : ℕ ↦ Real.exp (-t * κ k) • ⟪basis k, f⟫_ℝ • basis k)
      (modalParabolicSemigroup basis κ t f) := by
  rw [modalParabolicSemigroup_eq_repr_symm]
  have hsum := basis.hasSum_repr_symm (modalCoordCLM κ t (basis.repr f))
  have hfun : (fun k : ℕ ↦ Real.exp (-t * κ k) • ⟪basis k, f⟫_ℝ • basis k) =
      fun k : ℕ ↦ (modalCoordCLM κ t (basis.repr f) k) • basis k := by
    ext k
    rw [modalCoordCLM_apply_apply, modalFactor_of_monotone hmono ht, basis.repr_apply_apply,
      mul_smul]
  rw [hfun]
  exact hsum

/-- Explicit series evaluation $P_t f = \sum_{k=0}^\infty e^{-t \kappa_k} \langle e_k, f \rangle
e_k$ for $t \ge 0$ and nondecreasing $(\kappa_k)$. -/
theorem modalParabolicSemigroup_apply_eq_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ)
    {t : ℝ} (ht : 0 ≤ t) (f : H) :
    modalParabolicSemigroup basis κ t f =
      ∑' k : ℕ, Real.exp (-t * κ k) • ⟪basis k, f⟫_ℝ • basis k :=
  (hasSum_modalParabolicSemigroup basis hmono ht f).tsum_eq.symm

/-- Modal coordinate action $\langle e_k, P_t f \rangle = e^{-t \kappa_k} \langle e_k, f \rangle$
for $t \ge 0$ and nondecreasing $(\kappa_k)$. -/
@[simp]
theorem inner_basis_modalParabolicSemigroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ)
    {t : ℝ} (ht : 0 ≤ t) (f : H) (k : ℕ) :
    ⟪basis k, modalParabolicSemigroup basis κ t f⟫_ℝ =
      Real.exp (-t * κ k) * ⟪basis k, f⟫_ℝ := by
  rw [← basis.repr_apply_apply, modalParabolicSemigroup_eq_repr_symm,
    LinearIsometryEquiv.apply_symm_apply, modalCoordCLM_apply_apply,
    modalFactor_of_monotone hmono ht, basis.repr_apply_apply]

/-- Diagonal eigenmode action $P_t e_k = e^{-t \kappa_k} e_k$ for $t \ge 0$ and nondecreasing
$(\kappa_k)$. -/
@[simp]
theorem modalParabolicSemigroup_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    modalParabolicSemigroup basis κ t (basis k) = Real.exp (-t * κ k) • basis k := by
  apply basis.repr.injective
  ext j
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
    inner_basis_modalParabolicSemigroup basis hmono ht, basis.repr_self]
  by_cases hjk : j = k
  · subst hjk
    simp [basis.orthonormal.1 j]
  · have horth : ⟪basis j, basis k⟫_ℝ = 0 := basis.orthonormal.2 hjk
    simp [horth, hjk]

/-- Initial identity $P_0 = \mathrm{id}_H$ for nondecreasing $(\kappa_k)$. -/
@[simp]
theorem modalParabolicSemigroup_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ) :
    modalParabolicSemigroup basis κ 0 = ContinuousLinearMap.id ℝ H := by
  ext f
  apply basis.repr.injective
  ext k
  rw [ContinuousLinearMap.id_apply, basis.repr_apply_apply,
    inner_basis_modalParabolicSemigroup basis hmono le_rfl, basis.repr_apply_apply]
  simp

/-- Semigroup law $P_{t + s} = P_t \circ P_s$ for $t, s \ge 0$ and nondecreasing $(\kappa_k)$. -/
theorem modalParabolicSemigroup_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    modalParabolicSemigroup basis κ (t + s) =
      (modalParabolicSemigroup basis κ t).comp (modalParabolicSemigroup basis κ s) := by
  ext f
  apply basis.repr.injective
  ext k
  rw [ContinuousLinearMap.comp_apply, basis.repr_apply_apply,
    inner_basis_modalParabolicSemigroup basis hmono (add_nonneg ht hs),
    basis.repr_apply_apply, inner_basis_modalParabolicSemigroup basis hmono ht,
    inner_basis_modalParabolicSemigroup basis hmono hs, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Symmetry $\langle P_t f, g \rangle = \langle f, P_t g \rangle$ of the modal parabolic
semigroup. -/
theorem inner_modalParabolicSemigroup_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) (κ : ℕ → ℝ) (t : ℝ) (f g : H) :
    ⟪modalParabolicSemigroup basis κ t f, g⟫_ℝ =
      ⟪f, modalParabolicSemigroup basis κ t g⟫_ℝ := by
  rw [← basis.tsum_inner_mul_inner, ← basis.tsum_inner_mul_inner f]
  refine tsum_congr fun k ↦ ?_
  have hL : ⟪modalParabolicSemigroup basis κ t f, basis k⟫_ℝ =
      modalFactor κ t k * ⟪f, basis k⟫_ℝ := by
    rw [real_inner_comm, ← basis.repr_apply_apply, modalParabolicSemigroup_eq_repr_symm,
      LinearIsometryEquiv.apply_symm_apply, modalCoordCLM_apply_apply, basis.repr_apply_apply,
      real_inner_comm]
  have hR : ⟪basis k, modalParabolicSemigroup basis κ t g⟫_ℝ =
      modalFactor κ t k * ⟪basis k, g⟫_ℝ := by
    rw [← basis.repr_apply_apply, modalParabolicSemigroup_eq_repr_symm,
      LinearIsometryEquiv.apply_symm_apply, modalCoordCLM_apply_apply, basis.repr_apply_apply]
  rw [hL, hR]
  ring

/-- **Spectral-gap exponential decay bound** $\|P_t f\| \le e^{-t \kappa_0} \|f\|$. When
$\kappa_0 > 0$ and $t > 0$, the factor $e^{-t \kappa_0}$ is strictly less than $1$. -/
theorem norm_modalParabolicSemigroup_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) (κ : ℕ → ℝ) (t : ℝ) (f : H) :
    ‖modalParabolicSemigroup basis κ t f‖ ≤ Real.exp (-t * κ 0) * ‖f‖ := by
  rw [modalParabolicSemigroup_eq_repr_symm, LinearIsometryEquiv.norm_map]
  calc ‖modalCoordCLM κ t (basis.repr f)‖
      ≤ Real.exp (-t * κ 0) * ‖basis.repr f‖ := norm_modalFactor_mul_le κ t (basis.repr f)
    _ = Real.exp (-t * κ 0) * ‖f‖ := by rw [basis.repr.norm_map]

/-- Ground-state norm saturation $\|P_t e_0\| = e^{-t \kappa_0}$ for $t \ge 0$ and nondecreasing
$(\kappa_k)$. -/
theorem norm_modalParabolicSemigroup_basis_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖modalParabolicSemigroup basis κ t (basis 0)‖ = Real.exp (-t * κ 0) := by
  rw [modalParabolicSemigroup_basis basis hmono ht 0, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), basis.orthonormal.1 0, mul_one]

/-- Exact operator norm $\|P_t\| = e^{-t \kappa_0}$ for $t \ge 0$ and nondecreasing
$(\kappa_k)$. -/
theorem norm_modalParabolicSemigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ) {t : ℝ} (ht : 0 ≤ t) :
    ‖modalParabolicSemigroup basis κ t‖ = Real.exp (-t * κ 0) := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
      (norm_modalParabolicSemigroup_apply_le basis κ t)) ?_
  calc Real.exp (-t * κ 0)
      = ‖modalParabolicSemigroup basis κ t (basis 0)‖ :=
        (norm_modalParabolicSemigroup_basis_zero basis hmono ht).symm
    _ ≤ ‖modalParabolicSemigroup basis κ t‖ * ‖basis 0‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖modalParabolicSemigroup basis κ t‖ := by rw [basis.orthonormal.1 0, mul_one]

/-- **Dirichlet eigenbasis modal parabolic semigroup and sharp spectral-gap decay.** For any
nonempty bounded open domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) and any divergence-form
operator $(a, b, c)$ with essentially bounded jet integrand and symmetric coercive energy form on
$H^1_0(\Omega, \mu)$, there exist an orthonormal Hilbert basis $(e_k)_{k \in \mathbb{N}}$ of
$L^2(\Omega, \mu)$ of Dirichlet eigenfunctions and a nondecreasing eigenvalue sequence
$(\kappa_k)_{k \in \mathbb{N}}$ with $\kappa_0 = \lambda_1(\Omega; a, b, c) > 0$ such that the
modal parabolic semigroup $P_t$ satisfies $\|P_t f\|_{L^2(\Omega, \mu)} \le
e^{-t \lambda_1(\Omega; a, b, c)} \|f\|_{L^2(\Omega, \mu)}$ for every $t \ge 0$ and
$f \in L^2(\Omega, \mu)$, with $\|P_t\| = e^{-t \lambda_1(\Omega; a, b, c)}$. -/
theorem exists_dirichletEigenbasis_modalParabolicSemigroup_decay
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) (κ : ℕ → ℝ)
      (u : ℕ → W1p0 mu Omega 2),
      Monotone κ ∧
      κ 0 = firstDirichletEigenvalue hcoeff hcoercive ∧
      0 < κ 0 ∧
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 mu Omega 2),
        energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
          κ k * ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖modalParabolicSemigroup basis κ t‖ =
          Real.exp (-t * firstDirichletEigenvalue hcoeff hcoercive) ∧
        ∀ f : Lp ℝ 2 (mu.restrict Omega),
          ‖modalParabolicSemigroup basis κ t f‖ ≤
            Real.exp (-t * firstDirichletEigenvalue hcoeff hcoercive) * ‖f‖) := by
  let _ : NormedAddCommGroup (W1p0 mu Omega 2) := W1p0.instNormedAddCommGroup
  let _ : InnerProductSpace ℝ (W1p0 mu Omega 2) := W1p0.instInnerProductSpace
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm
    hOmega_nonempty).elim fun basis h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  have hmono : Monotone κ := h.1
  have hκ0 : κ 0 = firstDirichletEigenvalue hcoeff hcoercive := h.2.2.1
  have hpos : 0 < κ 0 :=
    hκ0 ▸ firstDirichletEigenvalue_pos hcoeff hcoercive hOmega hsymm hOmega_nonempty
  refine ⟨basis, κ, u, hmono, hκ0, hpos, h.2.2.2.1, h.2.2.2.2.1, fun t ht ↦ ⟨?_, fun f ↦ ?_⟩⟩
  · rw [norm_modalParabolicSemigroup basis hmono ht, hκ0]
  · rw [← hκ0]
    exact norm_modalParabolicSemigroup_apply_le basis κ t f

end ModalParabolicSemigroup

end TauCeti.PDE

end
