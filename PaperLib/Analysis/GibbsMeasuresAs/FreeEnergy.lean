module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Gibbs Measures as Minimizers of Helmholtz Free Energy

For a reference measure $\nu$ on a measurable space $X$, an inverse temperature
$\beta \in \mathbb{R}$, and a Hamiltonian $H : X \to \mathbb{R}$, the **Gibbs partition function**
is $Z_\nu(\beta, H) = \int \exp(-\beta H(x))\,d\nu(x)$, the **logarithmic partition function** is
$\log Z_\nu(\beta, H)$, the **Helmholtz free energy** is
$F_\nu(\beta, H) = -\beta^{-1} \log Z_\nu(\beta, H)$, and the **Gibbs measure** is the
exponentially tilted measure $\mu_{\nu,\beta,H} = \nu.\mathrm{tilted}(x \mapsto -\beta H(x))$.

Whenever $\exp \circ f$ is $\nu$-integrable, $\nu$ is automatically $\sigma$-finite without
upfront finiteness assumptions (`MeasureTheory.sigmaFinite_of_integrable_exp`), yielding
$\sigma$-finite-free Radon–Nikodym and log-density formulas for `MeasureTheory.gibbsMeasure`. On
candidate states $\mu$, the extended-real **variational free energy**
$\mathcal{F}_{\nu,\beta,H}(\mu) = \int H\,d\mu + \beta^{-1} \mathrm{Ent}_\nu(\mu)$ combines
`TauCeti.potentialEnergy` and `TauCeti.boltzmannEntropy`. Whenever $\nu \neq 0$, $\beta > 0$,
$\exp(-\beta H)$ is $\nu$-integrable, and $\mu$ is a probability measure with $\mu$-integrable $H$,
the free-energy Kullback–Leibler gap identity
$\mathcal{F}_{\nu,\beta,H}(\mu) =
  F_\nu(\beta, H) + \beta^{-1} D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H})$
holds in `EReal` without requiring $\nu$ to be finite
(`MeasureTheory.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv`). Consequently,
$F_\nu(\beta, H)$ is the global minimum of $\mathcal{F}_{\nu,\beta,H}$ over probability measures
with integrable Hamiltonian, and whenever $H$ is integrable against $\mu_{\nu,\beta,H}$, the Gibbs
measure $\mu_{\nu,\beta,H}$ is the unique Gibbs minimizer
(`MeasureTheory.isGibbsMinimizer_iff_eq_gibbsMeasure`,
`MeasureTheory.isLeast_variationalFreeEnergy`). We also establish bounded-measurable regularity and
unique attainment in the dual Donsker–Varadhan log-partition maximization
(`MeasureTheory.integral_sub_toReal_klDiv_eq_log_integral_exp_iff`,
`MeasureTheory.isGreatest_integral_sub_toReal_klDiv`), together with universal two-point
equilibrium and non-equilibrium theorems (`MeasureTheory.isGibbsMinimizer_twoPoint`,
`MeasureTheory.not_isGibbsMinimizer_dirac_twoPoint`) and `Bool` witnesses.

## Main declarations

- `MeasureTheory.gibbsPartition`, `MeasureTheory.logPartition`,
  `MeasureTheory.helmholtzFreeEnergy`: partition function, log-partition function, and Helmholtz
  free energy, together with zero-temperature, shift, scaling, positivity, and `mgf`/`cgf` bridges.
- `MeasureTheory.sigmaFinite_of_integrable_exp`: automatic $\sigma$-finiteness of any measure
  admitting an integrable exponential.
- `MeasureTheory.gibbsMeasure`: exponentially tilted Boltzmann–Gibbs measure, with shift
  invariance, sequential perturbation (`MeasureTheory.gibbsMeasure_gibbsMeasure`,
  `MeasureTheory.gibbsPartition_gibbsMeasure`, `MeasureTheory.integrable_exp_gibbsMeasure_iff`),
  mutual absolute continuity, $\sigma$-finite-free Radon–Nikodym and log-density identities
  (`MeasureTheory.rnDeriv_gibbsMeasure_self`,
  `MeasureTheory.rnDeriv_gibbsMeasure_eq_exp_sub_logPartition`,
  `MeasureTheory.log_rnDeriv_gibbsMeasure_self`), and singleton evaluation
  (`MeasureTheory.gibbsMeasure_singleton`).
- `MeasureTheory.variationalFreeEnergy`, `MeasureTheory.IsGibbsMinimizer`: extended-real
  variational free energy functional and Gibbs minimizer predicate.
- `MeasureTheory.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv`,
  `MeasureTheory.integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy`: extended-real and
  real-valued free-energy Kullback–Leibler gap identities.
- `MeasureTheory.helmholtzFreeEnergy_le_variationalFreeEnergy`,
  `MeasureTheory.variationalFreeEnergy_gibbsMeasure`,
  `MeasureTheory.isGibbsMinimizer_gibbsMeasure`,
  `MeasureTheory.isGibbsMinimizer_iff_eq_gibbsMeasure`,
  `MeasureTheory.isLeast_variationalFreeEnergy`: the Gibbs variational principle and uniqueness of
  the equilibrium state.
- `MeasureTheory.integrable_exp_of_bounded`,
  `MeasureTheory.integrable_gibbsMeasure_neg_of_bounded`,
  `MeasureTheory.klDiv_gibbsMeasure_neg_ne_top_of_bounded`,
  `MeasureTheory.integral_sub_toReal_klDiv_eq_log_integral_exp_iff`,
  `MeasureTheory.isGreatest_integral_sub_toReal_klDiv`: bounded-measurable regularity, unique
  attainment at `gibbsMeasure ν 1 (-f)`, and `IsGreatest` formulation for Donsker–Varadhan
  maximization of $\mu \mapsto \int f\,d\mu - D_{\mathrm{KL}}(\mu \Vert \nu)$.
- `MeasureTheory.isGibbsMinimizer_twoPoint`,
  `MeasureTheory.not_isGibbsMinimizer_dirac_twoPoint`,
  `MeasureTheory.exists_isGibbsMinimizer_bool`,
  `MeasureTheory.exists_not_isGibbsMinimizer_bool`: universal two-point equilibrium and
  non-equilibrium theorems and `Bool` witnesses.

## References

* Thomas Borsoni, Marzia Bisi, Maria Groppi, *A general framework for the kinetic modeling of
  polyatomic gases*, arXiv:2107.11432 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

section DefinitionsAndStructure

variable {X : Type*} [MeasurableSpace X]

/-! ### Partition function -/

/-- The **Gibbs partition function** $Z_\nu(\beta, H) = \int \exp(-\beta H(x))\,d\nu(x)$ of a
Hamiltonian $H : X \to \mathbb{R}$ at inverse temperature $\beta \in \mathbb{R}$ relative to a
reference measure $\nu$. -/
noncomputable def gibbsPartition (ν : Measure X) (β : ℝ) (H : X → ℝ) : ℝ :=
  ∫ x, Real.exp (-(β * H x)) ∂ν

/-- Defining formula for `MeasureTheory.gibbsPartition`. -/
theorem gibbsPartition_def (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    gibbsPartition ν β H = ∫ x, Real.exp (-(β * H x)) ∂ν :=
  rfl

/-- For the zero reference measure, the Gibbs partition function vanishes. -/
@[simp, grind =]
theorem gibbsPartition_zero_measure (β : ℝ) (H : X → ℝ) :
    gibbsPartition (0 : Measure X) β H = 0 := by
  simp [gibbsPartition_def]

/-- At inverse temperature $\beta = 0$, the Gibbs partition function equals the total mass
`ν.real Set.univ`. -/
@[simp, grind =]
theorem gibbsPartition_zero_temp (ν : Measure X) (H : X → ℝ) :
    gibbsPartition ν 0 H = ν.real Set.univ := by
  simp [gibbsPartition_def]

/-- When $\exp(-\beta H)$ is not $\nu$-integrable, `gibbsPartition ν β H` takes the Bochner default
value $0$. -/
theorem gibbsPartition_of_not_integrable {ν : Measure X} {β : ℝ} {H : X → ℝ}
    (hZ : ¬ Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    gibbsPartition ν β H = 0 := by
  rw [gibbsPartition_def, integral_undef hZ]

/-- The Gibbs partition function is the moment-generating function of $-H$ at $\beta$. -/
theorem gibbsPartition_eq_mgf_neg (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    gibbsPartition ν β H = ProbabilityTheory.mgf (-H) ν β := by
  simp_rw [gibbsPartition_def, ProbabilityTheory.mgf, Pi.neg_apply, mul_neg]

/-- The Gibbs partition function is always nonnegative. -/
theorem gibbsPartition_nonneg {ν : Measure X} {β : ℝ} {H : X → ℝ} :
    0 ≤ gibbsPartition ν β H :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Against a nonzero reference measure $\nu$, if $\exp(-\beta H)$ is $\nu$-integrable, then the
Gibbs partition function is strictly positive. -/
theorem gibbsPartition_pos {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    0 < gibbsPartition ν β H :=
  integral_exp_pos hZ

/-- Against a nonzero reference measure $\nu$, the Gibbs partition function is strictly positive if
and only if $\exp(-\beta H)$ is $\nu$-integrable. -/
theorem gibbsPartition_pos_iff {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ} :
    0 < gibbsPartition ν β H ↔ Integrable (fun x ↦ Real.exp (-(β * H x))) ν := by
  refine ⟨fun h ↦ ?_, gibbsPartition_pos⟩
  contrapose! h
  rw [gibbsPartition_of_not_integrable h]

/-- Adding an additive constant $c$ to the Hamiltonian multiplies the Gibbs partition function by
$\exp(-\beta c)$. -/
theorem gibbsPartition_add_const (ν : Measure X) (β : ℝ) (H : X → ℝ) (c : ℝ) :
    gibbsPartition ν β (fun x ↦ H x + c) = Real.exp (-(β * c)) * gibbsPartition ν β H := by
  have hexp (x : X) :
      Real.exp (-(β * (H x + c))) = Real.exp (-(β * c)) * Real.exp (-(β * H x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [gibbsPartition_def, hexp, integral_const_mul]

/-- Scaling the inverse temperature by $a \in \mathbb{R}$ is equivalent to scaling the Hamiltonian
by $a$. -/
theorem gibbsPartition_smul_temp (ν : Measure X) (a β : ℝ) (H : X → ℝ) :
    gibbsPartition ν (a * β) H = gibbsPartition ν β (fun x ↦ a * H x) := by
  simp_rw [gibbsPartition_def, mul_comm a β, mul_assoc]

/-- The Gibbs partition function depends on $H$ only up to $\nu$-almost everywhere equality. -/
theorem gibbsPartition_congr_ae {ν : Measure X} {β : ℝ} {H₁ H₂ : X → ℝ} (h : H₁ =ᵐ[ν] H₂) :
    gibbsPartition ν β H₁ = gibbsPartition ν β H₂ :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-! ### Logarithmic partition function -/

/-- The **logarithmic partition function**
$\log Z_\nu(\beta, H) = \log \int \exp(-\beta H(x))\,d\nu(x)$. -/
noncomputable def logPartition (ν : Measure X) (β : ℝ) (H : X → ℝ) : ℝ :=
  Real.log (gibbsPartition ν β H)

/-- Defining formula for `MeasureTheory.logPartition`. -/
theorem logPartition_def (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    logPartition ν β H = Real.log (gibbsPartition ν β H) :=
  rfl

/-- For the zero reference measure, `logPartition` takes the default value `0`. -/
@[simp, grind =]
theorem logPartition_zero_measure (β : ℝ) (H : X → ℝ) :
    logPartition (0 : Measure X) β H = 0 := by
  simp [logPartition_def]

/-- The logarithmic partition function is the cumulant-generating function of $-H$ at $\beta$. -/
theorem logPartition_eq_cgf_neg (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    logPartition ν β H = ProbabilityTheory.cgf (-H) ν β := by
  rw [logPartition_def, gibbsPartition_eq_mgf_neg, ProbabilityTheory.cgf]

/-- For a probability reference measure $\nu$, the logarithmic partition function vanishes at
$\beta = 0$. -/
@[simp, grind =]
theorem logPartition_zero_temp_prob (ν : Measure X) [IsProbabilityMeasure ν] (H : X → ℝ) :
    logPartition ν 0 H = 0 := by
  simp [logPartition_def]

/-- Against a nonzero reference measure $\nu$ with $\exp(-\beta H)$ integrable, exponentiating the
logarithmic partition function recovers the partition function. -/
theorem exp_logPartition {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Real.exp (logPartition ν β H) = gibbsPartition ν β H :=
  Real.exp_log (gibbsPartition_pos hZ)

/-- Against a nonzero reference measure $\nu$ with $\exp(-\beta H)$ integrable, shifting the
Hamiltonian by $c$ shifts the logarithmic partition function by $-\beta c$. -/
theorem logPartition_add_const {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (c : ℝ) :
    logPartition ν β (fun x ↦ H x + c) = logPartition ν β H - β * c := by
  rw [logPartition_def, gibbsPartition_add_const,
    Real.log_mul (Real.exp_pos _).ne' (gibbsPartition_pos hZ).ne', Real.log_exp, ← logPartition_def]
  ring

/-- Scaling the inverse temperature in `logPartition` transfers to scaling the Hamiltonian. -/
theorem logPartition_smul_temp (ν : Measure X) (a β : ℝ) (H : X → ℝ) :
    logPartition ν (a * β) H = logPartition ν β (fun x ↦ a * H x) := by
  rw [logPartition_def, gibbsPartition_smul_temp, logPartition_def]

/-- `logPartition` depends on $H$ only up to $\nu$-almost everywhere equality. -/
theorem logPartition_congr_ae {ν : Measure X} {β : ℝ} {H₁ H₂ : X → ℝ} (h : H₁ =ᵐ[ν] H₂) :
    logPartition ν β H₁ = logPartition ν β H₂ := by
  rw [logPartition_def, gibbsPartition_congr_ae h, logPartition_def]

/-! ### Helmholtz free energy -/

/-- The **Helmholtz free energy** $F_\nu(\beta, H) = -\beta^{-1} \log Z_\nu(\beta, H)$ of a
Hamiltonian $H$ at inverse temperature $\beta$ relative to $\nu$. -/
noncomputable def helmholtzFreeEnergy (ν : Measure X) (β : ℝ) (H : X → ℝ) : ℝ :=
  -logPartition ν β H / β

/-- Defining formula for `MeasureTheory.helmholtzFreeEnergy`. -/
theorem helmholtzFreeEnergy_def (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    helmholtzFreeEnergy ν β H = -logPartition ν β H / β :=
  rfl

/-- For the zero reference measure, `helmholtzFreeEnergy` takes the default value `0`. -/
@[simp, grind =]
theorem helmholtzFreeEnergy_zero_measure (β : ℝ) (H : X → ℝ) :
    helmholtzFreeEnergy (0 : Measure X) β H = 0 := by
  simp [helmholtzFreeEnergy_def]

/-- At inverse temperature $\beta = 0$, `helmholtzFreeEnergy` takes the default value `0`. -/
@[simp, grind =]
theorem helmholtzFreeEnergy_zero_temp (ν : Measure X) (H : X → ℝ) :
    helmholtzFreeEnergy ν 0 H = 0 := by
  simp [helmholtzFreeEnergy_def]

/-- For $\beta \neq 0$, multiplying the Helmholtz free energy by $\beta$ recovers
$-\log Z_\nu(\beta, H)$. -/
theorem mul_helmholtzFreeEnergy {ν : Measure X} {β : ℝ} {H : X → ℝ} (hβ : β ≠ 0) :
    β * helmholtzFreeEnergy ν β H = -logPartition ν β H := by
  rw [helmholtzFreeEnergy_def, mul_div_cancel₀ _ hβ]

/-- For a nonzero reference measure $\nu$, $\beta \neq 0$, and $\nu$-integrable $\exp(-\beta H)$,
adding a constant $c$ to the Hamiltonian shifts the Helmholtz free energy by $c$. -/
theorem helmholtzFreeEnergy_add_const {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hβ : β ≠ 0) (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (c : ℝ) :
    helmholtzFreeEnergy ν β (fun x ↦ H x + c) = helmholtzFreeEnergy ν β H + c := by
  rw [helmholtzFreeEnergy_def, logPartition_add_const hZ, helmholtzFreeEnergy_def]
  field_simp
  ring

/-- `helmholtzFreeEnergy` depends on $H$ only up to $\nu$-almost everywhere equality. -/
theorem helmholtzFreeEnergy_congr_ae {ν : Measure X} {β : ℝ} {H₁ H₂ : X → ℝ} (h : H₁ =ᵐ[ν] H₂) :
    helmholtzFreeEnergy ν β H₁ = helmholtzFreeEnergy ν β H₂ := by
  rw [helmholtzFreeEnergy_def, logPartition_congr_ae h, helmholtzFreeEnergy_def]

/-! ### Gibbs measure -/

/-- The **Gibbs measure** (Boltzmann–Gibbs distribution) $\mu_{\nu,\beta,H}$ associated with
reference measure $\nu$, inverse temperature $\beta$, and Hamiltonian $H$, defined as the
exponentially tilted measure $\nu.\mathrm{tilted}(x \mapsto -\beta H(x))$. -/
noncomputable def gibbsMeasure (ν : Measure X) (β : ℝ) (H : X → ℝ) : Measure X :=
  ν.tilted (fun x ↦ -(β * H x))

/-- Defining formula for `MeasureTheory.gibbsMeasure`. -/
theorem gibbsMeasure_def (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    gibbsMeasure ν β H = ν.tilted (fun x ↦ -(β * H x)) :=
  rfl

/-- For the zero reference measure, `gibbsMeasure` is the zero measure. -/
@[simp, grind =]
theorem gibbsMeasure_zero_measure (β : ℝ) (H : X → ℝ) :
    gibbsMeasure (0 : Measure X) β H = 0 := by
  simp [gibbsMeasure_def]

/-- When $\exp(-\beta H)$ is not $\nu$-integrable, `gibbsMeasure ν β H` is the zero measure. -/
@[simp, grind =]
theorem gibbsMeasure_of_not_integrable {ν : Measure X} {β : ℝ} {H : X → ℝ}
    (hZ : ¬ Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    gibbsMeasure ν β H = 0 :=
  tilted_of_not_integrable hZ

/-- At inverse temperature $\beta = 0$, the Gibbs measure normalizes $\nu$ by $(\nu(X))^{-1}$. -/
theorem gibbsMeasure_zero_temp' (ν : Measure X) (H : X → ℝ) :
    gibbsMeasure ν 0 H = (ν Set.univ)⁻¹ • ν := by
  simp [gibbsMeasure_def]

/-- For a probability reference measure $\nu$, the Gibbs measure at $\beta = 0$ is $\nu$ itself. -/
@[simp, grind =]
theorem gibbsMeasure_zero_temp (ν : Measure X) [IsProbabilityMeasure ν] (H : X → ℝ) :
    gibbsMeasure ν 0 H = ν := by
  rw [gibbsMeasure_zero_temp', measure_univ, inv_one, one_smul]

/-- Adding a constant $c$ to the Hamiltonian leaves the Gibbs measure unchanged unconditionally
(including when $\exp(-\beta H)$ fails to be $\nu$-integrable, where both sides vanish). -/
@[simp]
theorem gibbsMeasure_add_const (ν : Measure X) (β : ℝ) (H : X → ℝ) (c : ℝ) :
    gibbsMeasure ν β (fun x ↦ H x + c) = gibbsMeasure ν β H := by
  rw [gibbsMeasure_def, gibbsMeasure_def, Measure.tilted, Measure.tilted]
  congr 1 with x
  have hexp (y : X) :
      Real.exp (-(β * (H y + c))) = Real.exp (-(β * c)) * Real.exp (-(β * H y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Scaling the inverse temperature in `gibbsMeasure` transfers to scaling the Hamiltonian. -/
theorem gibbsMeasure_smul_temp (ν : Measure X) (a β : ℝ) (H : X → ℝ) :
    gibbsMeasure ν (a * β) H = gibbsMeasure ν β (fun x ↦ a * H x) := by
  simp_rw [gibbsMeasure_def, mul_comm a β, mul_assoc]

/-- At unit inverse temperature $\beta = 1$ and negated potential $-f$, `gibbsMeasure ν 1 (-f)`
coincides with the exponential tilt `ν.tilted f`. -/
theorem gibbsMeasure_one_neg (ν : Measure X) (f : X → ℝ) :
    gibbsMeasure ν 1 (-f) = ν.tilted f := by
  simp [gibbsMeasure_def]

/-- Iterated Gibbs tilting with integrable first stage adds the Hamiltonians: tilting
$\mu_{\nu,\beta,H_1}$ by $H_2$ at inverse temperature $\beta$ yields
$\mu_{\nu,\beta,H_1 + H_2}$. -/
theorem gibbsMeasure_gibbsMeasure {ν : Measure X} {β : ℝ} {H₁ H₂ : X → ℝ}
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β * H₁ x))) ν) :
    gibbsMeasure (gibbsMeasure ν β H₁) β H₂ = gibbsMeasure ν β (H₁ + H₂) := by
  rw [gibbsMeasure_def, gibbsMeasure_def, tilted_tilted hZ₁, gibbsMeasure_def]
  congr 1 with x
  simp only [Pi.add_apply]
  ring

/-- Partition function of a sequentially perturbed Gibbs measure: for any reference measure $\nu$,
inverse temperature $\beta$, and Hamiltonians $H_1, H_2$,
$Z_{\mu_{\nu,\beta,H_1}}(\beta, H_2) = Z_\nu(\beta, H_1 + H_2) / Z_\nu(\beta, H_1)$. -/
theorem gibbsPartition_gibbsMeasure (ν : Measure X) (β : ℝ) (H₁ H₂ : X → ℝ) :
    gibbsPartition (gibbsMeasure ν β H₁) β H₂ =
      gibbsPartition ν β (H₁ + H₂) / gibbsPartition ν β H₁ := by
  rw [gibbsPartition_def, gibbsMeasure_def, integral_exp_tilted, gibbsPartition_def,
    gibbsPartition_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  congr 1
  ring

/-- The Gibbs measure depends on $H$ only up to $\nu$-almost everywhere equality. -/
theorem gibbsMeasure_congr_ae {ν : Measure X} {β : ℝ} {H₁ H₂ : X → ℝ} (h : H₁ =ᵐ[ν] H₂) :
    gibbsMeasure ν β H₁ = gibbsMeasure ν β H₂ :=
  tilted_congr (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Against a nonzero reference measure $\nu$, if $\exp(-\beta H)$ is $\nu$-integrable, then
`gibbsMeasure ν β H` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    IsProbabilityMeasure (gibbsMeasure ν β H) :=
  isProbabilityMeasure_tilted hZ

/-- Every Gibbs measure is either zero or a probability measure. -/
instance instIsZeroOrProbabilityMeasureGibbsMeasure (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    IsZeroOrProbabilityMeasure (gibbsMeasure ν β H) := by
  rw [gibbsMeasure_def]
  infer_instance

/-- Every Gibbs measure is a finite measure. -/
instance instIsFiniteMeasureGibbsMeasure (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    IsFiniteMeasure (gibbsMeasure ν β H) := by
  rw [gibbsMeasure_def]
  infer_instance

/-- The Gibbs measure is always absolutely continuous with respect to its reference measure. -/
theorem gibbsMeasure_absolutelyContinuous (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    gibbsMeasure ν β H ≪ ν :=
  tilted_absolutelyContinuous ν _

/-- When $\exp(-\beta H)$ is $\nu$-integrable, the reference measure $\nu$ is absolutely continuous
with respect to `gibbsMeasure ν β H` (so the two measures are mutually absolutely continuous). -/
theorem absolutelyContinuous_gibbsMeasure {ν : Measure X} {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    ν ≪ gibbsMeasure ν β H :=
  absolutelyContinuous_tilted hZ

/-- Evaluation of `gibbsMeasure ν β H` on a measurable set $s$. -/
theorem gibbsMeasure_apply' (ν : Measure X) (β : ℝ) (H : X → ℝ) {s : Set X}
    (hs : MeasurableSet s) :
    gibbsMeasure ν β H s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-(β * H x)) / gibbsPartition ν β H) ∂ν := by
  rw [gibbsMeasure_def, tilted_apply' _ _ hs, gibbsPartition_def]

/-- Evaluation of `gibbsMeasure ν β H` on an arbitrary set $s$ when $\nu$ is s-finite. -/
theorem gibbsMeasure_apply (ν : Measure X) [SFinite ν] (β : ℝ) (H : X → ℝ) (s : Set X) :
    gibbsMeasure ν β H s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-(β * H x)) / gibbsPartition ν β H) ∂ν := by
  rw [gibbsMeasure_def, tilted_apply _ _ s, gibbsPartition_def]

/-- Lower Lebesgue integral against `gibbsMeasure ν β H`. -/
theorem lintegral_gibbsMeasure (ν : Measure X) (β : ℝ) (H : X → ℝ) (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂gibbsMeasure ν β H =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(β * H x)) / gibbsPartition ν β H) * g x ∂ν := by
  rw [gibbsMeasure_def, lintegral_tilted, gibbsPartition_def]

/-- Bochner integral against `gibbsMeasure ν β H`. -/
theorem integral_gibbsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) (β : ℝ) (H : X → ℝ) (g : X → E) :
    ∫ x, g x ∂gibbsMeasure ν β H =
      ∫ x, (Real.exp (-(β * H x)) / gibbsPartition ν β H) • g x ∂ν := by
  rw [gibbsMeasure_def, integral_tilted, gibbsPartition_def]

/-- Integrability of a Banach-space-valued function against `gibbsMeasure ν β H` when
$\exp(-\beta H)$ is $\nu$-integrable. -/
theorem integrable_gibbsMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure X} {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (g : X → E) :
    Integrable g (gibbsMeasure ν β H) ↔
      Integrable (fun x ↦ Real.exp (-(β * H x)) • g x) ν :=
  integrable_tilted_iff hZ g

/-- Sequential Boltzmann integrability: when $\exp(-\beta H_1)$ is $\nu$-integrable,
$\exp(-\beta H_2)$ is integrable against `gibbsMeasure ν β H₁` if and only if
$\exp(-\beta(H_1 + H_2))$ is $\nu$-integrable. -/
theorem integrable_exp_gibbsMeasure_iff {ν : Measure X} {β : ℝ} {H₁ H₂ : X → ℝ}
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β * H₁ x))) ν) :
    Integrable (fun x ↦ Real.exp (-(β * H₂ x))) (gibbsMeasure ν β H₁) ↔
      Integrable (fun x ↦ Real.exp (-(β * (H₁ + H₂) x))) ν := by
  rw [integrable_gibbsMeasure_iff hZ₁]
  congr! 2 with x
  rw [smul_eq_mul, ← Real.exp_add]
  congr 1
  simp only [Pi.add_apply]
  ring

/-- Any measure $\nu$ admitting an integrable exponential $\exp \circ f \in L^1(\nu)$ is
automatically $\sigma$-finite. -/
theorem sigmaFinite_of_integrable_exp {ν : Measure X} {f : X → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) ν) : SigmaFinite ν := by
  have hne : ∀ x, ENNReal.ofReal (Real.exp (f x)) ≠ 0 := fun x ↦
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have := isFiniteMeasure_withDensity_ofReal (μ := ν) hf.2
  have hs : SigmaFinite ((ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))).withDensity
      fun x ↦ (ENNReal.ofReal (Real.exp (f x)))⁻¹) :=
    SigmaFinite.withDensity_of_ne_top' fun x ↦ ENNReal.inv_ne_top.2 (hne x)
  rwa [withDensity_inv_same₀ hf.1.aemeasurable.ennreal_ofReal (.of_forall hne)
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)] at hs

/-- For any reference measure $\nu$, the Radon–Nikodym derivative of `gibbsMeasure ν β H` with
respect to $\nu$ is $\nu$-almost everywhere $\exp(-\beta H(x)) / Z_\nu(\beta, H)$ (without
assuming $\sigma$-finiteness upfront, since integrability of $\exp(-\beta H)$ automatically
renders $\nu$ $\sigma$-finite and both sides vanish otherwise). -/
theorem rnDeriv_gibbsMeasure_self (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    (gibbsMeasure ν β H).rnDeriv ν =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (Real.exp (-(β * H x)) / gibbsPartition ν β H) := by
  by_cases hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν
  · have : SigmaFinite ν := sigmaFinite_of_integrable_exp hZ
    exact rnDeriv_tilted_left_self (Real.aemeasurable_of_aemeasurable_exp hZ.1.aemeasurable)
  · rw [gibbsMeasure_of_not_integrable hZ, gibbsPartition_of_not_integrable hZ]
    filter_upwards [Measure.rnDeriv_zero ν] with x hx
    simp [hx]

/-- Against a nonzero reference measure $\nu$ with $\exp(-\beta H)$ integrable, the Radon–Nikodym
derivative of `gibbsMeasure ν β H` with respect to $\nu$ equals
$\exp(-\beta H(x) - \log Z_\nu(\beta, H))$ $\nu$-almost everywhere. -/
theorem rnDeriv_gibbsMeasure_eq_exp_sub_logPartition {ν : Measure X} [NeZero ν] {β : ℝ}
    {H : X → ℝ} (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    (gibbsMeasure ν β H).rnDeriv ν =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (Real.exp (-(β * H x) - logPartition ν β H)) := by
  filter_upwards [rnDeriv_gibbsMeasure_self ν β H] with x hx
  rw [hx, Real.exp_sub, exp_logPartition hZ]

/-- For any reference measure $\nu$ with $\exp(-\beta H)$ integrable, the log-density of
`gibbsMeasure ν β H` with respect to $\nu$ is $-\beta H - \log Z_\nu(\beta, H)$ $\nu$-almost
everywhere. -/
theorem log_rnDeriv_gibbsMeasure_self {ν : Measure X} {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    (fun x ↦ Real.log ((gibbsMeasure ν β H).rnDeriv ν x).toReal) =ᵐ[ν]
      fun x ↦ -(β * H x) - logPartition ν β H := by
  have : SigmaFinite ν := sigmaFinite_of_integrable_exp hZ
  exact log_rnDeriv_tilted_left_self hZ

/-- On a space with measurable singletons, the Gibbs measure assigns mass
$\mathrm{ofReal}(\exp(-\beta H(x)) / Z_\nu(\beta, H)) \cdot \nu\{x\}$ to each singleton $\{x\}$. -/
theorem gibbsMeasure_singleton [MeasurableSingletonClass X] (ν : Measure X) (β : ℝ) (H : X → ℝ)
    (x : X) :
    gibbsMeasure ν β H {x} =
      ENNReal.ofReal (Real.exp (-(β * H x)) / gibbsPartition ν β H) * ν {x} := by
  rw [gibbsMeasure_apply' _ _ _ (measurableSet_singleton x), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-! ### Variational free energy and Gibbs minimizer predicate -/

/-- The **variational free energy** functional
$\mathcal{F}_{\nu,\beta,H}(\mu) = \int H\,d\mu + \beta^{-1} \mathrm{Ent}_\nu(\mu)$ on measures
$\mu$, valued in `EReal` via `TauCeti.potentialEnergy` and `TauCeti.boltzmannEntropy`. -/
noncomputable def variationalFreeEnergy (ν : Measure X) (β : ℝ) (H : X → ℝ)
    (μ : Measure X) : EReal :=
  TauCeti.potentialEnergy H μ + ((β⁻¹ : ℝ) : EReal) * TauCeti.boltzmannEntropy ν μ

/-- Defining formula for `MeasureTheory.variationalFreeEnergy`. -/
theorem variationalFreeEnergy_def (ν : Measure X) (β : ℝ) (H : X → ℝ) (μ : Measure X) :
    variationalFreeEnergy ν β H μ =
      TauCeti.potentialEnergy H μ + ((β⁻¹ : ℝ) : EReal) * TauCeti.boltzmannEntropy ν μ :=
  rfl

/-- When $H$ is $\mu$-integrable, the potential energy term in `variationalFreeEnergy` agrees with
the Bochner integral $\int H\,d\mu$. -/
theorem variationalFreeEnergy_of_integrable {ν : Measure X} {β : ℝ} {H : X → ℝ} {μ : Measure X}
    (hH : Integrable H μ) :
    variationalFreeEnergy ν β H μ =
      ((∫ x, H x ∂μ : ℝ) : EReal) + ((β⁻¹ : ℝ) : EReal) * TauCeti.boltzmannEntropy ν μ := by
  rw [variationalFreeEnergy_def, TauCeti.potentialEnergy_of_integrable hH]

/-- When both $\nu$ and $\mu$ are probability measures, the Boltzmann entropy in
`variationalFreeEnergy` agrees with the Kullback–Leibler divergence
$D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem variationalFreeEnergy_eq_potentialEnergy_add_klDiv {ν : Measure X}
    [IsProbabilityMeasure ν] {β : ℝ} {H : X → ℝ} {μ : Measure X} [IsProbabilityMeasure μ] :
    variationalFreeEnergy ν β H μ =
      TauCeti.potentialEnergy H μ +
        ((β⁻¹ : ℝ) : EReal) * (InformationTheory.klDiv μ ν : EReal) := by
  rw [variationalFreeEnergy_def,
    TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)]

/-- A measure $\mu$ is a **Gibbs minimizer** for $(\nu, \beta, H)$ if $\mu$ is a probability
measure with $\mu$-integrable $H$ that minimizes `variationalFreeEnergy ν β H` among all
probability measures with integrable $H$. -/
def IsGibbsMinimizer (ν : Measure X) (β : ℝ) (H : X → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable H μ ∧
    ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable H σ →
      variationalFreeEnergy ν β H μ ≤ variationalFreeEnergy ν β H σ

/-- Defining characterization of `MeasureTheory.IsGibbsMinimizer`. -/
theorem isGibbsMinimizer_def (ν : Measure X) (β : ℝ) (H : X → ℝ) (μ : Measure X) :
    IsGibbsMinimizer ν β H μ ↔
      IsProbabilityMeasure μ ∧ Integrable H μ ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable H σ →
          variationalFreeEnergy ν β H μ ≤ variationalFreeEnergy ν β H σ :=
  Iff.rfl

/-- Simp characterization unfolding `MeasureTheory.IsGibbsMinimizer`. -/
@[simp, grind =]
theorem isGibbsMinimizer_iff {ν : Measure X} {β : ℝ} {H : X → ℝ} {μ : Measure X} :
    IsGibbsMinimizer ν β H μ ↔
      IsProbabilityMeasure μ ∧ Integrable H μ ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable H σ →
          variationalFreeEnergy ν β H μ ≤ variationalFreeEnergy ν β H σ :=
  Iff.rfl

/-- Every Gibbs minimizer is a probability measure. -/
theorem IsGibbsMinimizer.isProbabilityMeasure {ν : Measure X} {β : ℝ} {H : X → ℝ} {μ : Measure X}
    (h : IsGibbsMinimizer ν β H μ) : IsProbabilityMeasure μ :=
  h.1

/-- The Hamiltonian $H$ is integrable against any Gibbs minimizer $\mu$. -/
theorem IsGibbsMinimizer.integrable {ν : Measure X} {β : ℝ} {H : X → ℝ} {μ : Measure X}
    (h : IsGibbsMinimizer ν β H μ) : Integrable H μ :=
  h.2.1

/-- A Gibbs minimizer achieves at most the variational free energy of any probability measure with
integrable Hamiltonian. -/
theorem IsGibbsMinimizer.le {ν : Measure X} {β : ℝ} {H : X → ℝ} {μ σ : Measure X}
    (h : IsGibbsMinimizer ν β H μ) (hσ : IsProbabilityMeasure σ) (hHσ : Integrable H σ) :
    variationalFreeEnergy ν β H μ ≤ variationalFreeEnergy ν β H σ :=
  h.2.2 σ hσ hHσ

end DefinitionsAndStructure

section VariationalPrinciple

variable {X : Type*} [MeasurableSpace X]

/-! ### Free-energy Kullback–Leibler gap identity -/

/-- **Free-energy Kullback–Leibler gap identity** (`EReal` form). For a nonzero reference measure
$\nu$ (possibly infinite), $\beta > 0$, $\nu$-integrable $\exp(-\beta H)$, and any probability
measure $\mu$ against which $H$ is integrable,
$\mathcal{F}_{\nu,\beta,H}(\mu) =
  F_\nu(\beta, H) + \beta^{-1} D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H}).$ -/
theorem variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv {ν : Measure X} [NeZero ν]
    {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ} {H : X → ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hH : Integrable H μ) :
    variationalFreeEnergy ν β H μ =
      (helmholtzFreeEnergy ν β H : EReal) +
        ((β⁻¹ : ℝ) : EReal) * (InformationTheory.klDiv μ (gibbsMeasure ν β H) : EReal) := by
  have hfμ : Integrable (fun x ↦ -(β * H x)) μ := (hH.const_mul β).neg
  have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy hZ hfμ
  have hbot : TauCeti.boltzmannEntropy ν μ ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hZ hfμ
  rw [← gibbsMeasure_def, ← gibbsPartition_def, ← logPartition_def, probReal_univ, one_mul,
    integral_neg, integral_const_mul, ← EReal.coe_one, EReal.add_sub_cancel_right] at hkl
  rw [variationalFreeEnergy_of_integrable hH, hkl]
  generalize TauCeti.boltzmannEntropy ν μ = S at hbot ⊢
  induction S with
  | bot => exact absurd rfl hbot
  | top =>
    have hβi : 0 < β⁻¹ := inv_pos.2 hβ
    rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.coe_mul_top_of_pos hβi,
      EReal.coe_add_top, EReal.coe_add_top]
  | coe s =>
    rw [helmholtzFreeEnergy_def]
    norm_cast
    have hβ0 : β ≠ 0 := hβ.ne'
    field_simp
    ring

/-- For probability measures $\nu$ and $\mu$ with $\exp(-\beta H)$ integrable against $\nu$ and $H$
integrable against $\mu$, the relative entropy $D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H})$ is
finite if and only if $D_{\mathrm{KL}}(\mu \Vert \nu)$ is finite. -/
theorem klDiv_gibbsMeasure_ne_top_iff {ν : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hH : Integrable H μ) :
    InformationTheory.klDiv μ (gibbsMeasure ν β H) ≠ ∞ ↔ InformationTheory.klDiv μ ν ≠ ∞ := by
  have hfμ : Integrable (fun x ↦ -(β * H x)) μ := (hH.const_mul β).neg
  have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy hZ hfμ
  rw [← gibbsMeasure_def, ← TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp),
    probReal_univ, ← EReal.coe_one, EReal.add_sub_cancel_right] at hkl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> intro htop
  · rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_coe,
      EReal.coe_ennreal_eq_top_iff] at hkl
    exact h hkl
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub, ← EReal.coe_add] at hkl
    rw [htop, EReal.coe_ennreal_top] at hkl
    exact EReal.coe_ne_top _ hkl.symm

/-- If $\nu$ and $\mu$ are probability measures with $\exp(-\beta H)$ integrable against $\nu$, $H$
integrable against $\mu$, and $D_{\mathrm{KL}}(\mu \Vert \nu) \neq \infty$, then
$D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H}) \neq \infty$. -/
theorem klDiv_gibbsMeasure_ne_top {ν : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hH : Integrable H μ)
    (hkl : InformationTheory.klDiv μ ν ≠ ∞) :
    InformationTheory.klDiv μ (gibbsMeasure ν β H) ≠ ∞ :=
  (klDiv_gibbsMeasure_ne_top_iff hZ hH).mpr hkl

/-- **Free-energy Kullback–Leibler gap identity** (`ℝ` form). For probability measures $\nu$ and
$\mu$, $\beta > 0$, $\nu$-integrable $\exp(-\beta H)$, $\mu$-integrable $H$, and finite relative
entropy $D_{\mathrm{KL}}(\mu \Vert \nu) \neq \infty$,
$\left(\int H\,d\mu + \beta^{-1} D_{\mathrm{KL}}(\mu \Vert \nu)\right) - F_\nu(\beta, H) =
  \beta^{-1} D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H}).$ -/
theorem integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy {ν : Measure X}
    [IsProbabilityMeasure ν] {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ} {H : X → ℝ}
    (hβ : 0 < β) (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hH : Integrable H μ)
    (hkl : InformationTheory.klDiv μ ν ≠ ∞) :
    (∫ x, H x ∂μ + β⁻¹ * (InformationTheory.klDiv μ ν).toReal) - helmholtzFreeEnergy ν β H =
      β⁻¹ * (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal := by
  have hkl_gibbs : InformationTheory.klDiv μ (gibbsMeasure ν β H) ≠ ∞ :=
    klDiv_gibbsMeasure_ne_top hZ hH hkl
  have h₁ :=
    variationalFreeEnergy_eq_potentialEnergy_add_klDiv (ν := ν) (β := β) (H := H) (μ := μ)
  rw [TauCeti.potentialEnergy_of_integrable hH, ← EReal.coe_ennreal_toReal hkl] at h₁
  have h₂ := variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv hβ hZ hH
  rw [← EReal.coe_ennreal_toReal hkl_gibbs] at h₂
  have heq : ((∫ x, H x ∂μ + β⁻¹ * (InformationTheory.klDiv μ ν).toReal : ℝ) : EReal) =
      ((helmholtzFreeEnergy ν β H +
        β⁻¹ * (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_add, EReal.coe_mul] using h₁.symm.trans h₂
  linarith [EReal.coe_eq_coe_iff.mp heq]

/-! ### Gibbs variational principle -/

/-- **Gibbs variational lower bound**: the Helmholtz free energy $F_\nu(\beta, H)$ bounds the
variational free energy $\mathcal{F}_{\nu,\beta,H}(\mu)$ from below for every probability measure
$\mu$ against which $H$ is integrable. -/
theorem helmholtzFreeEnergy_le_variationalFreeEnergy {ν : Measure X} [NeZero ν]
    {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ} {H : X → ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hH : Integrable H μ) :
    (helmholtzFreeEnergy ν β H : EReal) ≤ variationalFreeEnergy ν β H μ := by
  rw [variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv hβ hZ hH]
  exact le_add_of_nonneg_right
    (mul_nonneg (EReal.coe_nonneg.2 (inv_nonneg.2 hβ.le)) (EReal.coe_ennreal_nonneg _))

/-- When $H$ is integrable against the Gibbs measure $\mu_{\nu,\beta,H}$, its variational free
energy equals the Helmholtz free energy $F_\nu(\beta, H)$. -/
theorem variationalFreeEnergy_gibbsMeasure {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hβ : 0 < β) (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    variationalFreeEnergy ν β H (gibbsMeasure ν β H) = helmholtzFreeEnergy ν β H := by
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  rw [variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv hβ hZ hHg,
    InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero, add_zero]

/-- When $H$ is integrable against $\mu_{\nu,\beta,H}$, the Gibbs measure $\mu_{\nu,\beta,H}$ is a
Gibbs minimizer of the variational free energy. -/
theorem isGibbsMinimizer_gibbsMeasure {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hβ : 0 < β) (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsGibbsMinimizer ν β H (gibbsMeasure ν β H) := by
  refine ⟨isProbabilityMeasure_gibbsMeasure hZ, hHg, fun σ hσ hHσ ↦ ?_⟩
  have : IsProbabilityMeasure σ := hσ
  rw [variationalFreeEnergy_gibbsMeasure hβ hZ hHg]
  exact helmholtzFreeEnergy_le_variationalFreeEnergy hβ hZ hHσ

/-- **Gibbs variational principle (uniqueness)**: for $\nu \neq 0$, $\beta > 0$, $\nu$-integrable
$\exp(-\beta H)$, and $\mu_{\nu,\beta,H}$-integrable $H$, a measure $\mu$ is a Gibbs minimizer for
$(\nu, \beta, H)$ if and only if $\mu = \mu_{\nu,\beta,H}$. -/
theorem isGibbsMinimizer_iff_eq_gibbsMeasure {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    {μ : Measure X} (hβ : 0 < β) (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsGibbsMinimizer ν β H μ ↔ μ = gibbsMeasure ν β H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isGibbsMinimizer_gibbsMeasure hβ hZ hHg⟩
  have hprob_μ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hprob_g : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have hle := h.le hprob_g hHg
  rw [variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv hβ hZ h.integrable,
    variationalFreeEnergy_gibbsMeasure hβ hZ hHg] at hle
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  have hne_top : InformationTheory.klDiv μ (gibbsMeasure ν β H) ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hβi, EReal.coe_add_top] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have htoReal_zero : (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal = 0 := by
    have hnonpos : β⁻¹ * (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal ≤ 0 := by
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hnonpos hβi) ENNReal.toReal_nonneg
  have hkl_zero : InformationTheory.klDiv μ (gibbsMeasure ν β H) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal_zero).resolve_right hne_top
  exact InformationTheory.klDiv_eq_zero_iff.mp hkl_zero

/-- **Gibbs variational principle (`IsLeast` formulation)**: the Helmholtz free energy
$F_\nu(\beta, H)$ is the least element of the image of `variationalFreeEnergy ν β H` over all
probability measures $\mu$ with $\mu$-integrable $H$. -/
theorem isLeast_variationalFreeEnergy {ν : Measure X} [NeZero ν] {β : ℝ} {H : X → ℝ}
    (hβ : 0 < β) (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsLeast
      ((variationalFreeEnergy ν β H) '' {μ : Measure X | IsProbabilityMeasure μ ∧ Integrable H μ})
      (helmholtzFreeEnergy ν β H : EReal) := by
  refine ⟨⟨gibbsMeasure ν β H, ⟨isProbabilityMeasure_gibbsMeasure hZ, hHg⟩,
    variationalFreeEnergy_gibbsMeasure hβ hZ hHg⟩, ?_⟩
  rintro _ ⟨μ, ⟨hμ, hHμ⟩, rfl⟩
  have : IsProbabilityMeasure μ := hμ
  exact helmholtzFreeEnergy_le_variationalFreeEnergy hβ hZ hHμ

/-! ### Dual Donsker–Varadhan log-partition maximization -/

/-- Against any finite measure $\nu$, every bounded measurable function $f : X \to \mathbb{R}$ is
$\nu$-integrable together with its exponential $\exp \circ f$. -/
theorem integrable_exp_of_bounded {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    Integrable f ν ∧ Integrable (fun x ↦ Real.exp (f x)) ν := by
  obtain ⟨C, hCf⟩ := hC
  exact ⟨.of_bound hf.aestronglyMeasurable C (.of_forall hCf),
    .of_bound hf.exp.aestronglyMeasurable (Real.exp C) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hCf x)))⟩

/-- Every bounded measurable potential $f : X \to \mathbb{R}$ is integrable against its tilted
Gibbs measure `gibbsMeasure ν 1 (-f)` (for any reference measure $\nu$). -/
theorem integrable_gibbsMeasure_neg_of_bounded {ν : Measure X} {f : X → ℝ}
    (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    Integrable f (gibbsMeasure ν 1 (-f)) :=
  (integrable_exp_of_bounded hf hC).1

/-- For a probability measure $\nu$ and any bounded measurable potential $f : X \to \mathbb{R}$,
the tilted Gibbs measure `gibbsMeasure ν 1 (-f)` has finite relative entropy with respect to
$\nu$. -/
theorem klDiv_gibbsMeasure_neg_ne_top_of_bounded {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    InformationTheory.klDiv (gibbsMeasure ν 1 (-f)) ν ≠ ∞ := by
  have hefν : Integrable (fun x ↦ Real.exp (f x)) ν := (integrable_exp_of_bounded hf hC).2
  have hZ : Integrable (fun x ↦ Real.exp (-(1 * (-f) x))) ν := by simpa using hefν
  have : IsProbabilityMeasure (gibbsMeasure ν 1 (-f)) := isProbabilityMeasure_gibbsMeasure hZ
  have hH : Integrable (-f) (gibbsMeasure ν 1 (-f)) :=
    (integrable_gibbsMeasure_neg_of_bounded hf hC).neg
  exact (klDiv_gibbsMeasure_ne_top_iff hZ hH).mp (by simp)

/-- **Donsker–Varadhan unique attainment**: for probability measures $\nu$ and $\mu$ with
$D_{\mathrm{KL}}(\mu \Vert \nu) \neq \infty$ and any bounded measurable $f : X \to \mathbb{R}$,
$\int f\,d\mu - D_{\mathrm{KL}}(\mu \Vert \nu) = \log \int \exp(f)\,d\nu$ holds if and only if
$\mu = \mu_{\nu,1,-f}$. -/
theorem integral_sub_toReal_klDiv_eq_log_integral_exp_iff {ν : Measure X}
    [IsProbabilityMeasure ν] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C) (hkl : InformationTheory.klDiv μ ν ≠ ∞) :
    ∫ x, f x ∂μ - (InformationTheory.klDiv μ ν).toReal =
      Real.log (∫ x, Real.exp (f x) ∂ν) ↔ μ = gibbsMeasure ν 1 (-f) := by
  have hefν : Integrable (fun x ↦ Real.exp (f x)) ν := (integrable_exp_of_bounded hf hC).2
  have hZ : Integrable (fun x ↦ Real.exp (-(1 * (-f) x))) ν := by simpa using hefν
  have hHμ : Integrable (-f) μ := (integrable_exp_of_bounded hf hC).1.neg
  have : IsProbabilityMeasure (gibbsMeasure ν 1 (-f)) := isProbabilityMeasure_gibbsMeasure hZ
  have hkl_g : InformationTheory.klDiv μ (gibbsMeasure ν 1 (-f)) ≠ ∞ :=
    klDiv_gibbsMeasure_ne_top hZ hHμ hkl
  have hgap := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy zero_lt_one hZ hHμ hkl
  simp only [Pi.neg_apply, integral_neg, one_mul, neg_neg, inv_one,
    helmholtzFreeEnergy_def, logPartition_def, gibbsPartition_def, div_one] at hgap
  have hiff : ∫ x, f x ∂μ - (InformationTheory.klDiv μ ν).toReal =
      Real.log (∫ x, Real.exp (f x) ∂ν) ↔
      (InformationTheory.klDiv μ (gibbsMeasure ν 1 (-f))).toReal = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff, ENNReal.toReal_eq_zero_iff, or_iff_left hkl_g, InformationTheory.klDiv_eq_zero_iff]

/-- **Dual Donsker–Varadhan log-partition maximization**: for a probability measure $\nu$ and any
bounded measurable function $f : X \to \mathbb{R}$, the maximum of
$\int f\,d\mu - D_{\mathrm{KL}}(\mu \Vert \nu)$ over probability measures $\mu$ with
$D_{\mathrm{KL}}(\mu \Vert \nu) \neq \infty$ is $\log \int \exp(f)\,d\nu$, attained at
`gibbsMeasure ν 1 (-f)`. -/
theorem isGreatest_integral_sub_toReal_klDiv {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    IsGreatest
      ((fun μ : Measure X ↦ ∫ x, f x ∂μ - (InformationTheory.klDiv μ ν).toReal) ''
        {μ : Measure X | IsProbabilityMeasure μ ∧ InformationTheory.klDiv μ ν ≠ ∞})
      (Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  have hefν : Integrable (fun x ↦ Real.exp (f x)) ν := (integrable_exp_of_bounded hf hC).2
  have hZ : Integrable (fun x ↦ Real.exp (-(1 * (-f) x))) ν := by simpa using hefν
  have hprob_g : IsProbabilityMeasure (gibbsMeasure ν 1 (-f)) :=
    isProbabilityMeasure_gibbsMeasure hZ
  have hkl_g : InformationTheory.klDiv (gibbsMeasure ν 1 (-f)) ν ≠ ∞ :=
    klDiv_gibbsMeasure_neg_ne_top_of_bounded hf hC
  refine ⟨⟨gibbsMeasure ν 1 (-f), ⟨hprob_g, hkl_g⟩,
    (integral_sub_toReal_klDiv_eq_log_integral_exp_iff hf hC hkl_g).mpr rfl⟩, ?_⟩
  rintro _ ⟨μ, ⟨hμ, hkl⟩, rfl⟩
  have : IsProbabilityMeasure μ := hμ
  have hfμ : Integrable f μ := (integrable_exp_of_bounded hf hC).1
  have hbound := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfμ hefν)
  linarith

/-! ### Two-point equilibrium and non-equilibrium witnesses -/

private lemma isProbabilityMeasure_twoPoint (x₀ x₁ : X) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) := by
  refine ⟨?_⟩
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integrable_twoPoint [MeasurableSingletonClass X] (x₀ x₁ : X) (g : X → ℝ) :
    Integrable g ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) :=
  ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
    (ENNReal.inv_ne_top.2 (by norm_num))

/-- On any measurable space with measurable singletons, for the uniform two-point reference measure
$\nu = \frac{1}{2}\delta_{x_0} + \frac{1}{2}\delta_{x_1}$, any $\beta > 0$, and any Hamiltonian
$H : X \to \mathbb{R}$, the Gibbs measure $\mu_{\nu,\beta,H}$ is a free-energy minimizer. -/
theorem isGibbsMinimizer_twoPoint [MeasurableSingletonClass X] {x₀ x₁ : X} {β : ℝ}
    {H : X → ℝ} (hβ : 0 < β) :
    IsGibbsMinimizer ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H
      (gibbsMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H) := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) :=
    isProbabilityMeasure_twoPoint x₀ x₁
  have hZ := integrable_twoPoint x₀ x₁ (fun x ↦ Real.exp (-(β * H x)))
  have hHg : Integrable H
      (gibbsMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H) :=
    (integrable_gibbsMeasure_iff hZ H).mpr
      (integrable_twoPoint x₀ x₁ (fun x ↦ Real.exp (-(β * H x)) • H x))
  exact isGibbsMinimizer_gibbsMeasure hβ hZ hHg

/-- On any measurable space with measurable singletons, for distinct points $x_0 \neq x_1$, the
uniform two-point reference measure $\nu = \frac{1}{2}\delta_{x_0} + \frac{1}{2}\delta_{x_1}$, any
$\beta > 0$, and any Hamiltonian $H : X \to \mathbb{R}$, the point mass $\delta_{x_1}$ integrates
$H$ but is not a free-energy minimizer for $(\nu, \beta, H)$. -/
theorem not_isGibbsMinimizer_dirac_twoPoint [MeasurableSingletonClass X] {x₀ x₁ : X}
    (hx : x₀ ≠ x₁) {β : ℝ} {H : X → ℝ} (hβ : 0 < β) :
    Integrable H (Measure.dirac x₁) ∧
      ¬ IsGibbsMinimizer ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H
          (Measure.dirac x₁) := by
  refine ⟨integrable_dirac (by simp), ?_⟩
  set ν : Measure X := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint x₀ x₁
  have hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν :=
    integrable_twoPoint x₀ x₁ (fun x ↦ Real.exp (-(β * H x)))
  have hHg : Integrable H (gibbsMeasure ν β H) :=
    (integrable_gibbsMeasure_iff hZ H).mpr
      (integrable_twoPoint x₀ x₁ (fun x ↦ Real.exp (-(β * H x)) • H x))
  rw [isGibbsMinimizer_iff_eq_gibbsMeasure hβ hZ hHg]
  intro heq
  have h_eval := congrArg (fun m : Measure X ↦ m {x₀}) heq
  have h_lhs : (Measure.dirac x₁ : Measure X) {x₀} = 0 := by simp [hx.symm]
  have h_ν_x₀ : ν {x₀} ≠ 0 := by
    simp [ν]
  have h_dens_pos : 0 < Real.exp (-(β * H x₀)) / gibbsPartition ν β H :=
    div_pos (Real.exp_pos _) (gibbsPartition_pos hZ)
  have h_rhs : gibbsMeasure ν β H {x₀} ≠ 0 := by
    rw [gibbsMeasure_singleton]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr h_dens_pos).ne' h_ν_x₀
  exact h_rhs (h_lhs ▸ h_eval.symm)

/-- Positive non-vacuity witness on the nontrivial carrier `Bool`: there exist a probability
reference measure $\nu$ on `Bool`, an inverse temperature $\beta > 0$, an injective Hamiltonian
$H : \mathrm{Bool} \to \mathbb{R}$, and a measure $\mu$ satisfying `IsGibbsMinimizer ν β H μ`. -/
theorem exists_isGibbsMinimizer_bool :
    ∃ (ν : Measure Bool) (β : ℝ) (H : Bool → ℝ) (μ : Measure Bool),
      IsProbabilityMeasure ν ∧ 0 < β ∧ Function.Injective H ∧ IsGibbsMinimizer ν β H μ := by
  refine ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true), 1,
    fun b ↦ if b then 1 else 0, _, isProbabilityMeasure_twoPoint false true, zero_lt_one, ?_,
    isGibbsMinimizer_twoPoint zero_lt_one⟩
  rintro (_ | _) (_ | _) h <;> simp at h ⊢

/-- Negative non-tautology witness on the nontrivial carrier `Bool`: there exist a probability
reference measure $\nu$ on `Bool`, $\beta > 0$, a Hamiltonian $H : \mathrm{Bool} \to \mathbb{R}$,
and a probability measure $\mu$ with $\mu$-integrable $H$ such that `¬ IsGibbsMinimizer ν β H μ`. -/
theorem exists_not_isGibbsMinimizer_bool :
    ∃ (ν : Measure Bool) (β : ℝ) (H : Bool → ℝ) (μ : Measure Bool),
      IsProbabilityMeasure ν ∧ 0 < β ∧ IsProbabilityMeasure μ ∧ Integrable H μ ∧
        ¬ IsGibbsMinimizer ν β H μ := by
  have ⟨hH, hnot⟩ := not_isGibbsMinimizer_dirac_twoPoint (H := fun b : Bool ↦ if b then 1 else 0)
    Bool.false_ne_true zero_lt_one
  exact ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true), 1,
    fun b ↦ if b then 1 else 0, Measure.dirac true, isProbabilityMeasure_twoPoint false true,
    zero_lt_one, inferInstance, hH, hnot⟩

end VariationalPrinciple

end MeasureTheory
