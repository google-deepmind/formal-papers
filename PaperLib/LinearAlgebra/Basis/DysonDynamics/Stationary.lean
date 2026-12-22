module

public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Stationary Dyson Preconditioning, Square-Root Factorization, and Quasi-Hermitian Observables

Operator-theoretic infrastructure for stationary Dyson preconditioning on complex Hilbert
spaces, positive-definite metric square-root factorizations, unitary gauge classification, and
Hermitian parameterizations of quasi-Hermitian observables:

1. **Positive-definite metric operators and quasi-Hermiticity**
   (`PaperLib.ContinuousLinearMap.IsPosDefMetric`,
   `PaperLib.ContinuousLinearMap.IsQuasiHermitianWith`,
   `PaperLib.ContinuousLinearMap.IsQuasiHermitian`): self-adjointness, strict positivity
   $\mathrm{Re}\,\langle v, \Theta v \rangle > 0$ for $v \neq 0$, real quadratic forms,
   injectivity, finite-dimensional invertibility as a continuous linear equivalence, and metric
   intertwining $A^\dagger \Theta = \Theta A$.
2. **Stationary Dyson correspondence and conjugate Schrödinger equations**
   (`PaperLib.ContinuousLinearMap.dysonMetric`, `PaperLib.ContinuousLinearMap.dysonPullDown`,
   `PaperLib.ContinuousLinearMap.dysonDoubleKet`, `PaperLib.ContinuousLinearMap.dysonDoubleBra`):
   metric positivity and invertibility $\Theta^{-1} = \Omega^{-1} (\Omega^{-1})^\dagger$,
   quasi-Hermiticity equivalence $A^\dagger \Theta = \Theta A \iff \mathfrak{a}^\dagger =
   \mathfrak{a}$, equivalence of the reference, preconditioned ket, and conjugate double-ket
   Schrödinger equations on open intervals, expectation-value equivalence, and conservation of the
   physical inner product.
3. **Positive-definite square-root factorization and unitary gauge classification**
   (`PaperLib.ContinuousLinearMap.posDefSqrt`): existence, uniqueness, invertibility, and commutant
   preservation of the positive-definite square root $\Theta^{1/2}$ on finite-dimensional complex
   Hilbert spaces, canonical Dyson factorization $\Theta = (\Theta^{1/2})^\dagger \Theta^{1/2}$, and
   classification $\Theta = \Omega^\dagger \Omega \iff \Omega = U \circ \Theta^{1/2}$ for a unique
   unitary isomorphism $U : H \simeqₗᵢ[\mathbb{C}] L$.
4. **Hermitian parameterization and Euclidean matrix bridge**
   (`PaperLib.ContinuousLinearMap.hermitianToQuasiHermitian`,
   `PaperLib.Matrix.isPosDef_iff_isPosDefMetric_toEuclideanLin`,
   `PaperLib.Matrix.isQuasiHermitianWith_iff_toEuclideanLin`): $\mathbb{R}$-linear isomorphism
   between self-adjoint and $\Theta$-quasi-Hermitian operators and bridge to
   `PaperLib.Matrix.IsQuasiHermitianWith` (from `PaperLib.LinearAlgebra.Matrix.PseudoHermitian`).

## Main definitions

* `PaperLib.ContinuousLinearMap.IsPosDefMetric`,
  `PaperLib.ContinuousLinearMap.IsPosDefMetric.toEquiv`,
  `PaperLib.ContinuousLinearMap.IsQuasiHermitianWith`,
  `PaperLib.ContinuousLinearMap.IsQuasiHermitian`.
* `PaperLib.ContinuousLinearMap.dysonDoubleKet`, `PaperLib.ContinuousLinearMap.dysonDoubleBra`,
  `PaperLib.ContinuousLinearMap.dysonMetric`, `PaperLib.ContinuousLinearMap.dysonPullDown`,
  `PaperLib.ContinuousLinearMap.adjointEquiv`, `PaperLib.ContinuousLinearMap.dysonMetricEquiv`.
* `PaperLib.ContinuousLinearMap.posDefSqrt`.
* `PaperLib.ContinuousLinearMap.selfAdjointSubmodule`,
  `PaperLib.ContinuousLinearMap.quasiHermitianSubmodule`,
  `PaperLib.ContinuousLinearMap.hermitianToQuasiHermitian`.

## Main results

* `PaperLib.ContinuousLinearMap.IsPosDefMetric.inv_isPosDefMetric`,
  `PaperLib.ContinuousLinearMap.isQuasiHermitianWith_dysonPullDown_iff`,
  `PaperLib.ContinuousLinearMap.stationary_schrodinger_ket_iff`,
  `PaperLib.ContinuousLinearMap.stationary_schrodinger_doubleKet_iff`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonPullDown`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_stationary_const`.
* `PaperLib.ContinuousLinearMap.posDefSqrt_sq`, `PaperLib.ContinuousLinearMap.posDefSqrt_unique`,
  `PaperLib.ContinuousLinearMap.posDefSqrt_comm`,
  `PaperLib.ContinuousLinearMap.dysonMetric_eq_iff_unitary_comp`.
* `PaperLib.Matrix.isPosDef_iff_isPosDefMetric_toEuclideanLin`,
  `PaperLib.Matrix.isQuasiHermitianWith_iff_toEuclideanLin`.

## References

* F. G. Scholtz, H. B. Geyer, and F. J. W. Hahne, *Quasi-Hermitian operators in quantum mechanics
  and the variational principle*, Annals of Physics **213** (1992), no. 1, 74–101,
  DOI `10.1016/0003-4916(92)90284-s`.
* A. Mostafazadeh, *Pseudo-Hermitian representation of quantum mechanics*, International Journal
  of Geometric Methods in Modern Physics **7** (2010), no. 7, 1191–1306,
  DOI `10.1142/s0219887810004816`.
* T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer-Verlag,
  Berlin, 1995, DOI `10.1007/978-3-642-66282-9`.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics **68**,
  Springer, New York, 1980, DOI `10.1007/978-1-4612-6027-1`.
* Miloslav Znojil, *Quasi-Hermitian formulation of quantum mechanics using two conjugate
  Schr\"{o}dinger equations*, arXiv:2306.12179 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section SingleHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Part 1: Positive-Definite Metric Operators and Quasi-Hermiticity -/

/-- A bounded linear operator $\Theta \in \mathcal{B}(H)$ on a complex Hilbert space is a
**positive-definite metric operator** if $\Theta^\dagger = \Theta$ and
$\mathrm{Re}\,\langle v, \Theta v \rangle > 0$ for every nonzero $v \in H$. -/
@[expose] def IsPosDefMetric (Θ : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint Θ ∧ ∀ v : H, v ≠ 0 → 0 < Complex.re ⟪v, Θ v⟫_ℂ

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsPosDefMetric`. -/
theorem isPosDefMetric_def (Θ : H →L[ℂ] H) :
    IsPosDefMetric Θ = (IsSelfAdjoint Θ ∧ ∀ v : H, v ≠ 0 → 0 < Complex.re ⟪v, Θ v⟫_ℂ) := rfl

@[grind =]
theorem isPosDefMetric_iff {Θ : H →L[ℂ] H} :
    IsPosDefMetric Θ ↔ IsSelfAdjoint Θ ∧ ∀ v : H, v ≠ 0 → 0 < Complex.re ⟪v, Θ v⟫_ℂ := Iff.rfl

/-- Extract self-adjointness $\Theta^\dagger = \Theta$ from `IsPosDefMetric Θ`. -/
theorem IsPosDefMetric.isSelfAdjoint {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) :
    IsSelfAdjoint Θ := hΘ.1

/-- Extract strict positivity $\mathrm{Re}\,\langle v, \Theta v \rangle > 0$ for $v \neq 0$. -/
theorem IsPosDefMetric.pos {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {v : H} (hv : v ≠ 0) :
    0 < Complex.re ⟪v, Θ v⟫_ℂ := hΘ.2 v hv

/-- For a self-adjoint operator $\Theta$, the quadratic form $\langle v, \Theta v \rangle$ has
zero imaginary part. -/
theorem inner_im_eq_zero_of_isSelfAdjoint {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ) (v : H) :
    Complex.im ⟪v, Θ v⟫_ℂ = 0 := by
  have hsym : (Θ : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hΘ
  have hvv : ⟪Θ v, v⟫_ℂ = ⟪v, Θ v⟫_ℂ := hsym v v
  have hconj : starRingEnd ℂ ⟪v, Θ v⟫_ℂ = ⟪v, Θ v⟫_ℂ :=
    (inner_conj_symm _ _).trans hvv
  exact Complex.conj_eq_iff_im.mp hconj

/-- For a self-adjoint operator $\Theta$, $\langle v, \Theta v \rangle$ equals its real part cast
to $\mathbb{C}$. -/
theorem inner_eq_re_of_isSelfAdjoint {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ) (v : H) :
    ⟪v, Θ v⟫_ℂ = (Complex.re ⟪v, Θ v⟫_ℂ : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [inner_im_eq_zero_of_isSelfAdjoint hΘ v]

/-- For a positive-definite metric $\Theta$, $\langle v, \Theta v \rangle \neq 0$ for every
nonzero $v \in H$. -/
theorem IsPosDefMetric.inner_ne_zero {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {v : H} (hv : v ≠ 0) : ⟪v, Θ v⟫_ℂ ≠ 0 := by
  intro h0
  have hpos := hΘ.pos hv
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Every positive-definite metric operator $\Theta$ is injective. -/
theorem IsPosDefMetric.injective {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) :
    Function.Injective Θ := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hpos := hΘ.pos hv0
  rw [hv, inner_zero_right, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- On a finite-dimensional complex Hilbert space, every positive-definite metric operator $\Theta$
is bijective. -/
theorem IsPosDefMetric.bijective [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) : Function.Bijective Θ :=
  ⟨hΘ.injective, LinearMap.injective_iff_surjective.mp hΘ.injective⟩

/-- On a finite-dimensional complex Hilbert space, a positive-definite metric operator $\Theta$
upgrades canonically to a continuous linear automorphism $H \simeq_L[\mathbb{C}] H$. -/
@[expose] noncomputable def IsPosDefMetric.toEquiv [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) : H ≃L[ℂ] H :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective (Θ : H →ₗ[ℂ] H) hΘ.bijective)

@[simp]
theorem IsPosDefMetric.toEquiv_apply [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) (v : H) : hΘ.toEquiv v = Θ v := rfl

@[simp]
theorem IsPosDefMetric.coe_toEquiv [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) : (hΘ.toEquiv : H →L[ℂ] H) = Θ := by
  ext v; rfl

@[simp]
theorem IsPosDefMetric.apply_symm_apply [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) (v : H) : Θ (hΘ.toEquiv.symm v) = v :=
  hΘ.toEquiv.apply_symm_apply v

@[simp]
theorem IsPosDefMetric.symm_apply_apply [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) (v : H) : hΘ.toEquiv.symm (Θ v) = v :=
  hΘ.toEquiv.symm_apply_apply v

/-- On a finite-dimensional complex Hilbert space, the inverse $\Theta^{-1}$ of a positive-definite
metric operator is again a positive-definite metric operator. -/
theorem IsPosDefMetric.inv_isPosDefMetric [FiniteDimensional ℂ H] {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) : IsPosDefMetric (hΘ.toEquiv.symm : H →L[ℂ] H) := by
  have hsym : (Θ : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_, fun v hv ↦ ?_⟩
  · have h1 : ⟪(hΘ.toEquiv.symm : H →L[ℂ] H) u, v⟫_ℂ =
        ⟪Θ (hΘ.toEquiv.symm u), hΘ.toEquiv.symm v⟫_ℂ := by
      nth_rw 1 [← hΘ.apply_symm_apply v]
      exact (hsym (hΘ.toEquiv.symm u) (hΘ.toEquiv.symm v)).symm
    have h2 : ⟪Θ (hΘ.toEquiv.symm u), hΘ.toEquiv.symm v⟫_ℂ =
        ⟪u, (hΘ.toEquiv.symm : H →L[ℂ] H) v⟫_ℂ := by
      rw [hΘ.apply_symm_apply u]; rfl
    exact h1.trans h2
  · have hw0 : hΘ.toEquiv.symm v ≠ 0 := by
      intro hw
      apply hv
      have hΘw : Θ (hΘ.toEquiv.symm v) = Θ 0 := congrArg Θ hw
      rwa [hΘ.apply_symm_apply, map_zero] at hΘw
    have hpos := hΘ.pos hw0
    have heq : ⟪v, (hΘ.toEquiv.symm : H →L[ℂ] H) v⟫_ℂ =
        ⟪hΘ.toEquiv.symm v, Θ (hΘ.toEquiv.symm v)⟫_ℂ := by
      nth_rw 1 [← hΘ.apply_symm_apply v]
      exact hsym (hΘ.toEquiv.symm v) (hΘ.toEquiv.symm v)
    rwa [heq]

/-- An operator $A \in \mathcal{B}(H)$ is **quasi-Hermitian with respect to $\Theta$** if $\Theta$
is a positive-definite metric operator and $A^\dagger \Theta = \Theta A$. -/
@[expose] def IsQuasiHermitianWith (A Θ : H →L[ℂ] H) : Prop :=
  IsPosDefMetric Θ ∧ adjoint A ∘L Θ = Θ ∘L A

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsQuasiHermitianWith`. -/
theorem isQuasiHermitianWith_def (A Θ : H →L[ℂ] H) :
    IsQuasiHermitianWith A Θ = (IsPosDefMetric Θ ∧ adjoint A ∘L Θ = Θ ∘L A) := rfl

@[grind =]
theorem isQuasiHermitianWith_iff {A Θ : H →L[ℂ] H} :
    IsQuasiHermitianWith A Θ ↔ IsPosDefMetric Θ ∧ adjoint A ∘L Θ = Θ ∘L A := Iff.rfl

/-- Extract the positive-definite metric property from `IsQuasiHermitianWith A Θ`. -/
theorem IsQuasiHermitianWith.isPosDefMetric {A Θ : H →L[ℂ] H} (h : IsQuasiHermitianWith A Θ) :
    IsPosDefMetric Θ := h.1

/-- Extract the metric intertwining identity $A^\dagger \Theta = \Theta A$. -/
theorem IsQuasiHermitianWith.adjoint_comp_eq {A Θ : H →L[ℂ] H} (h : IsQuasiHermitianWith A Θ) :
    adjoint A ∘L Θ = Θ ∘L A := h.2

/-- An operator $A \in \mathcal{B}(H)$ is **quasi-Hermitian** if it is quasi-Hermitian with
respect to some positive-definite metric operator $\Theta$. -/
@[expose] def IsQuasiHermitian (A : H →L[ℂ] H) : Prop :=
  ∃ Θ : H →L[ℂ] H, IsQuasiHermitianWith A Θ

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsQuasiHermitian`. -/
theorem isQuasiHermitian_def (A : H →L[ℂ] H) :
    IsQuasiHermitian A = ∃ Θ : H →L[ℂ] H, IsQuasiHermitianWith A Θ := rfl

@[grind =]
theorem isQuasiHermitian_iff {A : H →L[ℂ] H} :
    IsQuasiHermitian A ↔ ∃ Θ : H →L[ℂ] H, IsQuasiHermitianWith A Θ := Iff.rfl

/-- Witness `IsQuasiHermitian A` from `IsQuasiHermitianWith A Θ`. -/
theorem IsQuasiHermitianWith.isQuasiHermitian {A Θ : H →L[ℂ] H}
    (h : IsQuasiHermitianWith A Θ) : IsQuasiHermitian A := ⟨Θ, h⟩

/-- The identity operator `1` is a positive-definite metric operator. -/
theorem isPosDefMetric_one : IsPosDefMetric (1 : H →L[ℂ] H) := by
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ rfl, fun v hv ↦ ?_⟩
  change 0 < Complex.re ⟪v, v⟫_ℂ
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

theorem isQuasiHermitianWith_one_iff {A : H →L[ℂ] H} :
    IsQuasiHermitianWith A (1 : H →L[ℂ] H) ↔ IsSelfAdjoint A := by
  have h1 : adjoint A ∘L (1 : H →L[ℂ] H) = adjoint A := ext fun _ ↦ rfl
  have h2 : (1 : H →L[ℂ] H) ∘L A = A := ext fun _ ↦ rfl
  rw [isQuasiHermitianWith_iff, and_iff_right isPosDefMetric_one, h1, h2]
  rfl

/-- The **double-ket vector** $|\psi\rangle\!\rangle = \Theta |\psi\rangle$ associated with a
metric operator $\Theta \in \mathcal{B}(H)$ and ket $|\psi\rangle \in H$. -/
@[expose] def dysonDoubleKet (Θ : H →L[ℂ] H) (ψ : H) : H := Θ ψ

omit [CompleteSpace H] in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonDoubleKet`. -/
theorem dysonDoubleKet_def (Θ : H →L[ℂ] H) (ψ : H) :
    dysonDoubleKet Θ ψ = Θ ψ := rfl

omit [CompleteSpace H] in
@[grind =]
theorem dysonDoubleKet_apply (Θ : H →L[ℂ] H) (ψ : H) :
    dysonDoubleKet Θ ψ = Θ ψ := rfl

/-- The **double-bra pairing** $\langle\!\langle \phi | \psi \rangle = \langle \phi, \Theta \psi
\rangle_H$ associated with a metric operator $\Theta \in \mathcal{B}(H)$. -/
@[expose] def dysonDoubleBra (Θ : H →L[ℂ] H) (φ ψ : H) : ℂ := ⟪φ, Θ ψ⟫_ℂ

omit [CompleteSpace H] in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonDoubleBra`. -/
theorem dysonDoubleBra_def (Θ : H →L[ℂ] H) (φ ψ : H) :
    dysonDoubleBra Θ φ ψ = ⟪φ, Θ ψ⟫_ℂ := rfl

omit [CompleteSpace H] in
@[grind =]
theorem dysonDoubleBra_apply (Θ : H →L[ℂ] H) (φ ψ : H) :
    dysonDoubleBra Θ φ ψ = ⟪φ, Θ ψ⟫_ℂ := rfl

/-- When $\Theta$ is self-adjoint, the double-bra pairing $\langle\!\langle \phi | \psi \rangle$
coincides with the Hilbert inner product $\langle \phi\!\rangle\!\rangle, \psi \rangle_H$. -/
theorem dysonDoubleBra_eq_inner_doubleKet {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ) (φ ψ : H) :
    dysonDoubleBra Θ φ ψ = ⟪dysonDoubleKet Θ φ, ψ⟫_ℂ := by
  rw [dysonDoubleBra_apply, dysonDoubleKet_apply]
  exact (isSelfAdjoint_iff_isSymmetric.mp hΘ φ ψ).symm

/-- **Derivative of the physical inner product under stationary conjugate dynamics**: if
$H^\dagger \Theta = \Theta H$, $\mathrm{i}\dot{\phi}(t) = H\phi(t)$, and
$\mathrm{i}\dot{\psi}(t) = H\psi(t)$ on an open set $I \subseteq \mathbb{R}$, then
$\frac{d}{dt}\langle\!\langle \phi(t) | \psi(t) \rangle = 0$ on $I$. -/
theorem dysonDoubleBra_stationary_deriv_eq_zero {Θ H₀ : H →L[ℂ] H}
    (hH : adjoint H₀ ∘L Θ = Θ ∘L H₀)
    {I : Set ℝ} (hI : IsOpen I) {φ ψ : ℝ → H}
    (hφ_diff : DifferentiableOn ℝ φ I) (hψ_diff : DifferentiableOn ℝ ψ I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv φ t = H₀ (φ t))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = H₀ (ψ t))
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ dysonDoubleBra Θ (φ s) (ψ s)) t = 0 := by
  have hφt : HasDerivAt φ (deriv φ t) t :=
    ((hφ_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hψt : HasDerivAt ψ (deriv ψ t) t :=
    ((hψ_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hΘψt : HasDerivAt (fun s ↦ Θ (ψ s)) (Θ (deriv ψ t)) t :=
    (Θ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψt
  have hpair := hφt.inner ℂ hΘψt
  have hdφ : deriv φ t = -Complex.I • H₀ (φ t) := by
    have := congrArg (fun z : H ↦ -Complex.I • z) (hφ_eq t ht)
    simpa [smul_smul] using this
  have hdψ : deriv ψ t = -Complex.I • H₀ (ψ t) := by
    have := congrArg (fun z : H ↦ -Complex.I • z) (hψ_eq t ht)
    simpa [smul_smul] using this
  change deriv (fun s ↦ ⟪φ s, Θ (ψ s)⟫_ℂ) t = 0
  rw [hpair.deriv, hdφ, hdψ, Θ.map_smul, inner_smul_left, inner_smul_right, map_neg,
    Complex.conj_I]
  have hadj : ⟪H₀ (φ t), Θ (ψ t)⟫_ℂ = ⟪φ t, Θ (H₀ (ψ t))⟫_ℂ := by
    rw [← adjoint_inner_right, ← comp_apply (adjoint H₀), hH, comp_apply]
  rw [hadj]
  ring

/-- **Conservation of the physical inner product under stationary conjugate dynamics**: on a
connected open interval $I \subseteq \mathbb{R}$, $\langle\!\langle \phi(t) | \psi(t) \rangle$ is
constant in $t \in I$. -/
theorem dysonDoubleBra_stationary_const {Θ H₀ : H →L[ℂ] H}
    (hH : adjoint H₀ ∘L Θ = Θ ∘L H₀)
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I) {φ ψ : ℝ → H}
    (hφ_diff : DifferentiableOn ℝ φ I) (hψ_diff : DifferentiableOn ℝ ψ I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv φ t = H₀ (φ t))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = H₀ (ψ t))
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    dysonDoubleBra Θ (φ t) (ψ t) = dysonDoubleBra Θ (φ t₀) (ψ t₀) := by
  have hdiff : DifferentiableOn ℝ (fun s ↦ dysonDoubleBra Θ (φ s) (ψ s)) I := by
    intro s hs
    have hφs : HasDerivAt φ (deriv φ s) s :=
      ((hφ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    have hψs : HasDerivAt ψ (deriv ψ s) s :=
      ((hψ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    exact (hφs.inner ℂ ((Θ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hψs)).differentiableAt
      |>.differentiableWithinAt
  exact hI.is_const_of_deriv_eq_zero hIconn hdiff
    (fun s hs ↦ dysonDoubleBra_stationary_deriv_eq_zero hH hI hφ_diff hψ_diff hφ_eq hψ_eq hs)
    ht ht₀

end SingleHilbertSpace

section TwoHilbertSpaces

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-! ### Part 2: Stationary Dyson Correspondence and Conjugate Schrödinger Equations -/

/-- The **Dyson metric operator** $\Theta = \Omega^\dagger \Omega \in \mathcal{B}(H)$ induced by an
invertible continuous linear Dyson map $\Omega : H \simeq_L[\mathbb{C}] L$. -/
@[expose] noncomputable def dysonMetric (Ω : H ≃L[ℂ] L) : H →L[ℂ] H :=
  adjoint (Ω : H →L[ℂ] L) ∘L (Ω : H →L[ℂ] L)

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonMetric`. -/
theorem dysonMetric_def (Ω : H ≃L[ℂ] L) :
    dysonMetric Ω = adjoint (Ω : H →L[ℂ] L) ∘L (Ω : H →L[ℂ] L) := rfl

@[simp, grind =]
theorem dysonMetric_apply (Ω : H ≃L[ℂ] L) (v : H) :
    dysonMetric Ω v = adjoint (Ω : H →L[ℂ] L) (Ω v) := rfl

theorem inner_dysonMetric (Ω : H ≃L[ℂ] L) (u v : H) :
    ⟪u, dysonMetric Ω v⟫_ℂ = ⟪Ω u, Ω v⟫_ℂ := by
  rw [dysonMetric_apply, adjoint_inner_right]
  rfl

/-- The **Dyson pull-down** $A = \Omega^{-1} \mathfrak{a} \Omega \in \mathcal{B}(H)$ of a bounded
linear operator $\mathfrak{a} \in \mathcal{B}(L)$ along $\Omega : H \simeq_L[\mathbb{C}] L$. -/
@[expose] def dysonPullDown (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) : H →L[ℂ] H :=
  (Ω.symm : L →L[ℂ] H) ∘L a ∘L (Ω : H →L[ℂ] L)

omit [CompleteSpace H] [CompleteSpace L] in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonPullDown`. -/
theorem dysonPullDown_def (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) :
    dysonPullDown Ω a = (Ω.symm : L →L[ℂ] H) ∘L a ∘L (Ω : H →L[ℂ] L) := rfl

omit [CompleteSpace H] [CompleteSpace L] in
@[simp, grind =]
theorem dysonPullDown_apply (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) (v : H) :
    dysonPullDown Ω a v = Ω.symm (a (Ω v)) := rfl

/-- For $\Theta = \Omega^\dagger \Omega$ and $|\psi\rangle = \Omega^{-1} |\psi^{(SP)}\rangle$, the
double-ket equals $\Omega^\dagger |\psi^{(SP)}\rangle$. -/
theorem dysonDoubleKet_dysonMetric_symm (Ω : H ≃L[ℂ] L) (ψSP : L) :
    dysonDoubleKet (dysonMetric Ω) (Ω.symm ψSP) = adjoint (Ω : H →L[ℂ] L) ψSP := by
  simp [dysonDoubleKet_apply, dysonMetric_apply]

/-- The Dyson metric $\Theta = \Omega^\dagger \Omega$ is self-adjoint. -/
theorem dysonMetric_isSelfAdjoint (Ω : H ≃L[ℂ] L) :
    IsSelfAdjoint (dysonMetric Ω) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro u v
  calc ⟪(dysonMetric Ω : H →ₗ[ℂ] H) u, v⟫_ℂ
      = ⟪adjoint (Ω : H →L[ℂ] L) (Ω u), v⟫_ℂ := rfl
    _ = ⟪(Ω : H →L[ℂ] L) u, (Ω : H →L[ℂ] L) v⟫_ℂ := adjoint_inner_left _ _ _
    _ = ⟪u, (dysonMetric Ω : H →ₗ[ℂ] H) v⟫_ℂ := (adjoint_inner_right _ _ _).symm

/-- The Dyson metric $\Theta = \Omega^\dagger \Omega$ is a positive-definite metric operator. -/
theorem dysonMetric_isPosDefMetric (Ω : H ≃L[ℂ] L) :
    IsPosDefMetric (dysonMetric Ω) := by
  refine ⟨dysonMetric_isSelfAdjoint Ω, fun v hv ↦ ?_⟩
  rw [inner_dysonMetric, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (Ω.injective (by simpa using h0)))

/-- The adjoint of a continuous linear equivalence $\Omega : H \simeq_L[\mathbb{C}] L$ is a
continuous linear equivalence $L \simeq_L[\mathbb{C}] H$ with inverse $(\Omega^{-1})^\dagger$. -/
@[expose] noncomputable def adjointEquiv (Ω : H ≃L[ℂ] L) : L ≃L[ℂ] H where
  toLinearEquiv :=
    { toFun := adjoint (Ω : H →L[ℂ] L)
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := adjoint (Ω.symm : L →L[ℂ] H)
      left_inv := fun y ↦ by
        have hcomp : (Ω : H →L[ℂ] L) ∘L (Ω.symm : L →L[ℂ] H) = 1 := by
          ext z; simp
        have hadj := congrArg adjoint hcomp
        rw [adjoint_comp, adjoint_one] at hadj
        exact DFunLike.congr_fun hadj y
      right_inv := fun x ↦ by
        have hcomp : (Ω.symm : L →L[ℂ] H) ∘L (Ω : H →L[ℂ] L) = 1 := by
          ext z; simp
        have hadj := congrArg adjoint hcomp
        rw [adjoint_comp, adjoint_one] at hadj
        exact DFunLike.congr_fun hadj x }
  continuous_toFun := (adjoint (Ω : H →L[ℂ] L)).continuous
  continuous_invFun := (adjoint (Ω.symm : L →L[ℂ] H)).continuous

@[simp]
theorem adjointEquiv_apply (Ω : H ≃L[ℂ] L) (y : L) :
    adjointEquiv Ω y = adjoint (Ω : H →L[ℂ] L) y := rfl

@[simp]
theorem adjointEquiv_symm_apply (Ω : H ≃L[ℂ] L) (x : H) :
    (adjointEquiv Ω).symm x = adjoint (Ω.symm : L →L[ℂ] H) x := rfl

/-- For any invertible Dyson map $\Omega : H \simeq_L[\mathbb{C}] L$, the Dyson metric
$\Theta = \Omega^\dagger \Omega$ is a continuous linear automorphism $H \simeq_L[\mathbb{C}] H$
with inverse $\Theta^{-1} = \Omega^{-1} (\Omega^{-1})^\dagger$. -/
@[expose] noncomputable def dysonMetricEquiv (Ω : H ≃L[ℂ] L) : H ≃L[ℂ] H :=
  Ω.trans (adjointEquiv Ω)

@[simp]
theorem dysonMetricEquiv_apply (Ω : H ≃L[ℂ] L) (v : H) :
    dysonMetricEquiv Ω v = dysonMetric Ω v := rfl

@[simp]
theorem dysonMetricEquiv_symm_apply (Ω : H ≃L[ℂ] L) (v : H) :
    (dysonMetricEquiv Ω).symm v = Ω.symm (adjoint (Ω.symm : L →L[ℂ] H) v) := rfl

/-- Explicit formula $A^\dagger \Theta = \Omega^\dagger \mathfrak{a}^\dagger \Omega$ for a
pulled-down operator $A = \Omega^{-1} \mathfrak{a} \Omega$. -/
theorem adjoint_dysonPullDown_comp_dysonMetric (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) :
    adjoint (dysonPullDown Ω a) ∘L dysonMetric Ω =
      adjoint (Ω : H →L[ℂ] L) ∘L adjoint a ∘L (Ω : H →L[ℂ] L) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  have h1 : ⟪dysonPullDown Ω a u, dysonMetric Ω v⟫_ℂ = ⟪a (Ω u), Ω v⟫_ℂ := by
    change ⟪Ω.symm (a (Ω u)), adjoint (Ω : H →L[ℂ] L) (Ω v)⟫_ℂ = ⟪a (Ω u), Ω v⟫_ℂ
    rw [adjoint_inner_right]
    simp
  calc ⟪u, (adjoint (dysonPullDown Ω a) ∘L dysonMetric Ω) v⟫_ℂ
      = ⟪dysonPullDown Ω a u, dysonMetric Ω v⟫_ℂ := by rw [comp_apply, adjoint_inner_right]
    _ = ⟪a (Ω u), Ω v⟫_ℂ := h1
    _ = ⟪Ω u, adjoint a (Ω v)⟫_ℂ := (adjoint_inner_right _ _ _).symm
    _ = ⟪u, (adjoint (Ω : H →L[ℂ] L) ∘L adjoint a ∘L (Ω : H →L[ℂ] L)) v⟫_ℂ := by
        simp only [comp_apply, ContinuousLinearEquiv.coe_coe, adjoint_inner_right]

/-- Explicit formula $\Theta A = \Omega^\dagger \mathfrak{a} \Omega$ for a pulled-down operator
$A = \Omega^{-1} \mathfrak{a} \Omega$. -/
theorem dysonMetric_comp_dysonPullDown (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) :
    dysonMetric Ω ∘L dysonPullDown Ω a =
      adjoint (Ω : H →L[ℂ] L) ∘L a ∘L (Ω : H →L[ℂ] L) := by
  ext v
  simp [dysonMetric_apply, dysonPullDown_apply]

/-- A pulled-down operator $A = \Omega^{-1} \mathfrak{a} \Omega$ is $\Theta$-quasi-Hermitian
($\Theta = \Omega^\dagger \Omega$) if and only if $\mathfrak{a}$ is self-adjoint. -/
theorem isQuasiHermitianWith_dysonPullDown_iff (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) :
    IsQuasiHermitianWith (dysonPullDown Ω a) (dysonMetric Ω) ↔ IsSelfAdjoint a := by
  rw [isQuasiHermitianWith_iff, and_iff_right (dysonMetric_isPosDefMetric Ω),
    adjoint_dysonPullDown_comp_dysonMetric, dysonMetric_comp_dysonPullDown]
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · ext y
    have hv := DFunLike.congr_fun h (Ω.symm y)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      at hv
    exact (adjointEquiv Ω).injective hv
  · change star a = a at ha
    rw [← _root_.ContinuousLinearMap.star_eq_adjoint, ha]

/-- Helper lemma: applying a constant real-linear map $T$ commutes with `deriv` on an open
set $I \subseteq \mathbb{R}$. -/
private theorem clm_comp_deriv_eq_deriv_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hf : DifferentiableOn ℝ f I) {t : ℝ} (ht : t ∈ I) :
    T (deriv f t) = deriv (fun s ↦ T (f s)) t := by
  have hft : HasDerivAt f (deriv f t) t :=
    ((hf t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  exact (T.hasFDerivAt.comp_hasDerivAt t hft).deriv.symm

omit [CompleteSpace H] [CompleteSpace L] in
/-- **Stationary Schrödinger equation equivalence (ket)**: on an open set $I \subseteq \mathbb{R}$,
$|\psi^{(SP)}\rangle$ solves $\mathrm{i}\frac{d}{dt}|\psi^{(SP)}(t)\rangle =
\mathfrak{h}|\psi^{(SP)}(t)\rangle$ iff $|\psi(t)\rangle = \Omega^{-1}|\psi^{(SP)}(t)\rangle$
solves $\mathrm{i}\frac{d}{dt}|\psi(t)\rangle = H|\psi(t)\rangle$ with
$H = \Omega^{-1} \mathfrak{h} \Omega$. -/
theorem stationary_schrodinger_ket_iff (Ω : H ≃L[ℂ] L) (h : L →L[ℂ] L)
    {I : Set ℝ} (hI : IsOpen I) {ψSP : ℝ → L} (hψ : DifferentiableOn ℝ ψSP I) :
    (∀ t ∈ I, Complex.I • deriv ψSP t = h (ψSP t)) ↔
      (∀ t ∈ I, Complex.I • deriv (fun s ↦ Ω.symm (ψSP s)) t =
        dysonPullDown Ω h (Ω.symm (ψSP t))) := by
  have hΩinv : ∀ t ∈ I, deriv (fun s ↦ Ω.symm (ψSP s)) t = Ω.symm (deriv ψSP t) := fun t ht ↦
    (clm_comp_deriv_eq_deriv_comp ((Ω.symm : L →L[ℂ] H).restrictScalars ℝ) hI hψ ht).symm
  refine forall₂_congr fun t ht ↦ ?_
  rw [hΩinv t ht, ← map_smul, dysonPullDown_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨fun heq ↦ congrArg Ω.symm heq, fun heq ↦ Ω.symm.injective heq⟩

/-- **Stationary Schrödinger equation equivalence (double-ket)**: when $\mathfrak{h}^\dagger =
\mathfrak{h}$ and $H = \Omega^{-1}\mathfrak{h}\Omega$, $|\psi(t)\rangle =
\Omega^{-1}|\psi^{(SP)}(t)\rangle$ solves $\mathrm{i}\frac{d}{dt}|\psi(t)\rangle = H|\psi(t)\rangle$
if and only if $|\psi(t)\rangle\!\rangle = \Theta |\psi(t)\rangle$ solves
$\mathrm{i}\frac{d}{dt}|\psi(t)\rangle\!\rangle = H^\dagger |\psi(t)\rangle\!\rangle$. -/
theorem stationary_schrodinger_doubleKet_iff (Ω : H ≃L[ℂ] L) {h : L →L[ℂ] L}
    (hh : IsSelfAdjoint h) {I : Set ℝ} (hI : IsOpen I)
    {ψSP : ℝ → L} (hψ : DifferentiableOn ℝ ψSP I) :
    (∀ t ∈ I, Complex.I • deriv (fun s ↦ Ω.symm (ψSP s)) t =
        dysonPullDown Ω h (Ω.symm (ψSP t))) ↔
      (∀ t ∈ I,
        Complex.I • deriv (fun s ↦ dysonDoubleKet (dysonMetric Ω) (Ω.symm (ψSP s))) t =
        adjoint (dysonPullDown Ω h) (dysonDoubleKet (dysonMetric Ω) (Ω.symm (ψSP t)))) := by
  let ψ : ℝ → H := fun s ↦ Ω.symm (ψSP s)
  have hψdiff : DifferentiableOn ℝ ψ I :=
    ((Ω.symm : L →L[ℂ] H).restrictScalars ℝ).differentiable.comp_differentiableOn hψ
  have hΘ : ∀ t ∈ I, deriv (fun s ↦ dysonDoubleKet (dysonMetric Ω) (ψ s)) t =
      dysonMetric Ω (deriv ψ t) := fun t ht ↦
    (clm_comp_deriv_eq_deriv_comp ((dysonMetric Ω).restrictScalars ℝ) hI hψdiff ht).symm
  have hqh : adjoint (dysonPullDown Ω h) ∘L dysonMetric Ω =
      dysonMetric Ω ∘L dysonPullDown Ω h :=
    ((isQuasiHermitianWith_dysonPullDown_iff Ω h).mpr hh).adjoint_comp_eq
  refine forall₂_congr fun t ht ↦ ?_
  change Complex.I • deriv ψ t = dysonPullDown Ω h (ψ t) ↔
    Complex.I • deriv (fun s ↦ dysonDoubleKet (dysonMetric Ω) (ψ s)) t =
      adjoint (dysonPullDown Ω h) (dysonDoubleKet (dysonMetric Ω) (ψ t))
  rw [hΘ t ht, ← map_smul, dysonDoubleKet_apply, ← comp_apply (adjoint (dysonPullDown Ω h)),
    hqh, comp_apply]
  exact ⟨fun heq ↦ congrArg (dysonMetric Ω) heq,
    fun heq ↦ (dysonMetric_isPosDefMetric Ω).injective heq⟩

/-- **Expectation-value and matrix-element equivalence**: for any stationary operator
$\mathfrak{a} \in \mathcal{B}(L)$ and its pull-down $A = \Omega^{-1}\mathfrak{a}\Omega$,
$\langle\!\langle \phi | A | \psi \rangle = \langle \phi^{(SP)}, \mathfrak{a} \psi^{(SP)} \rangle$
for $|\phi\rangle = \Omega^{-1}|\phi^{(SP)}\rangle$ and
$|\psi\rangle = \Omega^{-1}|\psi^{(SP)}\rangle$. -/
theorem dysonDoubleBra_dysonPullDown (Ω : H ≃L[ℂ] L) (a : L →L[ℂ] L) (φSP ψSP : L) :
    dysonDoubleBra (dysonMetric Ω) (Ω.symm φSP) (dysonPullDown Ω a (Ω.symm ψSP)) =
      ⟪φSP, a ψSP⟫_ℂ := by
  simp only [dysonDoubleBra_apply, inner_dysonMetric, dysonPullDown_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- When $\mathfrak{a} \in \mathcal{B}(L)$ is self-adjoint, the diagonal expectation value
$\langle\!\langle \psi | A | \psi \rangle$ is real ($\mathrm{Im} = 0$). -/
theorem dysonDoubleBra_dysonPullDown_im_eq_zero (Ω : H ≃L[ℂ] L) {a : L →L[ℂ] L}
    (ha : IsSelfAdjoint a) (ψSP : L) :
    Complex.im (dysonDoubleBra (dysonMetric Ω) (Ω.symm ψSP)
      (dysonPullDown Ω a (Ω.symm ψSP))) = 0 := by
  rw [dysonDoubleBra_dysonPullDown]
  exact inner_im_eq_zero_of_isSelfAdjoint ha ψSP

end TwoHilbertSpaces

/-! ### Part 3: Positive-Definite Square-Root Factorization and Unitary Gauge Classification -/

section FiniteDimSingle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Spectral eigenvalue of a positive-definite metric $\Theta$ along its $i$-th orthonormal
eigenvector $b_i$: $\theta_i = \mathrm{Re}\,\langle b_i, \Theta b_i \rangle > 0$. -/
private noncomputable def metricEigenvalue (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (i : Fin (Module.finrank ℂ H)) : ℝ :=
  (isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint).eigenvalues rfl i

private theorem metricEigenvalue_pos (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (i : Fin (Module.finrank ℂ H)) : 0 < metricEigenvalue Θ hΘ i := by
  let hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsym.eigenvectorBasis rfl
  have hbne : b i ≠ 0 := b.orthonormal.ne_zero i
  have hpos := hΘ.pos hbne
  have happ : Θ (b i) = (metricEigenvalue Θ hΘ i : ℂ) • b i :=
    hsym.apply_eigenvectorBasis rfl i
  have hbb : ⟪b i, b i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
  rw [happ, inner_smul_right, hbb, mul_one, Complex.ofReal_re] at hpos
  exact hpos

/-- The unique positive-definite self-adjoint **square root** $\Theta^{1/2} \in \mathcal{B}(H)$ of a
positive-definite metric operator $\Theta$ on a finite-dimensional complex Hilbert space. -/
noncomputable def posDefSqrt (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ) : H →L[ℂ] H :=
  let hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsym.eigenvectorBasis rfl
  ({ toFun := fun v ↦
      ∑ i, ((Real.sqrt (hsym.eigenvalues rfl i) : ℂ) * b.repr v i) • b i
     map_add' := fun u v ↦ by
      simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
     map_smul' := fun c v ↦ by
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
        ← smul_smul, ← Finset.smul_sum] } : H →ₗ[ℂ] H).toContinuousLinearMap

private theorem posDefSqrt_apply_basis (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (i : Fin (Module.finrank ℂ H)) :
    posDefSqrt Θ hΘ
      ((isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint).eigenvectorBasis rfl i) =
      (Real.sqrt (metricEigenvalue Θ hΘ i) : ℂ) •
        (isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint).eigenvectorBasis rfl i := by
  let hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsym.eigenvectorBasis rfl
  change ∑ j, ((Real.sqrt (hsym.eigenvalues rfl j) : ℂ) * b.repr (b i) j) • b j =
    (Real.sqrt (metricEigenvalue Θ hΘ i) : ℂ) • b i
  rw [Finset.sum_eq_single i]
  · have hii : ⟪b i, b i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
    rw [OrthonormalBasis.repr_apply_apply, hii, mul_one]; rfl
  · intro j _ hji
    rw [OrthonormalBasis.repr_apply_apply, b.orthonormal.2 hji, mul_zero, zero_smul]
  · simp

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem isSymmetric_of_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H)
    {T : H →ₗ[ℂ] H} (h : ∀ i j, ⟪T (b i), b j⟫_ℂ = ⟪b i, T (b j)⟫_ℂ) :
    T.IsSymmetric := by
  intro u v
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [h i j]

/-- $\Theta^{1/2}$ is a positive-definite metric operator. -/
theorem posDefSqrt_isPosDefMetric (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ) :
    IsPosDefMetric (posDefSqrt Θ hΘ) := by
  let hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsym.eigenvectorBasis rfl
  have hb : ∀ i, posDefSqrt Θ hΘ (b i) = (Real.sqrt (metricEigenvalue Θ hΘ i) : ℂ) • b i :=
    posDefSqrt_apply_basis Θ hΘ
  have hsym_sqrt : ((posDefSqrt Θ hΘ : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    refine isSymmetric_of_basis b fun i j ↦ ?_
    change ⟪posDefSqrt Θ hΘ (b i), b j⟫_ℂ = ⟪b i, posDefSqrt Θ hΘ (b j)⟫_ℂ
    rw [hb i, hb j, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [b.orthonormal.2 hij]
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr hsym_sqrt, fun v hv ↦ ?_⟩
  have hre : ⟪v, posDefSqrt Θ hΘ v⟫_ℂ =
      ∑ i, (Real.sqrt (metricEigenvalue Θ hΘ i) : ℂ) *
        (starRingEnd ℂ (b.repr v i) * b.repr v i) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, hb, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hbb : ⟪b i, b i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
      rw [hbb, mul_one]; ring
    · intro j _ hji
      have hji' : ⟪b j, b i⟫_ℂ = 0 := b.orthonormal.2 hji
      simp [hji']
    · simp
  rw [hre, Complex.re_sum]
  have hne : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    rw [← b.sum_repr v]
    simp [hall]
  rcases hne with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hmul : (Real.sqrt (metricEigenvalue Θ hΘ i) : ℂ) *
        (starRingEnd ℂ (b.repr v i) * b.repr v i) =
        ((Real.sqrt (metricEigenvalue Θ hΘ i) * Complex.normSq (b.repr v i) : ℝ) : ℂ) := by
      rw [mul_comm _ (b.repr v i), Complex.mul_conj, Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
    exact mul_nonneg (Real.sqrt_nonneg _) (Complex.normSq_nonneg _)
  · have hmul : (Real.sqrt (metricEigenvalue Θ hΘ i₀) : ℂ) *
        (starRingEnd ℂ (b.repr v i₀) * b.repr v i₀) =
        ((Real.sqrt (metricEigenvalue Θ hΘ i₀) * Complex.normSq (b.repr v i₀) : ℝ) : ℂ) := by
      rw [mul_comm _ (b.repr v i₀), Complex.mul_conj, Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
    exact mul_pos (Real.sqrt_pos.mpr (metricEigenvalue_pos Θ hΘ i₀))
      (Complex.normSq_pos.mpr hi₀)

/-- $(\Theta^{1/2})^2 = \Theta$. -/
@[simp]
theorem posDefSqrt_sq (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ) :
    posDefSqrt Θ hΘ ∘L posDefSqrt Θ hΘ = Θ := by
  let hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsym.eigenvectorBasis rfl
  apply _root_.ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  change posDefSqrt Θ hΘ (posDefSqrt Θ hΘ (b i)) = Θ (b i)
  rw [posDefSqrt_apply_basis, map_smul, posDefSqrt_apply_basis, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_of_lt (metricEigenvalue_pos Θ hΘ i))]
  exact (hsym.apply_eigenvectorBasis rfl i).symm

/-- **Uniqueness of the positive-definite square root**: any positive-definite operator $S$ with
$S^2 = \Theta$ coincides with $\Theta^{1/2}$. -/
theorem posDefSqrt_unique (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    {S : H →L[ℂ] H} (hS : IsPosDefMetric S) (hsq : S ∘L S = Θ) :
    S = posDefSqrt Θ hΘ := by
  let hsymΘ := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsymΘ.eigenvectorBasis rfl
  let hsymS := isSelfAdjoint_iff_isSymmetric.mp hS.isSelfAdjoint
  let f := hsymS.eigenvectorBasis rfl
  have hSpos : ∀ j, 0 < hsymS.eigenvalues rfl j := fun j ↦ by
    have hpos := hS.pos (f.orthonormal.ne_zero j)
    have happ : S (f j) = (hsymS.eigenvalues rfl j : ℂ) • f j :=
      hsymS.apply_eigenvectorBasis rfl j
    have hff : ⟪f j, f j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, f.orthonormal.1 j]; norm_num
    rw [happ, inner_smul_right, hff, mul_one, Complex.ofReal_re] at hpos
    exact hpos
  have hinner : ∀ i j, ⟪b i, posDefSqrt Θ hΘ (f j)⟫_ℂ = ⟪b i, S (f j)⟫_ℂ := by
    intro i j
    have hsqrt_sym : ∀ u v : H, ⟪posDefSqrt Θ hΘ u, v⟫_ℂ = ⟪u, posDefSqrt Θ hΘ v⟫_ℂ :=
      isSelfAdjoint_iff_isSymmetric.mp (posDefSqrt_isPosDefMetric Θ hΘ).isSelfAdjoint
    have happS : S (f j) = (hsymS.eigenvalues rfl j : ℂ) • f j :=
      hsymS.apply_eigenvectorBasis rfl j
    rw [← hsqrt_sym (b i) (f j), posDefSqrt_apply_basis, happS,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hΘfj : Θ (f j) = ((hsymS.eigenvalues rfl j ^ 2 : ℝ) : ℂ) • f j := by
      have happ := congrArg (fun T : H →L[ℂ] H ↦ T (f j)) hsq.symm
      rw [comp_apply, happS, map_smul, happS, smul_smul, ← Complex.ofReal_mul, ← sq] at happ
      exact happ
    have hdiff : (metricEigenvalue Θ hΘ i - hsymS.eigenvalues rfl j ^ 2 : ℝ) *
        ⟪b i, f j⟫_ℂ = 0 := by
      have hl : ⟪Θ (b i), f j⟫_ℂ = ⟪b i, Θ (f j)⟫_ℂ := hsymΘ (b i) (f j)
      have happΘ : Θ (b i) = (metricEigenvalue Θ hΘ i : ℂ) • b i :=
        hsymΘ.apply_eigenvectorBasis rfl i
      rw [happΘ, hΘfj, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hl
      change (metricEigenvalue Θ hΘ i : ℂ) * ⟪b i, f j⟫_ℂ =
        ((hsymS.eigenvalues rfl j ^ 2 : ℝ) : ℂ) * ⟪b i, f j⟫_ℂ at hl
      rw [Complex.ofReal_sub, sub_mul, sub_eq_zero]
      exact hl
    by_cases h0 : ⟪b i, f j⟫_ℂ = 0
    · rw [h0, mul_zero, mul_zero]
    · have heq : metricEigenvalue Θ hΘ i = hsymS.eigenvalues rfl j ^ 2 :=
        sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h0))
      have hrt : Real.sqrt (metricEigenvalue Θ hΘ i) = hsymS.eigenvalues rfl j := by
        rw [heq, Real.sqrt_sq (le_of_lt (hSpos j))]
      rw [hrt]
  apply _root_.ContinuousLinearMap.coe_injective
  apply f.toBasis.ext
  intro j
  apply ext_inner_left ℂ
  intro u
  rw [← b.sum_repr u]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg _ (hinner i j).symm

/-- **Commutant preservation of $\Theta^{1/2}$**: any bounded operator $B$ commuting with $\Theta$
also commutes with $\Theta^{1/2}$. -/
theorem posDefSqrt_comm (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    {B : H →L[ℂ] H} (hB : B ∘L Θ = Θ ∘L B) :
    B ∘L posDefSqrt Θ hΘ = posDefSqrt Θ hΘ ∘L B := by
  let hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint
  let b := hsym.eigenvectorBasis rfl
  have hinner : ∀ i j, ⟪b i, (B ∘L posDefSqrt Θ hΘ) (b j)⟫_ℂ =
      ⟪b i, (posDefSqrt Θ hΘ ∘L B) (b j)⟫_ℂ := by
    intro i j
    have hsqrt_sym : ∀ u v : H, ⟪posDefSqrt Θ hΘ u, v⟫_ℂ = ⟪u, posDefSqrt Θ hΘ v⟫_ℂ :=
      isSelfAdjoint_iff_isSymmetric.mp (posDefSqrt_isPosDefMetric Θ hΘ).isSelfAdjoint
    simp only [comp_apply]
    rw [posDefSqrt_apply_basis, map_smul, inner_smul_right,
      ← hsqrt_sym (b i) (B (b j)), posDefSqrt_apply_basis, inner_smul_left, Complex.conj_ofReal]
    have hdiff : (metricEigenvalue Θ hΘ i - metricEigenvalue Θ hΘ j : ℝ) *
        ⟪b i, B (b j)⟫_ℂ = 0 := by
      have hl : ⟪Θ (b i), B (b j)⟫_ℂ = ⟪b i, Θ (B (b j))⟫_ℂ := hsym (b i) (B (b j))
      have hcomm : Θ (B (b j)) = B (Θ (b j)) :=
        (DFunLike.congr_fun hB (b j)).symm
      have happi : Θ (b i) = (metricEigenvalue Θ hΘ i : ℂ) • b i :=
        hsym.apply_eigenvectorBasis rfl i
      have happj : Θ (b j) = (metricEigenvalue Θ hΘ j : ℂ) • b j :=
        hsym.apply_eigenvectorBasis rfl j
      rw [hcomm, happi, happj, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        at hl
      change (metricEigenvalue Θ hΘ i : ℂ) * ⟪b i, B (b j)⟫_ℂ =
        (metricEigenvalue Θ hΘ j : ℂ) * ⟪b i, B (b j)⟫_ℂ at hl
      rw [Complex.ofReal_sub, sub_mul, sub_eq_zero]
      exact hl
    by_cases h0 : ⟪b i, B (b j)⟫_ℂ = 0
    · rw [h0, mul_zero, mul_zero]
    · have heq : metricEigenvalue Θ hΘ i = metricEigenvalue Θ hΘ j :=
        sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h0))
      rw [heq]
  apply _root_.ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  apply ext_inner_left ℂ
  intro u
  rw [← b.sum_repr u]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg _ (hinner i j)

/-- **Canonical Hermitian Dyson factorization**: $\Theta = (\Theta^{1/2})^\dagger \Theta^{1/2}$. -/
theorem dysonMetric_posDefSqrt (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ) :
    dysonMetric (posDefSqrt_isPosDefMetric Θ hΘ).toEquiv = Θ := by
  ext v
  simp only [dysonMetric_apply, IsPosDefMetric.coe_toEquiv]
  have hadj : adjoint (posDefSqrt Θ hΘ) = posDefSqrt Θ hΘ :=
    (posDefSqrt_isPosDefMetric Θ hΘ).isSelfAdjoint
  rw [hadj]
  exact DFunLike.congr_fun (posDefSqrt_sq Θ hΘ) v

end FiniteDimSingle

/-! ### Part 4: Hermitian Parameterization of $\Theta$-Quasi-Hermitian Observables -/

/-- The real vector space $\mathcal{S}(H)$ of self-adjoint operators on $H$. -/
@[expose] def selfAdjointSubmodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℝ (H →L[ℂ] H) where
  carrier := {A : H →L[ℂ] H | IsSelfAdjoint A}
  zero_mem' := IsSelfAdjoint.zero _
  add_mem' hx hy := hx.add hy
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq, IsSelfAdjoint] at hx ⊢
    rw [star_smul, star_trivial, hx]

@[simp, grind =]
theorem mem_selfAdjointSubmodule_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} :
    A ∈ selfAdjointSubmodule H ↔ IsSelfAdjoint A := Iff.rfl

section FiniteDimSingle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- The real vector space $\mathcal{Q}_\Theta(H)$ of $\Theta$-quasi-Hermitian operators on $H$. -/
@[expose] def quasiHermitianSubmodule (Θ : H →L[ℂ] H) : Submodule ℝ (H →L[ℂ] H) where
  carrier := {A : H →L[ℂ] H | adjoint A ∘L Θ = Θ ∘L A}
  zero_mem' := by simp
  add_mem' hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, add_comp, comp_add, hx, hy]
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    change star (c • x) ∘L Θ = Θ ∘L (c • x)
    rw [star_smul, star_trivial, smul_comp, comp_smul]
    exact congrArg (c • ·) hx

omit [FiniteDimensional ℂ H] in
@[simp, grind =]
theorem mem_quasiHermitianSubmodule_iff {A Θ : H →L[ℂ] H} :
    A ∈ quasiHermitianSubmodule Θ ↔ adjoint A ∘L Θ = Θ ∘L A := Iff.rfl

/-- For a positive-definite metric $\Theta \in \mathcal{B}(H)$, left multiplication by $\Theta^{-1}$
establishes an $\mathbb{R}$-linear isomorphism from $\mathcal{S}(H)$ onto
$\mathcal{Q}_\Theta(H)$. -/
@[expose] noncomputable def hermitianToQuasiHermitian (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ) :
    selfAdjointSubmodule H ≃ₗ[ℝ] quasiHermitianSubmodule Θ where
  toFun Λt :=
    ⟨(hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Λt.val, by
      rw [mem_quasiHermitianSubmodule_iff]
      have hadj_inv : adjoint (hΘ.toEquiv.symm : H →L[ℂ] H) = (hΘ.toEquiv.symm : H →L[ℂ] H) :=
        hΘ.inv_isPosDefMetric.isSelfAdjoint
      have hadj_Λt : adjoint Λt.val = Λt.val := mem_selfAdjointSubmodule_iff.mp Λt.property
      have h1 : (hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Θ = _root_.ContinuousLinearMap.id ℂ H := by
        ext v; simp
      have h2 : Θ ∘L (hΘ.toEquiv.symm : H →L[ℂ] H) = _root_.ContinuousLinearMap.id ℂ H := by
        ext v; simp
      calc adjoint ((hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Λt.val) ∘L Θ
          = adjoint Λt.val ∘L (adjoint (hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Θ) := by
            rw [adjoint_comp, comp_assoc]
        _ = Λt.val ∘L ((hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Θ) := by rw [hadj_Λt, hadj_inv]
        _ = Λt.val := by rw [h1, comp_id]
        _ = (Θ ∘L (hΘ.toEquiv.symm : H →L[ℂ] H)) ∘L Λt.val := by rw [h2, id_comp]
        _ = Θ ∘L ((hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Λt.val) := by rw [comp_assoc]⟩
  map_add' x y := by ext v; simp [comp_add]
  map_smul' c x := by ext v; simp [comp_smul]
  invFun Λ :=
    ⟨Θ ∘L Λ.val, by
      rw [mem_selfAdjointSubmodule_iff]
      change adjoint (Θ ∘L Λ.val) = Θ ∘L Λ.val
      have hadj_Θ : adjoint Θ = Θ := hΘ.isSelfAdjoint
      rw [adjoint_comp, hadj_Θ, mem_quasiHermitianSubmodule_iff.mp Λ.property]⟩
  left_inv Λt := by
    ext v
    simp
  right_inv Λ := by
    ext v
    simp

@[simp]
theorem hermitianToQuasiHermitian_apply (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (Λt : selfAdjointSubmodule H) :
    ((hermitianToQuasiHermitian Θ hΘ Λt : quasiHermitianSubmodule Θ) : H →L[ℂ] H) =
      (hΘ.toEquiv.symm : H →L[ℂ] H) ∘L Λt.val := rfl

@[simp]
theorem hermitianToQuasiHermitian_symm_apply (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (Λ : quasiHermitianSubmodule Θ) :
    (((hermitianToQuasiHermitian Θ hΘ).symm Λ : selfAdjointSubmodule H) : H →L[ℂ] H) =
      Θ ∘L Λ.val := rfl

/-- Every operator in the image of `hermitianToQuasiHermitian Θ hΘ` is $\Theta$-quasi-Hermitian. -/
theorem hermitianToQuasiHermitian_isQuasiHermitianWith (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (Λt : selfAdjointSubmodule H) :
    IsQuasiHermitianWith
      ((hermitianToQuasiHermitian Θ hΘ Λt : quasiHermitianSubmodule Θ) : H →L[ℂ] H) Θ :=
  ⟨hΘ, mem_quasiHermitianSubmodule_iff.mp (hermitianToQuasiHermitian Θ hΘ Λt).property⟩

/-- **Sesquilinear form correspondence**: for $\Lambda = \Theta^{-1} \widetilde{\Lambda}$,
$\langle\!\langle \phi | \Lambda | \psi \rangle = \langle \phi, \widetilde{\Lambda} \psi \rangle$.
-/
theorem dysonDoubleBra_hermitianToQuasiHermitian (Θ : H →L[ℂ] H) (hΘ : IsPosDefMetric Θ)
    (Λt : selfAdjointSubmodule H) (φ ψ : H) :
    dysonDoubleBra Θ φ
      (((hermitianToQuasiHermitian Θ hΘ Λt : quasiHermitianSubmodule Θ) : H →L[ℂ] H) ψ) =
      ⟪φ, Λt.val ψ⟫_ℂ := by
  simp [dysonDoubleBra_apply]

end FiniteDimSingle

section FiniteDimTwo

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- **Unitary gauge classification of Dyson factorizations**: for an invertible continuous linear
map $\Omega : H \simeq_L[\mathbb{C}] L$ and a positive-definite metric $\Theta \in \mathcal{B}(H)$,
$\Omega^\dagger \Omega = \Theta$ if and only if there exists a unique unitary isomorphism
$U : H \simeqₗᵢ[\mathbb{C}] L$ such that $\Omega = U \circ \Theta^{1/2}$. -/
theorem dysonMetric_eq_iff_unitary_comp (Ω : H ≃L[ℂ] L) (Θ : H →L[ℂ] H)
    (hΘ : IsPosDefMetric Θ) :
    dysonMetric Ω = Θ ↔
      ∃! U : H ≃ₗᵢ[ℂ] L,
        (Ω : H →L[ℂ] L) = U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          posDefSqrt Θ hΘ := by
  let S := posDefSqrt Θ hΘ
  let hS := posDefSqrt_isPosDefMetric Θ hΘ
  have hadjS : adjoint S = S := hS.isSelfAdjoint
  constructor
  · intro hmet
    let Uequiv : H ≃L[ℂ] L := hS.toEquiv.symm.trans Ω
    have hnorm : ∀ v : H, ‖Uequiv v‖ = ‖v‖ := fun v ↦ by
      have hinner_eq : ⟪Uequiv v, Uequiv v⟫_ℂ = ⟪v, v⟫_ℂ := by
        have h1 : ⟪Uequiv v, Uequiv v⟫_ℂ =
            ⟪hS.toEquiv.symm v, dysonMetric Ω (hS.toEquiv.symm v)⟫_ℂ := by
          change ⟪Ω (hS.toEquiv.symm v), Ω (hS.toEquiv.symm v)⟫_ℂ =
            ⟪hS.toEquiv.symm v, dysonMetric Ω (hS.toEquiv.symm v)⟫_ℂ
          exact (inner_dysonMetric Ω (hS.toEquiv.symm v) (hS.toEquiv.symm v)).symm
        have hSS : Θ (hS.toEquiv.symm v) = S (S (hS.toEquiv.symm v)) :=
          congrArg (fun T : H →L[ℂ] H ↦ T (hS.toEquiv.symm v)) (posDefSqrt_sq Θ hΘ).symm
        rw [h1, hmet, hSS, hS.apply_symm_apply v]
        have hsymS : ∀ x y : H, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ :=
          isSelfAdjoint_iff_isSymmetric.mp hadjS
        calc ⟪hS.toEquiv.symm v, S v⟫_ℂ
            = ⟪S (hS.toEquiv.symm v), v⟫_ℂ := (hsymS (hS.toEquiv.symm v) v).symm
          _ = ⟪v, v⟫_ℂ := by rw [hS.apply_symm_apply v]
      simp only [inner_self_eq_norm_sq_to_K] at hinner_eq
      norm_cast at hinner_eq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner_eq
    let U : H ≃ₗᵢ[ℂ] L :=
      { Uequiv with
        norm_map' := hnorm }
    refine ⟨U, ?_, ?_⟩
    · ext v
      simp [U, Uequiv]
    · intro U' hU'
      ext v
      have h1 := DFunLike.congr_fun hU' (hS.toEquiv.symm v)
      have h2 : (Ω : H →L[ℂ] L) (hS.toEquiv.symm v) = U v := by simp [U, Uequiv]
      rw [h2] at h1
      simpa using h1.symm
  · rintro ⟨U, hU, -⟩
    ext v
    have hadjU : adjoint (U.toContinuousLinearEquiv : H →L[ℂ] L) ∘L
        (U.toContinuousLinearEquiv : H →L[ℂ] L) = _root_.ContinuousLinearMap.id ℂ H := by
      ext x
      apply ext_inner_left ℂ
      intro y
      rw [comp_apply, adjoint_inner_right, id_apply]
      exact U.inner_map_map y x
    calc dysonMetric Ω v
        = adjoint (Ω : H →L[ℂ] L) ((Ω : H →L[ℂ] L) v) := rfl
      _ = adjoint (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L S)
            ((U.toContinuousLinearEquiv.toContinuousLinearMap ∘L S) v) := by rw [hU]
      _ = adjoint S ((adjoint (U.toContinuousLinearEquiv : H →L[ℂ] L) ∘L
            (U.toContinuousLinearEquiv : H →L[ℂ] L)) (S v)) := by
          rw [adjoint_comp]; rfl
      _ = S (S v) := by rw [hadjU, id_apply, hadjS]
      _ = Θ v := DFunLike.congr_fun (posDefSqrt_sq Θ hΘ) v

/-- **Dyson similarity equivalence for Hermitian parameterizations**: when
$\Theta = \Omega^\dagger \Omega$ and $\Lambda = \Theta^{-1} \widetilde{\Lambda}$, the conjugated
operator $\mathfrak{a} = \Omega \Lambda \Omega^{-1}$ satisfies
$\widetilde{\Lambda} = \Omega^\dagger \mathfrak{a} \Omega$ and
$\mathfrak{a} = (\Omega^{-1})^\dagger \widetilde{\Lambda} \Omega^{-1}$. -/
theorem dysonPullDown_eq_hermitianToQuasiHermitian (Ω : H ≃L[ℂ] L)
    (Λt : selfAdjointSubmodule H) :
    let hΘ := dysonMetric_isPosDefMetric Ω
    let Λ := ((hermitianToQuasiHermitian (dysonMetric Ω) hΘ Λt :
      quasiHermitianSubmodule (dysonMetric Ω)) : H →L[ℂ] H)
    let a : L →L[ℂ] L := (Ω : H →L[ℂ] L) ∘L Λ ∘L (Ω.symm : L →L[ℂ] H)
    Λt.val = adjoint (Ω : H →L[ℂ] L) ∘L a ∘L (Ω : H →L[ℂ] L) ∧
      a = adjoint (Ω.symm : L →L[ℂ] H) ∘L Λt.val ∘L (Ω.symm : L →L[ℂ] H) := by
  intro hΘ Λ a
  have hΘΛ : dysonMetric Ω ∘L Λ = Λt.val := by
    ext v; simp [Λ]
  have h1 : Λt.val = adjoint (Ω : H →L[ℂ] L) ∘L a ∘L (Ω : H →L[ℂ] L) := by
    rw [← hΘΛ]
    ext v
    simp [a, dysonMetric_apply]
  refine ⟨h1, ?_⟩
  ext y
  have hv := DFunLike.congr_fun h1 (Ω.symm y)
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    at hv
  calc a y
      = adjoint (Ω.symm : L →L[ℂ] H) (adjoint (Ω : H →L[ℂ] L) (a y)) :=
        ((adjointEquiv Ω).left_inv (a y)).symm
    _ = adjoint (Ω.symm : L →L[ℂ] H) (Λt.val (Ω.symm y)) := by rw [hv]

end FiniteDimTwo

end PaperLib.ContinuousLinearMap

/-! ### Part 5: Bridge Between Matrix and Euclidean Hilbert-Space Quasi-Hermiticity -/

namespace PaperLib.Matrix

open _root_.Matrix
open _root_.ContinuousLinearMap
open PaperLib.ContinuousLinearMap

/-- On `EuclideanSpace ℂ n`, a matrix $\Theta \in M_n(\mathbb{C})$ is positive definite
(`Matrix.PosDef`) if and only if its induced continuous linear operator is a positive-definite
metric (`PaperLib.ContinuousLinearMap.IsPosDefMetric`). -/
theorem isPosDef_iff_isPosDefMetric_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : _root_.Matrix n n ℂ) :
    Θ.PosDef ↔ IsPosDefMetric (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap := by
  have hinner : ∀ u v : EuclideanSpace ℂ n,
      ⟪u, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap v⟫_ℂ =
        star u.ofLp ⬝ᵥ (Θ *ᵥ v.ofLp) := fun u v ↦ by
    rw [LinearMap.coe_toContinuousLinearMap']
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hherm : Θ.IsHermitian ↔
      IsSelfAdjoint (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap := by
    rw [isSelfAdjoint_iff_isSymmetric]
    constructor
    · intro h u v
      change ⟪(_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap u, v⟫_ℂ =
        ⟪u, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap v⟫_ℂ
      calc ⟪(_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap u, v⟫_ℂ
          = starRingEnd ℂ ⟪v, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap u⟫_ℂ :=
            (inner_conj_symm _ _).symm
        _ = star (star v.ofLp ⬝ᵥ (Θ *ᵥ u.ofLp)) := by rw [hinner v u]; rfl
        _ = star u.ofLp ⬝ᵥ (Θ *ᵥ v.ofLp) := by
            rw [← h.star_dotProduct_mulVec_comm u.ofLp v.ofLp, star_star]
        _ = ⟪u, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap v⟫_ℂ := (hinner u v).symm
    · intro h
      refine _root_.Matrix.IsHermitian.ext fun i j ↦ ?_
      let ej : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single j (1 : ℂ))
      let ei : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single i (1 : ℂ))
      have hij : ⟪(_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap ei, ej⟫_ℂ =
          ⟪ei, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap ej⟫_ℂ := h ei ej
      have hl : ⟪(_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap ei, ej⟫_ℂ =
          starRingEnd ℂ (Θ j i) := by
        calc ⟪(_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap ei, ej⟫_ℂ
            = starRingEnd ℂ
                ⟪ej, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap ei⟫_ℂ :=
              (inner_conj_symm _ _).symm
          _ = starRingEnd ℂ (star ej.ofLp ⬝ᵥ (Θ *ᵥ ei.ofLp)) := by rw [hinner ej ei]
          _ = starRingEnd ℂ (Θ j i) := by
              congr 1
              simp [ej, ei, dotProduct, mulVec, Pi.single_apply]
      have hr :
          ⟪ei, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap ej⟫_ℂ = Θ i j := by
        rw [hinner ei ej]
        simp [ei, ej, dotProduct, mulVec, Pi.single_apply]
      rw [hl, hr] at hij
      exact hij
  rw [posDef_iff_dotProduct_mulVec, isPosDefMetric_iff, hherm]
  refine and_congr_right fun hsym ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.equiv 2 (n → ℂ) |>.injective h0)
    have hlt := h hv'
    rw [Complex.lt_def, ← hinner v v] at hlt
    exact hlt.1
  · let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hw_eq : ⟪w, (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap w⟫_ℂ =
        star v ⬝ᵥ Θ *ᵥ v := hinner w w
    have him : Complex.im (star v ⬝ᵥ Θ *ᵥ v) = 0 := by
      have himw := inner_im_eq_zero_of_isSelfAdjoint hsym w
      rwa [hw_eq] at himw
    have hpos := h w hw
    rw [hw_eq] at hpos
    rw [Complex.lt_def]
    simp [him, hpos]

/-- On `EuclideanSpace ℂ n`, a matrix $A \in M_n(\mathbb{C})$ is quasi-Hermitian with
respect to $\Theta$ (`PaperLib.Matrix.IsQuasiHermitianWith` from
`PaperLib.LinearAlgebra.Matrix.PseudoHermitian`) if and only if its induced continuous linear
operator is quasi-Hermitian with respect to the induced metric operator
(`PaperLib.ContinuousLinearMap.IsQuasiHermitianWith`). -/
theorem isQuasiHermitianWith_iff_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (A Θ : _root_.Matrix n n ℂ) :
    IsQuasiHermitianWith A Θ ↔
      PaperLib.ContinuousLinearMap.IsQuasiHermitianWith
        (_root_.Matrix.toEuclideanLin A).toContinuousLinearMap
        (_root_.Matrix.toEuclideanLin Θ).toContinuousLinearMap := by
  rw [isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq,
    PaperLib.ContinuousLinearMap.isQuasiHermitianWith_iff,
    isPosDef_iff_isPosDefMetric_toEuclideanLin]
  refine and_congr_right fun _ ↦ ?_
  have hinner : ∀ (M : _root_.Matrix n n ℂ) (x y : EuclideanSpace ℂ n),
      ⟪x, (_root_.Matrix.toEuclideanLin M).toContinuousLinearMap y⟫_ℂ =
        star x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := fun M x y ↦ by
    rw [LinearMap.coe_toContinuousLinearMap']
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hadj : adjoint (_root_.Matrix.toEuclideanLin A).toContinuousLinearMap =
      (_root_.Matrix.toEuclideanLin Aᴴ).toContinuousLinearMap := by
    refine _root_.ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [adjoint_inner_right, hinner Aᴴ u v]
    calc ⟪(_root_.Matrix.toEuclideanLin A).toContinuousLinearMap u, v⟫_ℂ
        = starRingEnd ℂ ⟪v, (_root_.Matrix.toEuclideanLin A).toContinuousLinearMap u⟫_ℂ :=
          (inner_conj_symm _ _).symm
      _ = star (star v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) := by rw [hinner A v u]; rfl
      _ = star (A *ᵥ u.ofLp) ⬝ᵥ v.ofLp :=
          (star_dotProduct (A *ᵥ u.ofLp) v.ofLp).symm
      _ = star u.ofLp ⬝ᵥ (Aᴴ *ᵥ v.ofLp) := by
          rw [_root_.Matrix.star_mulVec, _root_.Matrix.dotProduct_mulVec]
  rw [hadj]
  constructor
  · intro h
    refine _root_.ContinuousLinearMap.ext fun v ↦ (WithLp.equiv 2 (n → ℂ)).injective ?_
    have hv := congrArg (fun M : _root_.Matrix n n ℂ ↦ M *ᵥ v.ofLp) h
    simpa [LinearMap.coe_toContinuousLinearMap', mulVec_mulVec] using hv
  · intro h
    ext i j
    let ej : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have hv := congrArg (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n ↦
      (T ej).ofLp i) h
    change ((_root_.Matrix.toEuclideanLin Aᴴ) ((_root_.Matrix.toEuclideanLin Θ) ej)).ofLp i =
      ((_root_.Matrix.toEuclideanLin Θ) ((_root_.Matrix.toEuclideanLin A) ej)).ofLp i at hv
    have hl :
        ((_root_.Matrix.toEuclideanLin Aᴴ) ((_root_.Matrix.toEuclideanLin Θ) ej)).ofLp i =
        (Aᴴ * Θ) i j := by
      simp [ej, mulVec, dotProduct, _root_.Matrix.mul_apply, _root_.Matrix.conjTranspose_apply]
    have hr :
        ((_root_.Matrix.toEuclideanLin Θ) ((_root_.Matrix.toEuclideanLin A) ej)).ofLp i =
        (Θ * A) i j := by
      simp [ej, mulVec, dotProduct, _root_.Matrix.mul_apply]
    rwa [hl, hr] at hv

end PaperLib.Matrix
