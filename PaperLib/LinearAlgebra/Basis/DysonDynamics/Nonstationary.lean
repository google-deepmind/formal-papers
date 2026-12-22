module

public import PaperLib.LinearAlgebra.Basis.DysonDynamics.Stationary
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Non-Stationary Dyson Preconditioning, Quantum Coriolis Force, and Heisenberg Evolution

Operator-theoretic infrastructure for time-dependent Dyson preconditioning on complex Hilbert
spaces, quantum Coriolis operators, non-stationary conjugate Schrödinger equations, conservation of
the time-dependent physical inner product, and Heisenberg evolution and unique reconstruction of
pulled-down observables:

1. **Time-dependent Dyson objects and quantum Coriolis operator**
   (`PaperLib.ContinuousLinearMap.equivOfBijective`,
   `PaperLib.ContinuousLinearMap.dysonCoriolis`,
   `PaperLib.ContinuousLinearMap.dysonGenerator`,
   `PaperLib.ContinuousLinearMap.dysonPullDown_eq_dysonGenerator_add_dysonCoriolis`):
   open-mapping upgrade of bijective bounded operators to continuous linear equivalences, the
   quantum Coriolis operator $\Sigma(t) = \mathrm{i}\Omega^{-1}(t)\dot{\Omega}(t)$, and the
   non-Hermitian interaction-picture evolution generator $G(t) = H(t) - \Sigma(t)$.
2. **Differentiation of inverse and adjoint families and metric intertwining**
   (`PaperLib.ContinuousLinearMap.differentiableOn_dysonInv`,
   `PaperLib.ContinuousLinearMap.deriv_dysonInv_eq`,
   `PaperLib.ContinuousLinearMap.deriv_dysonInv_eq_coriolis`,
   `PaperLib.ContinuousLinearMap.differentiableOn_dysonAdjoint`,
   `PaperLib.ContinuousLinearMap.deriv_dysonAdjoint_eq`,
   `PaperLib.ContinuousLinearMap.differentiableOn_dysonMetric`,
   `PaperLib.ContinuousLinearMap.deriv_dysonMetric_eq`,
   `PaperLib.ContinuousLinearMap.dysonMetric_comp_dysonCoriolis`,
   `PaperLib.ContinuousLinearMap.adjoint_dysonCoriolis_comp_dysonMetric`,
   `PaperLib.ContinuousLinearMap.dysonMetric_comp_dysonCoriolis_sub`,
   `PaperLib.ContinuousLinearMap.adjoint_comp_sub_comp_eq_iff`,
   `PaperLib.ContinuousLinearMap.dysonGenerator_metric_intertwining`):
   exact derivative formulas $\frac{d}{dt}(\Omega^{-1}(t)) = -\Omega^{-1}(t)\dot{\Omega}(t)
   \Omega^{-1}(t) = \mathrm{i}\Sigma(t)\Omega^{-1}(t)$ and $\frac{d}{dt}(\Omega^\dagger(t)) =
   (\dot{\Omega}(t))^\dagger$ on open subsets of $\mathbb{R}$, the Coriolis intertwining law
   $\Theta(t)\Sigma(t) - \Sigma^\dagger(t)\Theta(t) = \mathrm{i}\dot{\Theta}(t)$, and the generator
   metric intertwining identity $G^\dagger(t)\Theta(t) - \Theta(t)G(t) = \mathrm{i}\dot{\Theta}(t)$.
3. **Non-stationary conjugate evolution and physical inner-product conservation**
   (`PaperLib.ContinuousLinearMap.nonstationary_schrodinger_ket_iff`,
   `PaperLib.ContinuousLinearMap.nonstationary_schrodinger_doubleKet_iff`,
   `PaperLib.ContinuousLinearMap.dysonDoubleBra_nonstationary_deriv_eq_zero`,
   `PaperLib.ContinuousLinearMap.dysonDoubleBra_nonstationary_const`,
   `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonGenerator_const`):
   equivalence of the reference Schrödinger equation, the Coriolis-shifted ket equation, and the
   conjugate double-ket equation, together with conservation of $\langle\!\langle \phi(t) |
   \psi(t) \rangle$ on connected open intervals.
4. **Heisenberg evolution and unique reconstruction of pulled-down observables**
   (`PaperLib.ContinuousLinearMap.differentiableOn_dysonPullDown`,
   `PaperLib.ContinuousLinearMap.dysonPullDown_heisenberg_deriv`,
   `PaperLib.ContinuousLinearMap.dysonPullDown_heisenberg_unique`,
   `PaperLib.ContinuousLinearMap.existsUnique_dysonPullDown_heisenberg`,
   `PaperLib.ContinuousLinearMap.isQuasiHermitianWith_dysonPullDown_family_iff`,
   `PaperLib.ContinuousLinearMap.isQuasiHermitianWith_dysonPullDown_initial_iff`,
   `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonPullDown_nonstationary`,
   `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonPullDown_nonstationary_im_eq_zero`):
   the Heisenberg commutator equation $\mathrm{i}\dot{A}(t) = A(t)\Sigma(t) - \Sigma(t)A(t)$,
   unique reconstruction of $A(t) = \Omega^{-1}(t)\Omega(t_0)A_0\Omega^{-1}(t_0)\Omega(t)$ from
   $A(t_0) = A_0$, persistence of $\Theta(t)$-quasi-Hermiticity, and expectation-value equivalence.

## Main definitions

* `PaperLib.ContinuousLinearMap.equivOfBijective`,
  `PaperLib.ContinuousLinearMap.dysonCoriolis`,
  `PaperLib.ContinuousLinearMap.dysonGenerator`.

## Main results

* `PaperLib.ContinuousLinearMap.equivOfBijective_apply`,
  `PaperLib.ContinuousLinearMap.coe_equivOfBijective`,
  `PaperLib.ContinuousLinearMap.dysonPullDown_eq_dysonGenerator_add_dysonCoriolis`.
* `PaperLib.ContinuousLinearMap.differentiableOn_dysonInv`,
  `PaperLib.ContinuousLinearMap.deriv_dysonInv_eq`,
  `PaperLib.ContinuousLinearMap.deriv_dysonInv_eq_coriolis`,
  `PaperLib.ContinuousLinearMap.differentiableOn_dysonAdjoint`,
  `PaperLib.ContinuousLinearMap.deriv_dysonAdjoint_eq`,
  `PaperLib.ContinuousLinearMap.differentiableOn_dysonMetric`,
  `PaperLib.ContinuousLinearMap.deriv_dysonMetric_eq`,
  `PaperLib.ContinuousLinearMap.dysonMetric_comp_dysonCoriolis`,
  `PaperLib.ContinuousLinearMap.adjoint_dysonCoriolis_comp_dysonMetric`,
  `PaperLib.ContinuousLinearMap.dysonMetric_comp_dysonCoriolis_sub`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_sub_comp_eq_iff`,
  `PaperLib.ContinuousLinearMap.dysonGenerator_metric_intertwining`.
* `PaperLib.ContinuousLinearMap.nonstationary_schrodinger_ket_iff`,
  `PaperLib.ContinuousLinearMap.nonstationary_schrodinger_doubleKet_iff`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_nonstationary_deriv_eq_zero`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_nonstationary_const`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonGenerator_const`.
* `PaperLib.ContinuousLinearMap.differentiableOn_dysonPullDown`,
  `PaperLib.ContinuousLinearMap.dysonPullDown_heisenberg_deriv`,
  `PaperLib.ContinuousLinearMap.dysonPullDown_heisenberg_unique`,
  `PaperLib.ContinuousLinearMap.existsUnique_dysonPullDown_heisenberg`,
  `PaperLib.ContinuousLinearMap.isQuasiHermitianWith_dysonPullDown_family_iff`,
  `PaperLib.ContinuousLinearMap.isQuasiHermitianWith_dysonPullDown_initial_iff`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonPullDown_nonstationary`,
  `PaperLib.ContinuousLinearMap.dysonDoubleBra_dysonPullDown_nonstationary_im_eq_zero`.

## References

* A. Fring and M. H. Y. Moussa, *Unitary quantum evolution for time-dependent quasi-Hermitian
  systems with nonobservable Hamiltonians*, Physical Review A **93** (2016), no. 4, 042114,
  DOI `10.1103/physreva.93.042114`.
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

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section CalculusHelpers

private lemma isBoundedBilinearMap_compReal (E F G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] :
    IsBoundedBilinearMap ℝ (fun p : (F →L[ℂ] G) × (E →L[ℂ] F) ↦ p.1 ∘L p.2) where
  add_left f₁ f₂ g := add_comp f₁ f₂ g
  smul_left c f g := smul_comp c f g
  add_right f g₁ g₂ := comp_add f g₁ g₂
  smul_right c f g := comp_smul f c g
  bound := ⟨1, zero_lt_one, fun f g ↦ by simpa using opNorm_comp_le f g⟩

private def compLeftRealCLM {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : F →L[ℂ] G) : (E →L[ℂ] F) →L[ℝ] (E →L[ℂ] G) where
  toFun S := T ∘L S
  map_add' S₁ S₂ := comp_add T S₁ S₂
  map_smul' c S := comp_smul T c S
  cont := (isBoundedBilinearMap_compReal E F G).continuous.comp
    (continuous_const.prodMk continuous_id)

private def compRightRealCLM {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : E →L[ℂ] F) : (F →L[ℂ] G) →L[ℝ] (E →L[ℂ] G) where
  toFun T := T ∘L S
  map_add' T₁ T₂ := add_comp T₁ T₂ S
  map_smul' c T := smul_comp c T S
  cont := (isBoundedBilinearMap_compReal E F G).continuous.comp
    (continuous_id.prodMk continuous_const)

private lemma differentiableOn_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {I : Set ℝ}
    (hc : DifferentiableOn ℝ c I) (hd : DifferentiableOn ℝ d I) :
    DifferentiableOn ℝ (fun s ↦ c s ∘L d s) I :=
  (isBoundedBilinearMap_compReal E F G).differentiable.comp_differentiableOn (hc.prodMk hd)

private lemma hasDerivAt_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {c' : F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {d' : E →L[ℂ] F} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ c s ∘L d s) (c' ∘L d t + c t ∘L d') t := by
  have h := ((isBoundedBilinearMap_compReal E F G).hasFDerivAt (c t, d t)).comp_hasDerivAt
    t (hc.prodMk hd)
  exact h.congr_deriv (by rw [IsBoundedBilinearMap.deriv_apply, add_comm])

private lemma differentiableAt_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t) :
    DifferentiableAt ℝ (fun s ↦ c s ∘L d s) t :=
  (hasDerivAt_compReal hc.hasDerivAt hd.hasDerivAt).differentiableAt

private lemma deriv_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t) :
    deriv (fun s ↦ c s ∘L d s) t = deriv c t ∘L d t + c t ∘L deriv d t :=
  (hasDerivAt_compReal hc.hasDerivAt hd.hasDerivAt).deriv

private lemma isBoundedBilinearMap_applyReal (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] F) × E ↦ p.1 p.2) where
  add_left f₁ f₂ x := add_apply f₁ f₂ x
  smul_left _ _ _ := rfl
  add_right f x₁ x₂ := map_add f x₁ x₂
  smul_right c f x := by
    have h1 : c • x = (c : ℂ) • x := (algebraMap_smul ℂ c x).symm
    have h2 : c • f x = (c : ℂ) • f x := (algebraMap_smul ℂ c (f x)).symm
    rw [h1, h2, map_smul]
  bound := ⟨1, zero_lt_one, fun f x ↦ by simpa using le_opNorm f x⟩

private lemma differentiableOn_applyReal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {c : ℝ → E →L[ℂ] F} {u : ℝ → E} {I : Set ℝ}
    (hc : DifferentiableOn ℝ c I) (hu : DifferentiableOn ℝ u I) :
    DifferentiableOn ℝ (fun s ↦ c s (u s)) I :=
  (isBoundedBilinearMap_applyReal E F).differentiable.comp_differentiableOn (hc.prodMk hu)

private lemma hasDerivAt_applyReal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {c : ℝ → E →L[ℂ] F} {c' : E →L[ℂ] F} {u : ℝ → E} {u' : E} {t : ℝ}
    (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ c s (u s)) (c t u' + c' (u t)) t := by
  have h := ((isBoundedBilinearMap_applyReal E F).hasFDerivAt (c t, u t)).comp_hasDerivAt
    t (hc.prodMk hu)
  exact h.congr_deriv (IsBoundedBilinearMap.deriv_apply _ _ _)

private noncomputable def adjointRealCLM (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    (E →L[ℂ] F) →L[ℝ] (F →L[ℂ] E) where
  toFun := adjoint
  map_add' := map_add _
  map_smul' c T := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [adjoint_inner_right]
    change ⟪c • T y, x⟫_ℂ = ⟪y, c • adjoint T x⟫_ℂ
    have hconj : starRingEnd ℂ (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c := Complex.conj_ofReal c
    rw [← algebraMap_smul ℂ c (T y), ← algebraMap_smul ℂ c (adjoint T x),
      inner_smul_left, inner_smul_right, hconj, adjoint_inner_right]
  cont := adjoint.continuous

end CalculusHelpers

section SingleHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Derivative of the physical inner product under general non-stationary dynamics**: if
$\Theta, G : I \to \mathcal{B}(H)$ with $\Theta$ differentiable on an open set
$I \subseteq \mathbb{R}$ satisfy $G^\dagger(t)\Theta(t) - \Theta(t)G(t) =
\mathrm{i}\dot{\Theta}(t)$, and $\phi, \psi : I \to H$ are differentiable solutions to
$\mathrm{i}\dot{\phi}(t) = G(t)\phi(t)$ and $\mathrm{i}\dot{\psi}(t) = G(t)\psi(t)$ on $I$, then
$\frac{d}{dt}\langle\!\langle \phi(t) | \psi(t) \rangle = 0$ on $I$. -/
theorem dysonDoubleBra_nonstationary_deriv_eq_zero {Θ G : ℝ → (H →L[ℂ] H)}
    {I : Set ℝ} (hI : IsOpen I) (hΘ : DifferentiableOn ℝ Θ I)
    (hinter : ∀ t ∈ I, adjoint (G t) ∘L Θ t - Θ t ∘L G t = Complex.I • deriv Θ t)
    {φ ψ : ℝ → H} (hφ_diff : DifferentiableOn ℝ φ I) (hψ_diff : DifferentiableOn ℝ ψ I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv φ t = G t (φ t))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = G t (ψ t))
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ dysonDoubleBra (Θ s) (φ s) (ψ s)) t = 0 := by
  have hφt : HasDerivAt φ (deriv φ t) t :=
    ((hφ_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hψt : HasDerivAt ψ (deriv ψ t) t :=
    ((hψ_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hΘt : HasDerivAt Θ (deriv Θ t) t :=
    ((hΘ t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hpair := hφt.inner ℂ (hasDerivAt_applyReal hΘt hψt)
  have hmul : Complex.I * deriv (fun s ↦ dysonDoubleBra (Θ s) (φ s) (ψ s)) t = 0 := by
    change Complex.I * deriv (fun s ↦ ⟪φ s, Θ s (ψ s)⟫_ℂ) t = 0
    rw [hpair.deriv, inner_add_right, mul_add, mul_add]
    have h1 : Complex.I * ⟪φ t, Θ t (deriv ψ t)⟫_ℂ = ⟪φ t, Θ t (G t (ψ t))⟫_ℂ := by
      rw [← inner_smul_right, ← map_smul, hψ_eq t ht]
    have h2 : Complex.I * ⟪φ t, deriv Θ t (ψ t)⟫_ℂ = ⟪φ t, Complex.I • deriv Θ t (ψ t)⟫_ℂ := by
      rw [← inner_smul_right]
    have h3 : Complex.I * ⟪deriv φ t, Θ t (ψ t)⟫_ℂ = -⟪φ t, adjoint (G t) (Θ t (ψ t))⟫_ℂ := by
      have hconj : ⟪Complex.I • deriv φ t, Θ t (ψ t)⟫_ℂ =
          -Complex.I * ⟪deriv φ t, Θ t (ψ t)⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_I]
      rw [hφ_eq t ht, ← adjoint_inner_right] at hconj
      calc Complex.I * ⟪deriv φ t, Θ t (ψ t)⟫_ℂ
          = -(-Complex.I * ⟪deriv φ t, Θ t (ψ t)⟫_ℂ) := by ring
        _ = -⟪φ t, adjoint (G t) (Θ t (ψ t))⟫_ℂ := by rw [hconj]
    have hint_vec : Θ t (G t (ψ t)) + Complex.I • deriv Θ t (ψ t) -
        adjoint (G t) (Θ t (ψ t)) = 0 := by
      have happ := DFunLike.congr_fun (hinter t ht) (ψ t)
      simp only [sub_apply, comp_apply, smul_apply] at happ
      rw [← happ]
      abel
    rw [h1, h2, h3, ← inner_add_right, ← sub_eq_add_neg, ← inner_sub_right, hint_vec,
      inner_zero_right]
  exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero

/-- **Conservation of the physical inner product under general non-stationary dynamics**: on a
connected open set $I \subseteq \mathbb{R}$, $\langle\!\langle \phi(t) | \psi(t) \rangle$ is
constant in $t \in I$ whenever $G^\dagger(t)\Theta(t) - \Theta(t)G(t) =
\mathrm{i}\dot{\Theta}(t)$. -/
theorem dysonDoubleBra_nonstationary_const {Θ G : ℝ → (H →L[ℂ] H)}
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I) (hΘ : DifferentiableOn ℝ Θ I)
    (hinter : ∀ t ∈ I, adjoint (G t) ∘L Θ t - Θ t ∘L G t = Complex.I • deriv Θ t)
    {φ ψ : ℝ → H} (hφ_diff : DifferentiableOn ℝ φ I) (hψ_diff : DifferentiableOn ℝ ψ I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv φ t = G t (φ t))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = G t (ψ t))
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    dysonDoubleBra (Θ t) (φ t) (ψ t) = dysonDoubleBra (Θ t₀) (φ t₀) (ψ t₀) := by
  have hdiff : DifferentiableOn ℝ (fun s ↦ dysonDoubleBra (Θ s) (φ s) (ψ s)) I := by
    intro s hs
    have hφs : HasDerivAt φ (deriv φ s) s :=
      ((hφ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    have hψs : HasDerivAt ψ (deriv ψ s) s :=
      ((hψ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    have hΘs : HasDerivAt Θ (deriv Θ s) s :=
      ((hΘ s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    exact (hφs.inner ℂ (hasDerivAt_applyReal hΘs hψs)).differentiableAt.differentiableWithinAt
  exact hI.is_const_of_deriv_eq_zero hIconn hdiff
    (fun s hs ↦ dysonDoubleBra_nonstationary_deriv_eq_zero hI hΘ hinter hφ_diff hψ_diff
      hφ_eq hψ_eq hs)
    ht ht₀

end SingleHilbertSpace

section TwoHilbertSpaces

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-! ### Part 1: Bijective Operator Upgrade and Time-Dependent Dyson Objects -/

/-- Upgrade a bijective continuous linear map $\Omega : H \to_L[\mathbb{C}] L$ between complex
Hilbert spaces to a continuous linear equivalence $H \simeq_L[\mathbb{C}] L$ via the open mapping
theorem. -/
@[expose] noncomputable def equivOfBijective (Ω : H →L[ℂ] L) (hΩ : Function.Bijective Ω) :
    H ≃L[ℂ] L :=
  (LinearEquiv.ofBijective (Ω : H →ₗ[ℂ] L) hΩ).toContinuousLinearEquivOfContinuous Ω.continuous

@[simp]
theorem equivOfBijective_apply (Ω : H →L[ℂ] L) (hΩ : Function.Bijective Ω) (v : H) :
    equivOfBijective Ω hΩ v = Ω v := rfl

@[simp]
theorem coe_equivOfBijective (Ω : H →L[ℂ] L) (hΩ : Function.Bijective Ω) :
    (equivOfBijective Ω hΩ : H →L[ℂ] L) = Ω := by
  ext v; rfl

omit [CompleteSpace H] [CompleteSpace L] in
/-- The **quantum Coriolis operator**
$\Sigma(t) = \mathrm{i}\Omega^{-1}(t)\dot{\Omega}(t) \in \mathcal{B}(H)$ associated with a
time-dependent invertible Dyson map $\Omega : \mathbb{R} \to (H \simeq_L[\mathbb{C}] L)$. -/
@[expose] noncomputable def dysonCoriolis (Ω : ℝ → (H ≃L[ℂ] L)) (t : ℝ) : H →L[ℂ] H :=
  Complex.I • (((Ω t).symm : L →L[ℂ] H) ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t)

omit [CompleteSpace H] [CompleteSpace L] in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonCoriolis`. -/
theorem dysonCoriolis_def (Ω : ℝ → (H ≃L[ℂ] L)) (t : ℝ) :
    dysonCoriolis Ω t =
      Complex.I • (((Ω t).symm : L →L[ℂ] H) ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) := rfl

omit [CompleteSpace H] [CompleteSpace L] in
@[simp, grind =]
theorem dysonCoriolis_apply (Ω : ℝ → (H ≃L[ℂ] L)) (t : ℝ) (v : H) :
    dysonCoriolis Ω t v =
      Complex.I • (Ω t).symm (deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t v) := rfl

omit [CompleteSpace H] [CompleteSpace L] in
/-- The **evolution generator** $G(t) = H(t) - \Sigma(t) \in \mathcal{B}(H)$ in the non-Hermitian
interaction picture, where $H(t) = \Omega^{-1}(t)\mathfrak{h}(t)\Omega(t)$ is the instantaneous
pulled-down Hamiltonian and $\Sigma(t)$ is the quantum Coriolis operator. -/
@[expose] noncomputable def dysonGenerator (Ω : ℝ → (H ≃L[ℂ] L)) (h : ℝ → (L →L[ℂ] L)) (t : ℝ) :
    H →L[ℂ] H :=
  dysonPullDown (Ω t) (h t) - dysonCoriolis Ω t

omit [CompleteSpace H] [CompleteSpace L] in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonGenerator`. -/
theorem dysonGenerator_def (Ω : ℝ → (H ≃L[ℂ] L)) (h : ℝ → (L →L[ℂ] L)) (t : ℝ) :
    dysonGenerator Ω h t = dysonPullDown (Ω t) (h t) - dysonCoriolis Ω t := rfl

omit [CompleteSpace H] [CompleteSpace L] in
@[simp, grind =]
theorem dysonGenerator_apply (Ω : ℝ → (H ≃L[ℂ] L)) (h : ℝ → (L →L[ℂ] L)) (t : ℝ) (v : H) :
    dysonGenerator Ω h t v = dysonPullDown (Ω t) (h t) v - dysonCoriolis Ω t v := rfl

omit [CompleteSpace H] [CompleteSpace L] in
/-- The **time-dependent Dyson equation**: $H(t) = G(t) + \Sigma(t)$. -/
theorem dysonPullDown_eq_dysonGenerator_add_dysonCoriolis
    (Ω : ℝ → (H ≃L[ℂ] L)) (h : ℝ → (L →L[ℂ] L)) (t : ℝ) :
    dysonPullDown (Ω t) (h t) = dysonGenerator Ω h t + dysonCoriolis Ω t := by
  rw [dysonGenerator_def, sub_add_cancel]

/-! ### Part 2: Differentiation of Inverse and Adjoint Families and Metric Intertwining -/

omit [CompleteSpace L] in
private lemma differentiableAt_dysonInv {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t := by
  let e := Ω t
  let O₂ : (H →L[ℂ] L) →L[ℝ] (H →L[ℂ] H) := compLeftRealCLM (e.symm : L →L[ℂ] H)
  let O₁ : (H →L[ℂ] H) →L[ℝ] (L →L[ℂ] H) := compRightRealCLM (e.symm : L →L[ℂ] H)
  have hΩ_at : DifferentiableAt ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) t :=
    (hΩ t ht).differentiableAt (hI.mem_nhds ht)
  have hg_at : DifferentiableAt ℝ (fun s ↦ O₂ (Ω s : H →L[ℂ] L)) t :=
    O₂.differentiableAt.comp t hΩ_at
  have hunit : IsUnit (O₂ (Ω t : H →L[ℂ] L)) := by
    have h1 : O₂ (Ω t : H →L[ℂ] L) = 1 := by
      ext v
      simp [O₂, compLeftRealCLM, e]
    rw [h1]
    exact isUnit_one
  have hcomp_at : DifferentiableAt ℝ (fun s ↦ O₁ (Ring.inverse (O₂ (Ω s : H →L[ℂ] L)))) t :=
    O₁.differentiableAt.comp t (hg_at.inverse hunit)
  have heq : (fun s ↦ O₁ (Ring.inverse (O₂ (Ω s : H →L[ℂ] L)))) =
      fun s ↦ ((Ω s).symm : L →L[ℂ] H) := by
    ext1 s
    rw [← inverse_equiv (Ω s), inverse_eq_ringInverse e (Ω s : H →L[ℂ] L)]
    rfl
  exact heq ▸ hcomp_at

omit [CompleteSpace L] in
/-- If $t \mapsto \Omega(t)$ is differentiable on an open set $I \subseteq \mathbb{R}$, then
$t \mapsto \Omega^{-1}(t)$ is differentiable on $I$. -/
theorem differentiableOn_dysonInv {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I) :
    DifferentiableOn ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) I :=
  fun _ ht ↦ (differentiableAt_dysonInv hI hΩ ht).differentiableWithinAt

omit [CompleteSpace L] in
/-- Derivative of the inverse Dyson family:
$\frac{d}{dt}\bigl(\Omega^{-1}(t)\bigr) = -\Omega^{-1}(t)\dot{\Omega}(t)\Omega^{-1}(t)$
on an open set $I \subseteq \mathbb{R}$. -/
theorem deriv_dysonInv_eq {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t =
      -(((Ω t).symm : L →L[ℂ] H) ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t ∘L
        ((Ω t).symm : L →L[ℂ] H)) := by
  have hΩ_at : DifferentiableAt ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) t :=
    (hΩ t ht).differentiableAt (hI.mem_nhds ht)
  have hinv_at : DifferentiableAt ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t :=
    differentiableAt_dysonInv hI hΩ ht
  have hcomp_deriv := deriv_compReal hinv_at hΩ_at
  have hconst : (fun s ↦ ((Ω s).symm : L →L[ℂ] H) ∘L (Ω s : H →L[ℂ] L)) =
      fun _ ↦ (1 : H →L[ℂ] H) := by
    ext s v
    simp
  rw [hconst, deriv_const] at hcomp_deriv
  have hmul : deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t ∘L (Ω t : H →L[ℂ] L) =
      -(((Ω t).symm : L →L[ℂ] H) ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) :=
    eq_neg_of_add_eq_zero_left hcomp_deriv.symm
  have hright := congrArg (fun T : H →L[ℂ] H ↦ T ∘L ((Ω t).symm : L →L[ℂ] H)) hmul
  have h1 : (Ω t : H →L[ℂ] L) ∘L ((Ω t).symm : L →L[ℂ] H) = 1 := by
    ext v
    simp
  simpa [comp_assoc, h1, neg_comp] using hright

omit [CompleteSpace L] in
/-- Coriolis form of the derivative of the inverse Dyson family:
$\frac{d}{dt}\bigl(\Omega^{-1}(t)\bigr) = \mathrm{i}\Sigma(t)\Omega^{-1}(t)$
on an open set $I \subseteq \mathbb{R}$. -/
theorem deriv_dysonInv_eq_coriolis {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t =
      Complex.I • (dysonCoriolis Ω t ∘L ((Ω t).symm : L →L[ℂ] H)) := by
  rw [deriv_dysonInv_eq hI hΩ ht, dysonCoriolis_def, smul_comp, smul_smul, Complex.I_mul_I,
    neg_one_smul, comp_assoc]

/-- If $t \mapsto \Omega(t)$ is differentiable on $I \subseteq \mathbb{R}$, then
$t \mapsto \Omega^\dagger(t)$ is differentiable on $I$. -/
theorem differentiableOn_dysonAdjoint {I : Set ℝ}
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I) :
    DifferentiableOn ℝ (fun s ↦ adjoint (Ω s : H →L[ℂ] L)) I :=
  (adjointRealCLM H L).differentiable.comp_differentiableOn hΩ

/-- Derivative of the adjoint Dyson family:
$\frac{d}{dt}\bigl(\Omega^\dagger(t)\bigr) = \bigl(\dot{\Omega}(t)\bigr)^\dagger$
on an open set $I \subseteq \mathbb{R}$. -/
theorem deriv_dysonAdjoint_eq {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ adjoint (Ω s : H →L[ℂ] L)) t =
      adjoint (deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) := by
  have hΩ_at : DifferentiableAt ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) t :=
    (hΩ t ht).differentiableAt (hI.mem_nhds ht)
  exact ((adjointRealCLM H L).hasFDerivAt.comp_hasDerivAt t hΩ_at.hasDerivAt).deriv

/-- If $t \mapsto \Omega(t)$ is differentiable on $I \subseteq \mathbb{R}$, then the induced
Dyson metric family $t \mapsto \Theta(t) = \Omega^\dagger(t)\Omega(t)$ is differentiable on $I$.
-/
theorem differentiableOn_dysonMetric {I : Set ℝ}
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I) :
    DifferentiableOn ℝ (fun s ↦ dysonMetric (Ω s)) I := by
  have heq : (fun s ↦ dysonMetric (Ω s)) =
      fun s ↦ adjoint (Ω s : H →L[ℂ] L) ∘L (Ω s : H →L[ℂ] L) :=
    funext fun s ↦ dysonMetric_def (Ω s)
  rw [heq]
  exact differentiableOn_compReal (differentiableOn_dysonAdjoint hΩ) hΩ

/-- Product rule for the time-dependent Dyson metric:
$\dot{\Theta}(t) = \dot{\Omega}^\dagger(t)\Omega(t) + \Omega^\dagger(t)\dot{\Omega}(t)$
on an open set $I \subseteq \mathbb{R}$. -/
theorem deriv_dysonMetric_eq {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ dysonMetric (Ω s)) t =
      adjoint (deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) ∘L (Ω t : H →L[ℂ] L) +
        adjoint (Ω t : H →L[ℂ] L) ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t := by
  have heq : (fun s ↦ dysonMetric (Ω s)) =
      fun s ↦ adjoint (Ω s : H →L[ℂ] L) ∘L (Ω s : H →L[ℂ] L) :=
    funext fun s ↦ dysonMetric_def (Ω s)
  have hΩ_at : DifferentiableAt ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) t :=
    (hΩ t ht).differentiableAt (hI.mem_nhds ht)
  have hadj_at : DifferentiableAt ℝ (fun s ↦ adjoint (Ω s : H →L[ℂ] L)) t :=
    ((differentiableOn_dysonAdjoint hΩ) t ht).differentiableAt (hI.mem_nhds ht)
  rw [heq, deriv_compReal hadj_at hΩ_at, deriv_dysonAdjoint_eq hI hΩ ht]

/-- Pointwise identity $\Theta(t)\Sigma(t) = \mathrm{i}\Omega^\dagger(t)\dot{\Omega}(t)$. -/
theorem dysonMetric_comp_dysonCoriolis (Ω : ℝ → (H ≃L[ℂ] L)) (t : ℝ) :
    dysonMetric (Ω t) ∘L dysonCoriolis Ω t =
      Complex.I • (adjoint (Ω t : H →L[ℂ] L) ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) := by
  ext v
  simp [dysonMetric_apply, dysonCoriolis_apply, map_smul]

/-- Pointwise identity
$\Sigma^\dagger(t)\Theta(t) = -\mathrm{i}\dot{\Omega}^\dagger(t)\Omega(t)$. -/
theorem adjoint_dysonCoriolis_comp_dysonMetric (Ω : ℝ → (H ≃L[ℂ] L)) (t : ℝ) :
    adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t) =
      -Complex.I • (adjoint (deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) ∘L (Ω t : H →L[ℂ] L)) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [comp_apply, adjoint_inner_right, dysonCoriolis_apply, dysonMetric_apply, inner_smul_left,
    Complex.conj_I, adjoint_inner_right]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [smul_apply, comp_apply, inner_smul_right, adjoint_inner_right]
  rfl

/-- **Coriolis intertwining identity**:
$\Theta(t)\Sigma(t) - \Sigma^\dagger(t)\Theta(t) = \mathrm{i}\dot{\Theta}(t)$
on an open set $I \subseteq \mathbb{R}$. -/
theorem dysonMetric_comp_dysonCoriolis_sub {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t : ℝ} (ht : t ∈ I) :
    dysonMetric (Ω t) ∘L dysonCoriolis Ω t -
      adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t) =
      Complex.I • deriv (fun s ↦ dysonMetric (Ω s)) t := by
  rw [dysonMetric_comp_dysonCoriolis, adjoint_dysonCoriolis_comp_dysonMetric,
    deriv_dysonMetric_eq hI hΩ ht, neg_smul, sub_neg_eq_add, add_comm, ← smul_add]

/-- **General generator metric intertwining criterion**: for any operator $G \in \mathcal{B}(H)$,
$G^\dagger \Theta(t) - \Theta(t) G = \mathrm{i}\dot{\Theta}(t)$ if and only if $H = G + \Sigma(t)$
satisfies $H^\dagger \Theta(t) = \Theta(t) H$. -/
theorem adjoint_comp_sub_comp_eq_iff {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    (G : H →L[ℂ] H) {t : ℝ} (ht : t ∈ I) :
    adjoint G ∘L dysonMetric (Ω t) - dysonMetric (Ω t) ∘L G =
      Complex.I • deriv (fun s ↦ dysonMetric (Ω s)) t ↔
      adjoint (G + dysonCoriolis Ω t) ∘L dysonMetric (Ω t) =
        dysonMetric (Ω t) ∘L (G + dysonCoriolis Ω t) := by
  have hadj_add : adjoint (G + dysonCoriolis Ω t) =
      adjoint G + adjoint (dysonCoriolis Ω t) := map_add _ _ _
  have hcor := dysonMetric_comp_dysonCoriolis_sub hI hΩ ht
  constructor
  · intro hG
    rw [hadj_add, add_comp, comp_add]
    have h1 : adjoint G ∘L dysonMetric (Ω t) =
        dysonMetric (Ω t) ∘L G + Complex.I • deriv (fun s ↦ dysonMetric (Ω s)) t :=
      eq_add_of_sub_eq' hG
    rw [h1, ← hcor]
    abel
  · intro hH
    rw [hadj_add, add_comp, comp_add] at hH
    rw [← hcor]
    have h1 : adjoint G ∘L dysonMetric (Ω t) =
        dysonMetric (Ω t) ∘L G + dysonMetric (Ω t) ∘L dysonCoriolis Ω t -
          adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t) := by
      calc adjoint G ∘L dysonMetric (Ω t)
          = (adjoint G ∘L dysonMetric (Ω t) + adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t)) -
              adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t) := by abel
        _ = (dysonMetric (Ω t) ∘L G + dysonMetric (Ω t) ∘L dysonCoriolis Ω t) -
              adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t) := by rw [hH]
        _ = dysonMetric (Ω t) ∘L G + dysonMetric (Ω t) ∘L dysonCoriolis Ω t -
              adjoint (dysonCoriolis Ω t) ∘L dysonMetric (Ω t) := by abel
    rw [h1]
    abel

/-- **Generator metric intertwining**: when $\mathfrak{h}(t)$ is self-adjoint, the evolution
generator $G(t) = \Omega^{-1}(t)\mathfrak{h}(t)\Omega(t) - \Sigma(t)$ satisfies
$G^\dagger(t)\Theta(t) - \Theta(t)G(t) = \mathrm{i}\dot{\Theta}(t)$. -/
theorem dysonGenerator_metric_intertwining {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {h : ℝ → (L →L[ℂ] L)} {t : ℝ} (ht : t ∈ I) (hh : IsSelfAdjoint (h t)) :
    adjoint (dysonGenerator Ω h t) ∘L dysonMetric (Ω t) -
      dysonMetric (Ω t) ∘L dysonGenerator Ω h t =
      Complex.I • deriv (fun s ↦ dysonMetric (Ω s)) t := by
  rw [adjoint_comp_sub_comp_eq_iff hI hΩ (dysonGenerator Ω h t) ht,
    ← dysonPullDown_eq_dysonGenerator_add_dysonCoriolis Ω h t]
  exact ((isQuasiHermitianWith_dysonPullDown_iff (Ω t) (h t)).mpr hh).adjoint_comp_eq

/-! ### Part 3: Non-Stationary Conjugate Evolution and Physical Inner-Product Conservation -/

omit [CompleteSpace L] in
/-- **Non-stationary Schrödinger equation equivalence (ket)**: on an open set
$I \subseteq \mathbb{R}$, $|\psi^{(SP)}\rangle$ solves $\mathrm{i}\frac{d}{dt}
|\psi^{(SP)}(t)\rangle = \mathfrak{h}(t)|\psi^{(SP)}(t)\rangle$ if and only if
$|\psi(t)\rangle = \Omega^{-1}(t)|\psi^{(SP)}(t)\rangle$ solves the Coriolis-shifted ket equation
$\mathrm{i}\frac{d}{dt}|\psi(t)\rangle = G(t)|\psi(t)\rangle$. -/
theorem nonstationary_schrodinger_ket_iff {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    (h : ℝ → (L →L[ℂ] L)) {ψSP : ℝ → L} (hψ : DifferentiableOn ℝ ψSP I) :
    (∀ t ∈ I, Complex.I • deriv ψSP t = h t (ψSP t)) ↔
      (∀ t ∈ I, Complex.I • deriv (fun s ↦ (Ω s).symm (ψSP s)) t =
        dysonGenerator Ω h t ((Ω t).symm (ψSP t))) := by
  refine forall₂_congr fun t ht ↦ ?_
  have hinv_at : DifferentiableAt ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t :=
    differentiableAt_dysonInv hI hΩ ht
  have hψ_at : DifferentiableAt ℝ ψSP t := (hψ t ht).differentiableAt (hI.mem_nhds ht)
  have hd : deriv (fun s ↦ (Ω s).symm (ψSP s)) t =
      (Ω t).symm (deriv ψSP t) + deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t (ψSP t) :=
    (hasDerivAt_applyReal hinv_at.hasDerivAt hψ_at.hasDerivAt).deriv
  have hcor_term : Complex.I • (deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t (ψSP t)) =
      -dysonCoriolis Ω t ((Ω t).symm (ψSP t)) := by
    rw [deriv_dysonInv_eq_coriolis hI hΩ ht, smul_apply, comp_apply, smul_smul, Complex.I_mul_I,
      neg_one_smul]
    rfl
  have hgen_term : dysonGenerator Ω h t ((Ω t).symm (ψSP t)) =
      (Ω t).symm (h t (ψSP t)) + -dysonCoriolis Ω t ((Ω t).symm (ψSP t)) := by
    rw [dysonGenerator_apply, dysonPullDown_apply, ContinuousLinearEquiv.apply_symm_apply,
      sub_eq_add_neg]
  rw [hd, smul_add, hcor_term, ← map_smul, hgen_term, add_right_cancel_iff]
  exact ⟨fun heq ↦ congrArg (Ω t).symm heq, fun heq ↦ (Ω t).symm.injective heq⟩

/-- **Non-stationary Schrödinger equation equivalence (double-ket)**: when
$\mathfrak{h}(t)^\dagger = \mathfrak{h}(t)$, $|\psi(t)\rangle = \Omega^{-1}(t)|\psi^{(SP)}(t)
\rangle$ solves $\mathrm{i}\frac{d}{dt}|\psi(t)\rangle = G(t)|\psi(t)\rangle$ on an open set
$I \subseteq \mathbb{R}$ if and only if $|\psi(t)\rangle\!\rangle = \Theta(t)|\psi(t)\rangle$
solves $\mathrm{i}\frac{d}{dt}|\psi(t)\rangle\!\rangle = G^\dagger(t)|\psi(t)\rangle\!\rangle$. -/
theorem nonstationary_schrodinger_doubleKet_iff {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {h : ℝ → (L →L[ℂ] L)} (hh : ∀ t ∈ I, IsSelfAdjoint (h t))
    {ψSP : ℝ → L} (hψ : DifferentiableOn ℝ ψSP I) :
    (∀ t ∈ I, Complex.I • deriv (fun s ↦ (Ω s).symm (ψSP s)) t =
        dysonGenerator Ω h t ((Ω t).symm (ψSP t))) ↔
      (∀ t ∈ I,
        Complex.I •
          deriv (fun s ↦ dysonDoubleKet (dysonMetric (Ω s)) ((Ω s).symm (ψSP s))) t =
        adjoint (dysonGenerator Ω h t)
          (dysonDoubleKet (dysonMetric (Ω t)) ((Ω t).symm (ψSP t)))) := by
  let ψ : ℝ → H := fun s ↦ (Ω s).symm (ψSP s)
  have hψdiff : DifferentiableOn ℝ ψ I :=
    differentiableOn_applyReal (differentiableOn_dysonInv hI hΩ) hψ
  have hΘdiff : DifferentiableOn ℝ (fun s ↦ dysonMetric (Ω s)) I :=
    differentiableOn_dysonMetric hΩ
  refine forall₂_congr fun t ht ↦ ?_
  have hΘ_at : DifferentiableAt ℝ (fun s ↦ dysonMetric (Ω s)) t :=
    (hΘdiff t ht).differentiableAt (hI.mem_nhds ht)
  have hψ_at : DifferentiableAt ℝ ψ t := (hψdiff t ht).differentiableAt (hI.mem_nhds ht)
  have hd : deriv (fun s ↦ dysonDoubleKet (dysonMetric (Ω s)) ((Ω s).symm (ψSP s))) t =
      dysonMetric (Ω t) (deriv ψ t) + deriv (fun s ↦ dysonMetric (Ω s)) t (ψ t) := by
    have heq : (fun s ↦ dysonDoubleKet (dysonMetric (Ω s)) ((Ω s).symm (ψSP s))) =
        fun s ↦ dysonMetric (Ω s) (ψ s) :=
      funext fun s ↦ dysonDoubleKet_apply (dysonMetric (Ω s)) (ψ s)
    rw [heq]
    exact (hasDerivAt_applyReal hΘ_at.hasDerivAt hψ_at.hasDerivAt).deriv
  have hinter : adjoint (dysonGenerator Ω h t) (dysonMetric (Ω t) (ψ t)) =
      dysonMetric (Ω t) (dysonGenerator Ω h t (ψ t)) +
        Complex.I • deriv (fun s ↦ dysonMetric (Ω s)) t (ψ t) := by
    have happ := DFunLike.congr_fun
      (dysonGenerator_metric_intertwining hI hΩ ht (hh t ht)) (ψ t)
    simp only [sub_apply, comp_apply, smul_apply] at happ
    exact eq_add_of_sub_eq' happ
  have hdiff_eq : Complex.I •
      deriv (fun s ↦ dysonDoubleKet (dysonMetric (Ω s)) ((Ω s).symm (ψSP s))) t -
      adjoint (dysonGenerator Ω h t)
        (dysonDoubleKet (dysonMetric (Ω t)) ((Ω t).symm (ψSP t))) =
      dysonMetric (Ω t) (Complex.I • deriv ψ t - dysonGenerator Ω h t (ψ t)) := by
    rw [hd, smul_add, dysonDoubleKet_apply, hinter, map_sub, map_smul]
    abel
  change Complex.I • deriv ψ t = dysonGenerator Ω h t (ψ t) ↔ _
  rw [← sub_eq_zero, ← sub_eq_zero (b := adjoint (dysonGenerator Ω h t) _), hdiff_eq]
  exact ⟨fun heq ↦ by rw [heq, map_zero],
    fun heq ↦ (dysonMetric_isPosDefMetric (Ω t)).injective (heq.trans (map_zero _).symm)⟩

/-- **Physical inner-product conservation for non-stationary Dyson evolution**: on a connected open
set $I \subseteq \mathbb{R}$, solutions $|\phi^{(SP)}\rangle, |\psi^{(SP)}\rangle$ to the
self-adjoint reference Schrödinger equation satisfy
$\langle\!\langle \phi(t) | \psi(t) \rangle = \langle\!\langle \phi(t_0) | \psi(t_0) \rangle
= \langle \phi^{(SP)}(t), \psi^{(SP)}(t) \rangle$. -/
theorem dysonDoubleBra_dysonGenerator_const {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {h : ℝ → (L →L[ℂ] L)} (hh : ∀ t ∈ I, IsSelfAdjoint (h t))
    {φSP ψSP : ℝ → L} (hφ : DifferentiableOn ℝ φSP I) (hψ : DifferentiableOn ℝ ψSP I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv φSP t = h t (φSP t))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψSP t = h t (ψSP t))
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    dysonDoubleBra (dysonMetric (Ω t)) ((Ω t).symm (φSP t)) ((Ω t).symm (ψSP t)) =
      dysonDoubleBra (dysonMetric (Ω t₀)) ((Ω t₀).symm (φSP t₀)) ((Ω t₀).symm (ψSP t₀)) ∧
      dysonDoubleBra (dysonMetric (Ω t)) ((Ω t).symm (φSP t)) ((Ω t).symm (ψSP t)) =
        ⟪φSP t, ψSP t⟫_ℂ := by
  have hinv : DifferentiableOn ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) I :=
    differentiableOn_dysonInv hI hΩ
  have hφ_diff : DifferentiableOn ℝ (fun s ↦ (Ω s).symm (φSP s)) I :=
    differentiableOn_applyReal hinv hφ
  have hψ_diff : DifferentiableOn ℝ (fun s ↦ (Ω s).symm (ψSP s)) I :=
    differentiableOn_applyReal hinv hψ
  have hφ_ket := (nonstationary_schrodinger_ket_iff hI hΩ h hφ).mp hφ_eq
  have hψ_ket := (nonstationary_schrodinger_ket_iff hI hΩ h hψ).mp hψ_eq
  refine ⟨?_, ?_⟩
  · exact dysonDoubleBra_nonstationary_const hI hIconn (differentiableOn_dysonMetric hΩ)
      (fun s hs ↦ dysonGenerator_metric_intertwining hI hΩ hs (hh s hs))
      hφ_diff hψ_diff hφ_ket hψ_ket ht ht₀
  · rw [dysonDoubleBra_apply, inner_dysonMetric, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]

/-! ### Part 4: Heisenberg Evolution and Unique Reconstruction of Pulled-Down Observables -/

omit [CompleteSpace L] in
/-- If $t \mapsto \Omega(t)$ is differentiable on an open set $I \subseteq \mathbb{R}$, then for
every stationary operator $\mathfrak{a}^{(SP)} \in \mathcal{B}(L)$, the pulled-down family
$A(t) = \Omega^{-1}(t)\mathfrak{a}^{(SP)}\Omega(t)$ is differentiable on $I$. -/
theorem differentiableOn_dysonPullDown {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    (aSP : L →L[ℂ] L) :
    DifferentiableOn ℝ (fun s ↦ dysonPullDown (Ω s) aSP) I := by
  have heq : (fun s ↦ dysonPullDown (Ω s) aSP) =
      fun s ↦ ((Ω s).symm : L →L[ℂ] H) ∘L (aSP ∘L (Ω s : H →L[ℂ] L)) :=
    funext fun s ↦ dysonPullDown_def (Ω s) aSP
  rw [heq]
  exact differentiableOn_compReal (differentiableOn_dysonInv hI hΩ)
    (differentiableOn_compReal (differentiableOn_const aSP) hΩ)

omit [CompleteSpace L] in
/-- **Heisenberg commutator equation for pulled-down observables**: for every stationary
operator $\mathfrak{a}^{(SP)} \in \mathcal{B}(L)$, $A(t) = \Omega^{-1}(t)\mathfrak{a}^{(SP)}
\Omega(t)$ satisfies $\mathrm{i}\dot{A}(t) = A(t)\Sigma(t) - \Sigma(t)A(t)$ on an open set
$I \subseteq \mathbb{R}$. -/
theorem dysonPullDown_heisenberg_deriv {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    (aSP : L →L[ℂ] L) {t : ℝ} (ht : t ∈ I) :
    Complex.I • deriv (fun s ↦ dysonPullDown (Ω s) aSP) t =
      dysonPullDown (Ω t) aSP ∘L dysonCoriolis Ω t -
        dysonCoriolis Ω t ∘L dysonPullDown (Ω t) aSP := by
  have heq : (fun s ↦ dysonPullDown (Ω s) aSP) =
      fun s ↦ ((Ω s).symm : L →L[ℂ] H) ∘L (aSP ∘L (Ω s : H →L[ℂ] L)) :=
    funext fun s ↦ dysonPullDown_def (Ω s) aSP
  have hΩ_at : DifferentiableAt ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) t :=
    (hΩ t ht).differentiableAt (hI.mem_nhds ht)
  have hinv_at : DifferentiableAt ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t :=
    differentiableAt_dysonInv hI hΩ ht
  have ha_at : DifferentiableAt ℝ (fun s ↦ aSP ∘L (Ω s : H →L[ℂ] L)) t :=
    differentiableAt_compReal (differentiableAt_const aSP) hΩ_at
  have hda : deriv (fun s ↦ aSP ∘L (Ω s : H →L[ℂ] L)) t =
      aSP ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t := by
    rw [deriv_compReal (differentiableAt_const aSP) hΩ_at, deriv_const, zero_comp, zero_add]
  have hd : deriv (fun s ↦ dysonPullDown (Ω s) aSP) t =
      deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t ∘L (aSP ∘L (Ω t : H →L[ℂ] L)) +
        ((Ω t).symm : L →L[ℂ] H) ∘L (aSP ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t) := by
    rw [heq, deriv_compReal hinv_at ha_at, hda]
  have hterm1 : Complex.I •
      (deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t ∘L (aSP ∘L (Ω t : H →L[ℂ] L))) =
      -(dysonCoriolis Ω t ∘L dysonPullDown (Ω t) aSP) := by
    rw [deriv_dysonInv_eq_coriolis hI hΩ ht, smul_comp, smul_smul, Complex.I_mul_I,
      neg_one_smul, dysonPullDown_def, comp_assoc]
  have hterm2 : Complex.I •
      (((Ω t).symm : L →L[ℂ] H) ∘L (aSP ∘L deriv (fun s ↦ (Ω s : H →L[ℂ] L)) t)) =
      dysonPullDown (Ω t) aSP ∘L dysonCoriolis Ω t := by
    ext v
    simp [dysonPullDown_apply, dysonCoriolis_apply, map_smul]
  rw [hd, smul_add, hterm1, hterm2, add_comm, sub_eq_add_neg]

omit [CompleteSpace L] in
/-- **Uniqueness for the Heisenberg commutator initial-value problem**: on a connected open set
$I \subseteq \mathbb{R}$, any differentiable solution $A : I \to \mathcal{B}(H)$ to
$\mathrm{i}\dot{A}(t) = A(t)\Sigma(t) - \Sigma(t)A(t)$ satisfies
$A(t) = \Omega^{-1}(t)\Omega(t_0)A(t_0)\Omega^{-1}(t_0)\Omega(t)$ for all $t, t_0 \in I$. -/
theorem dysonPullDown_heisenberg_unique {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {A : ℝ → (H →L[ℂ] H)} (hA : DifferentiableOn ℝ A I)
    (hHeis : ∀ t ∈ I, Complex.I • deriv A t =
      A t ∘L dysonCoriolis Ω t - dysonCoriolis Ω t ∘L A t)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    A t = dysonPullDown (Ω t)
      ((Ω t₀ : H →L[ℂ] L) ∘L A t₀ ∘L ((Ω t₀).symm : L →L[ℂ] H)) := by
  let B : ℝ → (L →L[ℂ] L) := fun s ↦
    (Ω s : H →L[ℂ] L) ∘L A s ∘L ((Ω s).symm : L →L[ℂ] H)
  have hinv : DifferentiableOn ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) I :=
    differentiableOn_dysonInv hI hΩ
  have hB_diff : DifferentiableOn ℝ B I :=
    differentiableOn_compReal hΩ (differentiableOn_compReal hA hinv)
  have hB_deriv : ∀ s ∈ I, deriv B s = 0 := by
    intro s hs
    have hΩ_at : DifferentiableAt ℝ (fun u ↦ (Ω u : H →L[ℂ] L)) s :=
      (hΩ s hs).differentiableAt (hI.mem_nhds hs)
    have hA_at : DifferentiableAt ℝ A s := (hA s hs).differentiableAt (hI.mem_nhds hs)
    have hinv_at : DifferentiableAt ℝ (fun u ↦ ((Ω u).symm : L →L[ℂ] H)) s :=
      differentiableAt_dysonInv hI hΩ hs
    have hAinv_at : DifferentiableAt ℝ (fun u ↦ A u ∘L ((Ω u).symm : L →L[ℂ] H)) s :=
      differentiableAt_compReal hA_at hinv_at
    have h1 : Complex.I • deriv (fun u ↦ (Ω u : H →L[ℂ] L)) s =
        (Ω s : H →L[ℂ] L) ∘L dysonCoriolis Ω s := by
      ext v
      simp [dysonCoriolis_apply]
    have h2 : Complex.I • deriv (fun u ↦ A u ∘L ((Ω u).symm : L →L[ℂ] H)) s =
        -(dysonCoriolis Ω s ∘L A s ∘L ((Ω s).symm : L →L[ℂ] H)) := by
      rw [deriv_compReal hA_at hinv_at, smul_add, ← smul_comp, hHeis s hs,
        deriv_dysonInv_eq_coriolis hI hΩ hs, comp_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
        sub_comp, comp_assoc]
      abel
    have hmul : Complex.I • deriv B s = 0 := by
      change Complex.I •
        deriv (fun u ↦ (Ω u : H →L[ℂ] L) ∘L (A u ∘L ((Ω u).symm : L →L[ℂ] H))) s = 0
      rw [deriv_compReal hΩ_at hAinv_at, smul_add, ← smul_comp, h1, ← comp_smul, h2, comp_neg]
      simp only [comp_assoc, add_neg_cancel]
    exact (smul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  have hBeq : B t = B t₀ :=
    hI.is_const_of_deriv_eq_zero hIconn hB_diff hB_deriv ht ht₀
  have hpull := congrArg (dysonPullDown (Ω t)) hBeq
  have hL : dysonPullDown (Ω t) (B t) = A t := by
    ext v
    simp [B, dysonPullDown_apply]
  exact hL.symm.trans hpull

omit [CompleteSpace L] in
/-- **Existence and uniqueness of Heisenberg reconstruction**: on a connected open set
$I \subseteq \mathbb{R}$ containing $t_0$, for every initial operator $A_0 \in \mathcal{B}(H)$
there exists a unique differentiable family $A : I \to \mathcal{B}(H)$ solving
$\mathrm{i}\dot{A}(t) = A(t)\Sigma(t) - \Sigma(t)A(t)$ with $A(t_0) = A_0$. -/
theorem existsUnique_dysonPullDown_heisenberg {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (A₀ : H →L[ℂ] H) :
    ∃ A : ℝ → (H →L[ℂ] H),
      (DifferentiableOn ℝ A I ∧
        (∀ t ∈ I, Complex.I • deriv A t =
          A t ∘L dysonCoriolis Ω t - dysonCoriolis Ω t ∘L A t) ∧
        A t₀ = A₀) ∧
      ∀ B : ℝ → (H →L[ℂ] H),
        DifferentiableOn ℝ B I →
        (∀ t ∈ I, Complex.I • deriv B t =
          B t ∘L dysonCoriolis Ω t - dysonCoriolis Ω t ∘L B t) →
        B t₀ = A₀ →
        ∀ t ∈ I, B t = A t := by
  let aSP : L →L[ℂ] L := (Ω t₀ : H →L[ℂ] L) ∘L A₀ ∘L ((Ω t₀).symm : L →L[ℂ] H)
  let A : ℝ → (H →L[ℂ] H) := fun t ↦ dysonPullDown (Ω t) aSP
  refine ⟨A, ⟨differentiableOn_dysonPullDown hI hΩ aSP,
    fun t ht ↦ dysonPullDown_heisenberg_deriv hI hΩ aSP ht, ?_⟩, ?_⟩
  · ext v
    simp [A, aSP, dysonPullDown_apply]
  · intro B hB hHeis hBt₀ t ht
    rw [dysonPullDown_heisenberg_unique hI hIconn hΩ hB hHeis ht ht₀, hBt₀]

/-- **Persistence of quasi-Hermiticity (reference picture form)**: on a nonempty set
$I \subseteq \mathbb{R}$, $A(t) = \Omega^{-1}(t)\mathfrak{a}^{(SP)}\Omega(t)$ is
$\Theta(t)$-quasi-Hermitian for all $t \in I$ if and only if $\mathfrak{a}^{(SP)}$ is
self-adjoint. -/
theorem isQuasiHermitianWith_dysonPullDown_family_iff (Ω : ℝ → (H ≃L[ℂ] L))
    {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (aSP : L →L[ℂ] L) :
    (∀ t ∈ I, IsQuasiHermitianWith (dysonPullDown (Ω t) aSP) (dysonMetric (Ω t))) ↔
      IsSelfAdjoint aSP := by
  refine ⟨fun h ↦ ?_, fun ha t _ ↦ ?_⟩
  · exact (isQuasiHermitianWith_dysonPullDown_iff (Ω t₀) aSP).mp (h t₀ ht₀)
  · exact (isQuasiHermitianWith_dysonPullDown_iff (Ω t) aSP).mpr ha

/-- **Persistence of quasi-Hermiticity (initial-value form)**: on a set
$I \subseteq \mathbb{R}$ containing $t_0$, the Heisenberg-reconstructed family
$A(t) = \Omega^{-1}(t)\Omega(t_0)A_0\Omega^{-1}(t_0)\Omega(t)$ is $\Theta(t)$-quasi-Hermitian
for all $t \in I$ if and only if $A_0$ is $\Theta(t_0)$-quasi-Hermitian. -/
theorem isQuasiHermitianWith_dysonPullDown_initial_iff (Ω : ℝ → (H ≃L[ℂ] L))
    {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (A₀ : H →L[ℂ] H) :
    (∀ t ∈ I,
      IsQuasiHermitianWith
        (dysonPullDown (Ω t)
          ((Ω t₀ : H →L[ℂ] L) ∘L A₀ ∘L ((Ω t₀).symm : L →L[ℂ] H)))
        (dysonMetric (Ω t))) ↔
      IsQuasiHermitianWith A₀ (dysonMetric (Ω t₀)) := by
  let aSP : L →L[ℂ] L := (Ω t₀ : H →L[ℂ] L) ∘L A₀ ∘L ((Ω t₀).symm : L →L[ℂ] H)
  have hA₀ : dysonPullDown (Ω t₀) aSP = A₀ := by
    ext v
    simp [aSP, dysonPullDown_apply]
  rw [isQuasiHermitianWith_dysonPullDown_family_iff Ω ht₀ aSP,
    ← isQuasiHermitianWith_dysonPullDown_iff (Ω t₀) aSP, hA₀]

/-- **Non-stationary matrix-element and expectation-value equivalence**: for any stationary
operator $\mathfrak{a}^{(SP)} \in \mathcal{B}(L)$ and its time-dependent pull-down
$A(t) = \Omega^{-1}(t)\mathfrak{a}^{(SP)}\Omega(t)$,
$\langle\!\langle \phi(t) | A(t) | \psi(t) \rangle = \langle \phi^{(SP)}(t),
\mathfrak{a}^{(SP)} \psi^{(SP)}(t) \rangle$ at every $t \in \mathbb{R}$. -/
theorem dysonDoubleBra_dysonPullDown_nonstationary (Ω : ℝ → (H ≃L[ℂ] L))
    (aSP : L →L[ℂ] L) (φSP ψSP : ℝ → L) (t : ℝ) :
    dysonDoubleBra (dysonMetric (Ω t)) ((Ω t).symm (φSP t))
      (dysonPullDown (Ω t) aSP ((Ω t).symm (ψSP t))) =
      ⟪φSP t, aSP (ψSP t)⟫_ℂ :=
  dysonDoubleBra_dysonPullDown (Ω t) aSP (φSP t) (ψSP t)

/-- When $\mathfrak{a}^{(SP)} \in \mathcal{B}(L)$ is self-adjoint, the time-dependent diagonal
expectation value $\langle\!\langle \psi(t) | A(t) | \psi(t) \rangle$ has zero imaginary part.
-/
theorem dysonDoubleBra_dysonPullDown_nonstationary_im_eq_zero (Ω : ℝ → (H ≃L[ℂ] L))
    {aSP : L →L[ℂ] L} (ha : IsSelfAdjoint aSP) (ψSP : ℝ → L) (t : ℝ) :
    Complex.im (dysonDoubleBra (dysonMetric (Ω t)) ((Ω t).symm (ψSP t))
      (dysonPullDown (Ω t) aSP ((Ω t).symm (ψSP t)))) = 0 :=
  dysonDoubleBra_dysonPullDown_im_eq_zero (Ω t) ha (ψSP t)

end TwoHilbertSpaces

end PaperLib.ContinuousLinearMap
