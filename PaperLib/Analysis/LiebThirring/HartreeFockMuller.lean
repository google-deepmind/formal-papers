module

public import PaperLib.Analysis.LiebThirring.CoulombExchange

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hartree–Fock and Müller Functionals on Fermionic One-Body Density Matrices

This module defines the spin-summed nuclear Coulomb attraction energy, the direct Coulomb (Hartree)
energy $D[\rho_\gamma]$, the fermionic Hartree–Fock functional $\mathcal{E}^{\mathrm{HF}}(\gamma)$,
the Müller functional $\mathcal{E}^{\mathrm{M}}(\gamma)$, and their neutral atomic ground-state
energies $E_{\mathrm{HF}}(q, Z)$ and $E_{\mathrm{M}}(q, Z)$ on admissible one-body density
matrices $\mathfrak{Q}$ and $\mathfrak{Q}_Z$ over
$\Sigma_q(\mathbb{R}^3) = \mathbb{R}^3 \times \mathrm{Fin}\, q$.

Using the complex three-dimensional Sobolev $W^{1,2}$ Hardy inequality, Fefferman–de la Llave's
ball-localized exchange representation, and Fatou's lemma along an a.e.-convergent spectral
subsequence, we establish:
1. Finiteness and Young–Hardy bounds for
   $\int \rho_\gamma(\mathbf{x})\|\mathbf{x} - \mathbf{a}\|^{-1}\,d\mathbf{x}$ and $D[\rho_\gamma]$
   for every $\gamma \in \mathfrak{Q}$.
2. Spectral Hardy bound $X(\sqrt{\gamma}) \le 4\beta\,\mathrm{tr}(\frac{1}{2}\mathbf{p}^2\gamma) +
   (8\beta)^{-1}\,\mathrm{tr}(\gamma) < \infty$ ($\beta > 0$) and comparison bounds
   $X(\gamma), X(\sqrt{\gamma(1-\gamma)}) \le X(\sqrt{\gamma}) < \infty$ on $\mathfrak{Q}$.
3. Uniform semiboundedness $\mathcal{E}^{\mathrm{M}}(\gamma) \ge -(4Z^2 + 2)N$ on
   $\mathfrak{Q}_N$ ($Z \ge 0$, $N \in \mathbb{R}$), boundedness below of $E_{\mathrm{M}}(q, Z) \le
   E_{\mathrm{HF}}(q, Z) \le 0$, and the vacuum base cases
   $E_{\mathrm{HF}}(q, 0) = E_{\mathrm{M}}(q, 0) = 0$.

## Main declarations

* Nuclear and direct energies: `LiebThirring.spinOneBodyDensity_zero_ae`,
  `LiebThirring.spinKineticEnergy_zero`, `LiebThirring.spinNuclearAttraction`,
  `LiebThirring.spinNuclearAttraction_def`, `LiebThirring.spinNuclearAttraction_zero_charge`,
  `LiebThirring.spinNuclearAttraction_zero_op`, `LiebThirring.directCoulombEnergy`,
  `LiebThirring.directCoulombEnergy_def`, `LiebThirring.directCoulombEnergy_zero`,
  `LiebThirring.directCoulombEnergy_nonneg`,
  `LiebThirring.directCoulombEnergy_spinOneBodyDensity_zero`.
* Hardy finiteness on $\mathfrak{Q}$:
  `LiebThirring.integrable_and_integral_spinOneBodyDensity_div_norm_sub`,
  `LiebThirring.spinNuclearAttraction_le_of_pos`,
  `LiebThirring.integrable_directCoulomb_of_isAdmissibleDensityMatrix`,
  `LiebThirring.directCoulombEnergy_le_of_isAdmissibleDensityMatrix`,
  `LiebThirring.exchangeEnergyENorm_posSqrt_le`,
  `LiebThirring.exchangeEnergyENorm_posSqrt_ne_top`,
  `LiebThirring.exchangeEnergy_posSqrt_le`,
  `LiebThirring.exchangeEnergyENorm_le_of_spectral_le`,
  `LiebThirring.exchangeEnergyENorm_self_le_posSqrt`,
  `LiebThirring.exchangeEnergyENorm_self_ne_top`,
  `LiebThirring.exchangeEnergy_self_le_posSqrt`,
  `LiebThirring.exchangeEnergyENorm_posSqrt_comp_one_sub_le_posSqrt`,
  `LiebThirring.exchangeEnergyENorm_posSqrt_comp_one_sub_ne_top`,
  `LiebThirring.exchangeEnergy_posSqrt_comp_one_sub_le_posSqrt`.
* Hartree–Fock and Müller energies and ground states:
  `LiebThirring.hartreeFockEnergy`, `LiebThirring.hartreeFockEnergy_def`,
  `LiebThirring.hartreeFockEnergy_zero_op`, `LiebThirring.mullerEnergy`,
  `LiebThirring.mullerEnergy_def`, `LiebThirring.mullerEnergy_zero_op`,
  `LiebThirring.mullerEnergy_le_hartreeFockEnergy`,
  `LiebThirring.mullerEnergy_ge_of_isParticleBoundedDensityMatrix`,
  `LiebThirring.hartreeFockEnergy_ge_of_isParticleBoundedDensityMatrix`,
  `LiebThirring.hartreeFockGroundStateEnergy`, `LiebThirring.hartreeFockGroundStateEnergy_def`,
  `LiebThirring.mullerGroundStateEnergy`, `LiebThirring.mullerGroundStateEnergy_def`,
  `LiebThirring.bddBelow_mullerEnergy_image`, `LiebThirring.bddBelow_hartreeFockEnergy_image`,
  `LiebThirring.mullerGroundStateEnergy_le_hartreeFockGroundStateEnergy`,
  `LiebThirring.mullerGroundStateEnergy_nonpos`,
  `LiebThirring.hartreeFockGroundStateEnergy_nonpos`,
  `LiebThirring.mullerGroundStateEnergy_zero`,
  `LiebThirring.hartreeFockGroundStateEnergy_zero`.

## References

* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  457–459.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* V. Bach, *Accuracy of mean field approximations for atoms and molecules*, Comm. Math. Phys.
  **155** (1993), 295–310.
* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals für
  schwere Atome*, J. Phys. A **42** (2009), 085201.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TopologicalSpace Topology InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace LiebThirring

/-! ### 1. Zero-Operator Density and Kinetic Identities -/

section ZeroOperator

/-- For the zero operator on $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$, the
spin-summed one-body density vanishes almost everywhere. -/
theorem spinOneBodyDensity_zero_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {q : ℕ} :
    spinOneBodyDensity (0 : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) =ᵐ[volume]
      0 := by
  have hint := integrable_spinOneBodyDensity (E := E) (q := q) (le_refl 0) (by simp)
  have h0 : ∫ x : E, spinOneBodyDensity (E := E) (q := q) 0 x = 0 := by
    rw [integral_spinOneBodyDensity_eq_nuclearENorm (le_refl 0) (by simp)]
    simp
  exact (integral_eq_zero_iff_of_nonneg_ae (.of_forall (spinOneBodyDensity_nonneg _)) hint).mp h0

/-- The spin-summed kinetic energy of the zero operator vanishes. -/
@[simp]
theorem spinKineticEnergy_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {q : ℕ} :
    spinKineticEnergy (0 : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) = 0 := by
  obtain ⟨u, _, _, hkin⟩ := exists_w12_spin_spectral_decomposition (q := q) (E := E)
    le_rfl (by simp) (isAdmissibleDensityMatrix_iff _ |>.mp isAdmissibleDensityMatrix_zero).2.2.2
    (ξ := fun _ ↦ 0) (lam := fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ h ↦ absurd rfl h)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp) (fun ψ ↦ by simp)
  simp [hkin]

end ZeroOperator

/-! ### 2. Nuclear Attraction and Direct Coulomb (Hartree) Energy -/

section NuclearAndDirect

/-- Spin-summed nuclear Coulomb attraction energy
$Z \int_{\mathbb{R}^3} \rho_\gamma(\mathbf{x}) / \|\mathbf{x}\|\,d\mathbf{x}$. -/
def spinNuclearAttraction {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  Z * ∫ x : EuclideanSpace ℝ (Fin 3), spinOneBodyDensity γ x / ‖x‖

/-- Definitional unfolding of `LiebThirring.spinNuclearAttraction`. -/
theorem spinNuclearAttraction_def {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    spinNuclearAttraction Z γ =
      Z * ∫ x : EuclideanSpace ℝ (Fin 3), spinOneBodyDensity γ x / ‖x‖ := by
  rw [spinNuclearAttraction]

/-- At nuclear charge `Z = 0`, `spinNuclearAttraction 0 γ` vanishes. -/
@[simp]
theorem spinNuclearAttraction_zero_charge {q : ℕ}
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    spinNuclearAttraction 0 γ = 0 := by
  simp [spinNuclearAttraction_def]

/-- For the zero density matrix `γ = 0`, `spinNuclearAttraction Z 0` vanishes. -/
@[simp]
theorem spinNuclearAttraction_zero_op {q : ℕ} (Z : ℝ) :
    spinNuclearAttraction (q := q) Z 0 = 0 := by
  rw [spinNuclearAttraction_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      spinOneBodyDensity (q := q) 0 x / ‖x‖) =ᵐ[volume] fun _ ↦ 0 :=
    (spinOneBodyDensity_zero_ae (E := EuclideanSpace ℝ (Fin 3)) (q := q)).mono fun x hx ↦ by
      simp [hx]
  rw [integral_congr_ae hae, integral_zero, mul_zero]

/-- Direct Coulomb (Hartree) energy
$D[\rho] = \frac{1}{2} \int_{\mathbb{R}^3} d\mathbf{x} \int_{\mathbb{R}^3} d\mathbf{y}\,
\rho(\mathbf{x})\rho(\mathbf{y}) / \|\mathbf{x} - \mathbf{y}\|$. -/
def directCoulombEnergy (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3),
    ∫ y : EuclideanSpace ℝ (Fin 3), (ρ x * ρ y) / ‖x - y‖

/-- Definitional unfolding of `LiebThirring.directCoulombEnergy`. -/
theorem directCoulombEnergy_def (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    directCoulombEnergy ρ = (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3),
      ∫ y : EuclideanSpace ℝ (Fin 3), (ρ x * ρ y) / ‖x - y‖ := by
  rw [directCoulombEnergy]

/-- The direct Coulomb energy of the zero density vanishes. -/
@[simp]
theorem directCoulombEnergy_zero : directCoulombEnergy 0 = 0 := by
  simp [directCoulombEnergy_def]

/-- Nonnegativity of `directCoulombEnergy ρ` for nonnegative spatial densities `ρ ≥ 0`. -/
theorem directCoulombEnergy_nonneg {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    0 ≤ directCoulombEnergy ρ := by
  rw [directCoulombEnergy_def]
  refine mul_nonneg (by norm_num) (integral_nonneg fun x ↦ integral_nonneg fun y ↦ ?_)
  exact div_nonneg (mul_nonneg (hρ x) (hρ y)) (norm_nonneg _)

/-- The direct Coulomb energy of the zero operator's density vanishes. -/
@[simp]
theorem directCoulombEnergy_spinOneBodyDensity_zero {q : ℕ} :
    directCoulombEnergy (spinOneBodyDensity (q := q) 0) = 0 := by
  rw [directCoulombEnergy_def]
  have hinner : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∫ y : EuclideanSpace ℝ (Fin 3),
      (spinOneBodyDensity (q := q) 0 x * spinOneBodyDensity (q := q) 0 y) / ‖x - y‖) =ᵐ[volume]
      fun _ ↦ 0 := by
    filter_upwards [spinOneBodyDensity_zero_ae (E := EuclideanSpace ℝ (Fin 3)) (q := q)] with x hx
    simp [hx]
  rw [integral_congr_ae hinner, integral_zero, mul_zero]

private lemma ae_ofReal_spinOneBodyDensity_div_norm_eq_tsum {q : ℕ}
    (a : EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 < α)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n) (hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hlam_sum : Summable lam) (hlam_tsum : ∑' n : ℕ, lam n = γ.nuclearENorm.toReal)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    {u : ℕ → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hu_val : ∀ n σ, w12ToL2 (u n σ) = spinSliceCLM σ (ξ n)) :
    let F : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦
      ∑ σ : Fin q, lam n * (‖w12ToL2 (u n σ) x‖ ^ 2 / ‖x - a‖)
    (∀ n, Integrable (F n) volume) ∧
      (∀ n x, 0 ≤ F n x) ∧
      (∀ n, AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (F n x)) volume) ∧
      ((fun x : EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal (spinOneBodyDensity γ x / ‖x - a‖)) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑' n : ℕ, ENNReal.ofReal (F n x)) := by
  intro F
  have hrho_ae := spinOneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hlam_nn hξ_norm
    hξ_orth hquad
  have hslice_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), ∀ n : ℕ, ∀ σ : Fin q,
      ξ n (x, σ) = w12ToL2 (u n σ) x :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun σ ↦ by
      filter_upwards [coeFn_spinSliceCLM σ (ξ n)] with x hx
      rw [← hx, hu_val n σ]
  let G : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦
    ∑ σ : Fin q, lam n * ‖w12ToL2 (u n σ) x‖ ^ 2
  have hF_int (n : ℕ) : Integrable (F n) volume :=
    integrable_finsetSum Finset.univ fun σ _ ↦
      ((integrable_and_integral_div_norm_w12Complex_le a hα (u n σ)).1).const_mul (lam n)
  have hF_nn (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ F n x :=
    Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hlam_nn n) (div_nonneg (sq_nonneg _) (norm_nonneg _))
  have hG_int (n : ℕ) : Integrable (G n) volume :=
    integrable_finsetSum Finset.univ fun σ _ ↦
      ((Lp.memLp (w12ToL2 (u n σ))).norm.integrable_sq).const_mul (lam n)
  have hG_nn (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ G n x :=
    Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)
  have hG_lint (n : ℕ) :
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (G n x) = ENNReal.ofReal (lam n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hG_int n) (.of_forall (hG_nn n))]
    congr 1
    simp_rw [G, integral_finsetSum Finset.univ fun σ _ ↦
      ((Lp.memLp (w12ToL2 (u n σ))).norm.integrable_sq).const_mul (lam n), integral_const_mul]
    have hnorm_slice (σ : Fin q) :
        ∫ x : EuclideanSpace ℝ (Fin 3), ‖w12ToL2 (u n σ) x‖ ^ 2 =
          ‖spinSliceCLM σ (ξ n)‖ ^ 2 := by
      rw [← hu_val n σ]
      have hre : ‖w12ToL2 (u n σ)‖ ^ 2 = RCLike.re ⟪w12ToL2 (u n σ), w12ToL2 (u n σ)⟫_ℂ :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (w12ToL2 (u n σ) x)).symm
    simp_rw [hnorm_slice, ← Finset.mul_sum, ← norm_sq_eq_sum_spinSliceCLM]
    by_cases hl : lam n = 0
    · simp [hl]
    · rw [hξ_norm n hl, one_pow, mul_one]
  have hG_aem (n : ℕ) :
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (G n x)) volume :=
    (hG_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_aem (n : ℕ) :
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (F n x)) volume :=
    (hF_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hG_tsum_lt :
      (∫⁻ x : EuclideanSpace ℝ (Fin 3), ∑' n : ℕ, ENNReal.ofReal (G n x)) < ∞ := by
    rw [lintegral_tsum hG_aem]
    simp_rw [hG_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg hlam_nn hlam_sum, hlam_tsum]
    exact ENNReal.ofReal_lt_top
  have hG_tsum_ne_top :
      ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
        (∑' n : ℕ, ENNReal.ofReal (G n x)) ≠ ∞ :=
    (ae_lt_top' (AEMeasurable.tsum hG_aem) hG_tsum_lt.ne).mono fun _ h ↦ h.ne
  have hF_ae : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (spinOneBodyDensity γ x / ‖x - a‖)) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑' n : ℕ, ENNReal.ofReal (F n x) := by
    filter_upwards [hrho_ae, hslice_ae, hG_tsum_ne_top] with x hrho_x hslice_x htsum_x
    have hG_sum : Summable (fun n : ℕ ↦ G n x) := by
      simpa only [ENNReal.toReal_ofReal (hG_nn _ x)] using ENNReal.summable_toReal htsum_x
    have hG_eq : spinOneBodyDensity γ x = ∑' n : ℕ, G n x := by
      rw [hrho_x]
      refine tsum_congr fun n ↦ ?_
      dsimp only [G]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact congrArg (fun z ↦ lam n * ‖z‖ ^ 2) (hslice_x n σ)
    have hF_eq (n : ℕ) : F n x = G n x / ‖x - a‖ := by
      simp only [F, G, Finset.sum_div, mul_div_assoc]
    have hF_sum : Summable (fun n : ℕ ↦ F n x) := by
      simpa only [← hF_eq] using hG_sum.div_const ‖x - a‖
    have hdiv_eq : spinOneBodyDensity γ x / ‖x - a‖ = ∑' n : ℕ, F n x := by
      rw [hG_eq, ← tsum_div_const]
      exact tsum_congr fun n ↦ (hF_eq n).symm
    rw [hdiv_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hF_nn n x) hF_sum]
  exact ⟨hF_int, hF_nn, hF_aem, hF_ae⟩

/-- **Shifted Young–Hardy Coulomb bound for admissible 1-pdms.** For any `a ∈ ℝ³`, `α > 0`, and
`γ ∈ 𝔔`, the Coulomb-weighted density `x ↦ ρ_γ(x) / ‖x - a‖` is integrable and bounded by
`8 * α * spinKineticEnergy γ + (1 / (4 * α)) * γ.nuclearENorm.toReal`. -/
theorem integrable_and_integral_spinOneBodyDensity_div_norm_sub {q : ℕ}
    (a : EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 < α)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ spinOneBodyDensity γ x / ‖x - a‖) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), spinOneBodyDensity γ x / ‖x - a‖ ≤
        8 * α * spinKineticEnergy γ + (1 / (4 * α)) * γ.nuclearENorm.toReal := by
  obtain ⟨hγ_pos, _, hγ_tr, hγ_kin⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, hξ_zero, hξ_orth, hlam_sum, hlam_tsum, _, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  obtain ⟨u, hu_val, hu_sum, hkin_eq⟩ :=
    exists_w12_spin_spectral_decomposition hγ_pos hγ_tr hγ_kin hlam_nn hξ_norm hξ_zero
      hξ_orth hquad
  have hrho_int := integrable_spinOneBodyDensity hγ_pos hγ_tr
  let F : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦
    ∑ σ : Fin q, lam n * (‖w12ToL2 (u n σ) x‖ ^ 2 / ‖x - a‖)
  obtain ⟨hF_int, hF_nn, hF_aem, hF_ae⟩ :=
    ae_ofReal_spinOneBodyDensity_div_norm_eq_tsum a hα hγ_pos hγ_tr hlam_nn hξ_norm hξ_orth
      hlam_sum hlam_tsum hquad hu_val
  let B : ℕ → ℝ := fun n ↦
    4 * α * (lam n * ∑ σ : Fin q, dirichletEnergy (u n σ)) + (1 / (4 * α)) * lam n
  have hB_sum : Summable B :=
    (hu_sum.mul_left (4 * α)).add (hlam_sum.mul_left (1 / (4 * α)))
  have hB_tsum : ∑' n : ℕ, B n =
      8 * α * spinKineticEnergy γ + (1 / (4 * α)) * γ.nuclearENorm.toReal := by
    dsimp only [B]
    rw [Summable.tsum_add (hu_sum.mul_left (4 * α)) (hlam_sum.mul_left (1 / (4 * α))),
      tsum_mul_left, tsum_mul_left, hlam_tsum, hkin_eq]
    ring
  have hF_int_le (n : ℕ) : ∫ x : EuclideanSpace ℝ (Fin 3), F n x ≤ B n := by
    dsimp only [F]
    rw [integral_finsetSum Finset.univ fun σ _ ↦
      ((integrable_and_integral_div_norm_w12Complex_le a hα (u n σ)).1).const_mul (lam n)]
    have hterm_le (σ : Fin q) :
        ∫ x : EuclideanSpace ℝ (Fin 3), lam n * (‖w12ToL2 (u n σ) x‖ ^ 2 / ‖x - a‖) ≤
          lam n * (4 * α * dirichletEnergy (u n σ) +
            (1 / (4 * α)) * ‖w12ToL2 (u n σ)‖ ^ 2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integrable_and_integral_div_norm_w12Complex_le a hα (u n σ)).2 (hlam_nn n)
    refine (Finset.sum_le_sum fun σ _ ↦ hterm_le σ).trans_eq ?_
    have hnorm_sum : ∑ σ : Fin q, ‖w12ToL2 (u n σ)‖ ^ 2 = ∑ σ : Fin q, ‖spinSliceCLM σ (ξ n)‖ ^ 2 :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [hu_val n σ]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sum,
      ← norm_sq_eq_sum_spinSliceCLM]
    have hlam_norm : lam n * ‖ξ n‖ ^ 2 = lam n := by
      by_cases hl : lam n = 0
      · simp [hl]
      · rw [hξ_norm n hl, one_pow, mul_one]
    dsimp only [B]
    rw [mul_left_comm (lam n) (4 * α), mul_left_comm (lam n) (1 / (4 * α)), hlam_norm]
  have hF_int_nn (n : ℕ) : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 3), F n x := integral_nonneg (hF_nn n)
  have hF_int_sum : Summable (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 3), F n x) :=
    Summable.of_nonneg_of_le hF_int_nn hF_int_le hB_sum
  have hlint_eq : (∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (spinOneBodyDensity γ x / ‖x - a‖)) =
      ENNReal.ofReal (∑' n : ℕ, ∫ x : EuclideanSpace ℝ (Fin 3), F n x) := by
    rw [lintegral_congr_ae hF_ae, lintegral_tsum hF_aem]
    have hterm (n : ℕ) :
        ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (F n x) =
          ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), F n x) :=
      (ofReal_integral_eq_lintegral_ofReal (hF_int n) (.of_forall (hF_nn n))).symm
    rw [tsum_congr hterm, ENNReal.ofReal_tsum_of_nonneg hF_int_nn hF_int_sum]
  have hmeas_div :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        spinOneBodyDensity γ x / ‖x - a‖) volume :=
    (hrho_int.aestronglyMeasurable.aemeasurable.div
      ((continuous_id.sub continuous_const).norm).measurable.aemeasurable).aestronglyMeasurable
  have hfin_int :
      HasFiniteIntegral (fun x : EuclideanSpace ℝ (Fin 3) ↦
        spinOneBodyDensity γ x / ‖x - a‖) volume := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦
      div_nonneg (spinOneBodyDensity_nonneg γ x) (norm_nonneg _)), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas_div, hfin_int⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x ↦ div_nonneg (spinOneBodyDensity_nonneg γ x) (norm_nonneg _))
      hmeas_div,
    hlint_eq, ENNReal.toReal_ofReal (tsum_nonneg hF_int_nn)]
  exact (hF_int_sum.tsum_le_tsum hF_int_le hB_sum).trans_eq hB_tsum

/-- Nuclear Coulomb attraction bound for admissible 1-pdms:
`spinNuclearAttraction Z γ ≤ Z * (8 * α * spinKineticEnergy γ + (1 / (4 * α)) * tr(γ))`. -/
theorem spinNuclearAttraction_le_of_pos {q : ℕ} {Z α : ℝ} (hZ : 0 ≤ Z) (hα : 0 < α)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    spinNuclearAttraction Z γ ≤
      Z * (8 * α * spinKineticEnergy γ + (1 / (4 * α)) * γ.nuclearENorm.toReal) := by
  rw [spinNuclearAttraction_def]
  have h0 := (integrable_and_integral_spinOneBodyDensity_div_norm_sub
    (0 : EuclideanSpace ℝ (Fin 3)) hα hγ).2
  simp only [sub_zero] at h0
  exact mul_le_mul_of_nonneg_left h0 hZ

/-- Half-kinetic nuclear attraction bound: for `Z ≥ 0` and `γ ∈ 𝔔`,
`spinNuclearAttraction Z γ ≤ (1 / 2) * spinKineticEnergy γ + 4 * Z ^ 2 * γ.nuclearENorm.toReal`. -/
theorem spinNuclearAttraction_le_half_kinetic {q : ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    spinNuclearAttraction Z γ ≤
      (1 / 2 : ℝ) * spinKineticEnergy γ + 4 * Z ^ 2 * γ.nuclearENorm.toReal := by
  rcases eq_or_lt_of_le hZ with rfl | hZ_pos
  · simp only [spinNuclearAttraction_zero_charge, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, add_zero]
    exact mul_nonneg (by norm_num) (spinKineticEnergy_nonneg γ)
  · have hα : 0 < (1 / (16 * Z) : ℝ) := by positivity
    refine (spinNuclearAttraction_le_of_pos hZ hα hγ).trans_eq ?_
    field_simp [hZ_pos.ne']
    ring

/-- For every `γ ∈ 𝔔`, the direct Coulomb integrand `(x, y) ↦ ρ_γ(x) ρ_γ(y) / ‖x - y‖` is
integrable on `ℝ³ × ℝ³`, and its inner spatial integral is integrable on `ℝ³`. -/
theorem integrable_directCoulomb_of_isAdmissibleDensityMatrix {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (spinOneBodyDensity γ p.1 * spinOneBodyDensity γ p.2) / ‖p.1 - p.2‖)
      (volume.prod volume) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∫ y : EuclideanSpace ℝ (Fin 3),
          (spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖) volume := by
  obtain ⟨hγ_pos, _, hγ_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  have hrho_int := integrable_spinOneBodyDensity hγ_pos hγ_tr
  have hprod_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (spinOneBodyDensity γ p.1 * spinOneBodyDensity γ p.2) / ‖p.1 - p.2‖)
      (volume.prod volume) :=
    (((hrho_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).aemeasurable.mul
      (hrho_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aemeasurable).div
      ((continuous_fst.sub continuous_snd).norm).measurable.aemeasurable).aestronglyMeasurable
  let M : ℝ := 8 * (1 : ℝ) * spinKineticEnergy γ + (1 / (4 * (1 : ℝ))) * γ.nuclearENorm.toReal
  have hslice_int (x : EuclideanSpace ℝ (Fin 3)) :
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖) volume := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦
          spinOneBodyDensity γ x * (spinOneBodyDensity γ y / ‖y - x‖) := by
      ext y; rw [norm_sub_rev, mul_div_assoc]
    rw [heq]
    exact (integrable_and_integral_spinOneBodyDensity_div_norm_sub x zero_lt_one hγ).1.const_mul _
  have houter_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ∫ y : EuclideanSpace ℝ (Fin 3),
        ‖(spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖‖) volume := by
    have hae : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∫ y : EuclideanSpace ℝ (Fin 3),
          ‖(spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖‖) volume := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ∫ y : EuclideanSpace ℝ (Fin 3),
              ‖(spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖‖) =
          fun x : EuclideanSpace ℝ (Fin 3) ↦
            spinOneBodyDensity γ x *
              ∫ y : EuclideanSpace ℝ (Fin 3), spinOneBodyDensity γ y / ‖y - x‖ := by
        ext x
        have hpt (y : EuclideanSpace ℝ (Fin 3)) :
            ‖(spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖‖ =
              spinOneBodyDensity γ x * (spinOneBodyDensity γ y / ‖y - x‖) := by
          rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (spinOneBodyDensity_nonneg γ x)
            (spinOneBodyDensity_nonneg γ y)) (norm_nonneg _)), norm_sub_rev, mul_div_assoc]
        simp_rw [hpt, integral_const_mul]
      rw [heq]
      have hmeas_inner : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ∫ y : EuclideanSpace ℝ (Fin 3), spinOneBodyDensity γ y / ‖y - x‖) volume := by
        have hker : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              spinOneBodyDensity γ p.2 / ‖p.2 - p.1‖) (volume.prod volume) :=
          ((hrho_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).aemeasurable.div
            ((continuous_snd.sub
              continuous_fst).norm).measurable.aemeasurable).aestronglyMeasurable
        exact hker.integral_prod_right'
      exact (hrho_int.aestronglyMeasurable.aemeasurable.mul
        hmeas_inner.aemeasurable).aestronglyMeasurable
    refine (hrho_int.const_mul M).mono' hae (.of_forall fun x ↦ ?_)
    have hpt (y : EuclideanSpace ℝ (Fin 3)) :
        ‖(spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖‖ =
          spinOneBodyDensity γ x * (spinOneBodyDensity γ y / ‖y - x‖) := by
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (spinOneBodyDensity_nonneg γ x)
        (spinOneBodyDensity_nonneg γ y)) (norm_nonneg _)), norm_sub_rev, mul_div_assoc]
    simp_rw [hpt, integral_const_mul]
    have hnn_int : 0 ≤ spinOneBodyDensity γ x *
        ∫ y : EuclideanSpace ℝ (Fin 3), spinOneBodyDensity γ y / ‖y - x‖ :=
      mul_nonneg (spinOneBodyDensity_nonneg γ x)
        (integral_nonneg fun y ↦ div_nonneg (spinOneBodyDensity_nonneg γ y) (norm_nonneg _))
    rw [Real.norm_of_nonneg hnn_int, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (integrable_and_integral_spinOneBodyDensity_div_norm_sub x zero_lt_one hγ).2
      (spinOneBodyDensity_nonneg γ x)
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (spinOneBodyDensity γ p.1 * spinOneBodyDensity γ p.2) / ‖p.1 - p.2‖)
      (volume.prod volume) :=
    (integrable_prod_iff hprod_meas).mpr ⟨.of_forall hslice_int, houter_int⟩
  exact ⟨hprod_int, hprod_int.integral_prod_left⟩

/-- Hardy bound on the direct Coulomb energy `D[ρ_γ]` for every `γ ∈ 𝔔` and `α > 0`. -/
theorem directCoulombEnergy_le_of_isAdmissibleDensityMatrix {q : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    directCoulombEnergy (spinOneBodyDensity γ) ≤
      (1 / 2 : ℝ) * γ.nuclearENorm.toReal *
        (8 * α * spinKineticEnergy γ + (1 / (4 * α)) * γ.nuclearENorm.toReal) := by
  obtain ⟨hγ_pos, _, hγ_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  have hrho_int := integrable_spinOneBodyDensity hγ_pos hγ_tr
  have houter_int := (integrable_directCoulomb_of_isAdmissibleDensityMatrix hγ).2
  let M : ℝ := 8 * α * spinKineticEnergy γ + (1 / (4 * α)) * γ.nuclearENorm.toReal
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      (∫ y : EuclideanSpace ℝ (Fin 3),
        (spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖) ≤
        M * spinOneBodyDensity γ x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦
          spinOneBodyDensity γ x * (spinOneBodyDensity γ y / ‖y - x‖) := by
      ext y; rw [norm_sub_rev, mul_div_assoc]
    rw [heq, integral_const_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (integrable_and_integral_spinOneBodyDensity_div_norm_sub x hα hγ).2
      (spinOneBodyDensity_nonneg γ x)
  have hmono := integral_mono houter_int (hrho_int.const_mul M) hpt
  rw [integral_const_mul, integral_spinOneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr] at hmono
  rw [directCoulombEnergy_def]
  calc (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3), ∫ y : EuclideanSpace ℝ (Fin 3),
        (spinOneBodyDensity γ x * spinOneBodyDensity γ y) / ‖x - y‖
      ≤ (1 / 2 : ℝ) * (M * γ.nuclearENorm.toReal) := mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (1 / 2 : ℝ) * γ.nuclearENorm.toReal * M := by ring

end NuclearAndDirect

/-! ### 3. Exchange Energy Hardy Bounds and Spectral Comparison -/

section ExchangeBounds

private lemma gradRe_complex_smul (z : ℂ)
    (w : TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤) :
    TauCeti.W12Complex.gradRe (z • w) =
      z.re • TauCeti.W12Complex.gradRe w - z.im • TauCeti.W12Complex.gradIm w := by
  simp only [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    TauCeti.W12Complex.re_smul, map_sub, map_smul]

private lemma gradIm_complex_smul (z : ℂ)
    (w : TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤) :
    TauCeti.W12Complex.gradIm (z • w) =
      z.im • TauCeti.W12Complex.gradRe w + z.re • TauCeti.W12Complex.gradIm w := by
  simp only [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    TauCeti.W12Complex.im_smul, map_add, map_smul]

private lemma coeFn_finsetSum_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) :
    (⇑(∑ n ∈ s, f n) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ n ∈ s, f n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ n ∈ s, f n), ih] with x h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, Pi.add_apply, h2]

private lemma grad_finsetSum_w12Complex_sq {N : ℕ}
    (u : ℕ → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤)
    (c : ℕ → ℂ) :
    let v : TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ :=
      ∑ n ∈ Finset.range N, c n • u n
    dirichletEnergy v =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ((star (c m) * c n).re *
          (⟪TauCeti.W12Complex.gradRe (u m), TauCeti.W12Complex.gradRe (u n)⟫_ℝ +
           ⟪TauCeti.W12Complex.gradIm (u m), TauCeti.W12Complex.gradIm (u n)⟫_ℝ) +
         (star (c m) * c n).im *
          (⟪TauCeti.W12Complex.gradIm (u m), TauCeti.W12Complex.gradRe (u n)⟫_ℝ -
           ⟪TauCeti.W12Complex.gradRe (u m), TauCeti.W12Complex.gradIm (u n)⟫_ℝ)) := by
  intro v
  let g (n : ℕ) := TauCeti.W12Complex.gradRe (u n)
  let h (n : ℕ) := TauCeti.W12Complex.gradIm (u n)
  have hre_v : TauCeti.W12Complex.gradRe v =
      ∑ n ∈ Finset.range N, ((c n).re • g n - (c n).im • h n) := by
    dsimp only [v, g, h]
    rw [← TauCeti.W12Complex.gradReL_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.W12Complex.gradReL_apply, gradRe_complex_smul]
  have him_v : TauCeti.W12Complex.gradIm v =
      ∑ n ∈ Finset.range N, ((c n).im • g n + (c n).re • h n) := by
    dsimp only [v, g, h]
    rw [← TauCeti.W12Complex.gradImL_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.W12Complex.gradImL_apply, gradIm_complex_smul]
  rw [dirichletEnergy_def, hre_v, him_v,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
  simp_rw [inner_sum, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hre_prod : (star (c m) * c n).re = (c m).re * (c n).re + (c m).im * (c n).im := by
    simp [Complex.mul_re]
  have him_prod : (star (c m) * c n).im = (c m).re * (c n).im - (c m).im * (c n).re := by
    simp [Complex.mul_im]; ring
  rw [hre_prod, him_prod]
  dsimp only [g, h]
  simp only [starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_finsetSum_l2 {N : ℕ}
    (ψ : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (c : ℕ → ℂ) :
    ‖∑ n ∈ Finset.range N, c n • ψ n‖ ^ 2 =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ((star (c m) * c n).re * (⟪ψ m, ψ n⟫_ℂ).re -
         (star (c m) * c n).im * (⟪ψ m, ψ n⟫_ℂ).im) := by
  have hre : ‖∑ n ∈ Finset.range N, c n • ψ n‖ ^ 2 =
      RCLike.re ⟪∑ n ∈ Finset.range N, c n • ψ n, ∑ n ∈ Finset.range N, c n • ψ n⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hre, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  rw [RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : starRingEnd ℂ (c m) * (c n * ⟪ψ m, ψ n⟫_ℂ) =
      (star (c m) * c n) * ⟪ψ m, ψ n⟫_ℂ := by
    rw [Complex.star_def]; ring
  rw [hmul, Complex.mul_re]

private lemma integrable_conj_mul_lp {q : ℕ}
    (f g : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    Integrable (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ star (f y) * g y)
      (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  simpa only [RCLike.inner_apply', Complex.star_def] using L2.integrable_inner (𝕜 := ℂ) f g

private lemma integral_conj_mul_lp {q : ℕ}
    (f g : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    ∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, star (f y) * g y
      ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_comm])

private lemma integral_re_mul_conj_symm {q : ℕ}
    {f g : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} (hfg : ⟪f, g⟫_ℂ = 0) :
    ∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, (f y * star (g y)).re
      ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q = 0 := by
  have heq : (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ (f y * star (g y)).re) =
      fun y ↦ RCLike.re (star (g y) * f y) := by
    ext y; rw [mul_comm, RCLike.re_to_complex]
  rw [heq, integral_re (integrable_conj_mul_lp g f), integral_conj_mul_lp g f,
    ← inner_conj_symm (𝕜 := ℂ) g f, hfg, map_zero, RCLike.zero_re]

private lemma integral_im_mul_conj_symm {q : ℕ}
    {f g : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} (hfg : ⟪f, g⟫_ℂ = 0) :
    ∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, (f y * star (g y)).im
      ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q = 0 := by
  have heq : (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ (f y * star (g y)).im) =
      fun y ↦ RCLike.im (star (g y) * f y) := by
    ext y; rw [mul_comm, RCLike.im_to_complex]
  rw [heq, integral_im (integrable_conj_mul_lp g f), integral_conj_mul_lp g f,
    ← inner_conj_symm (𝕜 := ℂ) g f, hfg, map_zero, RCLike.zero_im]

private def finiteRankSlice {q : ℕ} (N : ℕ) (lam : ℕ → ℝ)
    (ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q))
    (u : ℕ → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤)
    (σ : Fin q) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
    TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ :=
  ∑ n ∈ Finset.range N, ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) • u n σ

private lemma integral_dirichlet_finsetSum {q : ℕ} (N : ℕ) (σ : Fin q)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n) (hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (u : ℕ → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤)
    (hu_val : ∀ n σ, w12ToL2 (u n σ) = spinSliceCLM σ (ξ n)) :
    Integrable (fun y ↦ dirichletEnergy (finiteRankSlice N lam ξ u σ y))
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) ∧
      Integrable (fun y ↦ ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2)
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) ∧
      (∫ y, dirichletEnergy (finiteRankSlice N lam ξ u σ y)
          ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
        ∑ n ∈ Finset.range N, lam n * dirichletEnergy (u n σ) ∧
      (∫ y, ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2
          ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
        ∑ n ∈ Finset.range N, lam n * ‖spinSliceCLM σ (ξ n)‖ ^ 2 := by
  let w : SpinSpace (EuclideanSpace ℝ (Fin 3)) q →
      TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ :=
    finiteRankSlice N lam ξ u σ
  change Integrable (fun y ↦ dirichletEnergy (w y))
      (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) ∧
    Integrable (fun y ↦ ‖w12ToL2 (w y)‖ ^ 2)
      (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) ∧
    (∫ y, dirichletEnergy (w y) ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
      ∑ n ∈ Finset.range N, lam n * dirichletEnergy (u n σ) ∧
    (∫ y, ‖w12ToL2 (w y)‖ ^ 2 ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
      ∑ n ∈ Finset.range N, lam n * ‖spinSliceCLM σ (ξ n)‖ ^ 2
  let c (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) (n : ℕ) : ℂ :=
    (Real.sqrt (lam n) : ℂ) * star (ξ n y)
  have hc_prod (m n : ℕ) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      star (c y m) * c y n =
        ((Real.sqrt (lam m) * Real.sqrt (lam n) : ℝ) : ℂ) * (ξ m y * star (ξ n y)) := by
    simp only [c, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    push_cast; ring
  have hc_re (m n : ℕ) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      (star (c y m) * c y n).re =
        Real.sqrt (lam m) * Real.sqrt (lam n) * (ξ m y * star (ξ n y)).re := by
    rw [hc_prod, Complex.re_ofReal_mul]
  have hc_im (m n : ℕ) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      (star (c y m) * c y n).im =
        Real.sqrt (lam m) * Real.sqrt (lam n) * (ξ m y * star (ξ n y)).im := by
    rw [hc_prod, Complex.im_ofReal_mul]
  have hprod_int (m n : ℕ) :
      Integrable (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ ξ m y * star (ξ n y))
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    simpa only [mul_comm] using integrable_conj_mul_lp (ξ n) (ξ m)
  have hre_int (m n : ℕ) :
      Integrable (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ (star (c y m) * c y n).re)
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    simp_rw [hc_re]
    exact (Complex.reCLM.integrable_comp (hprod_int m n)).const_mul _
  have him_int (m n : ℕ) :
      Integrable (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ (star (c y m) * c y n).im)
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    simp_rw [hc_im]
    exact (Complex.imCLM.integrable_comp (hprod_int m n)).const_mul _
  have hre_val (m n : ℕ) :
      (∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, (star (c y m) * c y n).re
        ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
        if m = n then lam n else 0 := by
    simp_rw [hc_re]
    rw [integral_const_mul]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, Real.mul_self_sqrt (hlam_nn m)]
      have heq : (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
            (ξ m y * star (ξ m y)).re) = fun y ↦ ‖ξ m y‖ ^ 2 := by
        ext y; simp [Complex.mul_conj', ← Complex.ofReal_pow]
      rw [heq]
      have hnorm_eq : ∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, ‖ξ m y‖ ^ 2
          ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q = ‖ξ m‖ ^ 2 := by
        have hre : ‖ξ m‖ ^ 2 = RCLike.re ⟪ξ m, ξ m⟫_ℂ :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        exact integral_congr_ae (.of_forall fun y ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ξ m y)).symm)
      rw [hnorm_eq]
      by_cases hl : lam m = 0
      · simp [hl]
      · rw [hξ_norm m hl, one_pow, mul_one]
    · simp only [hmn, ↓reduceIte, integral_re_mul_conj_symm (hξ_orth m n hmn), mul_zero]
  have him_val (m n : ℕ) :
      (∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, (star (c y m) * c y n).im
        ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) = 0 := by
    simp_rw [hc_im]
    rw [integral_const_mul]
    by_cases hmn : m = n
    · subst hmn
      have heq : (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
            (ξ m y * star (ξ m y)).im) = fun _ ↦ 0 := by
        ext y; simp [Complex.mul_conj', ← Complex.ofReal_pow]
      rw [heq]; simp
    · rw [integral_im_mul_conj_symm (hξ_orth m n hmn), mul_zero]
  have hw_eq (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      dirichletEnergy (w y) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ((star (c y m) * c y n).re *
            (⟪TauCeti.W12Complex.gradRe (u m σ), TauCeti.W12Complex.gradRe (u n σ)⟫_ℝ +
             ⟪TauCeti.W12Complex.gradIm (u m σ), TauCeti.W12Complex.gradIm (u n σ)⟫_ℝ) +
           (star (c y m) * c y n).im *
            (⟪TauCeti.W12Complex.gradIm (u m σ), TauCeti.W12Complex.gradRe (u n σ)⟫_ℝ -
             ⟪TauCeti.W12Complex.gradRe (u m σ), TauCeti.W12Complex.gradIm (u n σ)⟫_ℝ)) :=
    grad_finsetSum_w12Complex_sq (fun n ↦ u n σ) (c y)
  have hw_int : Integrable (fun y ↦ dirichletEnergy (w y))
      (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    simp_rw [hw_eq]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
      ((hre_int m n).mul_const _).add ((him_int m n).mul_const _)
  have hl2_eq (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      ‖w12ToL2 (w y)‖ ^ 2 =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ((star (c y m) * c y n).re * (⟪spinSliceCLM σ (ξ m), spinSliceCLM σ (ξ n)⟫_ℂ).re -
           (star (c y m) * c y n).im * (⟪spinSliceCLM σ (ξ m), spinSliceCLM σ (ξ n)⟫_ℂ).im) := by
    have hm : w12ToL2 (w y) = ∑ n ∈ Finset.range N, c y n • spinSliceCLM σ (ξ n) := by
      dsimp only [w, finiteRankSlice]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, hu_val n σ]
    rw [hm]
    exact norm_sq_finsetSum_l2 (fun n ↦ spinSliceCLM σ (ξ n)) (c y)
  have hl2_int : Integrable (fun y ↦ ‖w12ToL2 (w y)‖ ^ 2)
      (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    simp_rw [hl2_eq]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
      ((hre_int m n).mul_const _).sub ((him_int m n).mul_const _)
  refine ⟨hw_int, hl2_int, ?_, ?_⟩
  · let F₁ (m n : ℕ) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) : ℝ :=
      (star (c y m) * c y n).re *
        (⟪TauCeti.W12Complex.gradRe (u m σ), TauCeti.W12Complex.gradRe (u n σ)⟫_ℝ +
         ⟪TauCeti.W12Complex.gradIm (u m σ), TauCeti.W12Complex.gradIm (u n σ)⟫_ℝ) +
      (star (c y m) * c y n).im *
        (⟪TauCeti.W12Complex.gradIm (u m σ), TauCeti.W12Complex.gradRe (u n σ)⟫_ℝ -
         ⟪TauCeti.W12Complex.gradRe (u m σ), TauCeti.W12Complex.gradIm (u n σ)⟫_ℝ)
    have hF₁_int (m n : ℕ) : Integrable (F₁ m n) (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) :=
      ((hre_int m n).mul_const _).add ((him_int m n).mul_const _)
    simp_rw [hw_eq]
    change ∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F₁ m n y
      ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q = _
    rw [integral_finsetSum (Finset.range N)
      (fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hF₁_int m n)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum (Finset.range N) (fun n _ ↦ hF₁_int m n)]
    have hdiag : ∀ n ∈ Finset.range N,
        (∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, F₁ m n y
          ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
          if n = m then lam m * dirichletEnergy (u m σ) else 0 := fun n _ ↦ by
      dsimp only [F₁]
      rw [integral_add ((hre_int m n).mul_const _) ((him_int m n).mul_const _),
        integral_mul_const, integral_mul_const, hre_val m n, him_val m n, zero_mul, add_zero]
      by_cases hmn : n = m
      · subst hmn
        simp only [↓reduceIte, real_inner_self_eq_norm_sq, dirichletEnergy_def]
      · simp [hmn, Ne.symm hmn]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp [hm]
  · let F₂ (m n : ℕ) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) : ℝ :=
      (star (c y m) * c y n).re * (⟪spinSliceCLM σ (ξ m), spinSliceCLM σ (ξ n)⟫_ℂ).re -
      (star (c y m) * c y n).im * (⟪spinSliceCLM σ (ξ m), spinSliceCLM σ (ξ n)⟫_ℂ).im
    have hF₂_int (m n : ℕ) : Integrable (F₂ m n) (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) :=
      ((hre_int m n).mul_const _).sub ((him_int m n).mul_const _)
    simp_rw [hl2_eq]
    change ∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F₂ m n y
      ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q = _
    rw [integral_finsetSum (Finset.range N)
      (fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hF₂_int m n)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum (Finset.range N) (fun n _ ↦ hF₂_int m n)]
    have hdiag : ∀ n ∈ Finset.range N,
        (∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q, F₂ m n y
          ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
          if n = m then lam m * ‖spinSliceCLM σ (ξ m)‖ ^ 2 else 0 := fun n _ ↦ by
      dsimp only [F₂]
      rw [integral_sub ((hre_int m n).mul_const _) ((him_int m n).mul_const _),
        integral_mul_const, integral_mul_const, hre_val m n, him_val m n, zero_mul, sub_zero]
      by_cases hmn : n = m
      · subst hmn
        simp only [↓reduceIte, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
      · simp [hmn, Ne.symm hmn]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp [hm]

private lemma ae_ne_prod_spinMeasure {q : ℕ} :
    ∀ᵐ p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q × SpinSpace (EuclideanSpace ℝ (Fin 3)) q
      ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q),
      p.1.1 ≠ p.2.1 := by
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let S : Set (SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q) := {p | p.1.1 = p.2.1}
  have hS_meas : MeasurableSet S :=
    isClosed_eq (continuous_fst.fst) (continuous_snd.fst) |>.measurableSet
  simp only [ae_iff, not_not]
  change (μq.prod μq) S = 0
  rw [Measure.prod_apply_symm hS_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr
    (.of_forall fun y ↦ ?_)
  have hpre : (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦ (x, y)) ⁻¹' S =
      ({y.1} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (Set.univ : Set (Fin q)) := by
    ext ⟨x, σ⟩; simp [S]
  dsimp only [μq]
  rw [hpre, spinMeasure_def, Measure.prod_prod, measure_singleton, zero_mul]; rfl

private lemma ae_ne_volume_single (y0 : EuclideanSpace ℝ (Fin 3)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ y0 := by
  simp only [ae_iff, not_not]
  exact measure_singleton y0

private lemma integral_hardy_rhs_finsetSum {q : ℕ} (β : ℝ) (N : ℕ)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n) (hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (u : ℕ → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤)
    (hu_val : ∀ n σ, w12ToL2 (u n σ) = spinSliceCLM σ (ξ n)) :
    Integrable (fun y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      ∑ σ : Fin q, (4 * β * dirichletEnergy (finiteRankSlice N lam ξ u σ y) +
        (1 / (4 * β)) * ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2))
      (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) ∧
    (∫ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
      ∑ σ : Fin q, (4 * β * dirichletEnergy (finiteRankSlice N lam ξ u σ y) +
        (1 / (4 * β)) * ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2)
      ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q) =
      4 * β * (∑ n ∈ Finset.range N, lam n * ∑ σ : Fin q, dirichletEnergy (u n σ)) +
        (1 / (4 * β)) * ∑ n ∈ Finset.range N, lam n := by
  have hprop (σ : Fin q) := integral_dirichlet_finsetSum N σ hlam_nn hξ_norm hξ_orth u hu_val
  refine ⟨integrable_finsetSum _ fun σ _ ↦
    ((hprop σ).1.const_mul _).add ((hprop σ).2.1.const_mul _), ?_⟩
  rw [integral_finsetSum (Finset.univ : Finset (Fin q))
    (f := fun σ y ↦ 4 * β * dirichletEnergy (finiteRankSlice N lam ξ u σ y) +
      (1 / (4 * β)) * ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2)
    fun σ _ ↦ ((hprop σ).1.const_mul _).add ((hprop σ).2.1.const_mul _)]
  have hterm (σ : Fin q) :
      ∫ y, (4 * β * dirichletEnergy (finiteRankSlice N lam ξ u σ y) +
          (1 / (4 * β)) * ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2)
        ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q =
        4 * β * (∑ n ∈ Finset.range N, lam n * dirichletEnergy (u n σ)) +
          (1 / (4 * β)) * ∑ n ∈ Finset.range N, lam n * ‖spinSliceCLM σ (ξ n)‖ ^ 2 := by
    rw [integral_add ((hprop σ).1.const_mul _) ((hprop σ).2.1.const_mul _),
      integral_const_mul, integral_const_mul, (hprop σ).2.2.1, (hprop σ).2.2.2]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
  · congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.mul_sum, ← norm_sq_eq_sum_spinSliceCLM]
    by_cases hl : lam n = 0
    · simp [hl]
    · rw [hξ_norm n hl, one_pow, mul_one]

private lemma exchangeEnergyENorm_finite_rank_bound {q : ℕ} {β : ℝ} (hβ : 0 < β)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    {ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n) (hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hlam_sum : Summable lam) (hlam_tsum : ∑' n : ℕ, lam n = γ.nuclearENorm.toReal)
    {u : ℕ → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hu_val : ∀ n σ, w12ToL2 (u n σ) = spinSliceCLM σ (ξ n))
    (hu_sum : Summable fun n ↦ lam n * ∑ σ : Fin q, dirichletEnergy (u n σ))
    (hkin_eq : spinKineticEnergy γ =
      (1 / 2 : ℝ) * ∑' n : ℕ, lam n * ∑ σ : Fin q, dirichletEnergy (u n σ))
    (N : ℕ)
    (hk_meas : AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      ENNReal.ofReal (‖∑ n ∈ Finset.range N,
          (Real.sqrt (lam n) : ℂ) * ξ n p.1 * star (ξ n p.2)‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖)
      ((spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q))) :
    (∫⁻ p, ENNReal.ofReal (‖∑ n ∈ Finset.range N,
        (Real.sqrt (lam n) : ℂ) * ξ n p.1 * star (ξ n p.2)‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖
      ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
        (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) ≤
      ENNReal.ofReal (8 * β * spinKineticEnergy γ + (1 / (4 * β)) * γ.nuclearENorm.toReal) := by
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let k (p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q) : ℂ :=
    ∑ n ∈ Finset.range N, (Real.sqrt (lam n) : ℂ) * ξ n p.1 * star (ξ n p.2)
  let w := finiteRankSlice N lam ξ u
  have hslice_eq (σ : Fin q) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ k ((x, σ), y)) =ᵐ[volume] w12ToL2 (w σ y) := by
    have hmap : w12ToL2 (w σ y) = ∑ n ∈ Finset.range N,
        ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) • spinSliceCLM σ (ξ n) := by
      dsimp only [w, finiteRankSlice]; rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hu_val n σ]
    have hsum_ae := coeFn_finsetSum_lp (Finset.range N)
      (fun n ↦ ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) • spinSliceCLM σ (ξ n))
    filter_upwards [hsum_ae,
      ae_all_iff.mpr fun n ↦
        Lp.coeFn_smul ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) (spinSliceCLM σ (ξ n)),
      ae_all_iff.mpr fun n ↦ coeFn_spinSliceCLM σ (ξ n)] with x hx1 hx2 hx3
    rw [hmap, hx1]; dsimp only [k]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hx2 n, Pi.smul_apply, smul_eq_mul, hx3 n]; ring
  have hinner_le (σ : Fin q) (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      (∫⁻ x : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (‖k ((x, σ), y)‖ ^ 2) / ENNReal.ofReal ‖x - y.1‖) ≤
        ENNReal.ofReal (4 * β * dirichletEnergy (w σ y) +
          (1 / (4 * β)) * ‖w12ToL2 (w σ y)‖ ^ 2) := by
    have hae : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal (‖k ((x, σ), y)‖ ^ 2) / ENNReal.ofReal ‖x - y.1‖)
        =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal (‖w12ToL2 (w σ y) x‖ ^ 2 / ‖x - y.1‖) := by
      filter_upwards [hslice_eq σ y, ae_ne_volume_single y.1] with x hkx hne
      rw [hkx, ENNReal.ofReal_div_of_pos (norm_sub_pos_iff.mpr hne)]
    have hhardy := integrable_and_integral_div_norm_w12Complex_le y.1 hβ (w σ y)
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hhardy.1
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hhardy.2
  have houter_le (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      (∑ σ : Fin q, ∫⁻ x : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (‖k ((x, σ), y)‖ ^ 2) / ENNReal.ofReal ‖x - y.1‖) ≤
        ENNReal.ofReal (∑ σ : Fin q,
          (4 * β * dirichletEnergy (w σ y) + (1 / (4 * β)) * ‖w12ToL2 (w σ y)‖ ^ 2)) := by
    refine (Finset.sum_le_sum fun σ _ ↦ hinner_le σ y).trans_eq ?_
    exact (ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ add_nonneg
      (mul_nonneg (by positivity) (dirichletEnergy_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))).symm
  obtain ⟨hG_int, hG_val⟩ := integral_hardy_rhs_finsetSum β N hlam_nn hξ_norm hξ_orth u hu_val
  have hG_nn : ∀ y, 0 ≤ ∑ σ : Fin q, (4 * β * dirichletEnergy (finiteRankSlice N lam ξ u σ y) +
      (1 / (4 * β)) * ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2) := fun y ↦
    Finset.sum_nonneg fun σ _ ↦ add_nonneg
      (mul_nonneg (by positivity) (dirichletEnergy_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hG_le : (∫ y, ∑ σ : Fin q, (4 * β * dirichletEnergy (finiteRankSlice N lam ξ u σ y) +
        (1 / (4 * β)) * ‖w12ToL2 (finiteRankSlice N lam ξ u σ y)‖ ^ 2) ∂μq) ≤
      8 * β * spinKineticEnergy γ + (1 / (4 * β)) * γ.nuclearENorm.toReal := by
    rw [show μq = spinMeasure (EuclideanSpace ℝ (Fin 3)) q from rfl, hG_val]
    have h1 : ∑ n ∈ Finset.range N, lam n * ∑ σ : Fin q, dirichletEnergy (u n σ) ≤
        2 * spinKineticEnergy γ := by
      rw [hkin_eq, show (2 : ℝ) * ((1 / 2 : ℝ) * ∑' n : ℕ, lam n *
          ∑ σ : Fin q, dirichletEnergy (u n σ)) =
          ∑' n : ℕ, lam n * ∑ σ : Fin q, dirichletEnergy (u n σ) by ring]
      exact Summable.sum_le_tsum (Finset.range N) (fun n _ ↦
        mul_nonneg (hlam_nn n) (Finset.sum_nonneg fun _ _ ↦ dirichletEnergy_nonneg _)) hu_sum
    have h2 : ∑ n ∈ Finset.range N, lam n ≤ γ.nuclearENorm.toReal := by
      rw [← hlam_tsum]
      exact Summable.sum_le_tsum (Finset.range N) (fun n _ ↦ hlam_nn n) hlam_sum
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * β),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * β))]
  rw [lintegral_prod_symm _ hk_meas]
  have hslice_meas (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      AEMeasurable (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖k (x, y)‖ ^ 2) / ENNReal.ofReal ‖x.1 - y.1‖) μq := by
    have hsum_eq (x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
        (∑ n ∈ Finset.range N, (Real.sqrt (lam n) : ℂ) * ξ n x * star (ξ n y)) =
          ∑ n ∈ Finset.range N, ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) * ξ n x :=
      Finset.sum_congr rfl fun n _ ↦ by ring
    have hk_y : (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖k (x, y)‖ ^ 2) / ENNReal.ofReal ‖x.1 - y.1‖) =
        fun x ↦ ENNReal.ofReal (‖∑ n ∈ Finset.range N,
          ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) * ξ n x‖ ^ 2) /
          ENNReal.ofReal ‖x.1 - y.1‖ := by
      ext x; simp_rw [k, hsum_eq]
    rw [hk_y]
    have hae_sum : AEMeasurable (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ∑ n ∈ Finset.range N, ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) * ξ n x) μq := by
      dsimp only [μq]
      have hfun : (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
          ∑ n ∈ Finset.range N, ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) * ξ n x) =
          ∑ n ∈ Finset.range N, fun x ↦ ((Real.sqrt (lam n) : ℂ) * star (ξ n y)) * ξ n x := by
        ext x; simp
      rw [hfun]
      exact Finset.aemeasurable_sum (Finset.range N) fun n _ ↦
        ((Lp.aestronglyMeasurable (ξ n)).aemeasurable).const_mul _
    exact (hae_sum.norm.pow_const 2).ennreal_ofReal.div
      (((continuous_fst.sub continuous_const).norm).measurable.ennreal_ofReal.aemeasurable)
  have hinner_eq (y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q) :
      (∫⁻ x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
        ENNReal.ofReal (‖k (x, y)‖ ^ 2) / ENNReal.ofReal ‖x.1 - y.1‖ ∂μq) =
        ∑ σ : Fin q, ∫⁻ x : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (‖k ((x, σ), y)‖ ^ 2) / ENNReal.ofReal ‖x - y.1‖ :=
    lintegral_spinMeasure _ (hslice_meas y)
  change ∫⁻ y : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
    (∫⁻ x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
      ENNReal.ofReal (‖k (x, y)‖ ^ 2) / ENNReal.ofReal ‖x.1 - y.1‖ ∂μq) ∂μq ≤ _
  simp_rw [hinner_eq]
  refine (lintegral_mono houter_le).trans ?_
  dsimp only [μq]
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int (.of_forall hG_nn)]
  exact ENNReal.ofReal_le_ofReal hG_le

/-- **Spectral Hardy bound on `X(√γ)`.** For any `β > 0` and any admissible 1-pdm `γ ∈ 𝔔`,
`exchangeEnergyENorm γ.posSqrt ≤`
`ENNReal.ofReal (4 * β * spinKineticEnergy γ + (1 / (8 * β)) * tr(γ))`. -/
theorem exchangeEnergyENorm_posSqrt_le {q : ℕ} {β : ℝ} (hβ : 0 < β)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergyENorm γ.posSqrt ≤
      ENNReal.ofReal (4 * β * spinKineticEnergy γ + (1 / (8 * β)) * γ.nuclearENorm.toReal) := by
  obtain ⟨hγ_pos, _, hγ_tr, hγ_kin⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, hξ_zero, hξ_orth, hlam_sum, hlam_tsum, _, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  obtain ⟨u, hu_val, hu_sum, hkin_eq⟩ :=
    exists_w12_spin_spectral_decomposition hγ_pos hγ_tr hγ_kin hlam_nn hξ_norm hξ_zero
      hξ_orth hquad
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let ν := μq.prod μq
  have hsqrt_hs : γ.posSqrt.IsHilbertSchmidt := isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr
  have hsqrt_sum := hasSum_posSqrt_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad
  have hK_hasSum := hasSum_hilbertSchmidtKernel_of_hasSum hsqrt_hs
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth hsqrt_sum
  let K_N (N : ℕ) : Lp ℂ 2 ν := ∑ n ∈ Finset.range N,
    hilbertSchmidtKernel ((Real.sqrt (lam n) : ℂ) • rankOne ℂ (ξ n) (ξ n))
  have hK_tendsto : Tendsto K_N atTop (𝓝 (hilbertSchmidtKernel γ.posSqrt)) :=
    hK_hasSum.tendsto_sum_nat
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hK_tendsto).exists_seq_tendsto_ae
  let k (N : ℕ) (p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q) : ℂ :=
    ∑ n ∈ Finset.range N, (Real.sqrt (lam n) : ℂ) * ξ n p.1 * star (ξ n p.2)
  have hK_ae (N : ℕ) :
      (K_N N : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[ν] k N := by
    have hterm (n : ℕ) :
        (hilbertSchmidtKernel ((Real.sqrt (lam n) : ℂ) • rankOne ℂ (ξ n) (ξ n)) :
          SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
            SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[ν]
          fun p ↦ (Real.sqrt (lam n) : ℂ) * ξ n p.1 * star (ξ n p.2) := by
      rw [hilbertSchmidtKernel_smul]
      filter_upwards [Lp.coeFn_smul (Real.sqrt (lam n) : ℂ)
          (hilbertSchmidtKernel (rankOne ℂ (ξ n) (ξ n))),
        coeFn_hilbertSchmidtKernel_rankOne (ξ n) (ξ n)] with p hp1 hp2
      rw [hp1, Pi.smul_apply, smul_eq_mul, hp2]; ring
    have hsum_ae := coeFn_finsetSum_lp (Finset.range N)
      (fun n ↦ hilbertSchmidtKernel ((Real.sqrt (lam n) : ℂ) • rankOne ℂ (ξ n) (ξ n)))
    filter_upwards [hsum_ae, ae_all_iff.mpr hterm] with p hp1 hp2
    rw [show K_N N = ∑ n ∈ Finset.range N,
      hilbertSchmidtKernel ((Real.sqrt (lam n) : ℂ) • rankOne ℂ (ξ n) (ξ n)) from rfl, hp1]
    exact Finset.sum_congr rfl fun n _ ↦ hp2 n
  have hlim_ae : ∀ᵐ p ∂ν,
      Tendsto (fun j ↦ ENNReal.ofReal (‖k (ns j) p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖)
        atTop
        (𝓝 (ENNReal.ofReal (‖hilbertSchmidtKernel γ.posSqrt p‖ ^ 2) /
          ENNReal.ofReal ‖p.1.1 - p.2.1‖)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr hK_ae, ae_ne_prod_spinMeasure] with p htp hkp hne
    have htp' : Tendsto (fun j ↦ k (ns j) p) atTop (𝓝 (hilbertSchmidtKernel γ.posSqrt p)) :=
      htp.congr fun j ↦ hkp (ns j)
    have hsq := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_norm.pow 2).continuousAt.tendsto.comp htp'))
    refine ENNReal.Tendsto.div_const hsq (Or.inr ?_)
    exact (ENNReal.ofReal_pos.mpr (norm_sub_pos_iff.mpr hne)).ne'
  have hk_meas (N : ℕ) :
      AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
          SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖k N p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) ν := by
    have hk_eq : (fun p ↦ ENNReal.ofReal (‖k N p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) =ᵐ[ν]
        fun p ↦ ENNReal.ofReal (‖K_N N p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖ :=
      (hK_ae N).mono fun p hp ↦ by dsimp only; rw [hp]
    have h_aem : AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
          SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖K_N N p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) ν :=
      ((Lp.aestronglyMeasurable (K_N N)).norm.pow 2).aemeasurable.ennreal_ofReal.div
        (((continuous_fst.fst.sub
          continuous_snd.fst).norm).measurable.ennreal_ofReal.aemeasurable)
    exact h_aem.congr hk_eq.symm
  have hfatou :
      (∫⁻ p, ENNReal.ofReal (‖hilbertSchmidtKernel γ.posSqrt p‖ ^ 2) /
          ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) ≤
        liminf (fun j ↦ ∫⁻ p, ENNReal.ofReal (‖k (ns j) p‖ ^ 2) /
          ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) atTop := by
    have hcongr := lintegral_congr_ae (hlim_ae.mono fun p hp ↦ hp.liminf_eq.symm)
    rw [hcongr]
    exact lintegral_liminf_le' fun j ↦ hk_meas (ns j)
  have hliminf_le : liminf (fun j ↦ ∫⁻ p, ENNReal.ofReal (‖k (ns j) p‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) atTop ≤
      ENNReal.ofReal (8 * β * spinKineticEnergy γ + (1 / (4 * β)) * γ.nuclearENorm.toReal) :=
    liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun j ↦
      exchangeEnergyENorm_finite_rank_bound hβ hlam_nn hξ_norm hξ_orth hlam_sum hlam_tsum
        hu_val hu_sum hkin_eq (ns j) (hk_meas (ns j))))
  rw [exchangeEnergyENorm_def]
  have hres := hfatou.trans hliminf_le
  calc (1 / 2 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖hilbertSchmidtKernel γ.posSqrt p‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν
      ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (8 * β * spinKineticEnergy γ +
          (1 / (4 * β)) * γ.nuclearENorm.toReal) := mul_le_mul_of_nonneg_left hres zero_le
    _ = ENNReal.ofReal (4 * β * spinKineticEnergy γ + (1 / (8 * β)) * γ.nuclearENorm.toReal) := by
        have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        rw [hhalf, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Finiteness of `exchangeEnergyENorm γ.posSqrt` for every admissible 1-pdm `γ ∈ 𝔔`. -/
theorem exchangeEnergyENorm_posSqrt_ne_top {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergyENorm γ.posSqrt ≠ ∞ :=
  ((exchangeEnergyENorm_posSqrt_le zero_lt_one hγ).trans_lt ENNReal.ofReal_lt_top).ne

/-- Real-valued Hardy bound on `X(√γ)` for every `β > 0` and `γ ∈ 𝔔`:
`exchangeEnergy γ.posSqrt ≤ 4 * β * spinKineticEnergy γ + (1 / (8 * β)) * γ.nuclearENorm.toReal`. -/
theorem exchangeEnergy_posSqrt_le {q : ℕ} {β : ℝ} (hβ : 0 < β)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergy γ.posSqrt ≤
      4 * β * spinKineticEnergy γ + (1 / (8 * β)) * γ.nuclearENorm.toReal := by
  rw [exchangeEnergy_def]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (exchangeEnergyENorm_posSqrt_le hβ hγ)
  rwa [ENNReal.toReal_ofReal (by
    exact add_nonneg (mul_nonneg (by positivity) (spinKineticEnergy_nonneg γ))
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg))] at h

/-- **Spectral comparison of Coulomb exchange energies.** If Hilbert–Schmidt operators `A` and `B`
on `L²(ℝ³ × Fin q; ℂ)` share an orthogonal spectral system `(ξ, a)` and `(ξ, b)` with
`0 ≤ a n ≤ b n` for all `n`, then `exchangeEnergyENorm A ≤ exchangeEnergyENorm B`. -/
theorem exchangeEnergyENorm_le_of_spectral_le {q : ℕ}
    {A B : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} {a b : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hξ_normA : ∀ n, a n ≠ 0 → ‖ξ n‖ = 1) (hξ_normB : ∀ n, b n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hsumA : ∀ ψ, HasSum (fun n ↦ ((a n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (A ψ))
    (hsumB : ∀ ψ, HasSum (fun n ↦ ((b n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (B ψ)) :
    exchangeEnergyENorm A ≤ exchangeEnergyENorm B := by
  rw [exchangeEnergyENorm_eq_ballIndicator_lintegral A,
    exchangeEnergyENorm_eq_ballIndicator_lintegral B]
  refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi
    (.of_forall fun r _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦ ?_) zero_le))
    zero_le
  rw [lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum hA ha_nn hξ_normA hξ_orth hsumA r z,
    lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum hB (fun n ↦ (ha_nn n).trans (hab n))
      hξ_normB hξ_orth hsumB r z]
  refine tsum_le_tsum fun m ↦ tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hab m) (hab n) (ha_nn n) ((ha_nn m).trans (hab m))) (sq_nonneg _)

/-- For every admissible 1-pdm `γ ∈ 𝔔`, `exchangeEnergyENorm γ ≤ exchangeEnergyENorm γ.posSqrt`. -/
theorem exchangeEnergyENorm_self_le_posSqrt {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergyENorm γ ≤ exchangeEnergyENorm γ.posSqrt := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, _, hξ_orth, _, _, hξ_eig, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hlam_le1 (n : ℕ) : lam n ≤ 1 := eigenvalue_le_one_of_le_one hγ_le hξ_norm hξ_eig n
  exact exchangeEnergyENorm_le_of_spectral_le
    (isHilbertSchmidt_of_nonneg_traceClass hγ_pos hγ_tr)
    (isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr)
    hlam_nn (fun n ↦ Real.le_sqrt_of_sq_le (by
      rw [sq]; exact mul_le_of_le_one_right (hlam_nn n) (hlam_le1 n)))
    hξ_norm (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth
    (hasSum_spectral_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad)
    (hasSum_posSqrt_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad)

/-- Finiteness of `exchangeEnergyENorm γ` for every `γ ∈ 𝔔`. -/
theorem exchangeEnergyENorm_self_ne_top {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergyENorm γ ≠ ∞ :=
  ((exchangeEnergyENorm_self_le_posSqrt hγ).trans_lt
    (exchangeEnergyENorm_posSqrt_ne_top hγ).lt_top).ne

/-- Real-valued comparison `exchangeEnergy γ ≤ exchangeEnergy γ.posSqrt` on `𝔔`. -/
theorem exchangeEnergy_self_le_posSqrt {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergy γ ≤ exchangeEnergy γ.posSqrt := by
  rw [exchangeEnergy_def, exchangeEnergy_def]
  exact ENNReal.toReal_mono (exchangeEnergyENorm_posSqrt_ne_top hγ)
    (exchangeEnergyENorm_self_le_posSqrt hγ)

/-- For every admissible 1-pdm `γ ∈ 𝔔`,
`exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt ≤ exchangeEnergyENorm γ.posSqrt`. -/
theorem exchangeEnergyENorm_posSqrt_comp_one_sub_le_posSqrt {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt ≤ exchangeEnergyENorm γ.posSqrt := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, _, hξ_orth, _, _, hξ_eig, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hlam_le1 (n : ℕ) : lam n ≤ 1 := eigenvalue_le_one_of_le_one hγ_le hξ_norm hξ_eig n
  exact exchangeEnergyENorm_le_of_spectral_le
    (isHilbertSchmidt_posSqrt_comp_one_sub hγ_pos hγ_le hγ_tr)
    (isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr)
    (fun n ↦ Real.sqrt_nonneg _)
    (fun n ↦ Real.sqrt_le_sqrt
      (mul_le_of_le_one_right (hlam_nn n) (sub_le_self 1 (hlam_nn n))))
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0]))
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth
    (hasSum_posSqrt_mul_one_sub_apply hγ_pos hγ_le hlam_nn hξ_norm hξ_orth hquad)
    (hasSum_posSqrt_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad)

/-- Finiteness of `exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt` for every `γ ∈ 𝔔`. -/
theorem exchangeEnergyENorm_posSqrt_comp_one_sub_ne_top {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt ≠ ∞ :=
  ((exchangeEnergyENorm_posSqrt_comp_one_sub_le_posSqrt hγ).trans_lt
    (exchangeEnergyENorm_posSqrt_ne_top hγ).lt_top).ne

/-- Real-valued comparison `exchangeEnergy (γ ∘L (1 - γ)).posSqrt ≤ exchangeEnergy γ.posSqrt`. -/
theorem exchangeEnergy_posSqrt_comp_one_sub_le_posSqrt {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergy (γ ∘L (1 - γ)).posSqrt ≤ exchangeEnergy γ.posSqrt := by
  rw [exchangeEnergy_def, exchangeEnergy_def]
  exact ENNReal.toReal_mono (exchangeEnergyENorm_posSqrt_ne_top hγ)
    (exchangeEnergyENorm_posSqrt_comp_one_sub_le_posSqrt hγ)

end ExchangeBounds

/-! ### 4. Hartree–Fock and Müller Functionals and Ground State Energies -/

section HartreeFockMullerEnergy

/-- The Hartree–Fock energy functional
$\mathcal{E}_Z^{\mathrm{HF}}(\gamma) = \mathrm{tr}((\frac{1}{2}\mathbf{p}^2 - Z/|\mathbf{x}|)\gamma)
+ D[\rho_\gamma] - X[\gamma]$ on $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$. -/
def hartreeFockEnergy {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  spinKineticEnergy γ - spinNuclearAttraction Z γ +
    directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ

/-- Definitional unfolding of `LiebThirring.hartreeFockEnergy`. -/
theorem hartreeFockEnergy_def {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    hartreeFockEnergy Z γ =
      spinKineticEnergy γ - spinNuclearAttraction Z γ +
        directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ := by
  rw [hartreeFockEnergy]

/-- The Hartree–Fock energy of the zero density matrix vanishes for every `Z`. -/
@[simp]
theorem hartreeFockEnergy_zero_op {q : ℕ} (Z : ℝ) :
    hartreeFockEnergy (q := q) Z 0 = 0 := by
  simp [hartreeFockEnergy_def]

/-- The Müller energy functional
$\mathcal{E}_Z^{\mathrm{M}}(\gamma) = \mathrm{tr}((\frac{1}{2}\mathbf{p}^2 - Z/|\mathbf{x}|)\gamma)
+ D[\rho_\gamma] - X[\sqrt{\gamma}]$ on $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$. -/
def mullerEnergy {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  spinKineticEnergy γ - spinNuclearAttraction Z γ +
    directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ.posSqrt

/-- Definitional unfolding of `LiebThirring.mullerEnergy`. -/
theorem mullerEnergy_def {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    mullerEnergy Z γ =
      spinKineticEnergy γ - spinNuclearAttraction Z γ +
        directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ.posSqrt := by
  rw [mullerEnergy]

/-- The Müller energy of the zero density matrix vanishes for every `Z`. -/
@[simp]
theorem mullerEnergy_zero_op {q : ℕ} (Z : ℝ) :
    mullerEnergy (q := q) Z 0 = 0 := by
  simp [mullerEnergy_def]

/-- For every admissible 1-pdm `γ ∈ 𝔔`, the Müller energy bounds the Hartree–Fock energy from
below: `mullerEnergy Z γ ≤ hartreeFockEnergy Z γ`. -/
theorem mullerEnergy_le_hartreeFockEnergy {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    mullerEnergy Z γ ≤ hartreeFockEnergy Z γ := by
  rw [mullerEnergy_def, hartreeFockEnergy_def]
  linarith [exchangeEnergy_self_le_posSqrt hγ]

/-- **Uniform semiboundedness of the Müller functional on `𝔔_N`.** For `Z ≥ 0`, `N : ℝ`, and
`γ ∈ 𝔔_N`, `-(4 * Z ^ 2 + 2) * N ≤ mullerEnergy Z γ`. -/
theorem mullerEnergy_ge_of_isParticleBoundedDensityMatrix {q : ℕ} {Z N : ℝ}
    (hZ : 0 ≤ Z)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsParticleBoundedDensityMatrix N γ) :
    -(4 * Z ^ 2 + 2) * N ≤ mullerEnergy Z γ := by
  rcases (isParticleBoundedDensityMatrix_iff N γ).mp hγ with ⟨hγ_adm, hγ_trN⟩
  have h1 := spinNuclearAttraction_le_half_kinetic hZ hγ_adm
  have h2 := exchangeEnergy_posSqrt_le (β := (1 / 8 : ℝ)) (by norm_num) hγ_adm
  have h3 := directCoulombEnergy_nonneg (spinOneBodyDensity_nonneg γ)
  have htr_nn : 0 ≤ γ.nuclearENorm.toReal := ENNReal.toReal_nonneg
  have hcoef : (1 / (8 * (1 / 8 : ℝ)) : ℝ) = 1 := by norm_num
  have hm : -(4 * Z ^ 2 + 2) * γ.nuclearENorm.toReal ≤ mullerEnergy Z γ := by
    rw [mullerEnergy_def]
    rw [show 4 * (1 / 8 : ℝ) = 1 / 2 by norm_num, hcoef] at h2
    linarith
  have hN_le : -(4 * Z ^ 2 + 2) * N ≤ -(4 * Z ^ 2 + 2) * γ.nuclearENorm.toReal := by
    have hcoeff_nn : 0 ≤ 4 * Z ^ 2 + 2 := by positivity
    nlinarith
  exact hN_le.trans hm

/-- **Uniform semiboundedness of the Hartree–Fock functional on `𝔔_N`.** For `Z ≥ 0`, `N : ℝ`, and
`γ ∈ 𝔔_N`, `-(4 * Z ^ 2 + 2) * N ≤ hartreeFockEnergy Z γ`. -/
theorem hartreeFockEnergy_ge_of_isParticleBoundedDensityMatrix {q : ℕ} {Z N : ℝ}
    (hZ : 0 ≤ Z)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsParticleBoundedDensityMatrix N γ) :
    -(4 * Z ^ 2 + 2) * N ≤ hartreeFockEnergy Z γ :=
  (mullerEnergy_ge_of_isParticleBoundedDensityMatrix hZ hγ).trans
    (mullerEnergy_le_hartreeFockEnergy Z ((isParticleBoundedDensityMatrix_iff N γ).mp hγ).1)

/-- Neutral $q$-spin Hartree–Fock ground state energy $E_{\mathrm{HF}}(q, Z) =
\inf \mathcal{E}_Z^{\mathrm{HF}}(\mathfrak{Q}_Z)$. -/
def hartreeFockGroundStateEnergy (q Z : ℕ) : ℝ :=
  sInf (hartreeFockEnergy (q := q) (Z : ℝ) ''
    {γ | IsParticleBoundedDensityMatrix (Z : ℝ) γ})

/-- Definitional unfolding of `LiebThirring.hartreeFockGroundStateEnergy`. -/
theorem hartreeFockGroundStateEnergy_def (q Z : ℕ) :
    hartreeFockGroundStateEnergy q Z =
      sInf (hartreeFockEnergy (q := q) (Z : ℝ) ''
        {γ | IsParticleBoundedDensityMatrix (Z : ℝ) γ}) := by
  rw [hartreeFockGroundStateEnergy]

/-- Neutral $q$-spin Müller ground state energy $E_{\mathrm{M}}(q, Z) =
\inf \mathcal{E}_Z^{\mathrm{M}}(\mathfrak{Q}_Z)$. -/
def mullerGroundStateEnergy (q Z : ℕ) : ℝ :=
  sInf (mullerEnergy (q := q) (Z : ℝ) ''
    {γ | IsParticleBoundedDensityMatrix (Z : ℝ) γ})

/-- Definitional unfolding of `LiebThirring.mullerGroundStateEnergy`. -/
theorem mullerGroundStateEnergy_def (q Z : ℕ) :
    mullerGroundStateEnergy q Z =
      sInf (mullerEnergy (q := q) (Z : ℝ) ''
        {γ | IsParticleBoundedDensityMatrix (Z : ℝ) γ}) := by
  rw [mullerGroundStateEnergy]

/-- Boundedness below of the Müller energy image over `𝔔_N` for `Z ≥ 0` and `N : ℝ`. -/
theorem bddBelow_mullerEnergy_image (q : ℕ) {Z N : ℝ} (hZ : 0 ≤ Z) :
    BddBelow (mullerEnergy (q := q) Z '' {γ | IsParticleBoundedDensityMatrix N γ}) := by
  refine ⟨-(4 * Z ^ 2 + 2) * N, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact mullerEnergy_ge_of_isParticleBoundedDensityMatrix hZ hγ

/-- Boundedness below of the Hartree–Fock energy image over `𝔔_N` for `Z ≥ 0` and `N : ℝ`. -/
theorem bddBelow_hartreeFockEnergy_image (q : ℕ) {Z N : ℝ} (hZ : 0 ≤ Z) :
    BddBelow (hartreeFockEnergy (q := q) Z '' {γ | IsParticleBoundedDensityMatrix N γ}) := by
  refine ⟨-(4 * Z ^ 2 + 2) * N, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact hartreeFockEnergy_ge_of_isParticleBoundedDensityMatrix hZ hγ

/-- Neutral Müller ground state energy is at most the Hartree–Fock ground state energy:
`mullerGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z`. -/
theorem mullerGroundStateEnergy_le_hartreeFockGroundStateEnergy (q Z : ℕ) :
    mullerGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z := by
  rw [mullerGroundStateEnergy_def, hartreeFockGroundStateEnergy_def]
  refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z),
    hartreeFockEnergy_zero_op _⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact (csInf_le (bddBelow_mullerEnergy_image q (Nat.cast_nonneg Z))
    ⟨γ, hγ, rfl⟩).trans (mullerEnergy_le_hartreeFockEnergy _
      ((isParticleBoundedDensityMatrix_iff _ γ).mp hγ).1)

/-- The neutral Müller ground state energy is nonpositive (`≤ 0`). -/
theorem mullerGroundStateEnergy_nonpos (q Z : ℕ) :
    mullerGroundStateEnergy q Z ≤ 0 := by
  rw [mullerGroundStateEnergy_def]
  exact csInf_le (bddBelow_mullerEnergy_image q (Nat.cast_nonneg Z))
    ⟨0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z), mullerEnergy_zero_op _⟩

/-- The neutral Hartree–Fock ground state energy is nonpositive (`≤ 0`). -/
theorem hartreeFockGroundStateEnergy_nonpos (q Z : ℕ) :
    hartreeFockGroundStateEnergy q Z ≤ 0 := by
  rw [hartreeFockGroundStateEnergy_def]
  exact csInf_le (bddBelow_hartreeFockEnergy_image q (Nat.cast_nonneg Z))
    ⟨0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z), hartreeFockEnergy_zero_op _⟩

/-- At `Z = 0`, the neutral Müller ground state energy vanishes for every `q : ℕ`. -/
@[simp]
theorem mullerGroundStateEnergy_zero (q : ℕ) : mullerGroundStateEnergy q 0 = 0 := by
  refine le_antisymm (mullerGroundStateEnergy_nonpos q 0) ?_
  rw [mullerGroundStateEnergy_def]
  refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (by norm_num),
    mullerEnergy_zero_op _⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ0 : IsParticleBoundedDensityMatrix (0 : ℝ) γ := by simpa using hγ
  simpa using mullerEnergy_ge_of_isParticleBoundedDensityMatrix (Z := 0) (N := 0) le_rfl hγ0

/-- At `Z = 0`, the neutral Hartree–Fock ground state energy vanishes for every `q : ℕ`. -/
@[simp]
theorem hartreeFockGroundStateEnergy_zero (q : ℕ) : hartreeFockGroundStateEnergy q 0 = 0 := by
  refine le_antisymm (hartreeFockGroundStateEnergy_nonpos q 0) ?_
  rw [hartreeFockGroundStateEnergy_def]
  refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (by norm_num),
    hartreeFockEnergy_zero_op _⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ0 : IsParticleBoundedDensityMatrix (0 : ℝ) γ := by simpa using hγ
  simpa using hartreeFockEnergy_ge_of_isParticleBoundedDensityMatrix
    (Z := 0) (N := 0) le_rfl hγ0

end HartreeFockMullerEnergy

end LiebThirring

end
