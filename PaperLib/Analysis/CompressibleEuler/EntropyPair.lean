module

public import PaperLib.Analysis.CompressibleEuler.Entropy
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tadmor Entropy Pair, Entropy Variables, and Viscous Dissipation for Compressible Euler

Foundational theory of the multi-dimensional Tadmor mathematical entropy pair, Fréchet
differentiation and entropy-flux compatibility on conservative states, and symmetric positive
semidefinite Hughes–Mallet–Shakib viscous dissipation for a calorically perfect gas in arbitrary
spatial dimension `d : ℕ`:

1. **Conservative-state bridge and primitive recovery**:
   `velocityOfCons`, `kineticEnergyOfCons`, `internalEnergyOfCons`, `consInner`, `consInnerCLM`,
   and the linear equivalence `consToFin` / `finToCons` preserving `dotProduct`.
2. **Tadmor ideal-gas entropy with positive reference state**:
   `thermoEntropy`, `tadmorEntropy`, affine bridge to `CompressibleEuler.eulerMathEntropy`,
   strict convexity `strictConvexOn_tadmorEntropy`, reference-state shift identity, and
   constant-density logarithmic internal-energy difference.
3. **Tadmor entropy variables and multivariable Fréchet derivative**:
   `tadmorEntropyVar`, momentum recovery, reference-state shift, multivariable Fréchet
   differentiability `hasFDerivAt_tadmorEntropy`, and 1D curve chain rule.
4. **Inviscid Euler flux, Tadmor entropy flux, potential, and Fréchet compatibility**:
   `eulerFlux`, `tadmorEntropyFlux`, `tadmorEntropyPotential`, exact potential identity and bridge
   to `NumericalAnalysis.SummationByParts.fluxPotential`, genuine Fréchet compatibility
   `hasFDerivAt_tadmorEntropyFlux`, `fderiv` form, and 1D chain-rule corollary.
5. **Newtonian viscous stress, viscous flux, and Hughes–Mallet–Shakib symmetric PSD diffusivity**:
   `newtonianStress`, symmetry, trace-free specialization at `2 / d`, Frobenius contraction
   nonnegativity for `bulkCoeff ≤ 2 / d`, `viscousFlux`, stress-cancellation contraction
   `consInner_tadmorEntropyVar_viscousFlux`, viscous entropy dissipation identity and nonnegativity,
   and explicit `(d + 2) × (d + 2)` diffusivity `hmsDiffusivity` satisfying block transpose
   symmetry, global quadratic-form nonnegativity, and exact viscous-flux recovery.
6. **Domain-authentic 3D witnesses**:
   admissible air state, strict convexity witness, and strictly positive viscous dissipation
   witness on `Fin 3` (`γ = 7 / 5`).

## Main declarations

- `CompressibleEuler.velocityOfCons`, `CompressibleEuler.kineticEnergyOfCons`,
  `CompressibleEuler.internalEnergyOfCons`, `CompressibleEuler.consInner`,
  `CompressibleEuler.consInnerCLM`, `CompressibleEuler.consToFin`, `CompressibleEuler.finToCons`
- `CompressibleEuler.thermoEntropy`, `CompressibleEuler.tadmorEntropy`,
  `CompressibleEuler.mul_tadmorEntropy_eq_eulerMathEntropy_add`,
  `CompressibleEuler.strictConvexOn_tadmorEntropy`, `CompressibleEuler.tadmorEntropy_ref_shift`,
  `CompressibleEuler.tadmorEntropy_sub_of_fst_eq`
- `CompressibleEuler.tadmorEntropyVar`, `CompressibleEuler.tadmorEntropyVar_ref_shift`,
  `CompressibleEuler.hasFDerivAt_tadmorEntropy`, `CompressibleEuler.fderiv_tadmorEntropy`,
  `CompressibleEuler.hasDerivAt_tadmorEntropy_comp`
- `CompressibleEuler.eulerFlux`, `CompressibleEuler.tadmorEntropyFlux`,
  `CompressibleEuler.tadmorEntropyPotential`,
  `CompressibleEuler.consInner_tadmorEntropyVar_eulerFlux_sub`,
  `CompressibleEuler.fluxPotential_eulerFlux_eq_tadmorEntropyPotential`,
  `CompressibleEuler.hasFDerivAt_eulerFlux`, `CompressibleEuler.hasFDerivAt_tadmorEntropyFlux`,
  `CompressibleEuler.hasFDerivAt_tadmorEntropyFlux_fderiv`,
  `CompressibleEuler.hasDerivAt_tadmorEntropyFlux_comp`
- `CompressibleEuler.newtonianStress`, `CompressibleEuler.isSymm_newtonianStress`,
  `CompressibleEuler.trace_newtonianStress_zero`,
  `CompressibleEuler.frobenius_contraction_newtonianStress_nonneg`,
  `CompressibleEuler.viscousFlux`, `CompressibleEuler.consInner_tadmorEntropyVar_viscousFlux`,
  `CompressibleEuler.entropyVarGradCol`,
  `CompressibleEuler.sum_consInner_entropyVarGradCol_viscousFlux`,
  `CompressibleEuler.viscous_entropy_dissipation_nonneg`, `CompressibleEuler.hmsDiffusivity`,
  `CompressibleEuler.hmsDiffusivity_transpose`, `CompressibleEuler.hmsDiffusivity_quadForm_nonneg`,
  `CompressibleEuler.sum_hmsDiffusivity_mulVec_eq_viscousFlux`

## References

* Andrew Giuliani, *A two-dimensional stabilized discontinuous Galerkin method on curvilinear
  embedded boundary grids*, arXiv:2102.01857 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace CompressibleEuler

/-! ### 1. Conservative-State Bridge and Primitive Variable Recovery -/

section ConservativeBridge

/-- Fluid velocity $\mathbf{u}(\mathbf{U}) = \rho^{-1}\mathbf{m}$ of $\mathbf{U} = (\rho,
\mathbf{m}, E)$. -/
def velocityOfCons {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  U.1⁻¹ • U.2.1

theorem velocityOfCons_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    velocityOfCons U = U.1⁻¹ • U.2.1 := rfl

@[simp, grind =]
theorem velocityOfCons_apply {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin d) :
    velocityOfCons U i = U.2.1 i / U.1 := by
  rw [velocityOfCons_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

@[simp, grind =]
theorem velocityOfCons_zero_momentum {d : ℕ} (ρ E : ℝ) :
    velocityOfCons (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = 0 := by simp [velocityOfCons_def]

/-- For $\rho \ne 0$, scaling `velocityOfCons U` by $\rho$ recovers $\mathbf{m}$. -/
theorem smul_velocityOfCons {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    U.1 • velocityOfCons U = U.2.1 := by
  rw [velocityOfCons_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Kinetic energy density $K(\mathbf{U}) = \|\mathbf{m}\|^2 / (2\rho)$ of $\mathbf{U}$. -/
def kineticEnergyOfCons {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ‖U.2.1‖ ^ 2 / (2 * U.1)

theorem kineticEnergyOfCons_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    kineticEnergyOfCons U = ‖U.2.1‖ ^ 2 / (2 * U.1) := rfl

@[simp, grind =]
theorem kineticEnergyOfCons_zero_momentum {d : ℕ} (ρ E : ℝ) :
    kineticEnergyOfCons (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = 0 := by
  simp [kineticEnergyOfCons_def]

/-- For $\rho \ne 0$, kinetic energy density equals $\frac{1}{2}\rho\|\mathbf{u}\|^2$. -/
theorem kineticEnergyOfCons_eq_half_mul_norm_velocity_sq {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    kineticEnergyOfCons U = (1 / 2) * U.1 * ‖velocityOfCons U‖ ^ 2 := by
  rw [kineticEnergyOfCons_def, velocityOfCons_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hρ]

/-- Volumetric internal energy $\rho e = E - \|\mathbf{m}\|^2 / (2\rho)$ of $\mathbf{U}$. -/
def internalEnergyOfCons {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  U.2.2 - kineticEnergyOfCons U

theorem internalEnergyOfCons_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    internalEnergyOfCons U = U.2.2 - kineticEnergyOfCons U := rfl

@[simp, grind =]
theorem internalEnergyOfCons_zero_momentum {d : ℕ} (ρ E : ℝ) :
    internalEnergyOfCons (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = E := by
  simp [internalEnergyOfCons_def]

/-- Total energy decomposes into volumetric internal energy plus kinetic energy. -/
theorem totalEnergy_eq_internal_add_kinetic {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    U.2.2 = internalEnergyOfCons U + kineticEnergyOfCons U := by
  rw [internalEnergyOfCons_def]; ring

/-- Polytropic pressure $p(\mathbf{U}) = (\gamma - 1)(\rho e)$ via `internalEnergyOfCons`. -/
theorem eulerPressureOfCons_eq_mul_internalEnergyOfCons {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPressureOfCons γ U = (γ - 1) * internalEnergyOfCons U := by
  rw [eulerPressureOfCons_def, internalEnergyOfCons_def, kineticEnergyOfCons_def]

/-- Admissible conservative states have strictly positive volumetric internal energy. -/
theorem internalEnergyOfCons_pos {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU : U ∈ eulerAdmissibleSet d) : 0 < internalEnergyOfCons U := hU.2

/-- Canonical state pairing $\langle \mathbf{U}, \mathbf{V}\rangle =
U_1 V_1 + \langle \mathbf{U}_{2,1}, \mathbf{V}_{2,1}\rangle + U_{2,2} V_{2,2}$. -/
def consInner {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  U.1 * V.1 + inner ℝ U.2.1 V.2.1 + U.2.2 * V.2.2

theorem consInner_def {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner U V = U.1 * V.1 + inner ℝ U.2.1 V.2.1 + U.2.2 * V.2.2 := rfl

@[simp, grind =]
theorem consInner_mk {d : ℕ} (ρ₁ : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (E₁ ρ₂ : ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (E₂ : ℝ) :
    consInner (ρ₁, m₁, E₁) (ρ₂, m₂, E₂) = ρ₁ * ρ₂ + inner ℝ m₁ m₂ + E₁ * E₂ := rfl

/-- Symmetry of `consInner`. -/
theorem consInner_comm {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner U V = consInner V U := by rw [consInner_def, consInner_def, real_inner_comm]; ring

@[simp, grind =]
theorem consInner_zero_left {d : ℕ} (V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner 0 V = 0 := by simp [consInner_def]

@[simp, grind =]
theorem consInner_zero_right {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner U 0 = 0 := by simp [consInner_def]

/-- Left additivity of `consInner`. -/
theorem consInner_add_left {d : ℕ} (U₁ U₂ V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner (U₁ + U₂) V = consInner U₁ V + consInner U₂ V := by
  change (U₁.1 + U₂.1) * V.1 + inner ℝ (U₁.2.1 + U₂.2.1) V.2.1 + (U₁.2.2 + U₂.2.2) * V.2.2 = _
  rw [inner_add_left, consInner_def, consInner_def]; ring

/-- Right additivity of `consInner`. -/
theorem consInner_add_right {d : ℕ} (U V₁ V₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner U (V₁ + V₂) = consInner U V₁ + consInner U V₂ := by
  rw [consInner_comm, consInner_add_left, consInner_comm V₁, consInner_comm V₂]

/-- Left scalar linearity of `consInner`. -/
theorem consInner_smul_left {d : ℕ} (c : ℝ) (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner (c • U) V = c * consInner U V := by
  change (c * U.1) * V.1 + inner ℝ (c • U.2.1) V.2.1 + (c * U.2.2) * V.2.2 = _
  rw [real_inner_smul_left, consInner_def]; ring

/-- Right scalar linearity of `consInner`. -/
theorem consInner_smul_right {d : ℕ} (c : ℝ) (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner U (c • V) = c * consInner U V := by
  rw [consInner_comm, consInner_smul_left, consInner_comm]

/-- Continuous linear functional $\mathbf{V} \mapsto \mathrm{consInner}(\mathbf{W}, \mathbf{V})$. -/
def consInnerCLM {d : ℕ} (W : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  W.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ) +
    (innerSL ℝ W.2.1).comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))) +
    W.2.2 • ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)))

theorem consInnerCLM_def {d : ℕ} (W : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInnerCLM W =
      W.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ) +
        (innerSL ℝ W.2.1).comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))) +
        W.2.2 • ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))) := rfl

@[simp, grind =]
theorem consInnerCLM_apply {d : ℕ} (W V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInnerCLM W V = consInner W V := by simp [consInnerCLM_def, consInner_def, smul_eq_mul]

/-- Canonical $\mathbb{R}$-linear equivalence between conservative state triples and
$\mathrm{Fin}(d + 2) \to \mathbb{R}$ ($0 \mapsto \rho$, $i.\mathrm{castSucc}.\mathrm{succ} \mapsto
m_i$, $\mathrm{Fin.last}(d + 1) \mapsto E$). -/
def consToFin {d : ℕ} : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] (Fin (d + 2) → ℝ) where
  toFun U := Fin.cons U.1 (Fin.snoc (fun i : Fin d ↦ U.2.1 i) U.2.2)
  map_add' U V := by
    ext k; refine Fin.cases (by simp) (fun j ↦ ?_) k
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c U := by
    ext k; refine Fin.cases (by simp) (fun j ↦ ?_) k
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  invFun v := (v 0, WithLp.toLp 2 (fun i : Fin d ↦ v i.castSucc.succ), v (Fin.last (d + 1)))
  left_inv U := by
    rcases U with ⟨ρ, m, E⟩; refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · ext i; dsimp only; rw [Fin.cons_succ, Fin.snoc_castSucc]
    · dsimp only
      rw [show Fin.last (d + 1) = (Fin.last d).succ by ext; simp, Fin.cons_succ, Fin.snoc_last]
  right_inv v := by
    ext k; refine Fin.cases (by simp) (fun j ↦ ?_) k; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · dsimp only
      rw [Fin.cons_succ, Fin.snoc_last, show Fin.last (d + 1) = (Fin.last d).succ by ext; simp]
    · dsimp only; rw [Fin.cons_succ, Fin.snoc_castSucc]

/-- Inverse linear equivalence from $\mathrm{Fin}(d + 2) \to \mathbb{R}$ to conservative states. -/
def finToCons {d : ℕ} : (Fin (d + 2) → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  consToFin.symm

theorem consToFin_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consToFin U = Fin.cons U.1 (Fin.snoc (fun i : Fin d ↦ U.2.1 i) U.2.2) := rfl

theorem finToCons_def {d : ℕ} (v : Fin (d + 2) → ℝ) :
    finToCons v = (v 0, WithLp.toLp 2 (fun i : Fin d ↦ v i.castSucc.succ), v (Fin.last (d + 1))) :=
  rfl

@[simp, grind =]
theorem consToFin_zero_idx {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consToFin U 0 = U.1 := by rw [consToFin_def, Fin.cons_zero]

@[simp, grind =]
theorem consToFin_momentum_idx {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin d) :
    consToFin U i.castSucc.succ = U.2.1 i := by
  rw [consToFin_def, Fin.cons_succ, Fin.snoc_castSucc]

@[simp, grind =]
theorem consToFin_last_idx {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consToFin U (Fin.last (d + 1)) = U.2.2 := by
  rw [consToFin_def, show Fin.last (d + 1) = (Fin.last d).succ by ext; simp, Fin.cons_succ,
    Fin.snoc_last]

@[simp, grind =]
theorem finToCons_fst {d : ℕ} (v : Fin (d + 2) → ℝ) : (finToCons v).1 = v 0 := rfl

@[simp, grind =]
theorem finToCons_momentum_apply {d : ℕ} (v : Fin (d + 2) → ℝ) (i : Fin d) :
    (finToCons v).2.1 i = v i.castSucc.succ := rfl

@[simp, grind =]
theorem finToCons_energy {d : ℕ} (v : Fin (d + 2) → ℝ) :
    (finToCons v).2.2 = v (Fin.last (d + 1)) := rfl

@[simp, grind =]
theorem finToCons_consToFin {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    finToCons (consToFin U) = U := consToFin.symm_apply_apply U

@[simp, grind =]
theorem consToFin_finToCons {d : ℕ} (v : Fin (d + 2) → ℝ) :
    consToFin (finToCons v) = v := consToFin.apply_symm_apply v

/-- Exact dot-product preservation under `consToFin`. -/
theorem consToFin_dotProduct {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consToFin U ⬝ᵥ consToFin V = consInner U V := by
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, consToFin_zero_idx, consToFin_zero_idx]
  have hlast : (Fin.last d).succ = Fin.last (d + 1) := by ext; simp
  simp only [hlast, consToFin_last_idx, consToFin_momentum_idx, consInner_def,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (U.2.1 i) (V.2.1 i)]; ring

end ConservativeBridge

/-! ### 2. Tadmor Ideal-Gas Entropy with Positive Reference State -/

section TadmorEntropy

/-- Dimensionless specific thermodynamic entropy
$s(\gamma, \rho_{\mathrm{ref}}, p_{\mathrm{ref}}, \rho, p) =
\log(p / p_{\mathrm{ref}}) - \gamma \log(\rho / \rho_{\mathrm{ref}})$. -/
def thermoEntropy (γ ρRef pRef ρ p : ℝ) : ℝ := Real.log (p / pRef) - γ * Real.log (ρ / ρRef)

theorem thermoEntropy_def (γ ρRef pRef ρ p : ℝ) :
    thermoEntropy γ ρRef pRef ρ p = Real.log (p / pRef) - γ * Real.log (ρ / ρRef) := rfl

@[simp, grind =]
theorem thermoEntropy_self {γ ρRef pRef : ℝ} (hρRef : ρRef ≠ 0) (hpRef : pRef ≠ 0) :
    thermoEntropy γ ρRef pRef ρRef pRef = 0 := by
  rw [thermoEntropy_def, div_self hpRef, div_self hρRef, Real.log_one]; ring

/-- Bridge from `thermoEntropy` to `idealGasSpecificEntropy` for $\gamma > 1$. -/
theorem thermoEntropy_eq_neg_idealGasSpecificEntropy_sub {γ ρRef pRef ρ p : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (hρ : 0 < ρ) (hp : 0 < p) :
    thermoEntropy γ ρRef pRef ρ p =
      -idealGasSpecificEntropy γ ρ p - Real.log (pRef / ((γ - 1) * ρRef ^ γ)) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρg : 0 < ρ ^ γ := Real.rpow_pos_of_pos hρ γ
  have hρRefg : 0 < ρRef ^ γ := Real.rpow_pos_of_pos hρRef γ
  rw [thermoEntropy_def, idealGasSpecificEntropy_def, Real.log_div hp.ne' hpRef.ne',
    Real.log_div hρ.ne' hρRef.ne', Real.log_div hp.ne' (mul_pos hγ1 hρg).ne',
    Real.log_div hpRef.ne' (mul_pos hγ1 hρRefg).ne', Real.log_mul hγ1.ne' hρg.ne',
    Real.log_mul hγ1.ne' hρRefg.ne', Real.log_rpow hρ, Real.log_rpow hρRef]
  ring

/-- Tadmor volumetric mathematical entropy $\eta(\mathbf{U}) = -\rho\,s / (\gamma - 1)$. -/
def tadmorEntropy {d : ℕ} (γ ρRef pRef : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  -U.1 * thermoEntropy γ ρRef pRef U.1 (eulerPressureOfCons γ U) / (γ - 1)

theorem tadmorEntropy_def {d : ℕ} (γ ρRef pRef : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropy γ ρRef pRef U =
      -U.1 * thermoEntropy γ ρRef pRef U.1 (eulerPressureOfCons γ U) / (γ - 1) := rfl

@[simp, grind =]
theorem tadmorEntropy_zero_density {d : ℕ} (γ ρRef pRef : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    tadmorEntropy γ ρRef pRef (0, m, E) = 0 := by simp [tadmorEntropy_def]

/-- Exact affine bridge between `tadmorEntropy` and `eulerMathEntropy` on `eulerAdmissibleSet d`. -/
theorem mul_tadmorEntropy_eq_eulerMathEntropy_add {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    (γ - 1) * tadmorEntropy γ ρRef pRef U =
      eulerMathEntropy γ U + U.1 * Real.log (pRef / ((γ - 1) * ρRef ^ γ)) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [tadmorEntropy_def, eulerMathEntropy_def, idealGasEntropy_eq_mul_specific,
    thermoEntropy_eq_neg_idealGasSpecificEntropy_sub hγ hρRef hpRef hU.1
      (eulerPressureOfCons_pos hγ hU)]
  field_simp [hγ1]; ring

/-- Solved form of `mul_tadmorEntropy_eq_eulerMathEntropy_add`. -/
theorem tadmorEntropy_eq_div_eulerMathEntropy_add {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    tadmorEntropy γ ρRef pRef U =
      (eulerMathEntropy γ U + U.1 * Real.log (pRef / ((γ - 1) * ρRef ^ γ))) / (γ - 1) := by
  rw [← mul_tadmorEntropy_eq_eulerMathEntropy_add hγ hρRef hpRef hU,
    mul_div_cancel_left₀ _ (sub_pos.mpr hγ).ne']

/-- **Strict Convexity of Tadmor Mathematical Entropy** on `eulerAdmissibleSet d`. -/
theorem strictConvexOn_tadmorEntropy {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) :
    StrictConvexOn ℝ (eulerAdmissibleSet d) (tadmorEntropy γ ρRef pRef) := by
  refine ⟨convex_eulerAdmissibleSet d, fun U₁ hU₁ U₂ hU₂ hne a b ha hb hab ↦ ?_⟩
  have hU : a • U₁ + b • U₂ ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d hU₁ hU₂ ha.le hb.le hab
  have hstrict := (strictConvexOn_eulerMathEntropy (d := d) hγ).2 hU₁ hU₂ hne ha hb hab
  let c := Real.log (pRef / ((γ - 1) * ρRef ^ γ))
  rw [tadmorEntropy_eq_div_eulerMathEntropy_add hγ hρRef hpRef hU,
    tadmorEntropy_eq_div_eulerMathEntropy_add hγ hρRef hpRef hU₁,
    tadmorEntropy_eq_div_eulerMathEntropy_add hγ hρRef hpRef hU₂]
  have hfst : (a • U₁ + b • U₂).1 = a * U₁.1 + b * U₂.1 := rfl
  simp only [smul_eq_mul, hfst] at hstrict ⊢
  have hdiv := div_lt_div_of_pos_right
    (show eulerMathEntropy γ (a • U₁ + b • U₂) + (a * U₁.1 + b * U₂.1) * c <
      a * (eulerMathEntropy γ U₁ + U₁.1 * c) + b * (eulerMathEntropy γ U₂ + U₂.1 * c) by
        linarith) (sub_pos.mpr hγ)
  linarith [show (a * (eulerMathEntropy γ U₁ + U₁.1 * c) +
      b * (eulerMathEntropy γ U₂ + U₂.1 * c)) / (γ - 1) =
    a * ((eulerMathEntropy γ U₁ + U₁.1 * c) / (γ - 1)) +
      b * ((eulerMathEntropy γ U₂ + U₂.1 * c) / (γ - 1)) by ring]

/-- Reference-state shift identity for `tadmorEntropy`: changing positive reference values shifts
`tadmorEntropy` by a linear multiple of the mass density $\rho = U_1$. -/
theorem tadmorEntropy_ref_shift {d : ℕ} {γ ρRef₁ pRef₁ ρRef₂ pRef₂ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρRef₁) (hp₁ : 0 < pRef₁) (hρ₂ : 0 < ρRef₂) (hp₂ : 0 < pRef₂)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    tadmorEntropy γ ρRef₂ pRef₂ U - tadmorEntropy γ ρRef₁ pRef₁ U =
      U.1 * ((Real.log (pRef₂ / pRef₁) - γ * Real.log (ρRef₂ / ρRef₁)) / (γ - 1)) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hg1 : 0 < ρRef₁ ^ γ := Real.rpow_pos_of_pos hρ₁ γ
  have hg2 : 0 < ρRef₂ ^ γ := Real.rpow_pos_of_pos hρ₂ γ
  rw [tadmorEntropy_eq_div_eulerMathEntropy_add hγ hρ₂ hp₂ hU,
    tadmorEntropy_eq_div_eulerMathEntropy_add hγ hρ₁ hp₁ hU,
    Real.log_div hp₂.ne' (mul_pos hγ1 hg2).ne', Real.log_div hp₁.ne' (mul_pos hγ1 hg1).ne',
    Real.log_mul hγ1.ne' hg2.ne', Real.log_mul hγ1.ne' hg1.ne',
    Real.log_rpow hρ₂, Real.log_rpow hρ₁,
    Real.log_div hp₂.ne' hp₁.ne', Real.log_div hρ₂.ne' hρ₁.ne']
  field_simp [hγ1.ne']; ring

/-- Constant-density entropy difference on `eulerAdmissibleSet d`: if $\rho_1 = \rho_2$, the
entropy difference equals $-(\rho_1 / (\gamma - 1)) \log\bigl((\rho e)_2 / (\rho e)_1\bigr)$. -/
theorem tadmorEntropy_sub_of_fst_eq {d : ℕ} {γ : ℝ} (ρRef : ℝ) {pRef : ℝ}
    (hγ : 1 < γ) (hpRef : 0 < pRef) {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU₁ : U₁ ∈ eulerAdmissibleSet d) (hU₂ : U₂ ∈ eulerAdmissibleSet d) (hρ : U₁.1 = U₂.1) :
    tadmorEntropy γ ρRef pRef U₂ - tadmorEntropy γ ρRef pRef U₁ =
      -(U₁.1 / (γ - 1)) * Real.log (internalEnergyOfCons U₂ / internalEnergyOfCons U₁) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hI₁ : 0 < internalEnergyOfCons U₁ := internalEnergyOfCons_pos hU₁
  have hI₂ : 0 < internalEnergyOfCons U₂ := internalEnergyOfCons_pos hU₂
  rw [tadmorEntropy_def, tadmorEntropy_def, thermoEntropy_def, thermoEntropy_def, ← hρ,
    Real.log_div (eulerPressureOfCons_pos hγ hU₂).ne' hpRef.ne',
    Real.log_div (eulerPressureOfCons_pos hγ hU₁).ne' hpRef.ne',
    eulerPressureOfCons_eq_mul_internalEnergyOfCons γ U₂,
    eulerPressureOfCons_eq_mul_internalEnergyOfCons γ U₁,
    Real.log_mul hγ1.ne' hI₂.ne', Real.log_mul hγ1.ne' hI₁.ne', Real.log_div hI₂.ne' hI₁.ne']
  field_simp [hγ1.ne']; ring

end TadmorEntropy

/-! ### 3. Tadmor Entropy Variables and Multivariable Fréchet Derivative -/

section TadmorEntropyVariables

/-- Tadmor entropy variables $\mathbf{w}(\mathbf{U}) = \partial \eta / \partial \mathbf{U} =
\bigl((\gamma - s)/(\gamma - 1) - \rho\|\mathbf{u}\|^2 / (2p),\; (\rho / p)\mathbf{u},\;
-\rho / p\bigr)$. -/
def tadmorEntropyVar {d : ℕ} (γ ρRef pRef : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  ((γ - thermoEntropy γ ρRef pRef U.1 (eulerPressureOfCons γ U)) / (γ - 1) -
      U.1 * ‖velocityOfCons U‖ ^ 2 / (2 * eulerPressureOfCons γ U),
    (U.1 / eulerPressureOfCons γ U) • velocityOfCons U, -(U.1 / eulerPressureOfCons γ U))

theorem tadmorEntropyVar_def {d : ℕ} (γ ρRef pRef : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropyVar γ ρRef pRef U =
      ((γ - thermoEntropy γ ρRef pRef U.1 (eulerPressureOfCons γ U)) / (γ - 1) -
          U.1 * ‖velocityOfCons U‖ ^ 2 / (2 * eulerPressureOfCons γ U),
        (U.1 / eulerPressureOfCons γ U) • velocityOfCons U, -(U.1 / eulerPressureOfCons γ U)) := rfl

@[simp, grind =]
theorem tadmorEntropyVar_fst {d : ℕ} (γ ρRef pRef : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (tadmorEntropyVar γ ρRef pRef U).1 =
      (γ - thermoEntropy γ ρRef pRef U.1 (eulerPressureOfCons γ U)) / (γ - 1) -
        U.1 * ‖velocityOfCons U‖ ^ 2 / (2 * eulerPressureOfCons γ U) := rfl

@[simp, grind =]
theorem tadmorEntropyVar_momentum {d : ℕ} (γ ρRef pRef : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (tadmorEntropyVar γ ρRef pRef U).2.1 = (U.1 / eulerPressureOfCons γ U) • velocityOfCons U := rfl

@[simp, grind =]
theorem tadmorEntropyVar_energy {d : ℕ} (γ ρRef pRef : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (tadmorEntropyVar γ ρRef pRef U).2.2 = -(U.1 / eulerPressureOfCons γ U) := rfl

/-- When $\rho \ne 0$, `(tadmorEntropyVar γ ρRef pRef U).2.1 = (eulerPressureOfCons γ U)⁻¹ • m`. -/
theorem tadmorEntropyVar_momentum_eq_inv_pressure_smul {d : ℕ} {γ ρRef pRef : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    (tadmorEntropyVar γ ρRef pRef U).2.1 = (eulerPressureOfCons γ U)⁻¹ • U.2.1 := by
  rw [tadmorEntropyVar_momentum, velocityOfCons_def, smul_smul]; congr 1; field_simp [hρ]

/-- Reference-state shift identity for `tadmorEntropyVar`: changing positive reference values shifts
only the first component by a constant. -/
theorem tadmorEntropyVar_ref_shift {d : ℕ} {γ ρRef₁ pRef₁ ρRef₂ pRef₂ : ℝ}
    (hρ₁ : 0 < ρRef₁) (hp₁ : 0 < pRef₁) (hρ₂ : 0 < ρRef₂) (hp₂ : 0 < pRef₂)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : 0 < U.1) (hp : 0 < eulerPressureOfCons γ U) :
    tadmorEntropyVar γ ρRef₂ pRef₂ U - tadmorEntropyVar γ ρRef₁ pRef₁ U =
      ((Real.log (pRef₂ / pRef₁) - γ * Real.log (ρRef₂ / ρRef₁)) / (γ - 1), 0, 0) := by
  refine Prod.ext ?_ (Prod.ext (by change _ - _ = 0; simp) (by change _ - _ = 0; simp))
  change (tadmorEntropyVar γ ρRef₂ pRef₂ U).1 - (tadmorEntropyVar γ ρRef₁ pRef₁ U).1 = _
  rw [tadmorEntropyVar_fst, tadmorEntropyVar_fst, thermoEntropy_def, thermoEntropy_def,
    Real.log_div hp.ne' hp₂.ne', Real.log_div hp.ne' hp₁.ne', Real.log_div hρ.ne' hρ₂.ne',
    Real.log_div hρ.ne' hρ₁.ne', Real.log_div hp₂.ne' hp₁.ne', Real.log_div hρ₂.ne' hρ₁.ne']
  ring

private def consFstCLM (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)

private def consMomCLM (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))

private def consEnergyCLM (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hmul := hf.mul ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg)
  rw [show (f * (fun y ↦ y⁻¹) ∘ g) = (fun y ↦ f y / g y) from
    funext fun y ↦ (div_eq_mul_inv (f y) (g y)).symm] at hmul
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hgx]; ring

/-- Fréchet derivative of `internalEnergyOfCons` at any conservative state with $\rho \ne 0$. -/
theorem hasFDerivAt_internalEnergyOfCons {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hρ : U.1 ≠ 0) :
    HasFDerivAt internalEnergyOfCons
      (consInnerCLM ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1)) U := by
  have hint : HasFDerivAt internalEnergyOfCons
      (consEnergyCLM d - ((2 * U.1)⁻¹ • (2 • (innerSL ℝ U.2.1).comp (consMomCLM d)) -
        (‖U.2.1‖ ^ 2 / (2 * U.1) ^ 2) • ((2 : ℝ) • consFstCLM d))) U :=
    (consEnergyCLM d).hasFDerivAt.sub (hasFDerivAt_div_real (consMomCLM d).hasFDerivAt.norm_sq
      ((consFstCLM d).hasFDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hρ))
  refine hint.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  simp only [consInnerCLM_apply, consInner_def, FunLike.coe_sub, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, consFstCLM, consMomCLM,
    consEnergyCLM, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul, velocityOfCons_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_neg_left,
    real_inner_smul_left]
  field_simp [hρ]; ring

/-- Fréchet derivative of `eulerPressureOfCons γ` at any conservative state with $\rho \ne 0$. -/
theorem hasFDerivAt_eulerPressureOfCons {d : ℕ} (γ : ℝ) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hρ : U.1 ≠ 0) :
    HasFDerivAt (eulerPressureOfCons γ)
      ((γ - 1) • consInnerCLM ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1)) U := by
  have h := (hasFDerivAt_internalEnergyOfCons hρ).const_mul (γ - 1)
  rwa [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ (γ - 1) * internalEnergyOfCons V) =
    eulerPressureOfCons γ from
      funext fun V ↦ (eulerPressureOfCons_eq_mul_internalEnergyOfCons γ V).symm] at h

/-- **Multivariable Fréchet Derivative of Tadmor Mathematical Entropy** on `eulerAdmissibleSet d`:
`HasFDerivAt (tadmorEntropy γ ρRef pRef) (consInnerCLM (tadmorEntropyVar γ ρRef pRef U)) U`. -/
theorem hasFDerivAt_tadmorEntropy {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    HasFDerivAt (tadmorEntropy γ ρRef pRef)
      (consInnerCLM (tadmorEntropyVar γ ρRef pRef U)) U := by
  have hρ : 0 < U.1 := hU.1
  have hp : 0 < eulerPressureOfCons γ U := eulerPressureOfCons_pos hγ hU
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have h_pdiv : HasFDerivAt (fun V ↦ eulerPressureOfCons γ V / pRef)
      (pRef⁻¹ • ((γ - 1) •
        consInnerCLM ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1))) U := by
    have h := (hasFDerivAt_eulerPressureOfCons γ hρ.ne').const_mul pRef⁻¹
    rwa [show (fun V ↦ pRef⁻¹ * eulerPressureOfCons γ V) = (fun V ↦ eulerPressureOfCons γ V / pRef)
      from funext fun V ↦ (div_eq_inv_mul _ _).symm] at h
  have h_rdiv : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.1 / ρRef)
      (ρRef⁻¹ • consFstCLM d) U := by
    have h := ((consFstCLM d).hasFDerivAt (x := U)).const_mul ρRef⁻¹
    rwa [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ρRef⁻¹ * consFstCLM d V) =
        (fun V ↦ V.1 / ρRef)
      from funext fun V ↦ (div_eq_inv_mul V.1 ρRef).symm] at h
  have h_thermo : HasFDerivAt (fun V ↦ thermoEntropy γ ρRef pRef V.1 (eulerPressureOfCons γ V))
      ((eulerPressureOfCons γ U / pRef)⁻¹ • (pRef⁻¹ • ((γ - 1) •
          consInnerCLM ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1))) -
        γ • ((U.1 / ρRef)⁻¹ • (ρRef⁻¹ • consFstCLM d))) U :=
    (h_pdiv.log (div_pos hp hpRef).ne').sub ((h_rdiv.log (div_pos hρ hρRef).ne').const_mul γ)
  have h_prod : HasFDerivAt
      (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        (γ - 1)⁻¹ * (-V.1 * thermoEntropy γ ρRef pRef V.1 (eulerPressureOfCons γ V)))
      ((γ - 1)⁻¹ • ((-U.1) • ((eulerPressureOfCons γ U / pRef)⁻¹ • (pRef⁻¹ • ((γ - 1) •
            consInnerCLM ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1))) -
          γ • ((U.1 / ρRef)⁻¹ • (ρRef⁻¹ • consFstCLM d))) +
        thermoEntropy γ ρRef pRef U.1 (eulerPressureOfCons γ U) • (-consFstCLM d))) U :=
    ((consFstCLM d).hasFDerivAt.neg.mul h_thermo).const_mul (γ - 1)⁻¹
  rw [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      (γ - 1)⁻¹ * (-V.1 * thermoEntropy γ ρRef pRef V.1 (eulerPressureOfCons γ V))) =
      tadmorEntropy γ ρRef pRef from
    funext fun V ↦ by rw [tadmorEntropy_def, div_eq_inv_mul]] at h_prod
  refine h_prod.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  simp only [consInnerCLM_apply, consInner_def, tadmorEntropyVar_fst, tadmorEntropyVar_momentum,
    tadmorEntropyVar_energy, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, consFstCLM,
    ContinuousLinearMap.coe_fst', smul_eq_mul, inner_neg_left, real_inner_smul_left]
  field_simp [hρ.ne', hp.ne', hγ1.ne', hρRef.ne', hpRef.ne']; ring

/-- Explicit `fderiv` formula for `tadmorEntropy` on `eulerAdmissibleSet d`. -/
theorem fderiv_tadmorEntropy {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    fderiv ℝ (tadmorEntropy γ ρRef pRef) U = consInnerCLM (tadmorEntropyVar γ ρRef pRef U) :=
  (hasFDerivAt_tadmorEntropy hγ hρRef hpRef hU).fderiv

/-- One-dimensional curve chain rule for `tadmorEntropy`. -/
theorem hasDerivAt_tadmorEntropy_comp {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef)
    {q : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {q' : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {t : ℝ}
    (hq : HasDerivAt q q' t) (hqt : q t ∈ eulerAdmissibleSet d) :
    HasDerivAt (fun s ↦ tadmorEntropy γ ρRef pRef (q s))
      (consInner (tadmorEntropyVar γ ρRef pRef (q t)) q') t := by
  have h := (hasFDerivAt_tadmorEntropy hγ hρRef hpRef hqt).comp_hasDerivAt t hq
  rwa [consInnerCLM_apply] at h

end TadmorEntropyVariables

/-! ### 4. Inviscid Euler Flux, Tadmor Entropy Flux, Potential, and Fréchet Compatibility -/

section InviscidFluxCompatibility

/-- Inviscid multi-dimensional compressible Euler flux in direction `j : Fin d`. -/
def eulerFlux {d : ℕ} (γ : ℝ) (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (U.2.1 j,
    (U.2.1 j / U.1) • U.2.1 + eulerPressureOfCons γ U • EuclideanSpace.single j (1 : ℝ),
    (U.2.2 + eulerPressureOfCons γ U) * (U.2.1 j / U.1))

theorem eulerFlux_def {d : ℕ} (γ : ℝ) (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFlux γ j U =
      (U.2.1 j,
        (U.2.1 j / U.1) • U.2.1 + eulerPressureOfCons γ U • EuclideanSpace.single j (1 : ℝ),
        (U.2.2 + eulerPressureOfCons γ U) * (U.2.1 j / U.1)) := rfl

@[simp, grind =]
theorem eulerFlux_fst {d : ℕ} (γ : ℝ) (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerFlux γ j U).1 = U.2.1 j := rfl

@[simp, grind =]
theorem eulerFlux_momentum {d : ℕ} (γ : ℝ) (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerFlux γ j U).2.1 =
      (U.2.1 j / U.1) • U.2.1 + eulerPressureOfCons γ U • EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem eulerFlux_energy {d : ℕ} (γ : ℝ) (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerFlux γ j U).2.2 = (U.2.2 + eulerPressureOfCons γ U) * (U.2.1 j / U.1) := rfl

/-- Tadmor entropy flux $f_{\eta, j}(\mathbf{U}) = \eta(\mathbf{U})\,u_j(\mathbf{U})$. -/
def tadmorEntropyFlux {d : ℕ} (γ ρRef pRef : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  tadmorEntropy γ ρRef pRef U * velocityOfCons U j

theorem tadmorEntropyFlux_def {d : ℕ} (γ ρRef pRef : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropyFlux γ ρRef pRef j U = tadmorEntropy γ ρRef pRef U * velocityOfCons U j := rfl

@[simp, grind =]
theorem tadmorEntropyFlux_zero_momentum {d : ℕ} (γ ρRef pRef : ℝ) (j : Fin d) (ρ E : ℝ) :
    tadmorEntropyFlux γ ρRef pRef j (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = 0 := by
  simp [tadmorEntropyFlux_def]

/-- Tadmor entropy flux potential $\psi_j(\mathbf{U}) = m_j = \rho u_j$ in direction `j : Fin d`. -/
def tadmorEntropyPotential {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  U.2.1 j

theorem tadmorEntropyPotential_def {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropyPotential j U = U.2.1 j := rfl

@[simp, grind =]
theorem tadmorEntropyPotential_zero_momentum {d : ℕ} (j : Fin d) (ρ E : ℝ) :
    tadmorEntropyPotential j (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = 0 := by
  simp [tadmorEntropyPotential_def]

/-- Exact Tadmor potential identity:
$\langle \mathbf{w}(\mathbf{U}), \mathbf{F}_j^a(\mathbf{U})\rangle - f_{\eta, j}(\mathbf{U}) =
\psi_j(\mathbf{U})$. -/
theorem consInner_tadmorEntropyVar_eulerFlux_sub {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : γ ≠ 1) (j : Fin d) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hρ : U.1 ≠ 0) (hp : eulerPressureOfCons γ U ≠ 0) :
    consInner (tadmorEntropyVar γ ρRef pRef U) (eulerFlux γ j U) -
        tadmorEntropyFlux γ ρRef pRef j U = tadmorEntropyPotential j U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hE : U.2.2 = eulerPressureOfCons γ U / (γ - 1) + ‖U.2.1‖ ^ 2 / (2 * U.1) := by
    rw [eulerPressureOfCons_def]; field_simp [hγ1]; ring
  rw [consInner_def, tadmorEntropyVar_fst, tadmorEntropyVar_momentum_eq_inv_pressure_smul hρ,
    tadmorEntropyVar_energy, eulerFlux_fst, eulerFlux_momentum, eulerFlux_energy,
    tadmorEntropyFlux_def, tadmorEntropy_def, tadmorEntropyPotential_def, velocityOfCons_apply,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul,
    show ‖velocityOfCons U‖ ^ 2 = ‖U.2.1‖ ^ 2 / U.1 ^ 2 by
      rw [velocityOfCons_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        div_eq_inv_mul], hE]
  simp only [conj_trivial, one_mul]; field_simp [hρ, hp, hγ1]; ring

/-- Bridge to `NumericalAnalysis.SummationByParts.fluxPotential` via `consToFin` / `finToCons`. -/
theorem fluxPotential_eulerFlux_eq_tadmorEntropyPotential {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : γ ≠ 1) (j : Fin d) {q : Fin (d + 2) → ℝ}
    (hρ : (finToCons q).1 ≠ 0) (hp : eulerPressureOfCons γ (finToCons q) ≠ 0) :
    NumericalAnalysis.SummationByParts.fluxPotential
        (fun v ↦ consToFin (eulerFlux γ j (finToCons v)))
        (fun v ↦ tadmorEntropyFlux γ ρRef pRef j (finToCons v))
        (fun v ↦ consToFin (tadmorEntropyVar γ ρRef pRef (finToCons v))) q =
      tadmorEntropyPotential j (finToCons q) := by
  rw [NumericalAnalysis.SummationByParts.fluxPotential_apply, consToFin_dotProduct]
  exact consInner_tadmorEntropyVar_eulerFlux_sub hγ j hρ hp

/-- Explicit Fréchet derivative of `eulerFlux γ j` at any conservative state with $\rho \ne 0$. -/
theorem hasFDerivAt_eulerFlux {d : ℕ} (γ : ℝ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    ∃ DF : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ),
      HasFDerivAt (eulerFlux γ j) DF U ∧
      ∀ V,
        (DF V).1 = V.2.1 j ∧
        (DF V).2.1 =
          ((V.2.1 j * U.1 - U.2.1 j * V.1) / U.1 ^ 2) • U.2.1 + (U.2.1 j / U.1) • V.2.1 +
            ((γ - 1) * consInner ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1) V) •
              EuclideanSpace.single j (1 : ℝ) ∧
        (DF V).2.2 =
          (V.2.2 + (γ - 1) * consInner ((1 / 2) * ‖velocityOfCons U‖ ^ 2, -velocityOfCons U, 1) V) *
            (U.2.1 j / U.1) +
          (U.2.2 + eulerPressureOfCons γ U) * ((V.2.1 j * U.1 - U.2.1 j * V.1) / U.1 ^ 2) := by
  let Lmj : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp (consMomCLM d)
  have hmj_fd : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.2.1 j) Lmj U := by
    rw [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.2.1 j) = Lmj by
      ext V; simp [Lmj, consMomCLM, EuclideanSpace.inner_single_left]]; exact Lmj.hasFDerivAt
  have huj_fd := hasFDerivAt_div_real hmj_fd (consFstCLM d).hasFDerivAt hρ
  have hp_fd := hasFDerivAt_eulerPressureOfCons γ hρ
  refine ⟨_, hmj_fd.prodMk (((huj_fd.smul (consMomCLM d).hasFDerivAt).add
    (hp_fd.smul_const (EuclideanSpace.single j (1 : ℝ)))).prodMk
      (((consEnergyCLM d).hasFDerivAt.add hp_fd).mul huj_fd)), fun V ↦ ⟨?_, ?_, ?_⟩⟩
  · simp [Lmj, consMomCLM, EuclideanSpace.inner_single_left]
  · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, consFstCLM, consMomCLM, Lmj, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, EuclideanSpace.inner_single_left,
      consInnerCLM_apply, smul_eq_mul, conj_trivial, one_mul]
    rw [show U.1⁻¹ * V.2.1 j - U.2.1 j / U.1 ^ 2 * V.1 =
      (V.2.1 j * U.1 - U.2.1 j * V.1) / U.1 ^ 2 by field_simp [hρ],
      add_comm ((U.2.1 j / U.1) • V.2.1)]
  · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, consFstCLM,
      consMomCLM, consEnergyCLM, Lmj, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, EuclideanSpace.inner_single_left, consInnerCLM_apply, smul_eq_mul,
      conj_trivial, one_mul]
    field_simp [hρ]; ring

/-- **Genuine Fréchet Entropy-Flux Compatibility** on `eulerAdmissibleSet d`:
`eulerFlux γ j` has Fréchet derivative `DF` and `tadmorEntropyFlux γ ρRef pRef j` has Fréchet
derivative `(consInnerCLM (tadmorEntropyVar γ ρRef pRef U)).comp DF` at `U`. -/
theorem hasFDerivAt_tadmorEntropyFlux {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    ∃ DF : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ),
      HasFDerivAt (eulerFlux γ j) DF U ∧
      HasFDerivAt (tadmorEntropyFlux γ ρRef pRef j)
        ((consInnerCLM (tadmorEntropyVar γ ρRef pRef U)).comp DF) U := by
  have hρ : 0 < U.1 := hU.1
  have hp : 0 < eulerPressureOfCons γ U := eulerPressureOfCons_pos hγ hU
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rcases hasFDerivAt_eulerFlux γ j hρ.ne' with ⟨DF, hDF, hDF_apply⟩
  let Lmj : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp (consMomCLM d)
  have hmj_fd : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.2.1 j) Lmj U := by
    rw [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.2.1 j) = Lmj by
      ext V; simp [Lmj, consMomCLM, EuclideanSpace.inner_single_left]]; exact Lmj.hasFDerivAt
  have huj_fd : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ velocityOfCons V j)
      (U.1⁻¹ • Lmj - (U.2.1 j / U.1 ^ 2) • consFstCLM d) U := by
    rw [← show (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.2.1 j / V.1) =
      (fun V ↦ velocityOfCons V j) from funext fun V ↦ (velocityOfCons_apply V j).symm]
    exact hasFDerivAt_div_real hmj_fd (consFstCLM d).hasFDerivAt hρ.ne'
  refine ⟨DF, hDF, ((hasFDerivAt_tadmorEntropy hγ hρRef hpRef hU).mul huj_fd).congr_fderiv
    (ContinuousLinearMap.ext fun V ↦ ?_)⟩
  rcases hDF_apply V with ⟨hDF1, hDFm, hDFE⟩
  have hE : U.2.2 = eulerPressureOfCons γ U / (γ - 1) + ‖U.2.1‖ ^ 2 / (2 * U.1) := by
    rw [eulerPressureOfCons_def]; field_simp [hγ1.ne']; ring
  simp only [ContinuousLinearMap.comp_apply, consInnerCLM_apply, consInner_def, hDF1, hDFm, hDFE,
    FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    consFstCLM, consMomCLM, Lmj, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, EuclideanSpace.inner_single_left, smul_eq_mul, conj_trivial, one_mul,
    tadmorEntropyVar_fst, tadmorEntropyVar_momentum_eq_inv_pressure_smul hρ.ne',
    tadmorEntropyVar_energy, tadmorEntropy_def, velocityOfCons_apply]
  rw [inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul,
    inner_neg_left, velocityOfCons_def, real_inner_smul_left]
  simp only [conj_trivial, one_mul]
  rw [show ‖U.1⁻¹ • U.2.1‖ ^ 2 = ‖U.2.1‖ ^ 2 / U.1 ^ 2 by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_inv_mul], hE]
  field_simp [hρ.ne', hp.ne', hγ1.ne']; ring

/-- `fderiv` form of Tadmor entropy-flux compatibility on `eulerAdmissibleSet d`. -/
theorem hasFDerivAt_tadmorEntropyFlux_fderiv {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    HasFDerivAt (tadmorEntropyFlux γ ρRef pRef j)
      ((consInnerCLM (tadmorEntropyVar γ ρRef pRef U)).comp (fderiv ℝ (eulerFlux γ j) U)) U := by
  rcases hasFDerivAt_tadmorEntropyFlux hγ hρRef hpRef j hU with ⟨DF, hDF, hFlux⟩
  rwa [hDF.fderiv]

/-- One-dimensional curve chain-rule corollary of Tadmor entropy-flux compatibility. -/
theorem hasDerivAt_tadmorEntropyFlux_comp {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (j : Fin d)
    {q : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {q' F' : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {t : ℝ}
    (hq : HasDerivAt q q' t) (hqt : q t ∈ eulerAdmissibleSet d)
    (hF : HasDerivAt (fun s ↦ eulerFlux γ j (q s)) F' t) :
    HasDerivAt (fun s ↦ tadmorEntropyFlux γ ρRef pRef j (q s))
      (consInner (tadmorEntropyVar γ ρRef pRef (q t)) F') t := by
  rcases hasFDerivAt_tadmorEntropyFlux hγ hρRef hpRef j hqt with ⟨DF, hDF, hFlux⟩
  have hF_eq : DF q' = F' := (hDF.comp_hasDerivAt t hq).unique hF
  have h := hFlux.comp_hasDerivAt t hq
  simp only [ContinuousLinearMap.comp_apply, consInnerCLM_apply, hF_eq] at h; exact h

end InviscidFluxCompatibility

/-! ### 5. Newtonian Viscous Stress, Viscous Flux, and Hughes–Mallet–Shakib Diffusivity -/

section ViscousDissipationHMS

/-- Newtonian viscous stress tensor
$\boldsymbol{\tau}(\mu, c_{\mathrm{bulk}}, \nabla\mathbf{u}) =
\mu\bigl(\nabla\mathbf{u} + (\nabla\mathbf{u})^T - c_{\mathrm{bulk}}\,\mathrm{tr}(\nabla\mathbf{u})
\mathbf{I}\bigr)$ (Stokes' hypothesis: $c_{\mathrm{bulk}} = 2 / d$). -/
def newtonianStress {d : ℕ} (μ bulkCoeff : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  μ • (gradU + gradUᵀ - (bulkCoeff * gradU.trace) • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem newtonianStress_def {d : ℕ} (μ bulkCoeff : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    newtonianStress μ bulkCoeff gradU =
      μ • (gradU + gradUᵀ - (bulkCoeff * gradU.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

@[simp, grind =]
theorem newtonianStress_apply {d : ℕ} (μ bulkCoeff : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    newtonianStress μ bulkCoeff gradU i j =
      μ * (gradU i j + gradU j i - bulkCoeff * gradU.trace * (if i = j then 1 else 0)) := by
  simp [newtonianStress_def, Matrix.one_apply]

/-- The Newtonian viscous stress tensor is symmetric. -/
theorem isSymm_newtonianStress {d : ℕ} (μ bulkCoeff : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    (newtonianStress μ bulkCoeff gradU).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, newtonianStress_apply]
  by_cases hij : i = j
  · subst hij; ring
  · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

/-- Under Stokes' hypothesis $c_{\mathrm{bulk}} = 2 / d$ ($d > 0$), `newtonianStress` is
trace-free. -/
theorem trace_newtonianStress_zero {d : ℕ} (hd : 0 < d) (μ : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) :
    (newtonianStress μ (2 / (d : ℝ)) gradU).trace = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [newtonianStress_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_transpose, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]; field_simp [hd0]; ring

/-- Frobenius contraction nonnegativity $0 \le \sum_{i, j} \tau_{ij}\,(\nabla\mathbf{u})_{ij}$ for
$\mu \ge 0$ and $c_{\mathrm{bulk}} \le 2 / d$ (including $c_{\mathrm{bulk}} = 2 / 3$ in $d = 3$). -/
theorem frobenius_contraction_newtonianStress_nonneg {d : ℕ} {μ bulkCoeff : ℝ}
    (hμ : 0 ≤ μ) (hbulk : bulkCoeff ≤ 2 / (d : ℝ)) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, newtonianStress μ bulkCoeff gradU i j * gradU i j := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hsym : ∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) ^ 2 =
        2 * ∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) * gradU i j := by
      have hswap : ∑ i : Fin d, ∑ j : Fin d, gradU j i ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d, gradU i j ^ 2 := Finset.sum_comm
      have h1 : ∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) ^ 2 =
          (∑ i : Fin d, ∑ j : Fin d, gradU i j ^ 2) +
            2 * (∑ i : Fin d, ∑ j : Fin d, gradU i j * gradU j i) +
            (∑ i : Fin d, ∑ j : Fin d, gradU j i ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : 2 * ∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) * gradU i j =
          2 * (∑ i : Fin d, ∑ j : Fin d, gradU i j ^ 2) +
            2 * (∑ i : Fin d, ∑ j : Fin d, gradU i j * gradU j i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hexp : ∑ i : Fin d, ∑ j : Fin d, newtonianStress μ bulkCoeff gradU i j * gradU i j =
        μ * (∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) * gradU i j) -
          μ * bulkCoeff * gradU.trace *
            ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * gradU i j := by
      simp only [newtonianStress_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [show ∑ i : Fin d, ∑ j : Fin d, newtonianStress μ bulkCoeff gradU i j * gradU i j =
        μ * ((1 / 2) * ∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) ^ 2 -
          bulkCoeff * gradU.trace ^ 2) by
      rw [hexp, show ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * gradU i j =
        gradU.trace by simp [Matrix.trace, Matrix.diag]]
      linarith [congrArg (fun x ↦ μ * x) hsym]]
    refine mul_nonneg hμ ?_
    have hdiag_le : 4 * ∑ i : Fin d, gradU i i ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, (gradU i j + gradU j i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hs := Finset.single_le_sum (f := fun j : Fin d ↦ (gradU i j + gradU j i) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith [show (gradU i i + gradU i i) ^ 2 = 4 * gradU i i ^ 2 by ring]
    have hcs : gradU.trace ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, gradU i i ^ 2 := by
      simpa [Matrix.trace, Matrix.diag] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i ↦ gradU i i)
    have hsq : 0 ≤ ∑ i : Fin d, gradU i i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h1 : bulkCoeff * gradU.trace ^ 2 ≤ 2 * ∑ i : Fin d, gradU i i ^ 2 := by
      by_cases hb0 : 0 ≤ bulkCoeff
      · exact le_trans (mul_le_mul_of_nonneg_left hcs hb0) (by
          linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hbulk) hsq])
      · push Not at hb0; linarith [mul_nonpos_of_nonpos_of_nonneg hb0.le (sq_nonneg gradU.trace)]
    linarith

/-- Viscous compressible Navier–Stokes flux in direction `j : Fin d`. -/
def viscousFlux {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (τ : Matrix (Fin d) (Fin d) ℝ)
    (jh : Fin d → ℝ) (j : Fin d) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (0, WithLp.toLp 2 (fun i ↦ τ i j), (∑ i : Fin d, u i * τ i j) - jh j)

theorem viscousFlux_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (τ : Matrix (Fin d) (Fin d) ℝ)
    (jh : Fin d → ℝ) (j : Fin d) :
    viscousFlux u τ jh j = (0, WithLp.toLp 2 (fun i ↦ τ i j), (∑ i : Fin d, u i * τ i j) - jh j) :=
  rfl

@[simp, grind =]
theorem viscousFlux_fst {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (τ : Matrix (Fin d) (Fin d) ℝ)
    (jh : Fin d → ℝ) (j : Fin d) : (viscousFlux u τ jh j).1 = 0 := rfl

@[simp, grind =]
theorem viscousFlux_momentum_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (τ : Matrix (Fin d) (Fin d) ℝ) (jh : Fin d → ℝ) (j i : Fin d) :
    (viscousFlux u τ jh j).2.1 i = τ i j := rfl

@[simp, grind =]
theorem viscousFlux_energy {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (τ : Matrix (Fin d) (Fin d) ℝ)
    (jh : Fin d → ℝ) (j : Fin d) :
    (viscousFlux u τ jh j).2.2 = (∑ i : Fin d, u i * τ i j) - jh j := rfl

/-- Exact viscous entropy-flux contraction: stress $\boldsymbol{\tau}$ cancels identically, leaving
$(\rho / p(\mathbf{U}))\,j_{h, j}$. -/
theorem consInner_tadmorEntropyVar_viscousFlux {d : ℕ} (γ ρRef pRef : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (τ : Matrix (Fin d) (Fin d) ℝ)
    (jh : Fin d → ℝ) (j : Fin d) :
    consInner (tadmorEntropyVar γ ρRef pRef U) (viscousFlux (velocityOfCons U) τ jh j) =
      (U.1 / eulerPressureOfCons γ U) * jh j := by
  rw [consInner_def, tadmorEntropyVar_momentum, tadmorEntropyVar_energy, viscousFlux_fst,
    viscousFlux_energy, mul_zero, zero_add, real_inner_smul_left, PiLp.inner_apply,
    Finset.sum_congr rfl fun i _ ↦
      show inner ℝ (velocityOfCons U i) ((viscousFlux (velocityOfCons U) τ jh j).2.1 i) =
        velocityOfCons U i * τ i j by simp [viscousFlux_momentum_apply, mul_comm]]
  ring

/-- Spatial derivative column $\partial_{x_j}\mathbf{w}$ of $\mathbf{w} = (w_0, \beta\mathbf{u},
-\beta)$ with $\beta = \rho / p$. -/
def entropyVarGradCol {d : ℕ} (β : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (w0Grad gradβ : Fin d → ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (w0Grad j, β • WithLp.toLp 2 (fun i ↦ gradU i j) + gradβ j • u, -gradβ j)

theorem entropyVarGradCol_def {d : ℕ} (β : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (w0Grad gradβ : Fin d → ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    entropyVarGradCol β u w0Grad gradβ gradU j =
      (w0Grad j, β • WithLp.toLp 2 (fun i ↦ gradU i j) + gradβ j • u, -gradβ j) := rfl

@[simp, grind =]
theorem entropyVarGradCol_fst {d : ℕ} (β : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (w0Grad gradβ : Fin d → ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    (entropyVarGradCol β u w0Grad gradβ gradU j).1 = w0Grad j := rfl

@[simp, grind =]
theorem entropyVarGradCol_momentum_apply {d : ℕ} (β : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (w0Grad gradβ : Fin d → ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) (j i : Fin d) :
    (entropyVarGradCol β u w0Grad gradβ gradU j).2.1 i = β * gradU i j + gradβ j * u i := by
  simp [entropyVarGradCol_def]

@[simp, grind =]
theorem entropyVarGradCol_energy {d : ℕ} (β : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (w0Grad gradβ : Fin d → ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    (entropyVarGradCol β u w0Grad gradβ gradU j).2.2 = -gradβ j := rfl

/-- Exact viscous entropy dissipation identity:
$\sum_j \langle \partial_{x_j}\mathbf{w}, \mathbf{F}_j^v\rangle =
\beta \sum_{i, j} \tau_{ij} (\nabla\mathbf{u})_{ij} + \sum_j (\partial_{x_j}\beta) j_{h, j}$. -/
theorem sum_consInner_entropyVarGradCol_viscousFlux {d : ℕ} (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w0Grad gradβ : Fin d → ℝ)
    (gradU τ : Matrix (Fin d) (Fin d) ℝ) (jh : Fin d → ℝ) :
    ∑ j : Fin d, consInner (entropyVarGradCol β u w0Grad gradβ gradU j) (viscousFlux u τ jh j) =
      β * (∑ i : Fin d, ∑ j : Fin d, τ i j * gradU i j) + ∑ j : Fin d, gradβ j * jh j := by
  have hterm : ∀ j : Fin d,
      consInner (entropyVarGradCol β u w0Grad gradβ gradU j) (viscousFlux u τ jh j) =
        β * (∑ i : Fin d, τ i j * gradU i j) + gradβ j * jh j := fun j ↦ by
    rw [consInner_def, viscousFlux_fst, mul_zero, zero_add, entropyVarGradCol_energy,
      viscousFlux_energy, PiLp.inner_apply, show
        ∑ i : Fin d, inner ℝ ((entropyVarGradCol β u w0Grad gradβ gradU j).2.1 i)
            ((viscousFlux u τ jh j).2.1 i) =
          β * (∑ i : Fin d, τ i j * gradU i j) + gradβ j * (∑ i : Fin d, u i * τ i j) by
        simp only [entropyVarGradCol_momentum_apply, viscousFlux_momentum_apply, RCLike.inner_apply,
          conj_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]

/-- Nonnegativity of viscous entropy dissipation for Newtonian stress and Fourier heat flux. -/
theorem viscous_entropy_dissipation_nonneg {d : ℕ} {μ bulkCoeff κ R T : ℝ}
    (hμ : 0 ≤ μ) (hbulk : bulkCoeff ≤ 2 / (d : ℝ)) (hκ : 0 ≤ κ) (hR : 0 < R) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin d)) (w0Grad gradT : Fin d → ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ∑ j : Fin d,
      consInner
        (entropyVarGradCol (1 / (R * T)) u w0Grad (fun k ↦ -gradT k / (R * T ^ 2)) gradU j)
        (viscousFlux u (newtonianStress μ bulkCoeff gradU) (fun k ↦ -κ * gradT k) j) := by
  rw [sum_consInner_entropyVarGradCol_viscousFlux]
  refine add_nonneg
    (mul_nonneg (by positivity) (frobenius_contraction_newtonianStress_nonneg hμ hbulk gradU))
    (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [show (-gradT j / (R * T ^ 2)) * (-κ * gradT j) = κ * gradT j ^ 2 / (R * T ^ 2) by ring]
  positivity

/-- Momentum-block entry $B_{ij}(a, b)$ of the Hughes–Mallet–Shakib diffusivity tensor. -/
def hmsMomBlock {d : ℕ} (μ bulkCoeff R T : ℝ) (i j a b : Fin d) : ℝ :=
  μ * R * T * ((if a = b then (1 : ℝ) else 0) * (if i = j then 1 else 0) +
    (if a = j then 1 else 0) * (if b = i then 1 else 0) -
    bulkCoeff * (if a = i then 1 else 0) * (if b = j then 1 else 0))

theorem hmsMomBlock_def {d : ℕ} (μ bulkCoeff R T : ℝ) (i j a b : Fin d) :
    hmsMomBlock μ bulkCoeff R T i j a b =
      μ * R * T * ((if a = b then (1 : ℝ) else 0) * (if i = j then 1 else 0) +
        (if a = j then 1 else 0) * (if b = i then 1 else 0) -
        bulkCoeff * (if a = i then 1 else 0) * (if b = j then 1 else 0)) := rfl

/-- Explicit Hughes–Mallet–Shakib symmetric positive semidefinite $(d + 2) \times (d + 2)$ viscous
diffusivity matrix $\mathbf{K}_{ij}$ in spatial directions $i, j \in \mathrm{Fin}\,d$ (constructed
via `consToFin` on columns of conservative covector rows). -/
def hmsDiffusivity {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j : Fin d) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun r c ↦
    consToFin
      (0, WithLp.toLp 2 fun a : Fin d ↦
          consToFin (0, WithLp.toLp 2 (fun b : Fin d ↦ hmsMomBlock μ bulkCoeff R T i j a b),
            ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u b) c,
        consToFin (0,
          WithLp.toLp 2 (fun b : Fin d ↦ ∑ a : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a),
          (∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a * u b) +
            κ * R * T ^ 2 * (if i = j then 1 else 0)) c) r

theorem hmsDiffusivity_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j : Fin d) :
    hmsDiffusivity u μ κ bulkCoeff R T i j =
      Matrix.of fun r c ↦
        consToFin
          (0, WithLp.toLp 2 fun a : Fin d ↦
              consToFin (0, WithLp.toLp 2 (fun b : Fin d ↦ hmsMomBlock μ bulkCoeff R T i j a b),
                ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u b) c,
            consToFin (0,
              WithLp.toLp 2
                (fun b : Fin d ↦ ∑ a : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a),
              (∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a * u b) +
                κ * R * T ^ 2 * (if i = j then 1 else 0)) c) r := rfl

@[simp, grind =]
theorem hmsDiffusivity_zero_row {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j : Fin d) (c : Fin (d + 2)) : hmsDiffusivity u μ κ bulkCoeff R T i j 0 c = 0 := by
  simp [hmsDiffusivity_def]

@[simp, grind =]
theorem hmsDiffusivity_zero_col {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j : Fin d) (r : Fin (d + 2)) : hmsDiffusivity u μ κ bulkCoeff R T i j r 0 = 0 := by
  refine Fin.cases (by simp) (fun r' ↦ ?_) r; refine Fin.lastCases ?_ (fun a ↦ ?_) r'
  · rw [show (Fin.last d).succ = Fin.last (d + 1) by ext; simp, hmsDiffusivity_def,
      Matrix.of_apply, consToFin_last_idx, consToFin_zero_idx]
  · rw [hmsDiffusivity_def, Matrix.of_apply, consToFin_momentum_idx]; exact consToFin_zero_idx _

@[simp, grind =]
theorem hmsDiffusivity_mom_mom {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j a b : Fin d) :
    hmsDiffusivity u μ κ bulkCoeff R T i j a.castSucc.succ b.castSucc.succ =
      hmsMomBlock μ bulkCoeff R T i j a b := by
  rw [hmsDiffusivity_def, Matrix.of_apply, consToFin_momentum_idx]; exact consToFin_momentum_idx _ b

@[simp, grind =]
theorem hmsDiffusivity_mom_last {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j a : Fin d) :
    hmsDiffusivity u μ κ bulkCoeff R T i j a.castSucc.succ (Fin.last (d + 1)) =
      ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u b := by
  rw [hmsDiffusivity_def, Matrix.of_apply, consToFin_momentum_idx]; exact consToFin_last_idx _

@[simp, grind =]
theorem hmsDiffusivity_last_mom {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j b : Fin d) :
    hmsDiffusivity u μ κ bulkCoeff R T i j (Fin.last (d + 1)) b.castSucc.succ =
      ∑ a : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a := by
  rw [hmsDiffusivity_def, Matrix.of_apply, consToFin_last_idx, consToFin_momentum_idx]

@[simp, grind =]
theorem hmsDiffusivity_last_last {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j : Fin d) :
    hmsDiffusivity u μ κ bulkCoeff R T i j (Fin.last (d + 1)) (Fin.last (d + 1)) =
      (∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a * u b) +
        κ * R * T ^ 2 * (if i = j then 1 else 0) := by
  rw [hmsDiffusivity_def, Matrix.of_apply, consToFin_last_idx, consToFin_last_idx]

private lemma hmsMomBlock_symm {d : ℕ} (μ bulkCoeff R T : ℝ) (i j a b : Fin d) :
    hmsMomBlock μ bulkCoeff R T i j a b = hmsMomBlock μ bulkCoeff R T j i b a := by
  simp only [hmsMomBlock_def]
  rw [show (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 by
      by_cases h : a = b <;> simp [h, eq_comm],
    show (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 by
      by_cases h : i = j <;> simp [h, eq_comm]]
  ring

private lemma sum_hmsMomBlock_mul {d : ℕ} (μ bulkCoeff R T : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (a i : Fin d) :
    ∑ j : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * M b j =
      (R * T) * newtonianStress μ bulkCoeff M a i := by
  have hs1 : ∑ j : Fin d, ∑ b : Fin d,
      (if a = b then (1 : ℝ) else 0) * (if i = j then 1 else 0) * M b j = M a i := by
    trans ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * M a j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← show ∑ b : Fin d, (if a = b then (1 : ℝ) else 0) * M b j = M a j by simp,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    · simp
  have hs2 : ∑ j : Fin d, ∑ b : Fin d,
      (if a = j then (1 : ℝ) else 0) * (if b = i then 1 else 0) * M b j = M i a := by
    trans ∑ j : Fin d, (if a = j then (1 : ℝ) else 0) * M i j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← show ∑ b : Fin d, (if b = i then (1 : ℝ) else 0) * M b j = M i j by simp,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    · simp
  have hs3 : ∑ j : Fin d, ∑ b : Fin d,
      bulkCoeff * (if a = i then (1 : ℝ) else 0) * (if b = j then 1 else 0) * M b j =
      bulkCoeff * M.trace * (if a = i then 1 else 0) := by
    rw [← show ∑ j : Fin d, ∑ b : Fin d, (if b = j then (1 : ℝ) else 0) * M b j = M.trace by
      simp [Matrix.trace, Matrix.diag],
      show bulkCoeff * (∑ j : Fin d, ∑ b : Fin d, (if b = j then (1 : ℝ) else 0) * M b j) *
          (if a = i then 1 else 0) =
        (bulkCoeff * (if a = i then (1 : ℝ) else 0)) *
          ∑ j : Fin d, ∑ b : Fin d, (if b = j then (1 : ℝ) else 0) * M b j by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  calc
    ∑ j : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * M b j
        = (μ * R * T) * ((∑ j : Fin d, ∑ b : Fin d,
              (if a = b then (1 : ℝ) else 0) * (if i = j then 1 else 0) * M b j) +
            (∑ j : Fin d, ∑ b : Fin d,
              (if a = j then (1 : ℝ) else 0) * (if b = i then 1 else 0) * M b j) -
            (∑ j : Fin d, ∑ b : Fin d,
              bulkCoeff * (if a = i then (1 : ℝ) else 0) * (if b = j then 1 else 0) * M b j)) := by
          simp only [hmsMomBlock_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (R * T) * newtonianStress μ bulkCoeff M a i := by
          rw [hs1, hs2, hs3, newtonianStress_apply]; ring

/-- Block transpose symmetry $\mathbf{K}_{ij} = \mathbf{K}_{ji}^T$ of `hmsDiffusivity`. -/
theorem hmsDiffusivity_transpose {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (μ κ bulkCoeff R T : ℝ)
    (i j : Fin d) :
    hmsDiffusivity u μ κ bulkCoeff R T i j = (hmsDiffusivity u μ κ bulkCoeff R T j i)ᵀ := by
  have hlast : (Fin.last d).succ = Fin.last (d + 1) := by ext; simp
  ext r c; rw [Matrix.transpose_apply]
  refine Fin.cases (by simp) (fun r' ↦ ?_) r; refine Fin.lastCases ?_ (fun a ↦ ?_) r'
  · refine Fin.cases (by simp) (fun c' ↦ ?_) c; refine Fin.lastCases ?_ (fun b ↦ ?_) c'
    · rw [hlast, hmsDiffusivity_last_last, hmsDiffusivity_last_last,
        show ∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a * u b =
            ∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T j i a b * u a * u b by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
            rw [hmsMomBlock_symm μ bulkCoeff R T i j a b]; ring,
        show (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 by
          by_cases h : i = j <;> simp [h, eq_comm]]
    · rw [hlast, hmsDiffusivity_last_mom, hmsDiffusivity_mom_last]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hmsMomBlock_symm μ bulkCoeff R T i j a b]
  · refine Fin.cases (by simp) (fun c' ↦ ?_) c; refine Fin.lastCases ?_ (fun b ↦ ?_) c'
    · rw [hlast, hmsDiffusivity_mom_last, hmsDiffusivity_last_mom]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hmsMomBlock_symm μ bulkCoeff R T i j a b]
    · rw [hmsDiffusivity_mom_mom, hmsDiffusivity_mom_mom]
      exact hmsMomBlock_symm μ bulkCoeff R T i j a b

private lemma hmsDiffusivity_mulVec_eq {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (μ κ bulkCoeff R T : ℝ) (i j : Fin d) (v : Fin (d + 2) → ℝ) :
    hmsDiffusivity u μ κ bulkCoeff R T i j *ᵥ v =
      consToFin
        (0, WithLp.toLp 2 (fun a : Fin d ↦
            ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b *
              (v b.castSucc.succ + u b * v (Fin.last (d + 1)))),
          (∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * u a *
              (v b.castSucc.succ + u b * v (Fin.last (d + 1)))) +
            κ * R * T ^ 2 * (if i = j then 1 else 0) * v (Fin.last (d + 1))) := by
  have hlast : (Fin.last d).succ = Fin.last (d + 1) := by ext; simp
  ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    hmsDiffusivity_zero_col, zero_mul, zero_add]
  refine Fin.cases ?_ (fun r' ↦ ?_) r
  · simp
  · refine Fin.lastCases ?_ (fun a ↦ ?_) r'
    · simp only [hlast, hmsDiffusivity_last_mom, hmsDiffusivity_last_last, consToFin_last_idx]
      rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm, add_mul,
        ← add_assoc]
      congr 1; simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · simp only [hlast, hmsDiffusivity_mom_last, hmsDiffusivity_mom_mom,
        consToFin_momentum_idx, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Global positive semidefiniteness $\sum_{i, j} g_i \cdot (\mathbf{K}_{ij} g_j) \ge 0$ of
`hmsDiffusivity` for $\mu \ge 0$, $c_{\mathrm{bulk}} \le 2 / d$, $\kappa \ge 0$, $R, T \ge 0$. -/
theorem hmsDiffusivity_quadForm_nonneg {d : ℕ} {μ κ bulkCoeff R T : ℝ}
    (hμ : 0 ≤ μ) (hbulk : bulkCoeff ≤ 2 / (d : ℝ)) (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (u : EuclideanSpace ℝ (Fin d)) (g : Fin d → Fin (d + 2) → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, g i ⬝ᵥ (hmsDiffusivity u μ κ bulkCoeff R T i j *ᵥ g j) := by
  let G : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a j ↦ g j a.castSucc.succ + u a * g j (Fin.last (d + 1))
  have hterm : ∀ i j : Fin d,
      g i ⬝ᵥ (hmsDiffusivity u μ κ bulkCoeff R T i j *ᵥ g j) =
        (∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * G a i * G b j) +
          κ * R * T ^ 2 * (if i = j then 1 else 0) *
            (g i (Fin.last (d + 1)) * g j (Fin.last (d + 1))) := fun i j ↦ by
    conv_lhs => rw [← consToFin_finToCons (g i)]
    rw [hmsDiffusivity_mulVec_eq, consToFin_dotProduct, consInner_def, PiLp.inner_apply,
      finToCons_energy]
    simp only [finToCons_momentum_apply, RCLike.inner_apply, conj_trivial, G, Matrix.of_apply]
    rw [mul_zero, zero_add, mul_add, ← add_assoc]; congr 1
    · simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · ring
  have hquad_mom :
      ∑ i : Fin d, ∑ j : Fin d,
          ∑ a : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * G a i * G b j =
        (R * T) * ∑ a : Fin d, ∑ i : Fin d, newtonianStress μ bulkCoeff G a i * G a i := by
    trans ∑ i : Fin d, ∑ a : Fin d,
        (∑ j : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * G b j) * G a i
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_hmsMomBlock_mul]; ring
  have hquad_heat :
      ∑ i : Fin d, ∑ j : Fin d,
          κ * R * T ^ 2 * (if i = j then (1 : ℝ) else 0) *
            (g i (Fin.last (d + 1)) * g j (Fin.last (d + 1))) =
        κ * R * T ^ 2 * ∑ i : Fin d, g i (Fin.last (d + 1)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  simp only [hterm, Finset.sum_add_distrib, hquad_mom, hquad_heat]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hR hT) (frobenius_contraction_newtonianStress_nonneg hμ hbulk G))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

/-- Exact viscous-flux recovery $\sum_j \mathbf{K}_{ij} (\partial_{x_j}\mathbf{w}) = \mathbf{F}_i^v$
for an ideal gas with Newtonian stress and Fourier heat conduction. -/
theorem sum_hmsDiffusivity_mulVec_eq_viscousFlux {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    (μ κ bulkCoeff : ℝ) (u : EuclideanSpace ℝ (Fin d)) (w0Grad gradT : Fin d → ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ∑ j : Fin d,
        hmsDiffusivity u μ κ bulkCoeff R T i j *ᵥ
          consToFin
            (entropyVarGradCol (1 / (R * T)) u w0Grad (fun k ↦ -gradT k / (R * T ^ 2)) gradU j) =
      consToFin
        (viscousFlux u (newtonianStress μ bulkCoeff gradU) (fun k ↦ -κ * gradT k) i) := by
  let gw : Fin d → Fin (d + 2) → ℝ := fun j ↦
    consToFin (entropyVarGradCol (1 / (R * T)) u w0Grad (fun k ↦ -gradT k / (R * T ^ 2)) gradU j)
  have hshift : ∀ j b : Fin d,
      gw j b.castSucc.succ + u b * gw j (Fin.last (d + 1)) = (1 / (R * T)) * gradU b j := by
    intro j b; simp only [gw, consToFin_momentum_idx, consToFin_last_idx,
      entropyVarGradCol_momentum_apply, entropyVarGradCol_energy]; ring
  have hmom : ∀ a : Fin d,
      ∑ j : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * ((1 / (R * T)) * gradU b j) =
        newtonianStress μ bulkCoeff gradU a i := fun a ↦ by
    rw [show ∑ j : Fin d, ∑ b : Fin d,
          hmsMomBlock μ bulkCoeff R T i j a b * ((1 / (R * T)) * gradU b j) =
        (1 / (R * T)) * ∑ j : Fin d, ∑ b : Fin d, hmsMomBlock μ bulkCoeff R T i j a b * gradU b j by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring,
      sum_hmsMomBlock_mul]
    field_simp [hR, hT]
  change ∑ j : Fin d, hmsDiffusivity u μ κ bulkCoeff R T i j *ᵥ gw j = _
  simp only [hmsDiffusivity_mulVec_eq, hshift]
  rw [← map_sum consToFin]
  apply congrArg consToFin
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext ?_ ?_)
  · ext a
    simp only [Prod.snd_sum, Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply,
      viscousFlux_momentum_apply]
    exact hmom a
  · simp only [Prod.snd_sum, viscousFlux_energy, Finset.sum_add_distrib]
    have h1 :
        ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
            hmsMomBlock μ bulkCoeff R T i j a b * u a * ((1 / (R * T)) * gradU b j) =
          ∑ a : Fin d, u a * newtonianStress μ bulkCoeff gradU a i := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hmom a, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 :
        ∑ j : Fin d, κ * R * T ^ 2 * (if i = j then (1 : ℝ) else 0) * gw j (Fin.last (d + 1)) =
          κ * gradT i := by
      simp [gw]; field_simp [hR, hT]
    rw [h1, h2]; ring

end ViscousDissipationHMS

/-! ### 6. Domain-Authentic 3D Witnesses (`Fin 3`, $\gamma = 7 / 5$) -/

section Witnesses

/-- Concrete 3D admissible air state ($\gamma = 7/5$, $\rho = 1$, $\mathbf{m} = (1, 0, 0)$,
$E = 3$, internal energy $5/2 > 0$, pressure $1 > 0$). -/
def sampleAirState3D : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (1, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), 3)

theorem sampleAirState3D_def :
    sampleAirState3D = (1, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), 3) := rfl

/-- `sampleAirState3D` belongs to `eulerAdmissibleSet 3`. -/
theorem sampleAirState3D_mem_eulerAdmissibleSet : sampleAirState3D ∈ eulerAdmissibleSet 3 := by
  rw [mem_eulerAdmissibleSet_iff, sampleAirState3D_def, PiLp.norm_single]; norm_num

/-- Non-vacuity witness for `strictConvexOn_tadmorEntropy` on 3D air ($\gamma = 7/5$). -/
theorem strictConvexOn_tadmorEntropy_witness_3D :
    let U₁ : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ := sampleAirState3D
    let U₂ : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ := (1, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), 5)
    tadmorEntropy (7 / 5) 1 1 ((1 / 2 : ℝ) • U₁ + (1 / 2 : ℝ) • U₂) <
      (1 / 2 : ℝ) * tadmorEntropy (7 / 5) 1 1 U₁ + (1 / 2 : ℝ) * tadmorEntropy (7 / 5) 1 1 U₂ := by
  intro U₁ U₂
  have hU₂ : U₂ ∈ eulerAdmissibleSet 3 := by
    rw [mem_eulerAdmissibleSet_iff]
    change 0 < (1 : ℝ) ∧ 0 < (5 : ℝ) - ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 / (2 * 1)
    rw [PiLp.norm_single]; norm_num
  have hne : U₁ ≠ U₂ := fun h ↦ by
    have hE := congrArg (fun V : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ ↦ V.2.2) h
    norm_num [U₁, U₂, sampleAirState3D_def] at hE
  simpa only [smul_eq_mul] using
    (strictConvexOn_tadmorEntropy (d := 3) (γ := 7 / 5) (ρRef := 1) (pRef := 1)
      (by norm_num) zero_lt_one zero_lt_one).2 sampleAirState3D_mem_eulerAdmissibleSet hU₂ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)

/-- Strictly positive 3D viscous entropy dissipation witness under Stokes' hypothesis
($c_{\mathrm{bulk}} = 2 / 3$) with pure shear velocity gradient and nonzero temperature gradient. -/
theorem viscous_entropy_dissipation_pos_witness_3D :
    let gradU : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
    0 < ∑ j : Fin 3,
      consInner
        (entropyVarGradCol (1 / (1 * 1)) (0 : EuclideanSpace ℝ (Fin 3)) (fun _ ↦ 0)
          (fun _ ↦ -1 / (1 * 1 ^ 2)) gradU j)
        (viscousFlux (0 : EuclideanSpace ℝ (Fin 3)) (newtonianStress 1 (2 / 3) gradU)
          (fun _ ↦ -(1 : ℝ) * 1) j) := by
  intro gradU; rw [sum_consInner_entropyVarGradCol_viscousFlux]
  have htr : gradU.trace = 0 := by simp [Matrix.trace, Matrix.diag, gradU]
  have hfrob : ∑ i : Fin 3, ∑ j : Fin 3, newtonianStress 1 (2 / 3) gradU i j * gradU i j = 1 := by
    simp [newtonianStress_apply, htr, Fin.sum_univ_three, gradU]
  rw [hfrob]; norm_num [Fin.sum_univ_three]

end Witnesses

end CompressibleEuler
