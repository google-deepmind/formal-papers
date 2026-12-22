module

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.LinearAlgebra.Matrix.BlockBorder

/-!
# Geometric Quasi-Linearization, Rusanov Invariant Domains, and Euler Flux Jacobian

Foundational theory of the Wu–Shu Geometric Quasi-Linearization (GQL) characterization of
the compressible Euler admissible state space, Guermond–Popov 1D Rusanov invariant-domain
preservation, and explicit real-diagonalizability of the multi-dimensional Euler flux Jacobian:

1. **Wu–Shu Geometric Quasi-Linearization (GQL)**:
   test states `gqlTestState v = ((1 / 2) * ‖v‖ ^ 2, -v, 1)`, exact quadratic-completion
   identity `consInner_gqlTestState_eq_internalEnergy`, GQL characterization
   `mem_eulerAdmissibleSet_iff_forall_gqlTestState`, and symmetric block-bordered matrix form
   `eulerStateBorderMatrix` via `Matrix.blockBorder`
   (`mem_eulerAdmissibleSet_iff_posDef_eulerStateBorderMatrix` for `[NeZero d]` and
   `mem_eulerAdmissibleSet_iff_fst_pos_and_posDef_eulerStateBorderMatrix` in general dimension
   `d : ℕ`).
2. **Guermond–Popov 1D Rusanov Invariant-Domain Theorem**:
   Rusanov intermediate state `eulerRusanovState`, exact algebraic identity
   `two_mul_internalEnergy_add_smul_eulerFlux`, sharp single-state wave-shifted admissibility
   `add_inv_smul_eulerFlux_mem_eulerAdmissibleSet` and
   `sub_inv_smul_eulerFlux_mem_eulerAdmissibleSet`, and invariant-domain preservation
   `eulerRusanovState_mem_eulerAdmissibleSet`.
3. **Multi-Dimensional Euler Flux Jacobian and Real-Diagonalizability**:
   explicit Fréchet Jacobian linear map `eulerFluxJac` and matrix `eulerFluxJacMatrix`, wave
   eigenvalues `eulerFluxJacEigvals` ($v_j - c$, $v_j$, $v_j + c$), explicit right and left
   eigenvector matrices `eulerFluxJacEigvecMatrix` and `eulerFluxJacLeftEigMatrix`, similarity
   diagonalization `eulerFluxJacMatrix_conj_eigvec`, `isRealDiagonalizable_eulerFluxJacMatrix`,
   characteristic polynomial and eigenvalue bounds `abs_eigenvalue_le_eulerFluxJac`, and affine
   matrix pencil diagonalizability `isRealDiagonalizable_smul_one_add_smul_eulerFluxJacMatrix`.
4. **Domain-Authentic 2D Witnesses (`Fin 2`, $\gamma = 5 / 3$)**:
   supersonic admissible witness `sampleSupersonicState2D`, Rusanov and diagonalizability
   witnesses, GQL vacuum-boundary separation witness `(0, 0, 1)`, and sub-CFL admissibility
   failure witness.

## Main declarations

- `CompressibleEuler.gqlTestState`, `CompressibleEuler.consInner_gqlTestState`,
  `CompressibleEuler.consInner_gqlTestState_eq_internalEnergy`,
  `CompressibleEuler.mem_eulerAdmissibleSet_iff_forall_gqlTestState`
- `CompressibleEuler.eulerStateBorderMatrix`,
  `CompressibleEuler.isSymm_eulerStateBorderMatrix`,
  `CompressibleEuler.schurComplementScalar_eulerStateBorderMatrix`,
  `CompressibleEuler.mem_eulerAdmissibleSet_iff_fst_pos_and_posDef_eulerStateBorderMatrix`,
  `CompressibleEuler.mem_eulerAdmissibleSet_iff_posDef_eulerStateBorderMatrix`
- `CompressibleEuler.eulerRusanovState`, `CompressibleEuler.eulerRusanovState_self`,
  `CompressibleEuler.two_mul_internalEnergy_add_smul_eulerFlux`,
  `CompressibleEuler.add_inv_smul_eulerFlux_mem_eulerAdmissibleSet`,
  `CompressibleEuler.sub_inv_smul_eulerFlux_mem_eulerAdmissibleSet`,
  `CompressibleEuler.eulerRusanovState_mem_eulerAdmissibleSet`
- `CompressibleEuler.eulerFluxJac`, `CompressibleEuler.hasFDerivAt_eulerFlux_eq_linearMap`,
  `CompressibleEuler.eulerFluxJacMatrix`, `CompressibleEuler.eulerFluxJacEigvals`,
  `CompressibleEuler.eulerFluxJacEigvecLin`, `CompressibleEuler.eulerFluxJacLeftEigLin`,
  `CompressibleEuler.eulerFluxJacEigvecMatrix`, `CompressibleEuler.eulerFluxJacLeftEigMatrix`,
  `CompressibleEuler.eulerFluxJacLeftEigMatrix_mul_eigvec`,
  `CompressibleEuler.isUnit_eulerFluxJacEigvecMatrix_det`,
  `CompressibleEuler.eulerFluxJacMatrix_conj_eigvec`,
  `CompressibleEuler.isRealDiagonalizable_eulerFluxJacMatrix`,
  `CompressibleEuler.isRoot_charpoly_eulerFluxJacMatrix_iff`,
  `CompressibleEuler.abs_eigenvalue_le_eulerFluxJac`,
  `CompressibleEuler.abs_eigenvalue_le_eulerFluxJac_of_mulVec`,
  `CompressibleEuler.smul_one_add_smul_eulerFluxJacMatrix_conj`,
  `CompressibleEuler.isRealDiagonalizable_smul_one_add_smul_eulerFluxJacMatrix`
- `CompressibleEuler.sampleSupersonicState2D`, `CompressibleEuler.gql_vacuum_boundary_witness_2D`,
  `CompressibleEuler.rusanov_sub_cfl_failure_witness_2D`

## References

* Gauthier Wissocq, Yongle Liu, Rémi Abgrall, *A positive- and bound-preserving vectorial
  lattice Boltzmann method in two dimensions*, arXiv:2411.15001 (2024) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### 1. Wu–Shu Geometric Quasi-Linearization (GQL) Characterization -/

section GQLCharacterization

/-- Wu–Shu GQL test vector $\boldsymbol{\xi}(\mathbf{v}) = (\frac{1}{2}\|\mathbf{v}\|^2,
-\mathbf{v}, 1) \in \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}$ parametrized by velocity
$\mathbf{v} \in \mathbb{R}^d$. -/
def gqlTestState {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  ((1 / 2 : ℝ) * ‖v‖ ^ 2, -v, 1)

theorem gqlTestState_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    gqlTestState v = ((1 / 2 : ℝ) * ‖v‖ ^ 2, -v, 1) := rfl

@[simp, grind =]
theorem gqlTestState_fst {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (gqlTestState v).1 = (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

@[simp, grind =]
theorem gqlTestState_momentum {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (gqlTestState v).2.1 = -v := rfl

@[simp, grind =]
theorem gqlTestState_energy {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (gqlTestState v).2.2 = 1 := rfl

@[simp, grind =]
theorem gqlTestState_zero {d : ℕ} :
    gqlTestState (0 : EuclideanSpace ℝ (Fin d)) = (0, 0, 1) := by
  simp [gqlTestState_def]

/-- Expansion of the canonical state pairing $\langle \mathbf{U}, \boldsymbol{\xi}(\mathbf{v})
\rangle$. -/
theorem consInner_gqlTestState {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    consInner U (gqlTestState v) =
      (1 / 2 : ℝ) * U.1 * ‖v‖ ^ 2 - inner ℝ U.2.1 v + U.2.2 := by
  rw [consInner_def, gqlTestState_fst, gqlTestState_momentum, gqlTestState_energy, inner_neg_right]
  ring

/-- Exact GQL square-completion identity: for any conservative state $\mathbf{U} = (\rho,
\mathbf{m}, E)$ with $\rho \ne 0$,
$\langle \mathbf{U}, \boldsymbol{\xi}(\mathbf{v})\rangle = I(\mathbf{U}) +
\frac{1}{2}\rho\|\mathbf{u}(\mathbf{U}) - \mathbf{v}\|^2$. -/
theorem consInner_gqlTestState_eq_internalEnergy {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    consInner U (gqlTestState v) =
      internalEnergyOfCons U + (1 / 2 : ℝ) * U.1 * ‖velocityOfCons U - v‖ ^ 2 := by
  rw [consInner_gqlTestState, internalEnergyOfCons_def, kineticEnergyOfCons_def,
    norm_sub_sq_real, velocityOfCons_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    real_inner_smul_left]
  field_simp [hρ]
  ring

/-- Evaluating $\langle \mathbf{U}, \boldsymbol{\xi}(\mathbf{v})\rangle$ at the fluid velocity
$\mathbf{v} = \mathbf{u}(\mathbf{U})$ recovers the volumetric internal energy $I(\mathbf{U})$
whenever $\rho \ne 0$. -/
theorem consInner_gqlTestState_velocityOfCons {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    consInner U (gqlTestState (velocityOfCons U)) = internalEnergyOfCons U := by
  rw [consInner_gqlTestState_eq_internalEnergy hρ, sub_self, norm_zero, sq, mul_zero, mul_zero,
    add_zero]

/-- **Wu–Shu Geometric Quasi-Linearization (GQL) characterization**:
a conservative state $\mathbf{U} = (\rho, \mathbf{m}, E)$ belongs to `eulerAdmissibleSet d` iff
$\rho > 0$ and $\langle \mathbf{U}, \boldsymbol{\xi}(\mathbf{v})\rangle > 0$ for every
$\mathbf{v} \in \mathbb{R}^d$. -/
theorem mem_eulerAdmissibleSet_iff_forall_gqlTestState {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerAdmissibleSet d ↔
      0 < U.1 ∧ ∀ v : EuclideanSpace ℝ (Fin d), 0 < consInner U (gqlTestState v) := by
  rw [mem_eulerAdmissibleSet_iff, ← kineticEnergyOfCons_def, ← internalEnergyOfCons_def]
  constructor
  · rintro ⟨hρ, hI⟩
    refine ⟨hρ, fun v ↦ ?_⟩
    rw [consInner_gqlTestState_eq_internalEnergy hρ.ne' v]
    have hkin : 0 ≤ (1 / 2 : ℝ) * U.1 * ‖velocityOfCons U - v‖ ^ 2 := by positivity
    linarith
  · rintro ⟨hρ, hv⟩
    refine ⟨hρ, ?_⟩
    have h0 := hv (velocityOfCons U)
    rwa [consInner_gqlTestState_velocityOfCons hρ.ne'] at h0

/-- Symmetric block-bordered $(d + 1) \times (d + 1)$ matrix representing the GQL quadratic form of
$\mathbf{U} = (\rho, \mathbf{m}, E)$:
$\begin{pmatrix} \rho \mathbf{I}_d & -\mathbf{m} \\ -\mathbf{m}^{\mathsf{T}} & 2E \end{pmatrix}$. -/
def eulerStateBorderMatrix {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.blockBorder (U.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun i ↦ -U.2.1 i) (2 * U.2.2)

theorem eulerStateBorderMatrix_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerStateBorderMatrix U =
      Matrix.blockBorder (U.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun i ↦ -U.2.1 i) (2 * U.2.2) :=
  rfl

@[simp, grind =]
theorem eulerStateBorderMatrix_apply_inl_inl {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
    (i j : Fin d) :
    eulerStateBorderMatrix U (Sum.inl i) (Sum.inl j) =
      if i = j then U.1 else 0 := by
  rw [eulerStateBorderMatrix_def, Matrix.blockBorder_apply_inl_inl, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
theorem eulerStateBorderMatrix_apply_inl_inr {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
    (i : Fin d) (j : Unit) :
    eulerStateBorderMatrix U (Sum.inl i) (Sum.inr j) = -U.2.1 i := by
  rw [eulerStateBorderMatrix_def, Matrix.blockBorder_apply_inl_inr]

@[simp, grind =]
theorem eulerStateBorderMatrix_apply_inr_inl {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
    (i : Unit) (j : Fin d) :
    eulerStateBorderMatrix U (Sum.inr i) (Sum.inl j) = -U.2.1 j := by
  rw [eulerStateBorderMatrix_def, Matrix.blockBorder_apply_inr_inl]

@[simp, grind =]
theorem eulerStateBorderMatrix_apply_inr_inr {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
    (i j : Unit) :
    eulerStateBorderMatrix U (Sum.inr i) (Sum.inr j) = 2 * U.2.2 := by
  rw [eulerStateBorderMatrix_def, Matrix.blockBorder_apply_inr_inr]

/-- Symmetry of `eulerStateBorderMatrix U`. -/
theorem isSymm_eulerStateBorderMatrix {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerStateBorderMatrix U).IsSymm := by
  rw [eulerStateBorderMatrix_def, Matrix.isSymm_blockBorder_iff]
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- Quadratic-form bridge between `eulerStateBorderMatrix U` and `consInner U (gqlTestState v)`. -/
theorem dotProduct_eulerStateBorderMatrix_mulVec_eq_two_mul_consInner {d : ℕ}
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Sum.elim v.ofLp (fun _ ↦ (1 : ℝ)) ⬝ᵥ
        (eulerStateBorderMatrix U *ᵥ Sum.elim v.ofLp (fun _ ↦ 1)) =
      2 * consInner U (gqlTestState v) := by
  rw [eulerStateBorderMatrix_def, Matrix.dotProduct_blockBorder_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hinner : (fun i : Fin d ↦ -U.2.1 i) ⬝ᵥ v.ofLp = -inner ℝ U.2.1 v := by
    rw [PiLp.inner_apply]
    simp [dotProduct, Finset.sum_neg_distrib, mul_comm]
  rw [hnorm, hinner, consInner_gqlTestState]
  ring

private lemma inv_smul_one {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    (ρ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = ρ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- The scalar Schur complement of the leading $\rho \mathbf{I}_d$ block in
`eulerStateBorderMatrix U` equals $2 I(\mathbf{U})$ whenever $\rho \ne 0$. -/
theorem schurComplementScalar_eulerStateBorderMatrix {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    Matrix.schurComplementScalar (U.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun i ↦ -U.2.1 i)
        (2 * U.2.2) =
      2 * internalEnergyOfCons U := by
  rw [Matrix.schurComplementScalar_def, inv_smul_one hρ, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, internalEnergyOfCons_def, kineticEnergyOfCons_def]
  have hsq : (fun i : Fin d ↦ -U.2.1 i) ⬝ᵥ (fun i : Fin d ↦ -U.2.1 i) = ‖U.2.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [hsq]
  field_simp [hρ]

private lemma posDef_smul_one {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hHerm : (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i, hi⟩
  have hdot : 0 < x ⬝ᵥ x := by
    rw [dotProduct]
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hi) ?_
    simpa only [sq] using Finset.single_le_sum (f := fun j : Fin d ↦ x j * x j)
      (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
  exact mul_pos hρ hdot

/-- Dimension-free matrix GQL characterization: `U ∈ eulerAdmissibleSet d` iff `0 < U.1` and
`eulerStateBorderMatrix U` is positive definite. -/
theorem mem_eulerAdmissibleSet_iff_fst_pos_and_posDef_eulerStateBorderMatrix {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerAdmissibleSet d ↔ 0 < U.1 ∧ (eulerStateBorderMatrix U).PosDef := by
  rw [mem_eulerAdmissibleSet_iff, ← kineticEnergyOfCons_def, ← internalEnergyOfCons_def,
    eulerStateBorderMatrix_def, Matrix.posDef_blockBorder_iff]
  constructor
  · rintro ⟨hρ, hI⟩
    refine ⟨hρ, posDef_smul_one hρ, ?_⟩
    rw [schurComplementScalar_eulerStateBorderMatrix hρ.ne']
    linarith
  · rintro ⟨hρ, _, hschur⟩
    rw [schurComplementScalar_eulerStateBorderMatrix hρ.ne'] at hschur
    exact ⟨hρ, by linarith⟩

/-- Matrix GQL characterization for `d > 0` (`[NeZero d]`): `U ∈ eulerAdmissibleSet d` iff
`eulerStateBorderMatrix U` is positive definite. -/
theorem mem_eulerAdmissibleSet_iff_posDef_eulerStateBorderMatrix {d : ℕ} [NeZero d]
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerAdmissibleSet d ↔ (eulerStateBorderMatrix U).PosDef := by
  rw [mem_eulerAdmissibleSet_iff_fst_pos_and_posDef_eulerStateBorderMatrix]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hdiag := h.diag_pos (i := Sum.inl (0 : Fin d))
  simpa using hdiag

end GQLCharacterization

/-! ### 2. Guermond–Popov 1D Rusanov Invariant-Domain Theorem -/

section RusanovInvariantDomain

/-- Rusanov / Lax–Friedrichs 1D intermediate state in spatial direction `j : Fin d`:
$\overline{\mathbf{U}}_{LR} = \frac{1}{2}(\mathbf{U}_L + \mathbf{U}_R) - \frac{1}{2 c}
(\mathbf{F}_j(\mathbf{U}_R) - \mathbf{F}_j(\mathbf{U}_L))$. -/
def eulerRusanovState {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (1 / 2 : ℝ) • (UL + UR) - (1 / (2 * c)) • (eulerFlux γ j UR - eulerFlux γ j UL)

theorem eulerRusanovState_def {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerRusanovState γ c j UL UR =
      (1 / 2 : ℝ) • (UL + UR) - (1 / (2 * c)) • (eulerFlux γ j UR - eulerFlux γ j UL) := rfl

@[simp, grind =]
theorem eulerRusanovState_fst {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerRusanovState γ c j UL UR).1 =
      (1 / 2 : ℝ) * (UL.1 + UR.1) - (1 / (2 * c)) * (UR.2.1 j - UL.2.1 j) := by
  simp [eulerRusanovState_def, eulerFlux_fst]
  ring

@[simp, grind =]
theorem eulerRusanovState_momentum {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerRusanovState γ c j UL UR).2.1 =
      (1 / 2 : ℝ) • (UL.2.1 + UR.2.1) -
        (1 / (2 * c)) •
          ((velocityOfCons UR j • UR.2.1 +
              eulerPressureOfCons γ UR • EuclideanSpace.single j (1 : ℝ)) -
            (velocityOfCons UL j • UL.2.1 +
              eulerPressureOfCons γ UL • EuclideanSpace.single j (1 : ℝ))) := by
  simp [eulerRusanovState_def, eulerFlux_momentum]

@[simp, grind =]
theorem eulerRusanovState_energy {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerRusanovState γ c j UL UR).2.2 =
      (1 / 2 : ℝ) * (UL.2.2 + UR.2.2) -
        (1 / (2 * c)) *
          ((UR.2.2 + eulerPressureOfCons γ UR) * velocityOfCons UR j -
            (UL.2.2 + eulerPressureOfCons γ UL) * velocityOfCons UL j) := by
  simp [eulerRusanovState_def, eulerFlux_energy]
  ring

@[simp, grind =]
theorem eulerRusanovState_self {d : ℕ} (γ c : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerRusanovState γ c j U U = U := by
  rw [eulerRusanovState_def, sub_self, smul_zero, sub_zero, ← two_smul ℝ U, smul_smul]
  norm_num

/-- Midpoint decomposition of `eulerRusanovState` into forward and backward wave-shifted
states: $\overline{\mathbf{U}}_{LR} = \frac{1}{2}(\mathbf{U}_L + c^{-1}\mathbf{F}_j(\mathbf{U}_L))
+ \frac{1}{2}(\mathbf{U}_R - c^{-1}\mathbf{F}_j(\mathbf{U}_R))$. -/
theorem eulerRusanovState_eq_midpoint {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerRusanovState γ c j UL UR =
      (1 / 2 : ℝ) • (UL + c⁻¹ • eulerFlux γ j UL) +
        (1 / 2 : ℝ) • (UR - c⁻¹ • eulerFlux γ j UR) := by
  rw [eulerRusanovState_def]
  have hc : 1 / (2 * c) = (1 / 2 : ℝ) * c⁻¹ := by ring
  rw [hc]
  ext i <;> simp [sub_eq_add_neg, smul_add, smul_smul] <;> ring

/-- Exact algebraic internal-energy identity for the wave-shifted state
$\mathbf{U} + s\,\mathbf{F}_j(\mathbf{U})$ whenever $\rho \ne 0$:
\[
  2\rho_s E_s - \|\mathbf{m}_s\|^2
  = 2\rho\,I(\mathbf{U})\,(1 + s u_j)^2 - p(\mathbf{U})^2 s^2.
\] -/
theorem two_mul_internalEnergy_add_smul_eulerFlux {d : ℕ} (γ s : ℝ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    2 * (U + s • eulerFlux γ j U).1 * (U + s • eulerFlux γ j U).2.2 -
        ‖(U + s • eulerFlux γ j U).2.1‖ ^ 2 =
      2 * U.1 * internalEnergyOfCons U * (1 + s * velocityOfCons U j) ^ 2 -
        eulerPressureOfCons γ U ^ 2 * s ^ 2 := by
  let u := velocityOfCons U
  let p := eulerPressureOfCons γ U
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hm_eq : U.2.1 = U.1 • u := (smul_velocityOfCons hρ).symm
  have hmj : U.2.1 j = U.1 * u j := by
    rw [velocityOfCons_apply]; field_simp [hρ]
  have hE : U.2.2 = internalEnergyOfCons U + ‖U.2.1‖ ^ 2 / (2 * U.1) := by
    rw [internalEnergyOfCons_def, kineticEnergyOfCons_def]; ring
  have hfst : (U + s • eulerFlux γ j U).1 = U.1 * (1 + s * u j) := by
    simp [eulerFlux_fst, hmj]; ring
  have henergy : (U + s • eulerFlux γ j U).2.2 =
      U.2.2 * (1 + s * u j) + s * p * u j := by
    simp [eulerFlux_energy, velocityOfCons_apply, u, p]; ring
  have hmom : (U + s • eulerFlux γ j U).2.1 = (1 + s * u j) • U.2.1 + (s * p) • ej := by
    rw [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, eulerFlux_momentum]
    simp only [smul_add, smul_smul, add_smul, one_smul, velocityOfCons_apply, u, p, ej]
    rw [add_assoc]
  have hnorm_sq : ‖(U + s • eulerFlux γ j U).2.1‖ ^ 2 =
      (1 + s * u j) ^ 2 * ‖U.2.1‖ ^ 2 + 2 * (1 + s * u j) * (s * p) * U.2.1 j +
        (s * p) ^ 2 := by
    rw [hmom, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, PiLp.norm_single, norm_one, one_pow, mul_one,
      real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    ring
  rw [hfst, henergy, hnorm_sq, hE, hmj]
  field_simp [hρ]
  ring

private lemma add_smul_eulerFlux_mem_eulerAdmissibleSet {d : ℕ} {γ c s : ℝ} {j : Fin d}
    (hγ : 1 < γ) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (hc : |velocityOfCons U j| +
      Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ≤ c)
    (hs : |s| = c⁻¹) :
    U + s • eulerFlux γ j U ∈ eulerAdmissibleSet d := by
  have hρ : 0 < U.1 := hU.1
  have hI : 0 < internalEnergyOfCons U := internalEnergyOfCons_pos hU
  have hp : 0 < eulerPressureOfCons γ U := eulerPressureOfCons_pos hγ hU
  set a := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
  have ha2 : a ^ 2 = polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U) := by
    dsimp only [a]
    exact Real.sq_sqrt (by rw [polytropicSoundSpeedSq_def]; positivity)
  have ha_pos : 0 < a := by
    dsimp only [a]
    rw [Real.sqrt_pos, polytropicSoundSpeedSq_def]
    positivity
  have hc_pos : 0 < c := by linarith [abs_nonneg (velocityOfCons U j)]
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, abs_zero] at hs
    exact (inv_pos.mpr hc_pos).ne' hs.symm
  have hfactor : a * |s| ≤ 1 + s * velocityOfCons U j := by
    have h1 : |s * velocityOfCons U j| ≤ |velocityOfCons U j| * c⁻¹ := by
      rw [abs_mul, hs]; ring_nf; rfl
    have h2 : |velocityOfCons U j| * c⁻¹ + a * c⁻¹ ≤ 1 := by
      rw [← add_mul, ← div_eq_mul_inv]
      exact (div_le_one hc_pos).mpr hc
    have hneg : -|s * velocityOfCons U j| ≤ s * velocityOfCons U j := neg_abs_le _
    rw [hs]
    linarith
  have hfactor_pos : 0 < 1 + s * velocityOfCons U j := lt_of_lt_of_le (by positivity) hfactor
  have hfst_pos : 0 < (U + s • eulerFlux γ j U).1 := by
    have hmj : U.2.1 j = U.1 * velocityOfCons U j := by
      rw [velocityOfCons_apply]; field_simp [hρ.ne']
    have heq : (U + s • eulerFlux γ j U).1 = U.1 * (1 + s * velocityOfCons U j) := by
      change U.1 + s * (eulerFlux γ j U).1 = _
      rw [eulerFlux_fst, hmj]
      ring
    rw [heq]
    exact mul_pos hρ hfactor_pos
  have hsq : a ^ 2 * s ^ 2 ≤ (1 + s * velocityOfCons U j) ^ 2 := by
    have hmul : (a * |s|) ^ 2 ≤ (1 + s * velocityOfCons U j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfactor 2
    rwa [mul_pow, sq_abs] at hmul
  have hdiff_pos : 0 < 2 * (U + s • eulerFlux γ j U).1 * (U + s • eulerFlux γ j U).2.2 -
      ‖(U + s • eulerFlux γ j U).2.1‖ ^ 2 := by
    rw [two_mul_internalEnergy_add_smul_eulerFlux γ s j hρ.ne']
    have h2 : 2 * U.1 * internalEnergyOfCons U * (a ^ 2 * s ^ 2) ≤
        2 * U.1 * internalEnergyOfCons U * (1 + s * velocityOfCons U j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hstrict : 0 < 2 * U.1 * internalEnergyOfCons U * (a ^ 2 * s ^ 2) -
        eulerPressureOfCons γ U ^ 2 * s ^ 2 := by
      rw [ha2, polytropicSoundSpeedSq_def, eulerPressureOfCons_eq_mul_internalEnergyOfCons]
      have hrem : 2 * U.1 * internalEnergyOfCons U *
            (γ * ((γ - 1) * internalEnergyOfCons U) / U.1 * s ^ 2) -
            ((γ - 1) * internalEnergyOfCons U) ^ 2 * s ^ 2 =
          (γ - 1) * (γ + 1) * internalEnergyOfCons U ^ 2 * s ^ 2 := by
        field_simp [hρ.ne']; ring
      rw [hrem]
      have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
      have hγp : 0 < γ + 1 := by linarith
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
      positivity
    linarith
  rw [mem_eulerAdmissibleSet_iff]
  refine ⟨hfst_pos, ?_⟩
  rw [sub_pos, div_lt_iff₀ (mul_pos two_pos hfst_pos)]
  linarith

/-- Sharp single-state forward wave-shift admissibility:
for $\gamma > 1$, $\mathbf{U} \in \mathcal{G}_d$, and $c \ge |u_j(\mathbf{U})| + a(\mathbf{U})$,
$\mathbf{U} + c^{-1}\mathbf{F}_j(\mathbf{U}) \in \mathcal{G}_d$. -/
theorem add_inv_smul_eulerFlux_mem_eulerAdmissibleSet {d : ℕ} {γ c : ℝ} {j : Fin d}
    (hγ : 1 < γ) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (hc : |velocityOfCons U j| +
      Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ≤ c) :
    U + c⁻¹ • eulerFlux γ j U ∈ eulerAdmissibleSet d := by
  have ha_pos : 0 < Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
    rw [Real.sqrt_pos, polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (eulerPressureOfCons_pos hγ hU)) hU.1
  have hc_pos : 0 < c := by linarith [abs_nonneg (velocityOfCons U j)]
  exact add_smul_eulerFlux_mem_eulerAdmissibleSet hγ hU hc (abs_of_pos (inv_pos.mpr hc_pos))

/-- Sharp single-state backward wave-shift admissibility:
for $\gamma > 1$, $\mathbf{U} \in \mathcal{G}_d$, and $c \ge |u_j(\mathbf{U})| + a(\mathbf{U})$,
$\mathbf{U} - c^{-1}\mathbf{F}_j(\mathbf{U}) \in \mathcal{G}_d$. -/
theorem sub_inv_smul_eulerFlux_mem_eulerAdmissibleSet {d : ℕ} {γ c : ℝ} {j : Fin d}
    (hγ : 1 < γ) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (hc : |velocityOfCons U j| +
      Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ≤ c) :
    U - c⁻¹ • eulerFlux γ j U ∈ eulerAdmissibleSet d := by
  have ha_pos : 0 < Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
    rw [Real.sqrt_pos, polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (eulerPressureOfCons_pos hγ hU)) hU.1
  have hc_pos : 0 < c := by linarith [abs_nonneg (velocityOfCons U j)]
  rw [sub_eq_add_neg, ← neg_smul]
  exact add_smul_eulerFlux_mem_eulerAdmissibleSet hγ hU hc
    (by rw [abs_neg, abs_of_pos (inv_pos.mpr hc_pos)])

/-- **Guermond–Popov 1D Rusanov Invariant-Domain Theorem**:
whenever $\gamma > 1$, $\mathbf{U}_L, \mathbf{U}_R \in \mathcal{G}_d$, and the Rusanov wave
speed $c$ satisfies $c \ge |u_j(\mathbf{U}_L)| + a(\mathbf{U}_L)$ and
$c \ge |u_j(\mathbf{U}_R)| + a(\mathbf{U}_R)$, the intermediate Rusanov state
`eulerRusanovState γ c j UL UR` belongs to `eulerAdmissibleSet d`. -/
theorem eulerRusanovState_mem_eulerAdmissibleSet {d : ℕ} {γ c : ℝ} {j : Fin d}
    (hγ : 1 < γ) {UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hUL : UL ∈ eulerAdmissibleSet d) (hUR : UR ∈ eulerAdmissibleSet d)
    (hcL : |velocityOfCons UL j| +
      Real.sqrt (polytropicSoundSpeedSq γ UL.1 (eulerPressureOfCons γ UL)) ≤ c)
    (hcR : |velocityOfCons UR j| +
      Real.sqrt (polytropicSoundSpeedSq γ UR.1 (eulerPressureOfCons γ UR)) ≤ c) :
    eulerRusanovState γ c j UL UR ∈ eulerAdmissibleSet d := by
  rw [eulerRusanovState_eq_midpoint]
  exact (convex_eulerAdmissibleSet d)
    (add_inv_smul_eulerFlux_mem_eulerAdmissibleSet hγ hUL hcL)
    (sub_inv_smul_eulerFlux_mem_eulerAdmissibleSet hγ hUR hcR)
    (by norm_num) (by norm_num) (by norm_num)

end RusanovInvariantDomain

/-! ### 3. Multi-Dimensional Euler Flux Jacobian Matrix and Real-Diagonalizability -/

section FluxJacobian

/-- Explicit linear map $D\mathbf{F}_j(\mathbf{U})$ representing the Fréchet derivative of the
inviscid Euler flux `eulerFlux γ j` on $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}$ at a
conservative state $\mathbf{U} = (\rho, \mathbf{m}, E)$ ($\rho \ne 0$). -/
def eulerFluxJac {d : ℕ} (γ : ℝ) (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun V :=
    let v := velocityOfCons U
    let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
    let dp := (γ - 1) * consInner (gqlTestState v) V
    let momJump := V.2.1 j - v j * V.1
    (V.2.1 j,
      momJump • v + v j • V.2.1 + dp • EuclideanSpace.single j (1 : ℝ),
      (V.2.2 + dp) * v j + H * momJump)
  map_add' V W := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, consInner_add_right]
      module
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, consInner_add_right]
      ring
  map_smul' r V := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, consInner_smul_right,
        RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, consInner_smul_right,
        RingHom.id_apply]
      ring

theorem eulerFluxJac_def {d : ℕ} (γ : ℝ) (j : Fin d) (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJac γ j U V =
      let v := velocityOfCons U
      let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
      let dp := (γ - 1) * consInner (gqlTestState v) V
      let momJump := V.2.1 j - v j * V.1
      (V.2.1 j,
        momJump • v + v j • V.2.1 + dp • EuclideanSpace.single j (1 : ℝ),
        (V.2.2 + dp) * v j + H * momJump) := rfl

@[simp, grind =]
theorem eulerFluxJac_fst {d : ℕ} (γ : ℝ) (j : Fin d)
    (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerFluxJac γ j U V).1 = V.2.1 j := rfl

@[simp, grind =]
theorem eulerFluxJac_momentum {d : ℕ} (γ : ℝ) (j : Fin d)
    (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerFluxJac γ j U V).2.1 =
      (V.2.1 j - velocityOfCons U j * V.1) • velocityOfCons U +
        velocityOfCons U j • V.2.1 +
        ((γ - 1) * consInner (gqlTestState (velocityOfCons U)) V) •
          EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem eulerFluxJac_energy {d : ℕ} (γ : ℝ) (j : Fin d)
    (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerFluxJac γ j U V).2.2 =
      (V.2.2 + (γ - 1) * consInner (gqlTestState (velocityOfCons U)) V) * velocityOfCons U j +
        ((U.2.2 + eulerPressureOfCons γ U) / U.1) * (V.2.1 j - velocityOfCons U j * V.1) := rfl

/-- Exact match between the Fréchet derivative `hasFDerivAt_eulerFlux` and `eulerFluxJac γ j U`
at any conservative state $\mathbf{U} = (\rho, \mathbf{m}, E)$ with $\rho \ne 0$. -/
theorem hasFDerivAt_eulerFlux_eq_linearMap {d : ℕ} (γ : ℝ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    ∃ DF : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ),
      HasFDerivAt (eulerFlux γ j) DF U ∧ DF.toLinearMap = eulerFluxJac γ j U := by
  rcases hasFDerivAt_eulerFlux γ j hρ with ⟨DF, hDF, hDF_apply⟩
  refine ⟨DF, hDF, LinearMap.ext fun V ↦ ?_⟩
  rcases hDF_apply V with ⟨h1, hm, he⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (DF V).1 = _
    rw [h1, eulerFluxJac_fst]
  · change (DF V).2.1 = _
    rw [hm, eulerFluxJac_momentum, gqlTestState_def]
    congr 2
    · rw [← smul_velocityOfCons hρ, smul_smul]
      congr 1
      rw [smul_velocityOfCons hρ, velocityOfCons_apply]
      field_simp [hρ]
    · rw [velocityOfCons_apply]
  · change (DF V).2.2 = _
    rw [he, eulerFluxJac_energy, gqlTestState_def, velocityOfCons_apply]
    field_simp [hρ]

/-- The $(d + 2) \times (d + 2)$ matrix representation of `eulerFluxJac γ j U` under the
coordinate isomorphism `consToFin` / `finToCons`. -/
def eulerFluxJacMatrix {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  LinearMap.toMatrix'
    (consToFin.toLinearMap.comp ((eulerFluxJac γ j U).comp finToCons.toLinearMap))

theorem eulerFluxJacMatrix_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacMatrix γ j U =
      LinearMap.toMatrix'
        (consToFin.toLinearMap.comp ((eulerFluxJac γ j U).comp finToCons.toLinearMap)) := rfl

@[simp, grind =]
theorem eulerFluxJacMatrix_mulVec {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (w : Fin (d + 2) → ℝ) :
    eulerFluxJacMatrix γ j U *ᵥ w = consToFin (eulerFluxJac γ j U (finToCons w)) := by
  rw [eulerFluxJacMatrix_def, LinearMap.toMatrix'_mulVec]
  rfl

/-- Characteristic wave eigenvalues of `eulerFluxJacMatrix γ j U`:
$0 \mapsto u_j - c$, $k.\mathrm{castSucc}.\mathrm{succ} \mapsto u_j$ ($k \in \mathrm{Fin}\,d$),
and $\mathrm{Fin.last}(d + 1) \mapsto u_j + c$, where
$c = \sqrt{\gamma p(\mathbf{U}) / \rho}$. -/
def eulerFluxJacEigvals {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : Fin (d + 2) → ℝ :=
  consToFin
    (velocityOfCons U j - Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)),
      WithLp.toLp 2 (fun _ : Fin d ↦ velocityOfCons U j),
      velocityOfCons U j + Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)))

theorem eulerFluxJacEigvals_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvals γ j U =
      consToFin
        (velocityOfCons U j - Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)),
          WithLp.toLp 2 (fun _ : Fin d ↦ velocityOfCons U j),
          velocityOfCons U j +
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) := rfl

@[simp, grind =]
theorem eulerFluxJacEigvals_zero {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvals γ j U 0 =
      velocityOfCons U j - Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
  rw [eulerFluxJacEigvals_def, consToFin_zero_idx]

@[simp, grind =]
theorem eulerFluxJacEigvals_momentum {d : ℕ} (γ : ℝ) (j k : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvals γ j U k.castSucc.succ = velocityOfCons U j := by
  rw [eulerFluxJacEigvals_def, consToFin_momentum_idx]

@[simp, grind =]
theorem eulerFluxJacEigvals_last {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvals γ j U (Fin.last (d + 1)) =
      velocityOfCons U j + Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
  rw [eulerFluxJacEigvals_def, consToFin_last_idx]

/-- Right eigenvector linear map on $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}$, sending
wave-mode coordinates $(a_0, \mathbf{a}, a_{d+1})$ to the conservative perturbation
$a_0 \mathbf{r}_0 + a_j \mathbf{r}_j + \sum_{k \ne j} a_k \mathbf{r}_k +
a_{d+1} \mathbf{r}_{d+1}$. -/
def eulerFluxJacEigvecLin {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun A :=
    let v := velocityOfCons U
    let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
    let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
    let K := (1 / 2 : ℝ) * ‖v‖ ^ 2
    let ej := EuclideanSpace.single j (1 : ℝ)
    (A.1 + A.2.1 j + A.2.2,
      (A.1 + A.2.1 j + A.2.2) • v + A.2.1 + (c * (A.2.2 - A.1) - A.2.1 j) • ej,
      (A.1 + A.2.2) * H + c * v j * (A.2.2 - A.1) + A.2.1 j * (K - v j) +
        inner ℝ A.2.1 v)
  map_add' A B := by
    refine Prod.ext (by simp; ring) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
      module
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, inner_add_left]
      ring
  map_smul' r A := by
    refine Prod.ext (by simp; ring) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        real_inner_smul_left]
      ring

theorem eulerFluxJacEigvecLin_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (U A : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvecLin γ j U A =
      let v := velocityOfCons U
      let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
      let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
      let K := (1 / 2 : ℝ) * ‖v‖ ^ 2
      let ej := EuclideanSpace.single j (1 : ℝ)
      (A.1 + A.2.1 j + A.2.2,
        (A.1 + A.2.1 j + A.2.2) • v + A.2.1 + (c * (A.2.2 - A.1) - A.2.1 j) • ej,
        (A.1 + A.2.2) * H + c * v j * (A.2.2 - A.1) + A.2.1 j * (K - v j) +
          inner ℝ A.2.1 v) := rfl

/-- Left eigenvector (characteristic projection) linear map on $\mathbb{R} \times \mathbb{R}^d
\times \mathbb{R}$, inverse to `eulerFluxJacEigvecLin γ j U` on `eulerAdmissibleSet d` when
$\gamma > 1$. -/
def eulerFluxJacLeftEigLin {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun W :=
    let v := velocityOfCons U
    let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
    let dp := (γ - 1) * consInner (gqlTestState v) W
    let momJump := W.2.1 j - v j * W.1
    let ej := EuclideanSpace.single j (1 : ℝ)
    (dp / (2 * c ^ 2) - momJump / (2 * c),
      W.2.1 - W.1 • v + (W.1 - dp / c ^ 2 - momJump) • ej,
      dp / (2 * c ^ 2) + momJump / (2 * c))
  map_add' V W := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, consInner_add_right]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, consInner_add_right]
      rw [show (γ - 1) * (consInner (gqlTestState (velocityOfCons U)) V +
          consInner (gqlTestState (velocityOfCons U)) W) /
          Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ^ 2 =
          (γ - 1) * consInner (gqlTestState (velocityOfCons U)) V /
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ^ 2 +
          (γ - 1) * consInner (gqlTestState (velocityOfCons U)) W /
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ^ 2 by ring]
      module
    · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, consInner_add_right]
      ring
  map_smul' r W := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, consInner_smul_right,
        RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, consInner_smul_right,
        RingHom.id_apply]
      rw [show (γ - 1) * (r * consInner (gqlTestState (velocityOfCons U)) W) /
          Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ^ 2 =
          r * ((γ - 1) * consInner (gqlTestState (velocityOfCons U)) W /
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ^ 2) by ring]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, consInner_smul_right,
        RingHom.id_apply]
      ring

theorem eulerFluxJacLeftEigLin_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (U W : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacLeftEigLin γ j U W =
      let v := velocityOfCons U
      let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
      let dp := (γ - 1) * consInner (gqlTestState v) W
      let momJump := W.2.1 j - v j * W.1
      let ej := EuclideanSpace.single j (1 : ℝ)
      (dp / (2 * c ^ 2) - momJump / (2 * c),
        W.2.1 - W.1 • v + (W.1 - dp / c ^ 2 - momJump) • ej,
        dp / (2 * c ^ 2) + momJump / (2 * c)) := rfl

/-- Explicit $(d + 2) \times (d + 2)$ right eigenvector matrix $P$ of `eulerFluxJacMatrix γ j U`. -/
def eulerFluxJacEigvecMatrix {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  LinearMap.toMatrix'
    (consToFin.toLinearMap.comp ((eulerFluxJacEigvecLin γ j U).comp finToCons.toLinearMap))

theorem eulerFluxJacEigvecMatrix_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvecMatrix γ j U =
      LinearMap.toMatrix'
        (consToFin.toLinearMap.comp ((eulerFluxJacEigvecLin γ j U).comp finToCons.toLinearMap)) :=
  rfl

@[simp, grind =]
theorem eulerFluxJacEigvecMatrix_mulVec {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (w : Fin (d + 2) → ℝ) :
    eulerFluxJacEigvecMatrix γ j U *ᵥ w =
      consToFin (eulerFluxJacEigvecLin γ j U (finToCons w)) := by
  rw [eulerFluxJacEigvecMatrix_def, LinearMap.toMatrix'_mulVec]
  rfl

/-- Explicit $(d + 2) \times (d + 2)$ left eigenvector matrix $P^{-1}$ of
`eulerFluxJacMatrix γ j U`. -/
def eulerFluxJacLeftEigMatrix {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  LinearMap.toMatrix'
    (consToFin.toLinearMap.comp ((eulerFluxJacLeftEigLin γ j U).comp finToCons.toLinearMap))

theorem eulerFluxJacLeftEigMatrix_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacLeftEigMatrix γ j U =
      LinearMap.toMatrix'
        (consToFin.toLinearMap.comp ((eulerFluxJacLeftEigLin γ j U).comp finToCons.toLinearMap)) :=
  rfl

@[simp, grind =]
theorem eulerFluxJacLeftEigMatrix_mulVec {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (w : Fin (d + 2) → ℝ) :
    eulerFluxJacLeftEigMatrix γ j U *ᵥ w =
      consToFin (eulerFluxJacLeftEigLin γ j U (finToCons w)) := by
  rw [eulerFluxJacLeftEigMatrix_def, LinearMap.toMatrix'_mulVec]
  rfl

private lemma fin_castSucc_succ_ne_last {d : ℕ} (k : Fin d) :
    k.castSucc.succ ≠ Fin.last (d + 1) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
  omega

/-- Column `0` of `eulerFluxJacEigvecMatrix γ j U` is the $1$-wave eigenvector
$(1, \mathbf{u} - c\mathbf{e}_j, H - u_j c)$ for eigenvalue $u_j - c$. -/
theorem eulerFluxJacEigvecMatrix_mulVec_single_zero {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvecMatrix γ j U *ᵥ Pi.single 0 (1 : ℝ) =
      consToFin
        (1,
          velocityOfCons U -
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) •
              EuclideanSpace.single j (1 : ℝ),
          (U.2.2 + eulerPressureOfCons γ U) / U.1 -
            velocityOfCons U j *
              Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) := by
  rw [eulerFluxJacEigvecMatrix_mulVec]
  congr 1
  have hfin : finToCons (Pi.single 0 (1 : ℝ) : Fin (d + 2) → ℝ) = (1, 0, 0) := by
    refine Prod.ext (by simp [finToCons_fst]) (Prod.ext ?_ ?_)
    · ext i
      rw [finToCons_momentum_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      rfl
    · simp [finToCons_energy, show Fin.last (d + 1) ≠ 0 by
        intro h; have hv := congrArg Fin.val h; simp at hv]
  rw [hfin, eulerFluxJacEigvecLin_def]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp [sub_eq_add_neg, neg_smul, add_comm]
  · simp; ring

/-- Column `j.castSucc.succ` of `eulerFluxJacEigvecMatrix γ j U` is the acoustic-contact entropy
wave eigenvector $(1, \mathbf{u}, \frac{1}{2}\|\mathbf{u}\|^2)$ for eigenvalue $u_j$. -/
theorem eulerFluxJacEigvecMatrix_mulVec_single_eq {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvecMatrix γ j U *ᵥ Pi.single j.castSucc.succ (1 : ℝ) =
      consToFin (1, velocityOfCons U, (1 / 2 : ℝ) * ‖velocityOfCons U‖ ^ 2) := by
  rw [eulerFluxJacEigvecMatrix_mulVec]
  congr 1
  have hfin : finToCons (Pi.single j.castSucc.succ (1 : ℝ) : Fin (d + 2) → ℝ) =
      (0, EuclideanSpace.single j (1 : ℝ), 0) := by
    refine Prod.ext (by simp [finToCons_fst]) (Prod.ext ?_ ?_)
    · ext i
      rw [finToCons_momentum_apply, PiLp.single_apply]
      by_cases hij : j = i <;> simp [hij, eq_comm]
    · simp [finToCons_energy]
  rw [hfin, eulerFluxJacEigvecLin_def]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp
  · simp [EuclideanSpace.inner_single_left]

/-- Column `k.castSucc.succ` ($k \ne j$) of `eulerFluxJacEigvecMatrix γ j U` is the shear wave
eigenvector $(0, \mathbf{e}_k, u_k)$ for eigenvalue $u_j$. -/
theorem eulerFluxJacEigvecMatrix_mulVec_single_ne {d : ℕ} (γ : ℝ) {j k : Fin d} (hkj : k ≠ j)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvecMatrix γ j U *ᵥ Pi.single k.castSucc.succ (1 : ℝ) =
      consToFin (0, EuclideanSpace.single k (1 : ℝ), velocityOfCons U k) := by
  rw [eulerFluxJacEigvecMatrix_mulVec]
  congr 1
  have hfin : finToCons (Pi.single k.castSucc.succ (1 : ℝ) : Fin (d + 2) → ℝ) =
      (0, EuclideanSpace.single k (1 : ℝ), 0) := by
    refine Prod.ext (by simp [finToCons_fst]) (Prod.ext ?_ ?_)
    · ext i
      rw [finToCons_momentum_apply, PiLp.single_apply]
      by_cases hik : k = i <;> simp [hik, eq_comm]
    · simp [finToCons_energy]
  rw [hfin, eulerFluxJacEigvecLin_def]
  refine Prod.ext (by simp [hkj.symm]) (Prod.ext ?_ ?_)
  · simp [hkj.symm]
  · simp [hkj.symm, EuclideanSpace.inner_single_left]

/-- Column `Fin.last (d + 1)` of `eulerFluxJacEigvecMatrix γ j U` is the $3$-wave eigenvector
$(1, \mathbf{u} + c\mathbf{e}_j, H + u_j c)$ for eigenvalue $u_j + c$. -/
theorem eulerFluxJacEigvecMatrix_mulVec_single_last {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacEigvecMatrix γ j U *ᵥ Pi.single (Fin.last (d + 1)) (1 : ℝ) =
      consToFin
        (1,
          velocityOfCons U +
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) •
              EuclideanSpace.single j (1 : ℝ),
          (U.2.2 + eulerPressureOfCons γ U) / U.1 +
            velocityOfCons U j *
              Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) := by
  rw [eulerFluxJacEigvecMatrix_mulVec]
  congr 1
  have hfin : finToCons (Pi.single (Fin.last (d + 1)) (1 : ℝ) : Fin (d + 2) → ℝ) =
      (0, 0, 1) := by
    refine Prod.ext (by simp [finToCons_fst]) (Prod.ext ?_ ?_)
    · ext i
      rw [finToCons_momentum_apply, Pi.single_eq_of_ne (fin_castSucc_succ_ne_last i)]
      rfl
    · simp [finToCons_energy]
  rw [hfin, eulerFluxJacEigvecLin_def]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp
  · simp; ring

private lemma soundSpeed_sq_eq_of_mem {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
    0 < c ∧
      c ^ 2 = (γ - 1) * ((U.2.2 + eulerPressureOfCons γ U) / U.1 -
        (1 / 2 : ℝ) * ‖velocityOfCons U‖ ^ 2) := by
  have hρ : 0 < U.1 := hU.1
  have hI : 0 < internalEnergyOfCons U := internalEnergyOfCons_pos hU
  have hp : 0 < eulerPressureOfCons γ U := eulerPressureOfCons_pos hγ hU
  have hcsq_pos : 0 < polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U) := by
    rw [polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) hp) hρ
  have hcsq : Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ^ 2 =
      polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U) := Real.sq_sqrt hcsq_pos.le
  refine ⟨Real.sqrt_pos.mpr hcsq_pos, ?_⟩
  rw [hcsq, polytropicSoundSpeedSq_def, eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    internalEnergyOfCons_def, kineticEnergyOfCons_def, velocityOfCons_def, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  field_simp [hρ.ne']
  ring

private lemma eulerFluxJacEigvecLin_invariants {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (A : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    let W := eulerFluxJacEigvecLin γ j U A
    let v := velocityOfCons U
    let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
    W.1 = A.1 + A.2.1 j + A.2.2 ∧
      W.2.1 j = W.1 * v j + c * (A.2.2 - A.1) ∧
      W.2.1 j - v j * W.1 = c * (A.2.2 - A.1) ∧
      (γ - 1) * consInner (gqlTestState v) W = c ^ 2 * (A.1 + A.2.2) := by
  obtain ⟨_, hcsq⟩ := soundSpeed_sq_eq_of_mem hγ hU
  set v := velocityOfCons U
  set c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
  set H := (U.2.2 + eulerPressureOfCons γ U) / U.1
  set K := (1 / 2 : ℝ) * ‖v‖ ^ 2
  set W := eulerFluxJacEigvecLin γ j U A
  have hW1 : W.1 = A.1 + A.2.1 j + A.2.2 := by dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
  have hWj : W.2.1 j = W.1 * v j + c * (A.2.2 - A.1) := by
    rw [hW1]; dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one, v, c]
    ring
  have hmom : W.2.1 j - v j * W.1 = c * (A.2.2 - A.1) := by rw [hWj]; ring
  have hinner_v : inner ℝ v W.2.1 =
      W.1 * ‖v‖ ^ 2 + inner ℝ v A.2.1 + (c * (A.2.2 - A.1) - A.2.1 j) * v j := by
    rw [hW1]; dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_right, conj_trivial, v, c]
    ring
  have hW2 : W.2.2 = (A.1 + A.2.2) * H + c * v j * (A.2.2 - A.1) +
      A.2.1 j * (K - v j) + inner ℝ A.2.1 v := by dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
  have hdp : (γ - 1) * consInner (gqlTestState v) W = c ^ 2 * (A.1 + A.2.2) := by
    rw [consInner_comm (gqlTestState v) W, consInner_gqlTestState, real_inner_comm v W.2.1,
      hinner_v, hW2, real_inner_comm v A.2.1]
    have hcalc : (γ - 1) *
          ((1 / 2 : ℝ) * W.1 * ‖v‖ ^ 2 -
            (W.1 * ‖v‖ ^ 2 + inner ℝ v A.2.1 + (c * (A.2.2 - A.1) - A.2.1 j) * v j) +
            ((A.1 + A.2.2) * H + c * v j * (A.2.2 - A.1) +
              A.2.1 j * (K - v j) + inner ℝ v A.2.1)) =
        (γ - 1) * (H - (1 / 2 : ℝ) * ‖v‖ ^ 2) * (A.1 + A.2.2) := by
      dsimp only [K]; rw [hW1]; ring
    rw [hcalc, ← hcsq]
  exact ⟨hW1, hWj, hmom, hdp⟩

private lemma eulerFluxJacLeftEigLin_comp_eigvecLin {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (A : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJacLeftEigLin γ j U (eulerFluxJacEigvecLin γ j U A) = A := by
  obtain ⟨hc_pos, _⟩ := soundSpeed_sq_eq_of_mem hγ hU
  obtain ⟨hW1, _, hmom, hdp⟩ := eulerFluxJacEigvecLin_invariants hγ j hU A
  set v := velocityOfCons U
  set c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
  set ej := EuclideanSpace.single j (1 : ℝ)
  set W := eulerFluxJacEigvecLin γ j U A
  rw [eulerFluxJacLeftEigLin_def]
  dsimp only
  change (((γ - 1) * consInner (gqlTestState v) W) / (2 * c ^ 2) - (W.2.1 j - v j * W.1) / (2 * c),
    W.2.1 - W.1 • v +
      (W.1 - ((γ - 1) * consInner (gqlTestState v) W) / c ^ 2 - (W.2.1 j - v j * W.1)) • ej,
    ((γ - 1) * consInner (gqlTestState v) W) / (2 * c ^ 2) + (W.2.1 j - v j * W.1) / (2 * c)) = A
  rw [hdp, hmom]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [hc_pos.ne']; ring
  · have hW_mom : W.2.1 = W.1 • v + A.2.1 + (c * (A.2.2 - A.1) - A.2.1 j) • ej := by
      dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
    have hcoeff : W.1 - c ^ 2 * (A.1 + A.2.2) / c ^ 2 - c * (A.2.2 - A.1) =
        -(c * (A.2.2 - A.1) - A.2.1 j) := by
      rw [hW1]; field_simp [hc_pos.ne']; ring
    rw [hW_mom, hcoeff]
    module
  · field_simp [hc_pos.ne']; ring

private lemma eulerFluxJac_comp_eigvecLin {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (A : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerFluxJac γ j U (eulerFluxJacEigvecLin γ j U A) =
      eulerFluxJacEigvecLin γ j U
        ((velocityOfCons U j -
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) * A.1,
          velocityOfCons U j • A.2.1,
          (velocityOfCons U j +
            Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) * A.2.2) := by
  obtain ⟨hW1, hWj, hmom, hdp⟩ := eulerFluxJacEigvecLin_invariants hγ j hU A
  set v := velocityOfCons U
  set c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
  set H := (U.2.2 + eulerPressureOfCons γ U) / U.1
  set K := (1 / 2 : ℝ) * ‖v‖ ^ 2
  set ej := EuclideanSpace.single j (1 : ℝ)
  set W := eulerFluxJacEigvecLin γ j U A
  rw [eulerFluxJac_def, eulerFluxJacEigvecLin_def]
  dsimp only
  change (W.2.1 j,
    (W.2.1 j - v j * W.1) • v + v j • W.2.1 + ((γ - 1) * consInner (gqlTestState v) W) • ej,
    (W.2.2 + (γ - 1) * consInner (gqlTestState v) W) * v j + H * (W.2.1 j - v j * W.1)) =
    ((v j - c) * A.1 + (v j • A.2.1) j + (v j + c) * A.2.2,
      ((v j - c) * A.1 + (v j • A.2.1) j + (v j + c) * A.2.2) • v + v j • A.2.1 +
        (c * ((v j + c) * A.2.2 - (v j - c) * A.1) - (v j • A.2.1) j) • ej,
      ((v j - c) * A.1 + (v j + c) * A.2.2) * H + c * v j * ((v j + c) * A.2.2 - (v j - c) * A.1) +
        (v j • A.2.1) j * (K - v j) + inner ℝ (v j • A.2.1) v)
  rw [hmom, hdp]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hWj, hW1]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · have hW_mom : W.2.1 = (A.1 + A.2.1 j + A.2.2) • v + A.2.1 +
        (c * (A.2.2 - A.1) - A.2.1 j) • ej := by
      dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
    rw [hW_mom]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have h1 : c * (A.2.2 - A.1) + v j * (A.1 + A.2.1 j + A.2.2) =
        (v j - c) * A.1 + v j * A.2.1 j + (v j + c) * A.2.2 := by ring
    have h2 : v j * (c * (A.2.2 - A.1) - A.2.1 j) + c ^ 2 * (A.1 + A.2.2) =
        c * ((v j + c) * A.2.2 - (v j - c) * A.1) - v j * A.2.1 j := by ring
    rw [← h1, ← h2]
    module
  · have hW2 : W.2.2 = (A.1 + A.2.2) * H + c * v j * (A.2.2 - A.1) +
        A.2.1 j * (K - v j) + inner ℝ A.2.1 v := by dsimp only [W]; rw [eulerFluxJacEigvecLin_def]
    rw [hW2, real_inner_smul_left]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

/-- Left-inverse identity $P^{-1} P = I_{d + 2}$ for `eulerFluxJacLeftEigMatrix` and
`eulerFluxJacEigvecMatrix` whenever $\gamma > 1$ and $\mathbf{U} \in \mathcal{G}_d$. -/
theorem eulerFluxJacLeftEigMatrix_mul_eigvec {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerFluxJacLeftEigMatrix γ j U * eulerFluxJacEigvecMatrix γ j U = 1 := by
  rw [eulerFluxJacLeftEigMatrix_def, eulerFluxJacEigvecMatrix_def, ← LinearMap.toMatrix'_comp,
    ← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
  rw [finToCons_consToFin, eulerFluxJacLeftEigLin_comp_eigvecLin hγ j hU, consToFin_finToCons]

/-- Nonsingularity ($\det P \in \mathbb{R}^\times$) of `eulerFluxJacEigvecMatrix γ j U` whenever
$\gamma > 1$ and $\mathbf{U} \in \mathcal{G}_d$. -/
theorem isUnit_eulerFluxJacEigvecMatrix_det {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    IsUnit (eulerFluxJacEigvecMatrix γ j U).det := by
  have hdet := congrArg Matrix.det (eulerFluxJacLeftEigMatrix_mul_eigvec hγ j hU)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv'.mpr ⟨_, hdet⟩

/-- Exact inverse identification $P^{-1} = \mathrm{eulerFluxJacLeftEigMatrix}$. -/
theorem inv_eulerFluxJacEigvecMatrix_eq {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    (eulerFluxJacEigvecMatrix γ j U)⁻¹ = eulerFluxJacLeftEigMatrix γ j U :=
  Matrix.inv_eq_left_inv (eulerFluxJacLeftEigMatrix_mul_eigvec hγ j hU)

/-- Right-inverse identity $P P^{-1} = I_{d + 2}$ whenever $\gamma > 1$ and
$\mathbf{U} \in \mathcal{G}_d$. -/
theorem eulerFluxJacEigvecMatrix_mul_leftEig {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerFluxJacEigvecMatrix γ j U * eulerFluxJacLeftEigMatrix γ j U = 1 := by
  rw [← inv_eulerFluxJacEigvecMatrix_eq hγ j hU]
  exact Matrix.mul_nonsing_inv _ (isUnit_eulerFluxJacEigvecMatrix_det hγ j hU)

/-- **Exact similarity diagonalization of the multi-dimensional Euler flux Jacobian**:
whenever $\gamma > 1$ and $\mathbf{U} \in \mathcal{G}_d$,
$P^{-1} J_j(\mathbf{U}) P = \mathrm{diag}(u_j - c, u_j, \dots, u_j, u_j + c)$. -/
theorem eulerFluxJacMatrix_conj_eigvec {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    (eulerFluxJacEigvecMatrix γ j U)⁻¹ * eulerFluxJacMatrix γ j U *
        eulerFluxJacEigvecMatrix γ j U =
      Matrix.diagonal (eulerFluxJacEigvals γ j U) := by
  refine (Matrix.inv_mul_mul_eq_diagonal_iff (isUnit_eulerFluxJacEigvecMatrix_det hγ j hU)).mpr ?_
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro w
  simp only [Matrix.mulVecLin_apply]
  have hdiag :
      Matrix.diagonal (eulerFluxJacEigvals γ j U) *ᵥ w =
        consToFin
          ((velocityOfCons U j -
              Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) *
                (finToCons w).1,
            velocityOfCons U j • (finToCons w).2.1,
            (velocityOfCons U j +
              Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))) *
                (finToCons w).2.2) := by
    ext k
    rw [Matrix.mulVec_diagonal]
    refine Fin.cases (by simp [finToCons_fst]) (fun k' ↦ ?_) k
    refine Fin.lastCases ?_ (fun a ↦ ?_) k'
    · rw [show (Fin.last d).succ = Fin.last (d + 1) by ext; simp]
      simp [finToCons_energy]
    · simp [finToCons_momentum_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eulerFluxJacEigvecMatrix_mulVec,
    eulerFluxJacMatrix_mulVec, finToCons_consToFin, hdiag, eulerFluxJacEigvecMatrix_mulVec,
    finToCons_consToFin, eulerFluxJac_comp_eigvecLin hγ j hU]

/-- **Hyperbolicity (real-diagonalizability) of the multi-dimensional Euler flux Jacobian**:
for every $\gamma > 1$, spatial direction $j \in \mathrm{Fin}\,d$, and admissible state
$\mathbf{U} \in \mathcal{G}_d$, `eulerFluxJacMatrix γ j U` is `Matrix.IsRealDiagonalizable`. -/
theorem isRealDiagonalizable_eulerFluxJacMatrix {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    Matrix.IsRealDiagonalizable (eulerFluxJacMatrix γ j U) :=
  ⟨eulerFluxJacEigvecMatrix γ j U, eulerFluxJacEigvals γ j U,
    isUnit_eulerFluxJacEigvecMatrix_det hγ j hU, eulerFluxJacMatrix_conj_eigvec hγ j hU⟩

/-- Exact characterization of real roots of `(eulerFluxJacMatrix γ j U).charpoly` as the three
acoustic and contact characteristic speeds $\{u_j - c, u_j, u_j + c\}$. -/
theorem isRoot_charpoly_eulerFluxJacMatrix_iff {d : ℕ} {γ μ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    (eulerFluxJacMatrix γ j U).charpoly.IsRoot μ ↔
      μ = velocityOfCons U j - Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ∨
        μ = velocityOfCons U j ∨
        μ = velocityOfCons U j +
          Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
  have hP : IsUnit (eulerFluxJacEigvecMatrix γ j U).det :=
    isUnit_eulerFluxJacEigvecMatrix_det hγ j hU
  have hchar : (eulerFluxJacMatrix γ j U).charpoly =
      (Matrix.diagonal (eulerFluxJacEigvals γ j U)).charpoly := by
    rw [← eulerFluxJacMatrix_conj_eigvec hγ j hU, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
  rw [Polynomial.IsRoot.def, hchar, Matrix.charpoly_diagonal, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.cases (fun h0 ↦ Or.inl ?_) (fun i' ↦ ?_) i hi
    · simpa only [eulerFluxJacEigvals_zero] using h0
    · refine Fin.lastCases (fun hl ↦ Or.inr (Or.inr ?_)) (fun a ha ↦ Or.inr (Or.inl ?_)) i'
      · rw [show (Fin.last d).succ = Fin.last (d + 1) by ext; simp,
          eulerFluxJacEigvals_last] at hl
        exact hl
      · simpa only [eulerFluxJacEigvals_momentum] using ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨j.castSucc.succ, by simp⟩
    · exact ⟨Fin.last (d + 1), by simp⟩

/-- **Spectral radius bound for real roots of the Euler flux Jacobian characteristic polynomial**:
every real root $\mu$ of `(eulerFluxJacMatrix γ j U).charpoly` satisfies
$\mu \in \{u_j - c, u_j, u_j + c\}$ and
$|\mu| \le |u_j(\mathbf{U})| + c \le \|\mathbf{u}(\mathbf{U})\| + c$. -/
theorem abs_eigenvalue_le_eulerFluxJac {d : ℕ} {γ μ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (hμ : (eulerFluxJacMatrix γ j U).charpoly.IsRoot μ) :
    let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
    (μ = velocityOfCons U j - c ∨ μ = velocityOfCons U j ∨ μ = velocityOfCons U j + c) ∧
      |μ| ≤ |velocityOfCons U j| + c ∧ |μ| ≤ ‖velocityOfCons U‖ + c := by
  have hmem := (isRoot_charpoly_eulerFluxJacMatrix_iff hγ j hU).mp hμ
  set c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hle_j : |μ| ≤ |velocityOfCons U j| + c := by
    rcases hmem with rfl | rfl | rfl
    · calc |velocityOfCons U j - c|
          = |velocityOfCons U j + (-c)| := by rw [sub_eq_add_neg]
        _ ≤ |velocityOfCons U j| + |-c| := abs_add_le _ _
        _ = |velocityOfCons U j| + c := by rw [abs_neg, abs_of_nonneg hc0]
    · linarith
    · exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hc0])
  have hv_le : |velocityOfCons U j| ≤ ‖velocityOfCons U‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (velocityOfCons U) j
  exact ⟨hmem, hle_j, by linarith⟩

/-- Eigenvector version of `abs_eigenvalue_le_eulerFluxJac`: every real eigenvalue $\mu$
admitting a nonzero eigenvector $\mathbf{w} \in \mathbb{R}^{d + 2}$ satisfies
$\mu \in \{u_j - c, u_j, u_j + c\}$ and
$|\mu| \le |u_j(\mathbf{U})| + c \le \|\mathbf{u}(\mathbf{U})\| + c$. -/
theorem abs_eigenvalue_le_eulerFluxJac_of_mulVec {d : ℕ} {γ μ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    {w : Fin (d + 2) → ℝ} (hw : w ≠ 0) (heig : eulerFluxJacMatrix γ j U *ᵥ w = μ • w) :
    let c := Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U))
    (μ = velocityOfCons U j - c ∨ μ = velocityOfCons U j ∨ μ = velocityOfCons U j + c) ∧
      |μ| ≤ |velocityOfCons U j| + c ∧ |μ| ≤ ‖velocityOfCons U‖ + c := by
  have hker : (Matrix.scalar (Fin (d + 2)) μ - eulerFluxJacMatrix γ j U) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.scalar_apply]
    ext i
    have hi := congrFun heig i
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at *
    linarith
  have hdet : (Matrix.scalar (Fin (d + 2)) μ - eulerFluxJacMatrix γ j U).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hker⟩
  have hroot : (eulerFluxJacMatrix γ j U).charpoly.IsRoot μ := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, hdet]
  exact abs_eigenvalue_le_eulerFluxJac hγ j hU hroot

/-- Exact similarity diagonalization of the affine flux-Jacobian pencil
$\alpha_0 I_{d + 2} + \alpha_1 J_j(\mathbf{U})$ under the same eigenvector basis $P$:
$P^{-1} (\alpha_0 I + \alpha_1 J_j(\mathbf{U})) P =
\mathrm{diag}(\alpha_0 + \alpha_1 \lambda_i)$. -/
theorem smul_one_add_smul_eulerFluxJacMatrix_conj {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) (α₀ α₁ : ℝ) :
    (eulerFluxJacEigvecMatrix γ j U)⁻¹ *
        (α₀ • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) + α₁ • eulerFluxJacMatrix γ j U) *
        eulerFluxJacEigvecMatrix γ j U =
      Matrix.diagonal (fun i ↦ α₀ + α₁ * eulerFluxJacEigvals γ j U i) := by
  have hP := isUnit_eulerFluxJacEigvecMatrix_det hγ j hU
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ hP, Matrix.mul_smul, Matrix.smul_mul,
    eulerFluxJacMatrix_conj_eigvec hγ j hU]
  ext i k
  by_cases hik : i = k <;> simp [hik]

/-- Real-diagonalizability of every affine matrix pencil
$\alpha_0 I_{d + 2} + \alpha_1 J_j(\mathbf{U})$ for $\gamma > 1$ and
$\mathbf{U} \in \mathcal{G}_d$. -/
theorem isRealDiagonalizable_smul_one_add_smul_eulerFluxJacMatrix {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (j : Fin d) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    (α₀ α₁ : ℝ) :
    Matrix.IsRealDiagonalizable
      (α₀ • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) + α₁ • eulerFluxJacMatrix γ j U) :=
  ⟨eulerFluxJacEigvecMatrix γ j U, fun i ↦ α₀ + α₁ * eulerFluxJacEigvals γ j U i,
    isUnit_eulerFluxJacEigvecMatrix_det hγ j hU,
    smul_one_add_smul_eulerFluxJacMatrix_conj hγ j hU α₀ α₁⟩

end FluxJacobian

/-! ### 4. Domain-Authentic 2D Witnesses (`Fin 2`, $\gamma = 5 / 3$) -/

section Witnesses

/-- Concrete 2D admissible supersonic state ($\gamma = 5 / 3$, $\rho = 1$, $\mathbf{m} = (2, 0)$,
$E = 29 / 10$, internal energy $9 / 10 > 0$, pressure $3 / 5 > 0$, sound speed $c = 1$, eigenvalues
$1, 2, 2, 3$). -/
def sampleSupersonicState2D : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![2, 0], 29 / 10)

theorem sampleSupersonicState2D_def :
    sampleSupersonicState2D = (1, WithLp.toLp 2 ![2, 0], (29 / 10 : ℝ)) := rfl

private lemma sampleSupersonicState2D_norm_sq :
    ‖sampleSupersonicState2D.2.1‖ ^ 2 = 4 := by
  rw [sampleSupersonicState2D_def, EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_two]

/-- `sampleSupersonicState2D` belongs to `eulerAdmissibleSet 2`. -/
theorem sampleSupersonicState2D_mem_eulerAdmissibleSet :
    sampleSupersonicState2D ∈ eulerAdmissibleSet 2 := by
  rw [mem_eulerAdmissibleSet_iff, sampleSupersonicState2D_norm_sq]
  change 0 < (1 : ℝ) ∧ 0 < (29 / 10 : ℝ) - 4 / (2 * 1)
  norm_num

/-- Exact sound speed ($c = 1$), eigenvalues (`1, 2, 2, 3`), and real-diagonalizability witness
for `sampleSupersonicState2D` at $\gamma = 5 / 3$ in direction $j = 0$. -/
theorem sampleSupersonicState2D_eigenstructure :
    Nontrivial (Fin 2) ∧
      Real.sqrt (polytropicSoundSpeedSq (5 / 3) sampleSupersonicState2D.1
        (eulerPressureOfCons (5 / 3) sampleSupersonicState2D)) = 1 ∧
      eulerFluxJacEigvals (5 / 3) 0 sampleSupersonicState2D = ![1, 2, 2, 3] ∧
      Matrix.IsRealDiagonalizable (eulerFluxJacMatrix (5 / 3) 0 sampleSupersonicState2D) := by
  have hc : Real.sqrt (polytropicSoundSpeedSq (5 / 3) sampleSupersonicState2D.1
      (eulerPressureOfCons (5 / 3) sampleSupersonicState2D)) = 1 := by
    rw [polytropicSoundSpeedSq_def, eulerPressureOfCons_def, sampleSupersonicState2D_norm_sq]
    change Real.sqrt ((5 / 3 : ℝ) * ((5 / 3 - 1) * (29 / 10 - 4 / (2 * 1))) / 1) = 1
    norm_num
  have hu0 : velocityOfCons sampleSupersonicState2D 0 = 2 := by
    rw [velocityOfCons_apply, sampleSupersonicState2D_def]; norm_num
  refine ⟨inferInstance, hc, ?_,
    isRealDiagonalizable_eulerFluxJacMatrix (by norm_num) 0
      sampleSupersonicState2D_mem_eulerAdmissibleSet⟩
  ext i
  fin_cases i <;> dsimp
  · rw [eulerFluxJacEigvals_zero, hc, hu0]; norm_num
  · change eulerFluxJacEigvals (5 / 3) 0 sampleSupersonicState2D (0 : Fin 2).castSucc.succ = _
    rw [eulerFluxJacEigvals_momentum, hu0]
  · change eulerFluxJacEigvals (5 / 3) 0 sampleSupersonicState2D (1 : Fin 2).castSucc.succ = _
    rw [eulerFluxJacEigvals_momentum, hu0]
  · change eulerFluxJacEigvals (5 / 3) 0 sampleSupersonicState2D (Fin.last 3) = _
    rw [eulerFluxJacEigvals_last, hc, hu0]; norm_num

/-- Rusanov invariant-domain witness at $c = 3$ and $\gamma = 5 / 3$ on `sampleSupersonicState2D`
and the quiescent state `(1, 0, 1)`. -/
theorem sampleSupersonicState2D_rusanov_admissible :
    let U₁ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
    eulerRusanovState (5 / 3) 3 0 sampleSupersonicState2D sampleSupersonicState2D ∈
        eulerAdmissibleSet 2 ∧
      eulerRusanovState (5 / 3) 3 0 sampleSupersonicState2D U₁ ∈ eulerAdmissibleSet 2 := by
  intro U₁
  have hc0 : |velocityOfCons sampleSupersonicState2D 0| +
      Real.sqrt (polytropicSoundSpeedSq (5 / 3) sampleSupersonicState2D.1
        (eulerPressureOfCons (5 / 3) sampleSupersonicState2D)) ≤ 3 := by
    rw [sampleSupersonicState2D_eigenstructure.2.1]
    have hu0 : velocityOfCons sampleSupersonicState2D 0 = 2 := by
      rw [velocityOfCons_apply, sampleSupersonicState2D_def]; norm_num
    rw [hu0]; norm_num
  have hU₁ : U₁ ∈ eulerAdmissibleSet 2 := by
    rw [mem_eulerAdmissibleSet_iff]
    change 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * 1)
    norm_num
  have hc1 : |velocityOfCons U₁ 0| +
      Real.sqrt (polytropicSoundSpeedSq (5 / 3) U₁.1 (eulerPressureOfCons (5 / 3) U₁)) ≤ 3 := by
    have hcsq : polytropicSoundSpeedSq (5 / 3) U₁.1 (eulerPressureOfCons (5 / 3) U₁) = 10 / 9 := by
      rw [polytropicSoundSpeedSq_def, eulerPressureOfCons_def]
      change (5 / 3 : ℝ) * ((5 / 3 - 1) * (1 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * 1))) /
        1 = 10 / 9
      norm_num
    have hu : velocityOfCons U₁ 0 = 0 := by
      rw [velocityOfCons_apply]; norm_num [U₁]
    rw [hu, abs_zero, zero_add, hcsq]
    have hsqrt : Real.sqrt (10 / 9 : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  exact ⟨eulerRusanovState_mem_eulerAdmissibleSet (by norm_num)
      sampleSupersonicState2D_mem_eulerAdmissibleSet sampleSupersonicState2D_mem_eulerAdmissibleSet
      hc0 hc0,
    eulerRusanovState_mem_eulerAdmissibleSet (by norm_num)
      sampleSupersonicState2D_mem_eulerAdmissibleSet hU₁ hc0 hc1⟩

/-- Negative GQL vacuum-boundary witness: `(0, 0, 1)` pairs strictly positively with every
`gqlTestState v`, yet fails `eulerAdmissibleSet 2` (and `PosDef`) because $\rho = 0$. -/
theorem gql_vacuum_boundary_witness_2D :
    let Uvac : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (0, 0, 1)
    (∀ v : EuclideanSpace ℝ (Fin 2), 0 < consInner Uvac (gqlTestState v)) ∧
      Uvac ∉ eulerAdmissibleSet 2 ∧ ¬ (eulerStateBorderMatrix Uvac).PosDef := by
  intro Uvac
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [consInner_gqlTestState]; simp [Uvac]
  · rw [mem_eulerAdmissibleSet_iff]; simp [Uvac]
  · rw [← mem_eulerAdmissibleSet_iff_posDef_eulerStateBorderMatrix, mem_eulerAdmissibleSet_iff]
    simp [Uvac]

/-- Negative sub-CFL wave-shift witness: at `c = 1 / 2` (below the wave speed $3$ of
`sampleSupersonicState2D`), the backward wave shift fails `eulerAdmissibleSet 2` with negative
density $-3$. -/
theorem rusanov_sub_cfl_failure_witness_2D :
    (sampleSupersonicState2D - (1 / 2 : ℝ)⁻¹ • eulerFlux (5 / 3) 0 sampleSupersonicState2D).1 = -3 ∧
      sampleSupersonicState2D - (1 / 2 : ℝ)⁻¹ • eulerFlux (5 / 3) 0 sampleSupersonicState2D ∉
        eulerAdmissibleSet 2 := by
  have h1 :
      (sampleSupersonicState2D - (1 / 2 : ℝ)⁻¹ • eulerFlux (5 / 3) 0 sampleSupersonicState2D).1 =
        -3 := by
    simp [eulerFlux_fst, sampleSupersonicState2D_def]; norm_num
  refine ⟨h1, ?_⟩
  rw [mem_eulerAdmissibleSet_iff, h1]
  norm_num

end Witnesses

end CompressibleEuler
