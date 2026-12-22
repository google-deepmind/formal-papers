module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli

/-!
# Single-Qubit Stabilizer States, Classical Shadows, and SWAP–Pauli Identities

This module develops the six single-qubit stabilizer pure states
$|0\rangle, |1\rangle, |+\rangle, |-\rangle, |+i\rangle, |-i\rangle$, their density matrices
and inverted classical-shadow snapshots, the multi-qubit product stabilizer states and exact
classical-shadow inversion identity on arbitrary finite qubit sets `V`, and the single-qubit
Pauli and bipartite SWAP operator identities. All proofs use standard Lean axioms.

## Main declarations

- `QuantumInformation.SingleQubitStabilizer`, `QuantumInformation.SingleQubitStabilizer.vec`,
  `QuantumInformation.SingleQubitStabilizer.density`,
  `QuantumInformation.SingleQubitStabilizer.snapshot`,
  `QuantumInformation.sum_density_singleQubitStabilizer`,
  `QuantumInformation.avg_density_singleQubitStabilizer`,
  `QuantumInformation.singleQubit_shadow_inversion`: single-qubit stabilizer states, 1-design
  average, classical shadow snapshots, and exact shadow inversion.
- `QuantumInformation.SingleQubitStabilizer.prodVec`,
  `QuantumInformation.SingleQubitStabilizer.prodDensity`,
  `QuantumInformation.SingleQubitStabilizer.prodSnapshot`,
  `QuantumInformation.sum_prodDensity`, `QuantumInformation.multiQubit_shadow_inversion`:
  multi-qubit product stabilizer states, product snapshots, and multi-qubit shadow inversion.
- `QuantumInformation.PauliLabel`, `QuantumInformation.PauliLabel.mat`,
  `QuantumInformation.PauliLabel.siteMat`,
  `QuantumInformation.PauliLabel.siteMat_X_eq_pauliSiteX`,
  `QuantumInformation.PauliLabel.siteMat_Y_eq_pauliSiteY`,
  `QuantumInformation.PauliLabel.siteMat_Z_eq_pauliSiteZ`: Pauli labels and site-lifted Paulis.
- `QuantumInformation.swapQubits`, `QuantumInformation.swapBipartite`,
  `QuantumInformation.swapAll`, `QuantumInformation.swapAll_mul_kronecker_mul_swapAll`,
  `QuantumInformation.swapBipartite_eq_pauli_sum`: intra-register, bipartite, and global SWAP
  operators and the SWAP–Pauli identity.
-/

public section

open scoped Matrix MatrixGroups Kronecker

namespace QuantumInformation

/-! ### Section 1: Single-Qubit Stabilizer States and Classical Shadows -/

section SingleQubitStabilizer

/-- The six single-qubit stabilizer eigenstates of the Pauli operators $Z$, $X$, and $Y$:
$|0\rangle, |1\rangle, |+\rangle, |-\rangle, |+i\rangle, |-i\rangle$. -/
inductive SingleQubitStabilizer : Type
  | ket0 | ket1 | ketPlus | ketMinus | ketYPlus | ketYMinus
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of the six single-qubit stabilizer states. -/
instance instFintypeSingleQubitStabilizer : Fintype SingleQubitStabilizer where
  elems := {.ket0, .ket1, .ketPlus, .ketMinus, .ketYPlus, .ketYMinus}
  complete s := by cases s <;> simp

/-- There are exactly $6$ single-qubit stabilizer states. -/
@[simp] theorem card_singleQubitStabilizer : Fintype.card SingleQubitStabilizer = 6 := by decide

/-- Explicit expansion of a sum over all six single-qubit stabilizer states. -/
theorem sum_singleQubitStabilizer {M : Type*} [AddCommMonoid M]
    (f : SingleQubitStabilizer → M) :
    ∑ s : SingleQubitStabilizer, f s =
      f .ket0 + f .ket1 + f .ketPlus + f .ketMinus + f .ketYPlus + f .ketYMinus := by
  change ({.ket0, .ket1, .ketPlus, .ketMinus, .ketYPlus, .ketYMinus} :
      Finset SingleQubitStabilizer).sum f = _
  simp [add_assoc]

/-- Computational-basis amplitude vector `Bool → ℂ` of a single-qubit stabilizer state. -/
noncomputable def SingleQubitStabilizer.vec : SingleQubitStabilizer → Bool → ℂ
  | .ket0, false => 1 | .ket0, true => 0
  | .ket1, false => 0 | .ket1, true => 1
  | .ketPlus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketPlus, true => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketMinus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketMinus, true => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketYPlus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketYPlus, true => Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketYMinus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .ketYMinus, true => -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Definitional expansion of `SingleQubitStabilizer.vec`. -/
theorem SingleQubitStabilizer.vec_def (s : SingleQubitStabilizer) (b : Bool) :
    s.vec b =
      match s, b with
      | .ket0, false => 1 | .ket0, true => 0
      | .ket1, false => 0 | .ket1, true => 1
      | .ketPlus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketPlus, true => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketMinus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketMinus, true => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketYPlus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketYPlus, true => Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketYMinus, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | .ketYMinus, true => -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases s <;> cases b <;> rfl

/-- Amplitude of `|0⟩` on `false`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ket0_false :
    SingleQubitStabilizer.ket0.vec false = 1 := by rfl

/-- Amplitude of `|0⟩` on `true`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ket0_true :
    SingleQubitStabilizer.ket0.vec true = 0 := by rfl

/-- Amplitude of `|1⟩` on `false`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ket1_false :
    SingleQubitStabilizer.ket1.vec false = 0 := by rfl

/-- Amplitude of `|1⟩` on `true`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ket1_true :
    SingleQubitStabilizer.ket1.vec true = 1 := by rfl

/-- Amplitude of `|+⟩` on `false`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketPlus_false :
    SingleQubitStabilizer.ketPlus.vec false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|+⟩` on `true`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketPlus_true :
    SingleQubitStabilizer.ketPlus.vec true = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|-⟩` on `false`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketMinus_false :
    SingleQubitStabilizer.ketMinus.vec false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|-⟩` on `true`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketMinus_true :
    SingleQubitStabilizer.ketMinus.vec true = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|+i⟩` on `false`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketYPlus_false :
    SingleQubitStabilizer.ketYPlus.vec false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|+i⟩` on `true`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketYPlus_true :
    SingleQubitStabilizer.ketYPlus.vec true = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|-i⟩` on `false`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketYMinus_false :
    SingleQubitStabilizer.ketYMinus.vec false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Amplitude of `|-i⟩` on `true`. -/
@[simp, grind =] theorem SingleQubitStabilizer.vec_ketYMinus_true :
    SingleQubitStabilizer.ketYMinus.vec true = -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  norm_num

/-- Every single-qubit stabilizer state vector has unit $\ell^2$ norm. -/
theorem SingleQubitStabilizer.sum_norm_sq_vec (s : SingleQubitStabilizer) :
    ∑ b : Bool, ‖s.vec b‖ ^ 2 = 1 := by cases s <;> simp <;> norm_num

/-- Rank-one density matrix $|s\rangle\langle s|$ of a single-qubit stabilizer state. -/
noncomputable def SingleQubitStabilizer.density
    (s : SingleQubitStabilizer) : Matrix Bool Bool ℂ :=
  Matrix.pureVecDensity s.vec

/-- Definitional expansion of `SingleQubitStabilizer.density`. -/
theorem SingleQubitStabilizer.density_def (s : SingleQubitStabilizer) :
    s.density = Matrix.pureVecDensity s.vec := by rfl

/-- Entrywise evaluation of `SingleQubitStabilizer.density`. -/
@[simp, grind =] theorem SingleQubitStabilizer.density_apply (s : SingleQubitStabilizer)
    (a b : Bool) : s.density a b = s.vec a * star (s.vec b) := by
  rw [density_def, Matrix.pureVecDensity_apply]

/-- Every single-qubit stabilizer density matrix is Hermitian. -/
theorem SingleQubitStabilizer.isHermitian_density (s : SingleQubitStabilizer) :
    s.density.IsHermitian := Matrix.pureVecDensity_isHermitian s.vec

/-- Every single-qubit stabilizer density matrix has unit trace. -/
@[simp] theorem SingleQubitStabilizer.trace_density (s : SingleQubitStabilizer) :
    s.density.trace = 1 := by
  rw [density_def, Matrix.trace_pureVecDensity, s.sum_norm_sq_vec]; simp

/-- Every single-qubit stabilizer density matrix satisfies `Matrix.IsDensityMatrix`. -/
theorem SingleQubitStabilizer.isDensityMatrix_density (s : SingleQubitStabilizer) :
    s.density.IsDensityMatrix := Matrix.isDensityMatrix_pureVecDensity s.sum_norm_sq_vec

/-- Completeness of the Pauli-$Z$ eigenbasis: $|0\rangle\langle 0| + |1\rangle\langle 1| = I$. -/
theorem density_ket0_add_ket1 :
    SingleQubitStabilizer.ket0.density + SingleQubitStabilizer.ket1.density = 1 := by
  ext a b; cases a <;> cases b <;> simp

/-- Completeness of the Pauli-$X$ eigenbasis: $|+\rangle\langle +| + |-\rangle\langle -| = I$. -/
theorem density_ketPlus_add_ketMinus :
    SingleQubitStabilizer.ketPlus.density + SingleQubitStabilizer.ketMinus.density = 1 := by
  ext a b; cases a <;> cases b <;> simp [inv_sqrt_two_mul_inv_sqrt_two] <;> ring

/-- Completeness of the Pauli-$Y$ eigenbasis:
$|+i\rangle\langle +i| + |-i\rangle\langle -i| = I$. -/
theorem density_ketYPlus_add_ketYMinus :
    SingleQubitStabilizer.ketYPlus.density + SingleQubitStabilizer.ketYMinus.density = 1 := by
  ext a b; cases a <;> cases b <;>
    simp [mul_left_comm, mul_comm, inv_sqrt_two_mul_inv_sqrt_two]
  · norm_num
  · ring_nf; simp [Complex.I_sq]

/-- The sum of all six single-qubit stabilizer density matrices equals $3 I_2$. -/
theorem sum_density_singleQubitStabilizer :
    ∑ s : SingleQubitStabilizer, s.density = (3 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  rw [sum_singleQubitStabilizer]
  have hre :
      SingleQubitStabilizer.ket0.density + SingleQubitStabilizer.ket1.density +
        SingleQubitStabilizer.ketPlus.density + SingleQubitStabilizer.ketMinus.density +
        SingleQubitStabilizer.ketYPlus.density + SingleQubitStabilizer.ketYMinus.density =
      (SingleQubitStabilizer.ket0.density + SingleQubitStabilizer.ket1.density) +
        (SingleQubitStabilizer.ketPlus.density + SingleQubitStabilizer.ketMinus.density) +
        (SingleQubitStabilizer.ketYPlus.density + SingleQubitStabilizer.ketYMinus.density) := by
    abel
  rw [hre, density_ket0_add_ket1, density_ketPlus_add_ketMinus, density_ketYPlus_add_ketYMinus]
  ext a b; cases a <;> cases b <;> simp <;> ring

/-- Stabilizer 1-design average: the uniform average of the six stabilizer projectors is
$\frac{1}{2} I_2$. -/
theorem avg_density_singleQubitStabilizer :
    (6 : ℂ)⁻¹ • ∑ s : SingleQubitStabilizer, s.density =
      (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  rw [sum_density_singleQubitStabilizer, smul_smul]; congr 1; norm_num

/-- Single-qubit classical shadow snapshot $\hat{\rho}_s = 3 |s\rangle\langle s| - I_2$. -/
noncomputable def SingleQubitStabilizer.snapshot
    (s : SingleQubitStabilizer) : Matrix Bool Bool ℂ :=
  (3 : ℂ) • s.density - 1

/-- Definitional expansion of `SingleQubitStabilizer.snapshot`. -/
theorem SingleQubitStabilizer.snapshot_def (s : SingleQubitStabilizer) :
    s.snapshot = (3 : ℂ) • s.density - 1 := by rfl

/-- Entrywise evaluation of `SingleQubitStabilizer.snapshot`. -/
@[simp, grind =] theorem SingleQubitStabilizer.snapshot_apply (s : SingleQubitStabilizer)
    (a b : Bool) : s.snapshot a b = 3 * s.density a b - (1 : Matrix Bool Bool ℂ) a b := by
  rw [snapshot_def]; rfl

/-- Every single-qubit classical shadow snapshot is Hermitian. -/
theorem SingleQubitStabilizer.isHermitian_snapshot (s : SingleQubitStabilizer) :
    s.snapshot.IsHermitian := by
  rw [Matrix.IsHermitian, snapshot_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, s.isHermitian_density.eq]
  simp

/-- Every single-qubit classical shadow snapshot has unit trace. -/
@[simp] theorem SingleQubitStabilizer.trace_snapshot (s : SingleQubitStabilizer) :
    s.snapshot.trace = 1 := by
  rw [snapshot_def, Matrix.trace_sub, Matrix.trace_smul, s.trace_density, Matrix.trace_one]
  norm_num

private lemma trace_mul_density_eval (A : Matrix Bool Bool ℂ) (s : SingleQubitStabilizer) :
    (A * s.density).trace =
      A false false * s.density false false + A false true * s.density true false +
      A true false * s.density false true + A true true * s.density true true := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Matrix.mul_apply]; ring

/-- Single-qubit classical shadow inversion identity: for every $2 \times 2$ complex matrix $A$,
$\frac{1}{3} \sum_{s} \mathrm{tr}(A |s\rangle\langle s|)\, \hat{\rho}_s = A$. -/
theorem singleQubit_shadow_inversion (A : Matrix Bool Bool ℂ) :
    (3 : ℂ)⁻¹ • ∑ s : SingleQubitStabilizer, (A * s.density).trace • s.snapshot = A := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, inv_sqrt_two_mul_inv_sqrt_two]
  have hsq4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = (4 : ℂ)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq2]; norm_num
  ext a b
  rw [Matrix.smul_apply, Matrix.sum_apply, sum_singleQubitStabilizer]
  simp only [Matrix.smul_apply, smul_eq_mul, trace_mul_density_eval,
    SingleQubitStabilizer.snapshot_apply, SingleQubitStabilizer.density_apply]
  cases a <;> cases b <;>
    simp only [SingleQubitStabilizer.vec_ket0_false, SingleQubitStabilizer.vec_ket0_true,
      SingleQubitStabilizer.vec_ket1_false, SingleQubitStabilizer.vec_ket1_true,
      SingleQubitStabilizer.vec_ketPlus_false, SingleQubitStabilizer.vec_ketPlus_true,
      SingleQubitStabilizer.vec_ketMinus_false, SingleQubitStabilizer.vec_ketMinus_true,
      SingleQubitStabilizer.vec_ketYPlus_false, SingleQubitStabilizer.vec_ketYPlus_true,
      SingleQubitStabilizer.vec_ketYMinus_false, SingleQubitStabilizer.vec_ketYMinus_true,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true, Complex.star_def, map_zero, map_one, map_neg, map_mul, map_inv₀,
      Complex.conj_ofReal, Complex.conj_I, mul_zero, mul_one, neg_mul, mul_neg, neg_neg] <;>
    (ring_nf; simp [Complex.I_sq, hsq2, hsq4]; ring)

end SingleQubitStabilizer

/-! ### Section 2: Multi-Qubit Stabilizer Product States and Classical Shadow Inversion -/

section MultiQubitStabilizer

variable {V : Type*}

/-- Tensor-product amplitude vector $\bigotimes_{v \in V} |s_v\rangle$ on `V → Bool`. -/
noncomputable def SingleQubitStabilizer.prodVec [Fintype V]
    (s : V → SingleQubitStabilizer) : (V → Bool) → ℂ := fun x ↦ ∏ v : V, (s v).vec (x v)

/-- Definitional expansion of `SingleQubitStabilizer.prodVec`. -/
theorem SingleQubitStabilizer.prodVec_def [Fintype V] (s : V → SingleQubitStabilizer) :
    prodVec s = fun x ↦ ∏ v : V, (s v).vec (x v) := by rfl

/-- Pointwise evaluation of `SingleQubitStabilizer.prodVec`. -/
@[simp, grind =] theorem SingleQubitStabilizer.prodVec_apply [Fintype V]
    (s : V → SingleQubitStabilizer) (x : V → Bool) :
    prodVec s x = ∏ v : V, (s v).vec (x v) := by rfl

/-- Tensor-product density matrix $\bigotimes_{v \in V} |s_v\rangle\langle s_v|$. -/
noncomputable def SingleQubitStabilizer.prodDensity [Fintype V]
    (s : V → SingleQubitStabilizer) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.piKronecker fun v ↦ (s v).density

/-- Definitional expansion of `SingleQubitStabilizer.prodDensity`. -/
theorem SingleQubitStabilizer.prodDensity_def [Fintype V] (s : V → SingleQubitStabilizer) :
    prodDensity s = Matrix.piKronecker fun v ↦ (s v).density := by rfl

/-- Entrywise evaluation of `SingleQubitStabilizer.prodDensity`. -/
@[simp, grind =] theorem SingleQubitStabilizer.prodDensity_apply [Fintype V]
    (s : V → SingleQubitStabilizer) (x y : V → Bool) :
    prodDensity s x y = ∏ v : V, (s v).density (x v) (y v) := by
  rw [prodDensity_def, Matrix.piKronecker_apply]

/-- Tensor-product classical shadow snapshot $\bigotimes_{v \in V} \hat{\rho}_{s_v}$. -/
noncomputable def SingleQubitStabilizer.prodSnapshot [Fintype V]
    (s : V → SingleQubitStabilizer) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.piKronecker fun v ↦ (s v).snapshot

/-- Definitional expansion of `SingleQubitStabilizer.prodSnapshot`. -/
theorem SingleQubitStabilizer.prodSnapshot_def [Fintype V] (s : V → SingleQubitStabilizer) :
    prodSnapshot s = Matrix.piKronecker fun v ↦ (s v).snapshot := by rfl

/-- Entrywise evaluation of `SingleQubitStabilizer.prodSnapshot`. -/
@[simp, grind =] theorem SingleQubitStabilizer.prodSnapshot_apply [Fintype V]
    (s : V → SingleQubitStabilizer) (x y : V → Bool) :
    prodSnapshot s x y = ∏ v : V, (s v).snapshot (x v) (y v) := by
  rw [prodSnapshot_def, Matrix.piKronecker_apply]

/-- The product stabilizer density matrix equals `Matrix.pureVecDensity` of the product vector. -/
theorem SingleQubitStabilizer.prodDensity_eq_pureVecDensity [Fintype V]
    (s : V → SingleQubitStabilizer) : prodDensity s = Matrix.pureVecDensity (prodVec s) := by
  ext x y
  simp only [prodDensity_apply, SingleQubitStabilizer.density_apply, Matrix.pureVecDensity_apply,
    prodVec_apply, Finset.prod_mul_distrib, Complex.star_def, map_prod]

/-- Every product stabilizer state vector has unit $\ell^2$ norm. -/
theorem SingleQubitStabilizer.sum_norm_sq_prodVec [Fintype V] [DecidableEq V]
    (s : V → SingleQubitStabilizer) : ∑ x : V → Bool, ‖prodVec s x‖ ^ 2 = 1 := by
  have hnorm : ∀ x : V → Bool, ‖prodVec s x‖ ^ 2 = ∏ v : V, ‖(s v).vec (x v)‖ ^ 2 := fun x ↦ by
    rw [prodVec_apply, norm_prod, Finset.prod_pow]
  simp_rw [hnorm]
  rw [← Fintype.prod_sum fun v b ↦ ‖(s v).vec b‖ ^ 2]
  simp_rw [SingleQubitStabilizer.sum_norm_sq_vec, Finset.prod_const_one]

/-- Every multi-qubit product stabilizer density matrix satisfies `Matrix.IsDensityMatrix`. -/
theorem SingleQubitStabilizer.isDensityMatrix_prodDensity [Fintype V] [DecidableEq V]
    (s : V → SingleQubitStabilizer) : (prodDensity s).IsDensityMatrix := by
  rw [prodDensity_eq_pureVecDensity]
  exact Matrix.isDensityMatrix_pureVecDensity (sum_norm_sq_prodVec s)

/-- Every multi-qubit product classical shadow snapshot is Hermitian. -/
theorem SingleQubitStabilizer.isHermitian_prodSnapshot [Fintype V]
    (s : V → SingleQubitStabilizer) : (prodSnapshot s).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun v ↦ (s v).isHermitian_snapshot

/-- Every multi-qubit product classical shadow snapshot has unit trace. -/
@[simp] theorem SingleQubitStabilizer.trace_prodSnapshot [Fintype V] [DecidableEq V]
    (s : V → SingleQubitStabilizer) : (prodSnapshot s).trace = 1 := by
  rw [prodSnapshot_def, Matrix.trace_piKronecker]; simp [SingleQubitStabilizer.trace_snapshot]

/-- Summing all $6^{|V|}$ multi-qubit product stabilizer density matrices gives $3^{|V|} I$. -/
theorem sum_prodDensity (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ s : V → SingleQubitStabilizer, SingleQubitStabilizer.prodDensity s =
      ((3 : ℂ) ^ Fintype.card V) • (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [SingleQubitStabilizer.prodDensity_apply]
  rw [← Fintype.prod_sum fun v (sv : SingleQubitStabilizer) ↦ sv.density (x v) (y v)]
  have hsite : ∀ v : V, (∑ sv : SingleQubitStabilizer, sv.density (x v) (y v)) =
      (3 : ℂ) * (1 : Matrix Bool Bool ℂ) (x v) (y v) := fun v ↦ by
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun sum_density_singleQubitStabilizer (x v)) (y v)
  simp_rw [hsite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  simpa [Matrix.piKronecker_apply] using congrFun (congrFun
    (Matrix.piKronecker_one (ι := V) (α := fun _ : V ↦ Bool) (R := ℂ)) x) y

private lemma single_eq_piKronecker [Fintype V] (a b : V → Bool) :
    Matrix.single a b (1 : ℂ) =
      Matrix.piKronecker fun v : V ↦ Matrix.single (a v) (b v) (1 : ℂ) := by
  classical
  ext x y; rw [Matrix.single_apply, Matrix.piKronecker_apply]
  by_cases h : a = x ∧ b = y
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    have hex : ∃ v : V, ¬(a v = x v ∧ b v = y v) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun v ↦ (hall v).1, funext fun v ↦ (hall v).2⟩
    obtain ⟨v, hv⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])).symm

private lemma multiQubit_shadow_inversion_piKronecker [Fintype V] [DecidableEq V]
    (M : V → Matrix Bool Bool ℂ) :
    ((3 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ s : V → SingleQubitStabilizer,
          (Matrix.piKronecker M * SingleQubitStabilizer.prodDensity s).trace •
            SingleQubitStabilizer.prodSnapshot s = Matrix.piKronecker M := by
  have h3pow : ((3 : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (by norm_num)
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.piKronecker_apply]
  have hterm : ∀ s : V → SingleQubitStabilizer,
      ((Matrix.piKronecker M * SingleQubitStabilizer.prodDensity s).trace •
          SingleQubitStabilizer.prodSnapshot s) x y =
        ∏ v : V, (M v * (s v).density).trace * (s v).snapshot (x v) (y v) := fun s ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, SingleQubitStabilizer.prodDensity_def,
      Matrix.piKronecker_mul, Matrix.trace_piKronecker, SingleQubitStabilizer.prodSnapshot_apply,
      Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun v (sv : SingleQubitStabilizer) ↦
    (M v * sv.density).trace * sv.snapshot (x v) (y v)]
  have hsite : ∀ v : V,
      (∑ sv : SingleQubitStabilizer, (M v * sv.density).trace * sv.snapshot (x v) (y v)) =
        (3 : ℂ) * M v (x v) (y v) := fun v ↦ by
    have h := congrFun (congrFun (singleQubit_shadow_inversion (M v)) (x v)) (y v)
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    simpa [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h3] using
      congrArg ((3 : ℂ) * ·) h
  simp_rw [hsite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ h3pow, one_mul]

/-- Multi-qubit classical shadow inversion identity: for any finite qubit index set `V` and any
complex matrix $A \in \mathrm{Mat}_{2^{|V|} \times 2^{|V|}}(\mathbb{C})$,
$3^{-|V|} \sum_{s : V \to \mathcal{S}_1} \mathrm{tr}(A \rho_s)\, \hat{\rho}_s = A$. -/
theorem multiQubit_shadow_inversion [Fintype V] [DecidableEq V]
    (A : Matrix (V → Bool) (V → Bool) ℂ) :
    ((3 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ s : V → SingleQubitStabilizer,
          (A * SingleQubitStabilizer.prodDensity s).trace •
            SingleQubitStabilizer.prodSnapshot s = A := by
  have hA : A = ∑ a : V → Bool, ∑ b : V → Bool, A a b • Matrix.single a b (1 : ℂ) := by
    ext x y; rw [Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hA]
  simp_rw [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  have hcomm :
      (∑ a : V → Bool, ∑ s : V → SingleQubitStabilizer, ∑ b : V → Bool,
          (A a b * (Matrix.single a b (1 : ℂ) * SingleQubitStabilizer.prodDensity s).trace) •
            SingleQubitStabilizer.prodSnapshot s) =
        ∑ a : V → Bool, ∑ b : V → Bool, ∑ s : V → SingleQubitStabilizer,
          (A a b * (Matrix.single a b (1 : ℂ) * SingleQubitStabilizer.prodDensity s).trace) •
            SingleQubitStabilizer.prodSnapshot s :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hA.symm
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpull :
      ((3 : ℂ) ^ Fintype.card V)⁻¹ •
          ∑ s : V → SingleQubitStabilizer,
            (A a b * (Matrix.single a b (1 : ℂ) * SingleQubitStabilizer.prodDensity s).trace) •
              SingleQubitStabilizer.prodSnapshot s =
        A a b • (((3 : ℂ) ^ Fintype.card V)⁻¹ •
          ∑ s : V → SingleQubitStabilizer,
            (Matrix.single a b (1 : ℂ) * SingleQubitStabilizer.prodDensity s).trace •
              SingleQubitStabilizer.prodSnapshot s) := by
    rw [smul_comm]; congr 1; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
  rw [hpull, single_eq_piKronecker a b, multiQubit_shadow_inversion_piKronecker]

end MultiQubitStabilizer

/-! ### Section 3: Pauli Labels, Site-Lifted Paulis, and SWAP Operators -/

section PauliOperators

/-- Labels for the three non-identity single-qubit Pauli operators $X$, $Y$, and $Z$. -/
inductive PauliLabel : Type | X | Y | Z
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of the three Pauli labels. -/
instance instFintypePauliLabel : Fintype PauliLabel where
  elems := {.X, .Y, .Z}
  complete P := by cases P <;> simp

/-- There are exactly $3$ Pauli labels `X`, `Y`, `Z`. -/
@[simp] theorem card_pauliLabel : Fintype.card PauliLabel = 3 := by decide

/-- Explicit expansion of a sum over all three Pauli labels. -/
theorem sum_pauliLabel {M : Type*} [AddCommMonoid M] (f : PauliLabel → M) :
    ∑ P : PauliLabel, f P = f .X + f .Y + f .Z := by
  change ({.X, .Y, .Z} : Finset PauliLabel).sum f = _; simp [add_assoc]

private def PauliLabel.xBit : PauliLabel → Bool
  | .X => true
  | .Y => true
  | .Z => false

private def PauliLabel.zBit : PauliLabel → Bool
  | .X => false
  | .Y => true
  | .Z => true

/-- The $2 \times 2$ complex Pauli matrix on `Bool` indexed by `PauliLabel`, factored onto
`QuantumInformation.pauliBitMat`. -/
noncomputable def PauliLabel.mat (P : PauliLabel) : Matrix Bool Bool ℂ :=
  (pauliBitMat P.xBit P.zBit).reindex finTwoEquiv finTwoEquiv

/-- Definitional expansion of `PauliLabel.mat`. -/
theorem PauliLabel.mat_def (P : PauliLabel) :
    P.mat = match P with
      | .X => Matrix.of fun a b ↦ if a = b then 0 else 1
      | .Y => Matrix.of fun | false, true => -Complex.I | true, false => Complex.I | _, _ => 0
      | .Z => Matrix.of fun | false, false => 1 | true, true => -1 | _, _ => 0 := by
  cases P <;> ext a b <;> cases a <;> cases b <;>
    simp [PauliLabel.mat, PauliLabel.xBit, PauliLabel.zBit, finTwoEquiv]

/-- Entrywise evaluation of `PauliLabel.X.mat`. -/
@[simp, grind =] theorem PauliLabel.mat_X_apply (a b : Bool) :
    PauliLabel.X.mat a b = if a = b then 0 else 1 := by
  cases a <;> cases b <;> simp [PauliLabel.mat_def]

/-- Entrywise evaluation of `PauliLabel.Y.mat`. -/
@[simp, grind =] theorem PauliLabel.mat_Y_apply (a b : Bool) :
    PauliLabel.Y.mat a b =
      match a, b with | false, true => -Complex.I | true, false => Complex.I | _, _ => 0 := by
  cases a <;> cases b <;> simp [PauliLabel.mat_def]

/-- Entrywise evaluation of `PauliLabel.Z.mat`. -/
@[simp, grind =] theorem PauliLabel.mat_Z_apply (a b : Bool) :
    PauliLabel.Z.mat a b =
      match a, b with | false, false => 1 | true, true => -1 | _, _ => 0 := by
  cases a <;> cases b <;> simp [PauliLabel.mat_def]

/-- Every single-qubit Pauli matrix `P.mat` is Hermitian. -/
theorem PauliLabel.isHermitian_mat (P : PauliLabel) : P.mat.IsHermitian := by
  ext a b
  simpa [PauliLabel.mat, Matrix.conjTranspose_apply] using
    congrFun₂ (pauliBitMat_isHermitian P.xBit P.zBit).eq
      (finTwoEquiv.symm a) (finTwoEquiv.symm b)

/-- Every single-qubit Pauli matrix is involutive: $P^2 = I_2$. -/
@[simp] theorem PauliLabel.mat_mul_self (P : PauliLabel) : P.mat * P.mat = 1 := by
  rw [PauliLabel.mat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ finTwoEquiv.symm,
    pauliBitMat_mul_self, Matrix.submatrix_one_equiv]

/-- Every single-qubit Pauli matrix belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem PauliLabel.mat_mem_unitaryGroup (P : PauliLabel) :
    P.mat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, P.isHermitian_mat.eq,
    P.mat_mul_self]

/-- Every single-qubit Pauli matrix is traceless. -/
@[simp] theorem PauliLabel.trace_mat (P : PauliLabel) : P.mat.trace = 0 := by
  cases P <;> simp [PauliLabel.mat_def, Matrix.trace]

private noncomputable def siteCoordEquiv (V : Type*) [Fintype V] :
    (V → Bool) ≃ (Fin (Fintype.card V) → Bool) where
  toFun x k := x ((Fintype.equivFin V).symm k)
  invFun y v := y (Fintype.equivFin V v)
  left_inv x := funext fun v ↦ by simp
  right_inv y := funext fun k ↦ by simp

/-- Site-$i$ lift of a single-qubit Pauli operator `P` to the multi-qubit register `V → Bool`,
factored onto `QuantumInformation.pauliNMat 0`. -/
noncomputable def PauliLabel.siteMat {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (pauliNMat 0
    (fun k ↦ if (Fintype.equivFin V).symm k = i then P.xBit else false)
    (fun k ↦ if (Fintype.equivFin V).symm k = i then P.zBit else false)).reindex
      (siteCoordEquiv V).symm (siteCoordEquiv V).symm

/-- Definitional expansion of `PauliLabel.siteMat`. -/
theorem PauliLabel.siteMat_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) :
    P.siteMat i = Matrix.subsystemLift (α := fun _ : V ↦ Bool) i P.mat := by
  ext a b
  rw [PauliLabel.siteMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    pauliNMat_def, pauliPhase_zero, one_mul, Matrix.subsystemLift_apply]
  have hprod :
      (∏ k : Fin (Fintype.card V),
        pauliBitMat
          (if (Fintype.equivFin V).symm k = i then P.xBit else false)
          (if (Fintype.equivFin V).symm k = i then P.zBit else false)
          (finTwoEquiv.symm (siteCoordEquiv V a k))
          (finTwoEquiv.symm (siteCoordEquiv V b k))) =
      ∏ v : V,
        pauliBitMat
          (if v = i then P.xBit else false)
          (if v = i then P.zBit else false)
          (finTwoEquiv.symm (a v)) (finTwoEquiv.symm (b v)) := by
    refine Fintype.prod_equiv (Fintype.equivFin V).symm _ _ fun k ↦ ?_
    simp [siteCoordEquiv]
  rw [hprod]
  split_ifs with hall
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        (∏ v ∈ Finset.univ.erase i,
          pauliBitMat (if v = i then P.xBit else false) (if v = i then P.zBit else false)
            (finTwoEquiv.symm (a v)) (finTwoEquiv.symm (b v))) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
      simp only [hvi, ↓reduceIte, hall v hvi, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [hrest, mul_one]
    simp only [↓reduceIte]
    rfl
  · push Not at hall
    obtain ⟨v, hvi, hne⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    simp only [hvi, ↓reduceIte, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hne)]

/-- Entrywise evaluation of `PauliLabel.siteMat`. -/
@[simp, grind =] theorem PauliLabel.siteMat_apply {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) (x y : V → Bool) :
    P.siteMat i x y = if ∀ j, j ≠ i → x j = y j then P.mat (x i) (y i) else 0 := by
  rw [siteMat_def, Matrix.subsystemLift_apply]

/-- Every site-lifted Pauli operator is Hermitian. -/
theorem PauliLabel.isHermitian_siteMat {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) : (P.siteMat i).IsHermitian := by
  rw [siteMat_def]
  exact P.isHermitian_mat.subsystemLift i

/-- Every site-lifted Pauli operator is involutive: $P_i^2 = I$. -/
@[simp] theorem PauliLabel.siteMat_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) : P.siteMat i * P.siteMat i = 1 := by
  rw [siteMat_def, ← Matrix.subsystemLift_mul, P.mat_mul_self, Matrix.subsystemLift_one]

/-- Every site-lifted Pauli operator is unitary. -/
theorem PauliLabel.siteMat_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) : P.siteMat i ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (P.isHermitian_siteMat i).eq,
    P.siteMat_mul_self]

/-- Every site-lifted Pauli operator is traceless. -/
@[simp] theorem PauliLabel.trace_siteMat {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliLabel) (i : V) : (P.siteMat i).trace = 0 := by
  rw [siteMat_def, ← Matrix.trace_sitePerm i, Matrix.sitePerm_subsystemLift_self,
    Matrix.trace_kronecker, P.trace_mat, mul_zero]

/-- Pauli operators acting on distinct sites commute. -/
theorem PauliLabel.commute_siteMat_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : PauliLabel) {i j : V} (hij : i ≠ j) : Commute (P.siteMat i) (Q.siteMat j) := by
  rw [siteMat_def, siteMat_def]
  exact Matrix.commute_subsystemLift_of_ne (α := fun _ : V ↦ Bool) hij P.mat Q.mat

private lemma siteMat_fin_eq_pauliNMat {n : ℕ} (P : PauliLabel) (i : Fin n) :
    P.siteMat i =
      pauliNMat 0 (Function.update (fun _ ↦ false) i P.xBit)
        (Function.update (fun _ ↦ false) i P.zBit) := by
  ext a b
  rw [PauliLabel.siteMat_apply, pauliNMat_def, pauliPhase_zero, one_mul]
  split_ifs with hall
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        (∏ j ∈ Finset.univ.erase i,
          pauliBitMat (Function.update (fun _ : Fin n ↦ false) i P.xBit j)
            (Function.update (fun _ : Fin n ↦ false) i P.zBit j)
            (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hji, Function.update_of_ne hji, hall j hji,
        pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [hrest, mul_one, Function.update_self, Function.update_self]
    rfl
  · push Not at hall
    obtain ⟨j, hji, hne⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Function.update_of_ne hji, Function.update_of_ne hji, pauliBitMat_false_false,
        Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hne)])).symm

/-- On `Fin n`, `PauliLabel.X.siteMat i` coincides with `pauliSiteX i`. -/
theorem PauliLabel.siteMat_X_eq_pauliSiteX {n : ℕ} (i : Fin n) :
    PauliLabel.X.siteMat i = (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [pauliSiteX_def, coe_pauliNUnitary]
  simpa [PauliLabel.xBit, PauliLabel.zBit, Function.update_eq_self] using
    siteMat_fin_eq_pauliNMat .X i

/-- On `Fin n`, `PauliLabel.Y.siteMat i` coincides with `pauliSiteY i`. -/
theorem PauliLabel.siteMat_Y_eq_pauliSiteY {n : ℕ} (i : Fin n) :
    PauliLabel.Y.siteMat i = (pauliSiteY i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [pauliSiteY_def, coe_pauliNUnitary]
  exact siteMat_fin_eq_pauliNMat .Y i

/-- On `Fin n`, `PauliLabel.Z.siteMat i` coincides with `pauliSiteZ i`. -/
theorem PauliLabel.siteMat_Z_eq_pauliSiteZ {n : ℕ} (i : Fin n) :
    PauliLabel.Z.siteMat i = (pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [pauliSiteZ_def, coe_pauliNUnitary]
  simpa [PauliLabel.xBit, PauliLabel.zBit, Function.update_eq_self] using
    siteMat_fin_eq_pauliNMat .Z i

end PauliOperators

section SwapOperators

private noncomputable def permMatrix {α : Type*} (σ : α → α) : Matrix α α ℂ := by
  classical exact Matrix.of fun x y ↦ if σ x = y then 1 else 0

private lemma permMatrix_apply_eq {α : Type*} (σ : α → α) (x : α) :
    permMatrix σ x (σ x) = 1 := by
  classical change (if σ x = σ x then (1 : ℂ) else 0) = 1; simp

private lemma permMatrix_apply_ne {α : Type*} (σ : α → α) {x y : α} (h : σ x ≠ y) :
    permMatrix σ x y = 0 := by
  classical change (if σ x = y then (1 : ℂ) else 0) = 0; simp [h]

private lemma permMatrix_apply_ite {α : Type*} [DecidableEq α] (σ : α → α) (x y : α) :
    permMatrix σ x y = if σ x = y then 1 else 0 := by
  by_cases h : σ x = y
  · subst h; rw [permMatrix_apply_eq, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
  · rw [permMatrix_apply_ne σ h, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

private lemma permMatrix_isHermitian {α : Type*} (σ : α → α) (hσ : Function.Involutive σ) :
    (permMatrix σ).IsHermitian := by
  classical
  ext x y; rw [Matrix.conjTranspose_apply]
  by_cases h : σ x = y
  · subst h
    have hxx : permMatrix σ (σ x) x = 1 := by simpa only [hσ x] using permMatrix_apply_eq σ (σ x)
    rw [permMatrix_apply_eq, hxx, star_one]
  · have h' : σ y ≠ x := fun hy ↦ h (by rw [← hy, hσ y])
    rw [permMatrix_apply_ne σ h', permMatrix_apply_ne σ h, star_zero]

private lemma permMatrix_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) (hσ : Function.Involutive σ) : permMatrix σ * permMatrix σ = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ x)]
  · rw [permMatrix_apply_eq, one_mul]
    by_cases h : x = y
    · subst h
      have hxx : permMatrix σ (σ x) x = 1 := by
        simpa only [hσ x] using permMatrix_apply_eq σ (σ x)
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, hxx]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, permMatrix_apply_ne σ (by rwa [hσ x])]
  · intro z _ hz; rw [permMatrix_apply_ne σ (Ne.symm hz), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma permMatrix_conj {α : Type*} [Fintype α]
    (σ : α → α) (hσ : Function.Involutive σ) (M : Matrix α α ℂ) (x y : α) :
    (permMatrix σ * M * permMatrix σ) x y = M (σ x) (σ y) := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ y)]
  · rw [Finset.sum_eq_single (σ x)]
    · have hyy : permMatrix σ (σ y) y = 1 := by
        simpa only [hσ y] using permMatrix_apply_eq σ (σ y)
      rw [permMatrix_apply_eq, one_mul, hyy, mul_one]
    · intro z _ hz; rw [permMatrix_apply_ne σ (Ne.symm hz), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro z _ hz
    exact by rw [permMatrix_apply_ne σ (fun h ↦ hz (by rw [← h, hσ z])), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Permutation matrix on `V → Bool` swapping qubits `i` and `j`. -/
noncomputable def swapQubits {V : Type*} [DecidableEq V] (i j : V) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  permMatrix fun x : V → Bool ↦ x ∘ Equiv.swap i j

/-- Entrywise evaluation of `swapQubits` on matching swapped bitstrings. -/
theorem swapQubits_apply_eq {V : Type*} [DecidableEq V] (i j : V) (x : V → Bool) :
    swapQubits i j x (x ∘ Equiv.swap i j) = 1 := permMatrix_apply_eq _ x

/-- Entrywise evaluation of `swapQubits` off the permutation graph. -/
theorem swapQubits_apply_ne {V : Type*} [DecidableEq V] (i j : V) {x y : V → Bool}
    (h : x ∘ Equiv.swap i j ≠ y) : swapQubits i j x y = 0 := permMatrix_apply_ne _ h

/-- Entrywise evaluation of `swapQubits`. -/
@[simp, grind =] theorem swapQubits_apply {V : Type*} [Fintype V] [DecidableEq V] (i j : V)
    (x y : V → Bool) : swapQubits i j x y = if x ∘ Equiv.swap i j = y then 1 else 0 :=
  permMatrix_apply_ite _ x y

/-- Definitional expansion of `swapQubits` on a finite register. -/
theorem swapQubits_def {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    swapQubits i j = Matrix.of fun x y ↦ if x ∘ Equiv.swap i j = y then 1 else 0 := by
  ext x y; exact swapQubits_apply i j x y

private lemma swapQubits_invol {V : Type*} [DecidableEq V] (i j : V) :
    Function.Involutive (fun x : V → Bool ↦ x ∘ Equiv.swap i j) := fun x ↦ by funext v; simp

/-- Swapping a qubit with itself is the identity matrix. -/
@[simp] theorem swapQubits_self {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    swapQubits i i = 1 := by
  ext x y; by_cases h : x = y <;> simp [swapQubits_apply, Matrix.one_apply, h]

/-- `swapQubits i j` is Hermitian. -/
theorem isHermitian_swapQubits {V : Type*} [DecidableEq V] (i j : V) :
    (swapQubits i j).IsHermitian := permMatrix_isHermitian _ (swapQubits_invol i j)

/-- `swapQubits i j` is involutive. -/
@[simp] theorem swapQubits_mul_self {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    swapQubits i j * swapQubits i j = 1 := permMatrix_mul_self _ (swapQubits_invol i j)

/-- `swapQubits i j` is unitary. -/
theorem swapQubits_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    swapQubits i j ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_swapQubits i j).eq, swapQubits_mul_self]

/-- Bipartite SWAP operator on `(V → Bool) × (V → Bool)` exchanging qubit `i` between the two
copies of the register `V`. -/
noncomputable def swapBipartite {V : Type*} [DecidableEq V] (i : V) :
    Matrix ((V → Bool) × (V → Bool)) ((V → Bool) × (V → Bool)) ℂ :=
  permMatrix fun p : (V → Bool) × (V → Bool) ↦
    (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))

/-- Entrywise evaluation of `swapBipartite` on matching swapped pairs. -/
theorem swapBipartite_apply_eq {V : Type*} [DecidableEq V] (i : V)
    (p : (V → Bool) × (V → Bool)) :
    swapBipartite i p (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)) = 1 :=
  permMatrix_apply_eq _ p

/-- Entrywise evaluation of `swapBipartite` off the permutation graph. -/
theorem swapBipartite_apply_ne {V : Type*} [DecidableEq V] (i : V)
    {p q : (V → Bool) × (V → Bool)}
    (h : (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)) ≠ q) :
    swapBipartite i p q = 0 := permMatrix_apply_ne _ h

/-- Entrywise evaluation of `swapBipartite`. -/
@[simp, grind =] theorem swapBipartite_apply {V : Type*} [Fintype V] [DecidableEq V] (i : V)
    (p q : (V → Bool) × (V → Bool)) :
    swapBipartite i p q =
      if (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)) = q then 1 else 0 :=
  permMatrix_apply_ite _ p q

/-- Definitional expansion of `swapBipartite` on a finite register. -/
theorem swapBipartite_def {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    swapBipartite i = Matrix.of fun p q ↦
      if (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)) = q then 1 else 0 := by
  ext p q; exact swapBipartite_apply i p q

private lemma swapBipartite_invol {V : Type*} [DecidableEq V] (i : V) :
    Function.Involutive (fun p : (V → Bool) × (V → Bool) ↦
      (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))) := by rintro ⟨x₁, x₂⟩; simp

/-- `swapBipartite i` is Hermitian. -/
theorem isHermitian_swapBipartite {V : Type*} [DecidableEq V] (i : V) :
    (swapBipartite i).IsHermitian := permMatrix_isHermitian _ (swapBipartite_invol i)

/-- `swapBipartite i` is involutive. -/
@[simp] theorem swapBipartite_mul_self {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    swapBipartite i * swapBipartite i = 1 := permMatrix_mul_self _ (swapBipartite_invol i)

/-- `swapBipartite i` is unitary. -/
theorem swapBipartite_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    swapBipartite i ∈ Matrix.unitaryGroup ((V → Bool) × (V → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_swapBipartite i).eq, swapBipartite_mul_self]

/-- Global SWAP operator on `(V → Bool) × (V → Bool)` exchanging the two register copies
`(x, y) ↦ (y, x)`. -/
noncomputable def swapAll (V : Type*) :
    Matrix ((V → Bool) × (V → Bool)) ((V → Bool) × (V → Bool)) ℂ :=
  permMatrix (Prod.swap : (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool))

/-- Entrywise evaluation of `swapAll` on swapped pairs. -/
theorem swapAll_apply_eq (V : Type*) (p : (V → Bool) × (V → Bool)) :
    swapAll V p (Prod.swap p) = 1 := permMatrix_apply_eq Prod.swap p

/-- Entrywise evaluation of `swapAll` off the permutation graph. -/
theorem swapAll_apply_ne (V : Type*) {p q : (V → Bool) × (V → Bool)} (h : Prod.swap p ≠ q) :
    swapAll V p q = 0 := permMatrix_apply_ne Prod.swap h

/-- Entrywise evaluation of `swapAll`. -/
@[simp, grind =] theorem swapAll_apply (V : Type*) [Fintype V]
    (p q : (V → Bool) × (V → Bool)) : swapAll V p q = if Prod.swap p = q then 1 else 0 :=
  permMatrix_apply_ite Prod.swap p q

/-- Definitional expansion of `swapAll` on a finite register. -/
theorem swapAll_def (V : Type*) [Fintype V] :
    swapAll V = Matrix.of fun p q ↦ if Prod.swap p = q then 1 else 0 := by
  ext p q; exact swapAll_apply V p q

/-- `swapAll V` is Hermitian. -/
theorem isHermitian_swapAll (V : Type*) : (swapAll V).IsHermitian :=
  permMatrix_isHermitian Prod.swap fun ⟨_, _⟩ ↦ rfl

/-- `swapAll V` is involutive. -/
@[simp] theorem swapAll_mul_self (V : Type*) [Fintype V] [DecidableEq V] :
    swapAll V * swapAll V = 1 := permMatrix_mul_self Prod.swap fun ⟨_, _⟩ ↦ rfl

/-- `swapAll V` is unitary. -/
theorem swapAll_mem_unitaryGroup (V : Type*) [Fintype V] [DecidableEq V] :
    swapAll V ∈ Matrix.unitaryGroup ((V → Bool) × (V → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_swapAll V).eq, swapAll_mul_self]

/-- Conjugating a Kronecker product by `swapAll V` swaps its tensor factors. -/
theorem swapAll_mul_kronecker_mul_swapAll {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix (V → Bool) (V → Bool) ℂ) : swapAll V * (A ⊗ₖ B) * swapAll V = B ⊗ₖ A := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rw [swapAll, permMatrix_conj Prod.swap (fun ⟨_, _⟩ ↦ rfl) (A ⊗ₖ B)]
  simp [Matrix.kroneckerMap_apply, mul_comm]

private lemma single_qubit_swap_pauli (a₁ a₂ b₁ b₂ : Bool) :
    (2 : ℂ)⁻¹ *
      ((1 : Matrix Bool Bool ℂ) a₁ b₁ * (1 : Matrix Bool Bool ℂ) a₂ b₂ +
        (PauliLabel.X.mat a₁ b₁ * PauliLabel.X.mat a₂ b₂ +
          PauliLabel.Y.mat a₁ b₁ * PauliLabel.Y.mat a₂ b₂ +
          PauliLabel.Z.mat a₁ b₁ * PauliLabel.Z.mat a₂ b₂)) =
      if a₂ = b₁ ∧ a₁ = b₂ then 1 else 0 := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp <;> norm_num

/-- SWAP–Pauli expansion identity: the bipartite single-qubit SWAP at site `i` equals
$\frac{1}{2}\bigl(I \otimes I + \sum_{P \in \{X, Y, Z\}} P_i \otimes P_i\bigr)$. -/
theorem swapBipartite_eq_pauli_sum {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    swapBipartite i =
      (2 : ℂ)⁻¹ •
        ((1 : Matrix (V → Bool) (V → Bool) ℂ) ⊗ₖ 1 +
          ∑ P : PauliLabel, P.siteMat i ⊗ₖ P.siteMat i) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rw [swapBipartite_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
    sum_pauliLabel]
  dsimp only
  have hcond :
      (Function.update x₁ i (x₂ i), Function.update x₂ i (x₁ i)) = (y₁, y₂) ↔
        ((∀ j, j ≠ i → x₁ j = y₁ j) ∧ (∀ j, j ≠ i → x₂ j = y₂ j)) ∧
          (x₂ i = y₁ i ∧ x₁ i = y₂ i) := by
    simp only [Prod.mk.injEq, funext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun j hj ↦ by simpa [Function.update_of_ne hj] using h1 j,
        fun j hj ↦ by simpa [Function.update_of_ne hj] using h2 j⟩,
        by simpa using h1 i, by simpa using h2 i⟩,
      fun ⟨⟨h1, h2⟩, hi1, hi2⟩ ↦ ⟨fun j ↦ if hj : j = i then by subst hj; simpa using hi1
          else by simpa [Function.update_of_ne hj] using h1 j hj,
        fun j ↦ if hj : j = i then by subst hj; simpa using hi2
          else by simpa [Function.update_of_ne hj] using h2 j hj⟩⟩
  by_cases hother : (∀ j, j ≠ i → x₁ j = y₁ j) ∧ (∀ j, j ≠ i → x₂ j = y₂ j)
  · rcases hother with ⟨h1, h2⟩
    have hx1y1 : x₁ = y₁ ↔ x₁ i = y₁ i :=
      ⟨fun h ↦ congrFun h i, fun hi ↦ funext fun j ↦ if hj : j = i then hj ▸ hi else h1 j hj⟩
    have hx2y2 : x₂ = y₂ ↔ x₂ i = y₂ i :=
      ⟨fun h ↦ congrFun h i, fun hi ↦ funext fun j ↦ if hj : j = i then hj ▸ hi else h2 j hj⟩
    have h1eq : (1 : Matrix (V → Bool) (V → Bool) ℂ) x₁ y₁ =
        (1 : Matrix Bool Bool ℂ) (x₁ i) (y₁ i) := by simp [Matrix.one_apply, hx1y1]
    have h2eq : (1 : Matrix (V → Bool) (V → Bool) ℂ) x₂ y₂ =
        (1 : Matrix Bool Bool ℂ) (x₂ i) (y₂ i) := by simp [Matrix.one_apply, hx2y2]
    have hP : ∀ P : PauliLabel, (P.siteMat i ⊗ₖ P.siteMat i) (x₁, x₂) (y₁, y₂) =
        P.mat (x₁ i) (y₁ i) * P.mat (x₂ i) (y₂ i) := fun P ↦ by
      rw [Matrix.kroneckerMap_apply, PauliLabel.siteMat_apply, PauliLabel.siteMat_apply,
        ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim, ite_eq_left_iff.mpr fun hc ↦ (hc h2).elim]
    rw [Matrix.kroneckerMap_apply, h1eq, h2eq, hP .X, hP .Y, hP .Z, single_qubit_swap_pauli]
    by_cases hi : x₂ i = y₁ i ∧ x₁ i = y₂ i
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hi).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc (hcond.mpr ⟨⟨h1, h2⟩, hi⟩)).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hi hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hi (hcond.mp hc).2).elim]
  · have hneq : (Function.update x₁ i (x₂ i), Function.update x₂ i (x₁ i)) ≠ (y₁, y₂) :=
      fun h ↦ hother (hcond.mp h).1
    rcases not_and_or.mp hother with h1 | h2
    · have hne1 : x₁ ≠ y₁ := fun heq ↦ h1 fun j _ ↦ congrFun heq j
      simp [Matrix.kroneckerMap_apply, PauliLabel.siteMat_apply, hneq, h1,
        Matrix.one_apply_ne hne1]
    · have hne2 : x₂ ≠ y₂ := fun heq ↦ h2 fun j _ ↦ congrFun heq j
      simp [Matrix.kroneckerMap_apply, PauliLabel.siteMat_apply, hneq, h2,
        Matrix.one_apply_ne hne2]

end SwapOperators

end QuantumInformation
