module

public import PaperLib.InformationTheory.UnitaryDesign.CliffordGroup
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Mathlib.LinearAlgebra.Trace

/-!
# Multi-Qubit Clifford, Local Clifford, and CNOT-Dihedral Channel Twirls

Superoperator trace `Matrix.superopTrace`, finite-ensemble channel twirling
`Matrix.channelTwirl`, canonical superoperator projectors (`Matrix.trivProj`, `Matrix.adjProj`,
`Matrix.computationalDephasing`, `Matrix.pauliZProj`, `Matrix.cnotDihedralOrtProj`,
`Matrix.localCliffordProj`), and exact channel-twirl formulas for `Matrix.cliffordFinset`,
`Matrix.cnotDihedralFinset`, and `Matrix.localCliffordFinset`.

## Main declarations
* `Matrix.superopTrace`, `Matrix.channelTwirl`: superoperator trace, finite-ensemble channel
  twirling, quantum-channel preservation, and subgroup conjugation invariance.
* `Matrix.trivProj`, `Matrix.adjProj`, `Matrix.computationalDephasing`, `Matrix.pauliZProj`,
  `Matrix.cnotDihedralOrtProj`, `Matrix.localCliffordProj`: canonical superoperator projectors,
  projector algebra, Pauli-basis action, Hilbert–Schmidt self-adjointness, and exact traces.
* `Matrix.channelTwirl_cliffordFinset`, `Matrix.channelTwirl_cnotDihedralFinset`,
  `Matrix.channelTwirl_localCliffordFinset`,
  `Matrix.channelTwirl_cliffordFinset_computationalDephasing`: exact channel-twirl formulas.

## References

* E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, et al., *Noise-mitigated
  randomized measurements and self-calibrating shadow estimation*, arXiv:2403.04751 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped Matrix ComplexOrder
open QuantumCode

namespace Matrix

/-! ### 1. Superoperator trace and channel twirling -/

section SuperopTrace

/-- The superoperator trace of a `ℂ`-linear map on `Matrix d d ℂ`. -/
def superopTrace {d : Type*} (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : ℂ :=
  LinearMap.trace ℂ (Matrix d d ℂ) Φ

/-- Definitional expansion of `Matrix.superopTrace`. -/
theorem superopTrace_def {d : Type*} (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace Φ = LinearMap.trace ℂ (Matrix d d ℂ) Φ := by rfl

/-- Standard matrix-unit expansion of `Matrix.superopTrace`. -/
theorem superopTrace_eq_sum_single {d : Type*} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace Φ = ∑ i : d, ∑ j : d, Φ (Matrix.single i j 1) i j := by
  rw [superopTrace_def, LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ d d) Φ,
    Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis]

/-- Cyclicity of `Matrix.superopTrace` under superoperator composition. -/
theorem superopTrace_comp_comm {d : Type*} (Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace (Φ ∘ₗ Ψ) = superopTrace (Ψ ∘ₗ Φ) :=
  LinearMap.trace_mul_comm ℂ Φ Ψ

/-- The superoperator trace of the identity map is `|d|^2`. -/
@[simp] theorem superopTrace_id {d : Type*} [Fintype d] :
    superopTrace (LinearMap.id : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) = (Fintype.card d : ℂ) ^ 2 := by
  classical
  rw [superopTrace_eq_sum_single]; simp [sq]

/-- Additivity of `Matrix.superopTrace`. -/
theorem superopTrace_add {d : Type*} (Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace (Φ + Ψ) = superopTrace Φ + superopTrace Ψ :=
  map_add (LinearMap.trace ℂ (Matrix d d ℂ)) Φ Ψ

private lemma superopTrace_sub {d : Type*} (Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace (Φ - Ψ) = superopTrace Φ - superopTrace Ψ :=
  map_sub (LinearMap.trace ℂ (Matrix d d ℂ)) Φ Ψ

/-- Scalar linearity of `Matrix.superopTrace`. -/
theorem superopTrace_smul {d : Type*} (c : ℂ) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace (c • Φ) = c * superopTrace Φ := by
  rw [superopTrace_def, superopTrace_def, map_smul, smul_eq_mul]

/-- Hermitian Pauli-basis expansion of `Matrix.superopTrace`. -/
theorem superopTrace_eq_sum_pauliHermOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    superopTrace Φ = ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ *
      ∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2, (pauliHermOp a b * Φ (pauliHermOp a b)).trace := by
  rw [superopTrace_eq_sum_single]
  let f : (ι → ZMod 2) → (ι → ZMod 2) → ((ι → ZMod 2) × (ι → ZMod 2)) → ℂ :=
    fun i j ab ↦ pauliHermOp ab.1 ab.2 j i * Φ (pauliHermOp ab.1 ab.2) i j
  have hsingle : ∀ i j : ι → ZMod 2,
      Φ (Matrix.single i j 1) i j = ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * ∑ ab, f i j ab := by
    intro i j; conv_lhs => rw [matrix_eq_sum_pauliHermOp (Matrix.single i j (1 : ℂ))]
    simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, f]
    congr 1; refine Finset.sum_congr rfl fun ab _ ↦ ?_; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro k _ hki; simp [hki.symm]
    · intro l _ hlj; exact Finset.sum_eq_zero fun k _ ↦ by simp [hlj.symm]
  simp_rw [hsingle, ← Finset.mul_sum]; congr 1
  have hswap : (∑ i, ∑ j, ∑ ab, f i j ab) = ∑ ab, ∑ j, ∑ i, f i j ab := by
    calc (∑ i, ∑ j, ∑ ab, f i j ab) = ∑ i, ∑ ab, ∑ j, f i j ab :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ab, ∑ i, ∑ j, f i j ab := Finset.sum_comm
      _ = ∑ ab, ∑ j, ∑ i, f i j ab := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [f, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

end SuperopTrace

section ChannelTwirl

/-- Finite-ensemble channel twirl `X ↦ |S|⁻¹ • ∑ U ∈ S, Uᴴ * Φ (U * X * Uᴴ) * U`. -/
def channelTwirl {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ))
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * Φ (U * X * Uᴴ) * U
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- Definitional expansion of `Matrix.channelTwirl`. -/
theorem channelTwirl_def {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ))
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    channelTwirl S Φ =
      { toFun := fun X ↦ (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * Φ (U * X * Uᴴ) * U
        map_add' := fun X Y ↦ by
          simp only [Matrix.mul_add, Matrix.add_mul, map_add, Finset.sum_add_distrib, smul_add]
        map_smul' := fun c X ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, ← Finset.smul_sum,
            RingHom.id_apply]
          rw [smul_comm] } := by rfl

/-- Evaluation of `Matrix.channelTwirl` on a matrix. -/
@[simp] theorem channelTwirl_apply {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ))
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (X : Matrix d d ℂ) :
    channelTwirl S Φ X = (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * Φ (U * X * Uᴴ) * U := by rfl

/-- Additivity of `Matrix.channelTwirl` in the channel argument. -/
theorem channelTwirl_add {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ))
    (Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    channelTwirl S (Φ + Ψ) = channelTwirl S Φ + channelTwirl S Ψ := by
  ext X i j
  simp only [channelTwirl_apply, LinearMap.add_apply, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib, smul_add]

/-- Scalar linearity of `Matrix.channelTwirl` in the channel argument. -/
theorem channelTwirl_smul {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ)) (c : ℂ)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    channelTwirl S (c • Φ) = c • channelTwirl S Φ := by
  ext X i j
  simp only [channelTwirl_apply, LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum]
  rw [smul_comm (S.card : ℂ)⁻¹ c]

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma unitary_conjTranspose_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) :
    Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU

private lemma unitary_mul_conjTranspose {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) :
    U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU

/-- Twirling a trace-preserving map over a nonempty finite set of unitaries preserves trace. -/
theorem isTracePreservingMap_channelTwirl {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ U ∈ S, U ∈ unitaryGroup d ℂ) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΦ : IsTracePreservingMap Φ) : IsTracePreservingMap (channelTwirl S Φ) := by
  intro X
  rw [channelTwirl_apply, trace_smul, trace_sum, smul_eq_mul]
  have hterm : ∀ U ∈ S, (Uᴴ * Φ (U * X * Uᴴ) * U).trace = X.trace := fun U hUS ↦ by
    rw [trace_mul_cycle, unitary_mul_conjTranspose (hU U hUS), Matrix.one_mul, hΦ,
      trace_mul_cycle, unitary_conjTranspose_mul (hU U hUS), Matrix.one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'), one_mul]

/-- Twirling a quantum channel over a nonempty finite set of unitaries yields a quantum channel. -/
theorem isQuantumChannel_channelTwirl {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ U ∈ S, U ∈ unitaryGroup d ℂ) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΦ : IsQuantumChannel Φ) : IsQuantumChannel (channelTwirl S Φ) := by
  refine ⟨fun k X hX ↦ ?_, isTracePreservingMap_channelTwirl hS hU hΦ.isTracePreservingMap⟩
  let M : Matrix (Fin k × d) (Fin k × d) ℂ :=
    ∑ U ∈ S, idTensorMap (Fin k) ((unitaryChannel Uᴴ).comp (Φ.comp (unitaryChannel U))) X
  have hM : M.PosSemidef := posSemidef_sum S fun U hUS ↦ by
    have hU' : Uᴴ ∈ unitaryGroup d ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact unitary_conjTranspose_mul (hU U hUS)
    exact ((isQuantumChannel_unitaryChannel_of_mem_unitaryGroup hU').comp
      (hΦ.comp (isQuantumChannel_unitaryChannel_of_mem_unitaryGroup (hU U hUS)))).1 k hX
  let c : ℂ := (Real.sqrt (S.card : ℝ)⁻¹ : ℂ)
  have hcsq : c * star c = (S.card : ℂ)⁻¹ := by
    simp only [c, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have heq : idTensorMap (Fin k) (channelTwirl S Φ) X =
      (c • (1 : Matrix (Fin k × d) (Fin k × d) ℂ)) * M *
        (c • (1 : Matrix (Fin k × d) (Fin k × d) ℂ))ᴴ := by
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, mul_comm (star c) c, hcsq]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [M, idTensorMap_apply, channelTwirl_apply, Matrix.smul_apply, Matrix.sum_apply,
      LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose, smul_eq_mul]
  rw [heq]; exact hM.mul_mul_conjTranspose_same _

/-- Subgroup twirling is invariant under conjugation by any element of the subgroup. -/
theorem channelTwirl_subgroupFinset_conj {G : Subgroup (unitaryGroup d ℂ)}
    (hG : (G : Set (unitaryGroup d ℂ)).Finite) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    {V : unitaryGroup d ℂ} (hV : V ∈ G) (X : Matrix d d ℂ) :
    V.valᴴ * channelTwirl (subgroupFinset G hG) Φ (V.val * X * V.valᴴ) * V.val =
      channelTwirl (subgroupFinset G hG) Φ X := by
  simp only [channelTwirl_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_bij (fun U _ ↦ U * V.val) ?_ ?_ ?_ (fun U _ ↦ by
    simp only [conjTranspose_mul, Matrix.mul_assoc])
  · intro U hU; obtain ⟨W, hWG, rfl⟩ := (mem_subgroupFinset G hG U).mp hU
    exact (mem_subgroupFinset G hG _).mpr ⟨W * V, mul_mem hWG hV, rfl⟩
  · intro U₁ _ U₂ _ heq
    have := congrArg (· * V.valᴴ) heq
    simpa only [Matrix.mul_assoc, unitary_mul_conjTranspose V.property, Matrix.mul_one] using this
  · intro U hU; obtain ⟨W, hWG, rfl⟩ := (mem_subgroupFinset G hG U).mp hU
    refine ⟨(W * V⁻¹).val,
      (mem_subgroupFinset G hG _).mpr ⟨W * V⁻¹, mul_mem hWG (inv_mem hV), rfl⟩, ?_⟩
    change W.val * (V⁻¹).val * V.val = W.val
    rw [Matrix.mul_assoc, coe_unitaryGroup_inv, unitary_conjTranspose_mul V.property,
        Matrix.mul_one]

/-- Subgroup twirling commutes with conjugation by any element of the subgroup. -/
theorem channelTwirl_subgroupFinset_comm {G : Subgroup (unitaryGroup d ℂ)}
    (hG : (G : Set (unitaryGroup d ℂ)).Finite) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    {V : unitaryGroup d ℂ} (hV : V ∈ G) (X : Matrix d d ℂ) :
    V.val * channelTwirl (subgroupFinset G hG) Φ X * V.valᴴ =
      channelTwirl (subgroupFinset G hG) Φ (V.val * X * V.valᴴ) := by
  rw [← channelTwirl_subgroupFinset_conj hG Φ hV X]
  simp only [← Matrix.mul_assoc, unitary_mul_conjTranspose V.property, Matrix.one_mul]
  rw [Matrix.mul_assoc, unitary_mul_conjTranspose V.property, Matrix.mul_one]

end ChannelTwirl

/-! ### 2. Canonical Superoperator Projectors -/

section DiagProjectors

/-- The computational-basis dephasing channel `X ↦ diag(diag(X))`. -/
def computationalDephasing (d : Type*) [DecidableEq d] : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := Matrix.diagonal (Matrix.diag X)
  map_add' X Y := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c X := by ext i j; by_cases h : i = j <;> simp [h]

/-- The off-diagonal (CNOT-dihedral orthogonal) projector `id - computationalDephasing d`. -/
def cnotDihedralOrtProj (d : Type*) [DecidableEq d] : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  LinearMap.id - computationalDephasing d

variable {d : Type*} [DecidableEq d]

/-- Definitional expansion of `Matrix.computationalDephasing`. -/
theorem computationalDephasing_def :
    computationalDephasing d =
      { toFun := fun X ↦ Matrix.diagonal (Matrix.diag X)
        map_add' := fun X Y ↦ by ext i j; by_cases h : i = j <;> simp [h]
        map_smul' := fun c X ↦ by ext i j; by_cases h : i = j <;> simp [h] } := by rfl

/-- Evaluation of `Matrix.computationalDephasing`. -/
@[simp] theorem computationalDephasing_apply (X : Matrix d d ℂ) :
    computationalDephasing d X = Matrix.diagonal (Matrix.diag X) := by rfl

/-- Definitional expansion of `Matrix.cnotDihedralOrtProj`. -/
theorem cnotDihedralOrtProj_def :
    cnotDihedralOrtProj d = LinearMap.id - computationalDephasing d := by rfl

/-- Evaluation of `Matrix.cnotDihedralOrtProj`. -/
@[simp] theorem cnotDihedralOrtProj_apply (X : Matrix d d ℂ) :
    cnotDihedralOrtProj d X = X - Matrix.diagonal (Matrix.diag X) := by rfl

/-- `computationalDephasing d` is idempotent. -/
theorem computationalDephasing_comp_self :
    computationalDephasing d ∘ₗ computationalDephasing d = computationalDephasing d := by
  ext X i j; simp [Matrix.diagonal_apply]

/-- `cnotDihedralOrtProj d` is idempotent. -/
theorem cnotDihedralOrtProj_comp_cnotDihedralOrtProj :
    cnotDihedralOrtProj d ∘ₗ cnotDihedralOrtProj d = cnotDihedralOrtProj d := by
  rw [cnotDihedralOrtProj_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
    LinearMap.id_comp, LinearMap.comp_id, computationalDephasing_comp_self]; abel

end DiagProjectors

section Projectors

/-- The trivial (completely depolarizing) projector `X ↦ (Tr(X) / |d|) • 1`. -/
def trivProj (d : Type*) [Fintype d] [DecidableEq d] : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)
  map_add' X Y := by simp [trace_add, add_div, add_smul]
  map_smul' c X := by simp [trace_smul, mul_div_assoc, smul_smul]

/-- The adjoint (traceless) projector `id - trivProj d`. -/
def adjProj (d : Type*) [Fintype d] [DecidableEq d] : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  LinearMap.id - trivProj d

/-- The traceless diagonal (Pauli-`Z`) projector `computationalDephasing d - trivProj d`. -/
def pauliZProj (d : Type*) [Fintype d] [DecidableEq d] : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  computationalDephasing d - trivProj d

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Definitional expansion of `Matrix.trivProj`. -/
theorem trivProj_def :
    trivProj d =
      { toFun := fun X ↦ (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)
        map_add' := fun X Y ↦ by simp [trace_add, add_div, add_smul]
        map_smul' := fun c X ↦ by simp [trace_smul, mul_div_assoc, smul_smul] } := by rfl

/-- Evaluation of `Matrix.trivProj`. -/
@[simp] theorem trivProj_apply (X : Matrix d d ℂ) :
    trivProj d X = (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by rfl

/-- Definitional expansion of `Matrix.adjProj`. -/
theorem adjProj_def : adjProj d = LinearMap.id - trivProj d := by rfl

/-- Evaluation of `Matrix.adjProj`. -/
@[simp] theorem adjProj_apply (X : Matrix d d ℂ) :
    adjProj d X = X - (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by rfl

/-- Definitional expansion of `Matrix.pauliZProj`. -/
theorem pauliZProj_def : pauliZProj d = computationalDephasing d - trivProj d := by rfl

/-- Evaluation of `Matrix.pauliZProj`. -/
@[simp] theorem pauliZProj_apply (X : Matrix d d ℂ) :
    pauliZProj d X =
      Matrix.diagonal (Matrix.diag X) - (X.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by
  rfl

/-- `trivProj d` is idempotent. -/
theorem trivProj_comp_trivProj : trivProj d ∘ₗ trivProj d = trivProj d := by
  ext X i j
  have hc : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  simp only [LinearMap.comp_apply, trivProj_apply, trace_smul, trace_one, smul_eq_mul,
    div_mul_cancel₀ _ hc]

/-- `adjProj d` is idempotent. -/
theorem adjProj_comp_adjProj : adjProj d ∘ₗ adjProj d = adjProj d := by
  rw [adjProj_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
    LinearMap.id_comp, LinearMap.comp_id, trivProj_comp_trivProj]; abel

/-- `trivProj d ∘ₗ adjProj d = 0`. -/
theorem trivProj_comp_adjProj : trivProj d ∘ₗ adjProj d = 0 := by
  rw [adjProj_def, LinearMap.comp_sub, LinearMap.comp_id, trivProj_comp_trivProj, sub_self]

/-- `adjProj d ∘ₗ trivProj d = 0`. -/
theorem adjProj_comp_trivProj : adjProj d ∘ₗ trivProj d = 0 := by
  rw [adjProj_def, LinearMap.sub_comp, LinearMap.id_comp, trivProj_comp_trivProj, sub_self]

/-- `computationalDephasing d = trivProj d + pauliZProj d`. -/
theorem computationalDephasing_eq_trivProj_add_pauliZProj :
    computationalDephasing d = trivProj d + pauliZProj d := by rw [pauliZProj_def]; abel

private lemma trivProj_comp_computationalDephasing :
    trivProj d ∘ₗ computationalDephasing d = trivProj d := by ext X i j; simp [Matrix.trace]

private lemma computationalDephasing_comp_trivProj :
    computationalDephasing d ∘ₗ trivProj d = trivProj d := by
  ext X i j; by_cases hij : i = j <;> simp [hij]

/-- `pauliZProj d = adjProj d ∘ₗ computationalDephasing d`. -/
theorem pauliZProj_eq_adjProj_comp_computationalDephasing :
    pauliZProj d = adjProj d ∘ₗ computationalDephasing d := by
  rw [pauliZProj_def, adjProj_def, LinearMap.sub_comp, LinearMap.id_comp,
    trivProj_comp_computationalDephasing]

/-- `pauliZProj d` is idempotent. -/
theorem pauliZProj_comp_pauliZProj : pauliZProj d ∘ₗ pauliZProj d = pauliZProj d := by
  rw [pauliZProj_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
    computationalDephasing_comp_self, computationalDephasing_comp_trivProj,
    trivProj_comp_computationalDephasing, trivProj_comp_trivProj]; abel

/-- `pauliZProj d ∘ₗ trivProj d = 0`. -/
theorem pauliZProj_comp_trivProj : pauliZProj d ∘ₗ trivProj d = 0 := by
  rw [pauliZProj_def, LinearMap.sub_comp, computationalDephasing_comp_trivProj,
    trivProj_comp_trivProj, sub_self]

/-- `trivProj d ∘ₗ pauliZProj d = 0`. -/
theorem trivProj_comp_pauliZProj : trivProj d ∘ₗ pauliZProj d = 0 := by
  rw [pauliZProj_def, LinearMap.comp_sub, trivProj_comp_computationalDephasing,
    trivProj_comp_trivProj, sub_self]

/-- `pauliZProj d ∘ₗ cnotDihedralOrtProj d = 0`. -/
theorem pauliZProj_comp_cnotDihedralOrtProj : pauliZProj d ∘ₗ cnotDihedralOrtProj d = 0 := by
  rw [pauliZProj_def, cnotDihedralOrtProj_def, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_id, computationalDephasing_comp_self,
    trivProj_comp_computationalDephasing, sub_self, sub_self, sub_self]

/-- `cnotDihedralOrtProj d ∘ₗ pauliZProj d = 0`. -/
theorem cnotDihedralOrtProj_comp_pauliZProj : cnotDihedralOrtProj d ∘ₗ pauliZProj d = 0 := by
  rw [cnotDihedralOrtProj_def, pauliZProj_def, LinearMap.sub_comp, LinearMap.id_comp,
    LinearMap.comp_sub, computationalDephasing_comp_self, computationalDephasing_comp_trivProj,
    sub_self]

/-- `trivProj d ∘ₗ cnotDihedralOrtProj d = 0`. -/
theorem trivProj_comp_cnotDihedralOrtProj : trivProj d ∘ₗ cnotDihedralOrtProj d = 0 := by
  rw [cnotDihedralOrtProj_def, LinearMap.comp_sub, LinearMap.comp_id,
    trivProj_comp_computationalDephasing, sub_self]

/-- `cnotDihedralOrtProj d ∘ₗ trivProj d = 0`. -/
theorem cnotDihedralOrtProj_comp_trivProj : cnotDihedralOrtProj d ∘ₗ trivProj d = 0 := by
  rw [cnotDihedralOrtProj_def, LinearMap.sub_comp, LinearMap.id_comp,
    computationalDephasing_comp_trivProj, sub_self]

/-- `adjProj d ∘ₗ pauliZProj d = pauliZProj d`. -/
theorem adjProj_comp_pauliZProj : adjProj d ∘ₗ pauliZProj d = pauliZProj d := by
  rw [adjProj_def, LinearMap.sub_comp, LinearMap.id_comp, trivProj_comp_pauliZProj, sub_zero]

/-- `pauliZProj d ∘ₗ adjProj d = pauliZProj d`. -/
theorem pauliZProj_comp_adjProj : pauliZProj d ∘ₗ adjProj d = pauliZProj d := by
  rw [adjProj_def, LinearMap.comp_sub, LinearMap.comp_id, pauliZProj_comp_trivProj, sub_zero]

/-- Resolution of the identity into trivial and adjoint projectors. -/
theorem trivProj_add_adjProj : trivProj d + adjProj d = LinearMap.id := by rw [adjProj_def]; abel

/-- Resolution of the identity into trivial, Pauli-`Z`, and CNOT-dihedral orthogonal projectors. -/
theorem trivProj_add_pauliZProj_add_cnotDihedralOrtProj :
    trivProj d + pauliZProj d + cnotDihedralOrtProj d = LinearMap.id := by
  rw [pauliZProj_def, cnotDihedralOrtProj_def]; abel

/-- `computationalDephasing d` is a quantum channel. -/
theorem computationalDephasing_isQuantumChannel :
    IsQuantumChannel (computationalDephasing d) := by
  have hkraus : computationalDephasing d =
      krausChannel (fun b : d ↦ Matrix.single b b (1 : ℂ)) := by
    ext X i j
    simp only [computationalDephasing_apply, krausChannel_apply, Matrix.diagonal_apply,
      Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]; by_cases hij : i = j <;> simp [hij]
    · intro b _ hbi; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp only [hbi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hkraus]; apply isQuantumChannel_krausChannel; ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun b _ hbi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hbi])]
  by_cases hij : i = j <;> simp [hij]

/-- Hilbert–Schmidt self-adjointness of `Matrix.trivProj`. -/
theorem trace_mul_trivProj (A B : Matrix d d ℂ) :
    (A * trivProj d B).trace = (trivProj d A * B).trace := by
  simp only [trivProj_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    trace_smul, smul_eq_mul]; ring

/-- Hilbert–Schmidt self-adjointness of `Matrix.adjProj`. -/
theorem trace_mul_adjProj (A B : Matrix d d ℂ) :
    (A * adjProj d B).trace = (adjProj d A * B).trace := by
  simp only [adjProj_def, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mul_sub, Matrix.sub_mul,
    trace_sub, trace_mul_trivProj]

/-- Hilbert–Schmidt self-adjointness of `Matrix.computationalDephasing`. -/
theorem trace_mul_computationalDephasing (A B : Matrix d d ℂ) :
    (A * computationalDephasing d B).trace = (computationalDephasing d A * B).trace := by
  simp only [computationalDephasing_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji ↦ by simp [hji]),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji ↦ by simp [hji.symm])]; simp

/-- Hilbert–Schmidt self-adjointness of `Matrix.pauliZProj`. -/
theorem trace_mul_pauliZProj (A B : Matrix d d ℂ) :
    (A * pauliZProj d B).trace = (pauliZProj d A * B).trace := by
  simp only [pauliZProj_def, LinearMap.sub_apply, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    trace_mul_computationalDephasing, trace_mul_trivProj]

/-- Hilbert–Schmidt self-adjointness of `Matrix.cnotDihedralOrtProj`. -/
theorem trace_mul_cnotDihedralOrtProj (A B : Matrix d d ℂ) :
    (A * cnotDihedralOrtProj d B).trace = (cnotDihedralOrtProj d A * B).trace := by
  simp only [cnotDihedralOrtProj_def, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mul_sub,
    Matrix.sub_mul, trace_sub, trace_mul_computationalDephasing]

/-- Superoperator trace of `Matrix.trivProj d` on a nonempty index set. -/
theorem superopTrace_trivProj [Nonempty d] : superopTrace (trivProj d) = 1 := by
  rw [superopTrace_eq_sum_single]
  have h1 : ∀ i j : d, trivProj d (Matrix.single i j 1) i j =
      if i = j then (Fintype.card d : ℂ)⁻¹ else 0 := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, Matrix.trace_single_eq_same, one_div]
  have hc : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- Superoperator trace of `Matrix.adjProj d` on a nonempty index set. -/
theorem superopTrace_adjProj [Nonempty d] :
    superopTrace (adjProj d) = (Fintype.card d : ℂ) ^ 2 - 1 := by
  rw [adjProj_def, superopTrace_sub, superopTrace_id, superopTrace_trivProj]

/-- Superoperator trace of `Matrix.computationalDephasing d`. -/
theorem superopTrace_computationalDephasing :
    superopTrace (computationalDephasing d) = (Fintype.card d : ℂ) := by
  rw [superopTrace_eq_sum_single]
  have h1 : ∀ i j : d, computationalDephasing d (Matrix.single i j 1) i j =
      if i = j then 1 else 0 := fun i j ↦ by by_cases hij : i = j <;> simp [hij]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Superoperator trace of `Matrix.pauliZProj d` on a nonempty index set. -/
theorem superopTrace_pauliZProj [Nonempty d] :
    superopTrace (pauliZProj d) = (Fintype.card d : ℂ) - 1 := by
  rw [pauliZProj_def, superopTrace_sub, superopTrace_computationalDephasing, superopTrace_trivProj]

/-- Superoperator trace of `Matrix.cnotDihedralOrtProj d`. -/
theorem superopTrace_cnotDihedralOrtProj :
    superopTrace (cnotDihedralOrtProj d) = (Fintype.card d : ℂ) ^ 2 - (Fintype.card d : ℂ) := by
  rw [cnotDihedralOrtProj_def, superopTrace_sub, superopTrace_id,
    superopTrace_computationalDephasing]

/-- `superopTrace (trivProj d ∘ₗ Φ) = (Φ 1).trace / |d|`. -/
theorem superopTrace_trivProj_comp (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace (trivProj d ∘ₗ Φ) = (Φ 1).trace / (Fintype.card d : ℂ) := by
  rw [superopTrace_eq_sum_single]
  have h1 : ∀ i j : d, (trivProj d ∘ₗ Φ) (Matrix.single i j 1) i j =
      if i = j then (Φ (Matrix.single i i 1)).trace / (Fintype.card d : ℂ) else 0 := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij]
  have hsum1 : (∑ i : d, Matrix.single i i (1 : ℂ)) = 1 := by
    ext i j; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hki ↦ by simp [hki])]
    by_cases hij : i = j <;> simp [hij]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← trace_sum,
    ← map_sum, hsum1]

/-- For a trace-preserving map `Φ`, `superopTrace (trivProj d ∘ₗ Φ) = 1`. -/
theorem superopTrace_trivProj_comp_of_tp [Nonempty d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsTracePreservingMap Φ) :
    superopTrace (trivProj d ∘ₗ Φ) = 1 := by
  rw [superopTrace_trivProj_comp, hΦ 1, trace_one,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- For a trace-preserving map `Φ`,
`superopTrace (pauliZProj d ∘ₗ Φ) = (∑ b, Φ (single b b 1) b b) - 1`. -/
theorem superopTrace_pauliZProj_comp_of_tp [Nonempty d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsTracePreservingMap Φ) :
    superopTrace (pauliZProj d ∘ₗ Φ) = (∑ b : d, Φ (Matrix.single b b 1) b b) - 1 := by
  rw [pauliZProj_def, LinearMap.sub_comp, superopTrace_sub, superopTrace_trivProj_comp_of_tp hΦ]
  congr 1; rw [superopTrace_eq_sum_single]
  have h1 : ∀ i j : d, (computationalDephasing d ∘ₗ Φ) (Matrix.single i j 1) i j =
      if i = j then Φ (Matrix.single i i 1) i i else 0 := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end Projectors

section MultiQubitProjectors

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_cases x).resolve_left hx

private lemma pauliHermOp_zero_zero {ι : Type*} [Fintype ι] :
    pauliHermOp (0 : ι → ZMod 2) 0 = 1 := by
  rw [pauliHermOp_eq_smul_pauliOp, pauliOp_zero_zero]; simp

private lemma linearMap_eq_of_pauliHermOp {ι : Type*} [Fintype ι]
    {Φ Ψ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : ∀ a b : ι → ZMod 2, Φ (pauliHermOp a b) = Ψ (pauliHermOp a b)) : Φ = Ψ := by
  classical
  ext X i j
  conv_lhs => rw [matrix_eq_sum_pauliHermOp X]
  conv_rhs => rw [matrix_eq_sum_pauliHermOp X]
  simp only [map_smul, map_sum, h]

/-- Action of `computationalDephasing` on `pauliHermOp a b`. -/
theorem computationalDephasing_pauliHermOp {ι : Type*} [Fintype ι] (a b : ι → ZMod 2) :
    computationalDephasing (ι → ZMod 2) (pauliHermOp a b) =
      if a = 0 then pauliHermOp a b else 0 := by
  rw [computationalDephasing_apply]; split_ifs with ha
  · subst ha; ext y x
    simp only [Matrix.diagonal_apply, Matrix.diag, pauliHermOp_eq_smul_pauliOp,
      Matrix.smul_apply, pauliOp_apply, Pi.zero_apply, add_zero, smul_eq_mul]
    by_cases hyx : y = x <;> simp [hyx]
  · ext y x
    simp only [Matrix.diagonal_apply, Matrix.diag, pauliHermOp_eq_smul_pauliOp,
      Matrix.smul_apply, pauliOp_apply, Matrix.zero_apply, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx; have hne : y ≠ y + a := fun h ↦ ha (by simpa using h.symm); simp [hne]
    · simp [hyx]

/-- Action of `cnotDihedralOrtProj` on `pauliHermOp a b`. -/
theorem cnotDihedralOrtProj_pauliHermOp {ι : Type*} [Fintype ι] (a b : ι → ZMod 2) :
    cnotDihedralOrtProj (ι → ZMod 2) (pauliHermOp a b) =
      if a ≠ 0 then pauliHermOp a b else 0 := by
  rw [cnotDihedralOrtProj_def, LinearMap.sub_apply, LinearMap.id_apply,
    computationalDephasing_pauliHermOp]
  by_cases ha : a = 0 <;> simp [ha]

private def maskZ {ι : Type*} (w : ι → Bool) : ι → ZMod 2 := fun i ↦ if w i then 1 else 0

private lemma maskZ_spec {ι : Type*} (w : ι → Bool) (b : ι → ZMod 2) :
    (∀ i, ((0 : ι → ZMod 2) i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) ↔ b = maskZ w := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, by rintro rfl i; cases hwi : w i <;> simp [maskZ, hwi]⟩
  have hi := h i; simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_or] at hi
  cases hwi : w i
  · simp only [maskZ, hwi, Bool.false_eq_true, ↓reduceIte]
    by_contra hb; exact Bool.false_ne_true (hwi ▸ hi.mp hb)
  · simp only [maskZ, hwi, ↓reduceIte]; exact zmod2_eq_one_of_ne_zero (hi.mpr hwi)

private lemma neg_one_pow_zmod2_add (u v : ZMod 2) :
    (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2).val = 1 by rfl]

private lemma neg_one_pow_dotProduct_eq {ι : Type*} [Fintype ι] (w : ι → Bool) (x y : ι → ZMod 2) :
    (-1 : ℂ) ^ (maskZ w ⬝ᵥ x).val * (-1 : ℂ) ^ (maskZ w ⬝ᵥ y).val =
      (-1 : ℂ) ^ (∑ i : ι, if w i then (x i + y i).val else 0) := by
  classical
  rw [← neg_one_pow_zmod2_add, ← dotProduct_add]
  have hsum : ∀ (s : Finset ι) (f : ι → ZMod 2),
      (-1 : ℂ) ^ (∑ i ∈ s, f i).val = (-1 : ℂ) ^ (∑ i ∈ s, (f i).val) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs, neg_one_pow_zmod2_add, pow_add, ih]
  rw [dotProduct, hsum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by cases hwi : w i <;> simp [maskZ, hwi]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local-Clifford projector onto Hermitian Pauli strings whose qubit support equals
`{i | w i = true}`. -/
def localCliffordProj (w : ι → Bool) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ where
  toFun X :=
    ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ •
      ∑ ab ∈ Finset.univ.filter
        (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦ ∀ i, (ab.1 i ≠ 0 ∨ ab.2 i ≠ 0) ↔ w i = true),
        (pauliHermOp ab.1 ab.2 * X).trace • pauliHermOp ab.1 ab.2
  map_add' X Y := by
    simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      RingHom.id_apply]
    rw [smul_comm]

/-- Definitional expansion of `Matrix.localCliffordProj`. -/
theorem localCliffordProj_def (w : ι → Bool) :
    localCliffordProj w =
      { toFun := fun X ↦
          ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ •
            ∑ ab ∈ Finset.univ.filter
              (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦
                ∀ i, (ab.1 i ≠ 0 ∨ ab.2 i ≠ 0) ↔ w i = true),
              (pauliHermOp ab.1 ab.2 * X).trace • pauliHermOp ab.1 ab.2
        map_add' := fun X Y ↦ by
          simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib, smul_add]
        map_smul' := fun c X ↦ by
          simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum,
            RingHom.id_apply]
          rw [smul_comm] } := by rfl

/-- Evaluation of `Matrix.localCliffordProj`. -/
@[simp] theorem localCliffordProj_apply (w : ι → Bool) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    localCliffordProj w X =
      ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ •
        ∑ ab ∈ Finset.univ.filter
          (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦ ∀ i, (ab.1 i ≠ 0 ∨ ab.2 i ≠ 0) ↔ w i = true),
          (pauliHermOp ab.1 ab.2 * X).trace • pauliHermOp ab.1 ab.2 := by rfl

omit [DecidableEq ι] in
private lemma two_pow_card_ne_zero : ((2 ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))

private lemma trace_pauliHermOp (a b : ι → ZMod 2) :
    (pauliHermOp a b).trace = if a = 0 ∧ b = 0 then ((2 ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  have h := trace_pauliHermOp_mul (0 : ι → ZMod 2) 0 a b
  rw [pauliHermOp_zero_zero, Matrix.one_mul] at h; simpa only [eq_comm] using h

/-- Action of `trivProj` on `pauliHermOp a b`. -/
theorem trivProj_pauliHermOp (a b : ι → ZMod 2) :
    trivProj (ι → ZMod 2) (pauliHermOp a b) =
      if a = 0 ∧ b = 0 then pauliHermOp a b else 0 := by
  rw [trivProj_apply, trace_pauliHermOp]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [show (Fintype.card (ι → ZMod 2) : ℂ) = ((2 ^ Fintype.card ι : ℕ) : ℂ) by simp [ZMod.card],
      div_self two_pow_card_ne_zero, one_smul, pauliHermOp_zero_zero]
  · simp

/-- Action of `adjProj` on `pauliHermOp a b`. -/
theorem adjProj_pauliHermOp (a b : ι → ZMod 2) :
    adjProj (ι → ZMod 2) (pauliHermOp a b) = if a = 0 ∧ b = 0 then 0 else pauliHermOp a b := by
  rw [adjProj_def, LinearMap.sub_apply, LinearMap.id_apply, trivProj_pauliHermOp]
  split_ifs <;> simp

/-- Action of `pauliZProj` on `pauliHermOp a b`. -/
theorem pauliZProj_pauliHermOp (a b : ι → ZMod 2) :
    pauliZProj (ι → ZMod 2) (pauliHermOp a b) =
      if a = 0 ∧ b ≠ 0 then pauliHermOp a b else 0 := by
  rw [pauliZProj_def, LinearMap.sub_apply, computationalDephasing_pauliHermOp, trivProj_pauliHermOp]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- Action of `localCliffordProj w` on `pauliHermOp a b`. -/
theorem localCliffordProj_pauliHermOp (w : ι → Bool) (a b : ι → ZMod 2) :
    localCliffordProj w (pauliHermOp a b) =
      if (∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) then pauliHermOp a b else 0 := by
  rw [localCliffordProj_apply]; split_ifs with hw
  · rw [Finset.sum_eq_single_of_mem (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)]
    · rw [trace_pauliHermOp_mul]
      simp only [and_self, ↓reduceIte, smul_smul, inv_mul_cancel₀ two_pow_card_ne_zero, one_smul]
    · intro ab _ hne
      rw [trace_pauliHermOp_mul]
      simp [show ¬(ab.1 = a ∧ ab.2 = b) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
  · rw [Finset.sum_eq_zero, smul_zero]; intro ab hab; rw [trace_pauliHermOp_mul]
    simp [show ¬(ab.1 = a ∧ ab.2 = b) from
      by rintro ⟨rfl, rfl⟩; exact hw (Finset.mem_filter.mp hab).2]

/-- Orthogonality and idempotence of `localCliffordProj`. -/
theorem localCliffordProj_comp_localCliffordProj (w₁ w₂ : ι → Bool) :
    localCliffordProj w₁ ∘ₗ localCliffordProj w₂ =
      if w₁ = w₂ then localCliffordProj w₁ else 0 := by
  apply linearMap_eq_of_pauliHermOp; intro a b; split_ifs with heq
  · subst heq; rw [LinearMap.comp_apply, localCliffordProj_pauliHermOp]; split_ifs with hw
    · rw [localCliffordProj_pauliHermOp]; split_ifs; rfl
    · rw [map_zero]
  · rw [LinearMap.zero_apply, LinearMap.comp_apply, localCliffordProj_pauliHermOp]
    split_ifs with h2
    · have h1 : ¬(∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w₁ i = true) := fun h ↦ heq <| funext fun i ↦ by
        cases hwi : w₁ i <;> cases hw2i : w₂ i <;> simp_all
      simp only [localCliffordProj_pauliHermOp, h1, ↓reduceIte]
    · rw [map_zero]

/-- Completeness of `localCliffordProj` across all support masks `w : ι → Bool`. -/
theorem sum_localCliffordProj : ∑ w : ι → Bool, localCliffordProj w = LinearMap.id := by
  apply linearMap_eq_of_pauliHermOp; intro a b
  simp only [LinearMap.sum_apply, LinearMap.id_apply, localCliffordProj_pauliHermOp]
  let w₀ : ι → Bool := fun i ↦ decide (a i ≠ 0 ∨ b i ≠ 0)
  rw [Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _)]
  · simp [w₀]
  · intro w _ hne
    have hnot : ¬(∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) := fun h ↦ hne <| funext fun i ↦ by
      have hi := h i; cases hwi : w i <;> simp_all [w₀]
    simp only [hnot, ↓reduceIte]

/-- `Π_w ∘ B ∘ Π_w = Π_w ∘ B` for `localCliffordProj w` and `computationalDephasing`. -/
theorem localCliffordProj_comp_computationalDephasing_comp_self (w : ι → Bool) :
    localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ localCliffordProj w =
      localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) := by
  apply linearMap_eq_of_pauliHermOp; intro a b; simp only [LinearMap.comp_apply]
  rw [localCliffordProj_pauliHermOp, computationalDephasing_pauliHermOp]
  split_ifs with hw ha ha
  · rw [computationalDephasing_pauliHermOp]
    simp only [ha, ↓reduceIte, localCliffordProj_pauliHermOp]
  · rw [computationalDephasing_pauliHermOp]; simp only [ha, ↓reduceIte, map_zero]
  · rw [map_zero, map_zero, localCliffordProj_pauliHermOp]; simp only [hw, ↓reduceIte]
  · rw [map_zero, map_zero]

/-- Hilbert–Schmidt self-adjointness of `Matrix.localCliffordProj`. -/
theorem trace_mul_localCliffordProj (w : ι → Bool)
    (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (A * localCliffordProj w B).trace = (localCliffordProj w A * B).trace := by
  simp only [localCliffordProj_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_sum,
    Matrix.sum_mul, trace_sum]
  congr 1; refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp only [smul_eq_mul]; rw [trace_mul_comm A (pauliHermOp ab.1 ab.2), mul_comm]

private lemma card_filter_support (w : ι → Bool) :
    (Finset.univ.filter
      (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦
        ∀ i, (ab.1 i ≠ 0 ∨ ab.2 i ≠ 0) ↔ w i = true)).card =
      3 ^ (Finset.univ.filter fun i ↦ w i = true).card := by
  let S : ι → Finset (ZMod 2 × ZMod 2) := fun i ↦
    Finset.univ.filter fun p : ZMod 2 × ZMod 2 ↦ (p.1 ≠ 0 ∨ p.2 ≠ 0) ↔ w i = true
  let e : ((ι → ZMod 2) × (ι → ZMod 2)) ≃ (ι → ZMod 2 × ZMod 2) :=
    ⟨fun ab i ↦ (ab.1 i, ab.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : (Finset.univ.filter
      (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦
        ∀ i, (ab.1 i ≠ 0 ∨ ab.2 i ≠ 0) ↔ w i = true)).card = (Fintype.piFinset S).card := by
    refine Finset.card_bij (fun ab _ ↦ e ab) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro ab hab; rw [Fintype.mem_piFinset]
      exact fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2 i⟩
    · intro f hf
      refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, e.apply_symm_apply f⟩
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
  rw [hcard, Fintype.card_piFinset]
  have hS : ∀ i : ι, (S i).card = if w i = true then 3 else 1 := fun i ↦ by
    cases hwi : w i <;> simp only [S, hwi] <;> decide
  simp_rw [hS, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Superoperator trace of `Matrix.localCliffordProj w` is `3^|supp(w)|`. -/
theorem superopTrace_localCliffordProj (w : ι → Bool) :
    superopTrace (localCliffordProj w) =
      (3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card := by
  rw [superopTrace_eq_sum_pauliHermOp]; simp_rw [localCliffordProj_pauliHermOp]
  have hterm : ∀ a b : ι → ZMod 2,
      (pauliHermOp a b *
        if (∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) then pauliHermOp a b else 0).trace =
      if (∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) then ((2 ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
    intro a b; split_ifs
    · rw [trace_pauliHermOp_mul]; simp
    · simp
  simp_rw [hterm, ← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, card_filter_support]
  rw [mul_comm (((3 ^ _ : ℕ) : ℂ)), ← mul_assoc, inv_mul_cancel₀ two_pow_card_ne_zero, one_mul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- `superopTrace (localCliffordProj w ∘ₗ computationalDephasing _) = 1`. -/
theorem superopTrace_localCliffordProj_comp_computationalDephasing (w : ι → Bool) :
    superopTrace (localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2)) = 1 := by
  rw [superopTrace_eq_sum_pauliHermOp]
  simp only [LinearMap.comp_apply, computationalDephasing_pauliHermOp]
  rw [Finset.sum_eq_single_of_mem (0 : ι → ZMod 2) (Finset.mem_univ _) (fun a _ ha ↦ by simp [ha])]
  simp only [↓reduceIte, localCliffordProj_pauliHermOp, maskZ_spec]
  rw [Finset.sum_eq_single_of_mem (maskZ w) (Finset.mem_univ _) (fun b _ hb ↦ by simp [hb])]
  simp only [↓reduceIte, trace_pauliHermOp_mul, and_self, inv_mul_cancel₀ two_pow_card_ne_zero]

/-- Explicit computational-basis formula for
`superopTrace (localCliffordProj w ∘ₗ computationalDephasing _ ∘ₗ Φ)`. -/
theorem superopTrace_localCliffordProj_comp_computationalDephasing_comp (w : ι → Bool)
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    superopTrace (localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Φ) =
      ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ *
        ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
          (-1 : ℂ) ^ (∑ i : ι, if w i then (x i + y i).val else 0) *
            Φ (Matrix.single x x 1) y y := by
  rw [superopTrace_eq_sum_pauliHermOp]; congr 1
  have hterm : ∀ a b : ι → ZMod 2,
      (pauliHermOp a b * (localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Φ)
        (pauliHermOp a b)).trace =
        if a = 0 ∧ b = maskZ w then
          (pauliHermOp 0 (maskZ w) * Φ (pauliHermOp 0 (maskZ w))).trace
        else 0 := fun a b ↦ by
    simp only [LinearMap.comp_apply]
    rw [trace_mul_localCliffordProj, trace_mul_computationalDephasing,
      localCliffordProj_pauliHermOp]
    split_ifs with hw h h
    · rcases h with ⟨rfl, rfl⟩; rw [computationalDephasing_pauliHermOp]; simp only [↓reduceIte]
    · rw [computationalDephasing_pauliHermOp]; split_ifs with ha
      · subst ha; exact absurd ⟨rfl, (maskZ_spec w b).mp hw⟩ h
      · simp
    · rcases h with ⟨rfl, rfl⟩; exact absurd ((maskZ_spec w _).mpr rfl) hw
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single_of_mem (0 : ι → ZMod 2) (Finset.mem_univ _) (fun a _ ha ↦ by simp [ha]),
    Finset.sum_eq_single_of_mem (maskZ w) (Finset.mem_univ _) (fun b _ hb ↦ by simp [hb])]
  simp only [and_self, ↓reduceIte]
  have hdiag : pauliHermOp 0 (maskZ w) =
      Matrix.diagonal fun x : ι → ZMod 2 ↦ (-1 : ℂ) ^ (maskZ w ⬝ᵥ x).val := by
    ext y x
    simp only [pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, zero_mul, ZMod.val_zero,
      Finset.sum_const_zero, pow_zero, one_smul, pauliOp_apply, add_zero, Matrix.diagonal_apply]
    by_cases hyx : y = x <;> simp [hyx]
  have hPdiag : (Matrix.diagonal fun x : ι → ZMod 2 ↦ (-1 : ℂ) ^ (maskZ w ⬝ᵥ x).val) =
      ∑ x : ι → ZMod 2, (-1 : ℂ) ^ (maskZ w ⬝ᵥ x).val • Matrix.single x x 1 := by
    ext y x; simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun k _ hkx ↦ by simp [hkx])]
    by_cases hyx : y = x <;> simp [hyx, eq_comm]
  rw [hdiag, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  rw [hPdiag, map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (maskZ w ⬝ᵥ y).val), neg_one_pow_dotProduct_eq]

end MultiQubitProjectors

/-! ### 3. Exact Channel Twirl Formulas -/

section ExactTwirls

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pauliOp_conj_pauliHermOp (a' b' a b : ι → ZMod 2) :
    pauliOp a' b' * pauliHermOp a b * (pauliOp a' b')ᴴ =
      (-1 : ℂ) ^ (symplecticPairing a' b' a b).val • pauliHermOp a b := by
  rw [pauliHermOp_eq_smul_pauliOp, Matrix.mul_smul, Matrix.smul_mul, pauliOp_mul_comm a' b' a b,
    Matrix.smul_mul, Matrix.mul_assoc, pauliOp_mul_conjTranspose_self, Matrix.mul_one, smul_comm]

private lemma channelTwirl_diag_pauliHermOp {G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hG : (G : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite)
    (hPauli : ∀ a b : ι → ZMod 2, pauliOpUnitary a b ∈ G)
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (a b : ι → ZMod 2) :
    channelTwirl (subgroupFinset G hG) Φ (pauliHermOp a b) =
      (((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ *
        (pauliHermOp a b * channelTwirl (subgroupFinset G hG) Φ (pauliHermOp a b)).trace) •
        pauliHermOp a b := by
  set T := channelTwirl (subgroupFinset G hG) Φ
  have hzero : ∀ c d : ι → ZMod 2, (c ≠ a ∨ d ≠ b) →
      (pauliHermOp c d * T (pauliHermOp a b)).trace = 0 := fun c d hne ↦ by
    have hne' : ¬(a + c = 0 ∧ b + d = 0) := by
      rintro ⟨h1, h2⟩
      have hsub : ∀ f g : ι → ZMod 2, f + g = 0 → g = f := fun f g hfg ↦ funext fun i ↦ by
        have hi := congrFun hfg i
        rcases zmod2_cases (f i) with hf | hf <;> rcases zmod2_cases (g i) with hg | hg <;>
          simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
      exact hne.elim (fun hc ↦ hc (hsub a c h1)) (fun hd ↦ hd (hsub b d h2))
    obtain ⟨a', b', hsp⟩ : ∃ a' b' : ι → ZMod 2, symplecticPairing a' b' (a + c) (b + d) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne' (symplecticPairing_nondegenerate fun a' b' ↦ by
        rw [symplecticPairing_comm]; exact hall a' b')
    have hconj := channelTwirl_subgroupFinset_conj hG Φ (hPauli a' b') (pauliHermOp a b)
    change (pauliOp a' b')ᴴ * T (pauliOp a' b' * pauliHermOp a b * (pauliOp a' b')ᴴ) *
      pauliOp a' b' = T (pauliHermOp a b) at hconj
    rw [pauliOp_conj_pauliHermOp, map_smul, Matrix.mul_smul, Matrix.smul_mul] at hconj
    have htr := congrArg (fun M ↦ (pauliHermOp c d * M).trace) hconj.symm
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul] at htr
    have hcyc : (pauliHermOp c d * ((pauliOp a' b')ᴴ * T (pauliHermOp a b) * pauliOp a' b')).trace =
        (pauliOp a' b' * pauliHermOp c d * (pauliOp a' b')ᴴ * T (pauliHermOp a b)).trace := by
      rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have hlin : symplecticPairing a' b' a b + symplecticPairing a' b' c d =
        symplecticPairing a' b' (a + c) (b + d) := by
      simp only [symplecticPairing_def, dotProduct_add]; ring
    rw [hcyc, pauliOp_conj_pauliHermOp, Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_assoc,
      ← neg_one_pow_zmod2_add, hlin, zmod2_eq_one_of_ne_zero hsp,
      show (1 : ZMod 2).val = 1 by rfl, pow_one, neg_one_mul] at htr
    linear_combination (1 / 2 : ℂ) * htr
  conv_lhs => rw [matrix_eq_sum_pauliHermOp (T (pauliHermOp a b))]
  rw [Finset.sum_eq_single_of_mem (a, b) (Finset.mem_univ _) (fun cd _ hne ↦ by
    rw [hzero cd.1 cd.2 (by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)), zero_smul]),
    smul_smul]

private def PauliOrbitRel (G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ))
    (p q : (ι → ZMod 2) × (ι → ZMod 2)) : Prop :=
  ∃ U : unitaryGroup (ι → ZMod 2) ℂ, U ∈ G ∧
    ∃ s : ℂ, s ^ 2 = 1 ∧ U.val * pauliHermOp p.1 p.2 * U.valᴴ = s • pauliHermOp q.1 q.2

private lemma pauliOrbitRel_refl (G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ))
    (p : (ι → ZMod 2) × (ι → ZMod 2)) : PauliOrbitRel G p p :=
  ⟨1, one_mem G, 1, one_pow 2, by simp⟩

private lemma pauliOrbitRel_trans {G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    {p q r : (ι → ZMod 2) × (ι → ZMod 2)}
    (h1 : PauliOrbitRel G p q) (h2 : PauliOrbitRel G q r) : PauliOrbitRel G p r := by
  obtain ⟨U₁, hU₁, s₁, hs₁, hc₁⟩ := h1; obtain ⟨U₂, hU₂, s₂, hs₂, hc₂⟩ := h2
  refine ⟨U₂ * U₁, mul_mem hU₂ hU₁, s₁ * s₂, by rw [mul_pow, hs₁, hs₂, one_mul], ?_⟩
  have hmul : (U₂ * U₁).val * pauliHermOp p.1 p.2 * (U₂ * U₁).valᴴ =
      U₂.val * (U₁.val * pauliHermOp p.1 p.2 * U₁.valᴴ) * U₂.valᴴ := by
    simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul, hc₁, Matrix.mul_smul, Matrix.smul_mul, hc₂, smul_smul]

private lemma pauliOrbitRel_mono {G H : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)} (hle : G ≤ H)
    {p q : (ι → ZMod 2) × (ι → ZMod 2)} (h : PauliOrbitRel G p q) : PauliOrbitRel H p q := by
  obtain ⟨U, hUG, s, hs, hc⟩ := h; exact ⟨U, hle hUG, s, hs, hc⟩

private lemma channelTwirl_eigenvalue_eq_of_orbit {G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hG : (G : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite)
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    {a b a' b' : ι → ZMod 2} (h : PauliOrbitRel G (a, b) (a', b')) :
    (pauliHermOp a b * channelTwirl (subgroupFinset G hG) Φ (pauliHermOp a b)).trace =
      (pauliHermOp a' b' * channelTwirl (subgroupFinset G hG) Φ (pauliHermOp a' b')).trace := by
  obtain ⟨U, hUG, s, hs, hconj⟩ := h; set T := channelTwirl (subgroupFinset G hG) Φ
  have hcomm := channelTwirl_subgroupFinset_comm hG Φ hUG (pauliHermOp a b)
  have hss : s * s = 1 := by rw [← sq]; exact hs
  have h1 := congrArg (s • ·) hconj; rw [smul_smul, hss, one_smul] at h1
  have hmul : pauliHermOp a' b' * T (pauliHermOp a' b') =
      U.val * (pauliHermOp a b * T (pauliHermOp a b)) * U.valᴴ := by
    rw [← h1, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hss, one_smul, ← hcomm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ, unitary_conjTranspose_mul U.property, Matrix.one_mul]
  rw [hmul, trace_mul_cycle, unitary_conjTranspose_mul U.property, Matrix.one_mul]

private lemma unitaryChannel_comp_conjTranspose (V : unitaryGroup (ι → ZMod 2) ℂ) :
    unitaryChannel V.val ∘ₗ unitaryChannel V.valᴴ = LinearMap.id := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, unitaryChannel_apply, LinearMap.id_apply,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc, unitary_mul_conjTranspose V.property,
        Matrix.one_mul]
  rw [Matrix.mul_assoc, unitary_mul_conjTranspose V.property, Matrix.mul_one]

private lemma superopTrace_proj_comp_channelTwirl {G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hG : (G : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite)
    (P Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (hcomm : ∀ U ∈ G, P ∘ₗ unitaryChannel U.valᴴ = unitaryChannel U.valᴴ ∘ₗ P) :
    superopTrace (P ∘ₗ channelTwirl (subgroupFinset G hG) Φ) = superopTrace (P ∘ₗ Φ) := by
  have hcomp_sum : P ∘ₗ channelTwirl (subgroupFinset G hG) Φ =
      ((subgroupFinset G hG).card : ℂ)⁻¹ • ∑ U ∈ subgroupFinset G hG,
        P ∘ₗ ((unitaryChannel Uᴴ).comp (Φ.comp (unitaryChannel U))) := by
    apply LinearMap.ext; intro X
    simp [channelTwirl_apply, LinearMap.sum_apply, map_smul, map_sum, unitaryChannel_apply]
  rw [hcomp_sum, superopTrace_smul, superopTrace_def, map_sum]
  have hterm : ∀ U ∈ subgroupFinset G hG,
      LinearMap.trace ℂ _ (P ∘ₗ ((unitaryChannel Uᴴ).comp (Φ.comp (unitaryChannel U)))) =
        superopTrace (P ∘ₗ Φ) := fun U hU ↦ by
    obtain ⟨V, hVG, rfl⟩ := (mem_subgroupFinset G hG U).mp hU
    change superopTrace (P ∘ₗ ((unitaryChannel V.valᴴ).comp (Φ.comp (unitaryChannel V.val)))) = _
    rw [← LinearMap.comp_assoc, hcomm V hVG, LinearMap.comp_assoc, superopTrace_comp_comm,
      show (P ∘ₗ (Φ ∘ₗ unitaryChannel V.val)) ∘ₗ unitaryChannel V.valᴴ =
        (P ∘ₗ Φ) ∘ₗ (unitaryChannel V.val ∘ₗ unitaryChannel V.valᴴ) from rfl,
      unitaryChannel_comp_conjTranspose V, LinearMap.comp_id]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (subgroupFinset_nonempty G hG).card_pos.ne'), one_mul]

private lemma superopTrace_coeff_eq {G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hG : (G : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite)
    (P Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (c : ℂ) (hcomm : ∀ U ∈ G, P ∘ₗ unitaryChannel U.valᴴ = unitaryChannel U.valᴴ ∘ₗ P)
    (hPT : P ∘ₗ channelTwirl (subgroupFinset G hG) Φ = c • P) (hP : superopTrace P ≠ 0) :
    superopTrace (P ∘ₗ Φ) / superopTrace P = c := by
  rw [← superopTrace_proj_comp_channelTwirl hG P Φ hcomm, hPT, superopTrace_smul,
    mul_div_cancel_right₀ c hP]

private lemma trivProj_comm_unitary (U : unitaryGroup (ι → ZMod 2) ℂ) :
    trivProj (ι → ZMod 2) ∘ₗ unitaryChannel U.valᴴ =
      unitaryChannel U.valᴴ ∘ₗ trivProj (ι → ZMod 2) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, trivProj_apply, unitaryChannel_apply,
    conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    unitary_conjTranspose_mul U.property, trace_mul_cycle, unitary_mul_conjTranspose U.property,
        Matrix.one_mul]

private lemma adjProj_comm_unitary (U : unitaryGroup (ι → ZMod 2) ℂ) :
    adjProj (ι → ZMod 2) ∘ₗ unitaryChannel U.valᴴ =
      unitaryChannel U.valᴴ ∘ₗ adjProj (ι → ZMod 2) := by
  rw [adjProj_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id,
    trivProj_comm_unitary]

private lemma comm_subgroup_le (P : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ]
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    ∃ H : Subgroup (unitaryGroup (ι → ZMod 2) ℂ),
      ∀ U, U ∈ H ↔ P ∘ₗ unitaryChannel U.val = unitaryChannel U.val ∘ₗ P := by
  refine ⟨{
    carrier := {U | P ∘ₗ unitaryChannel U.val = unitaryChannel U.val ∘ₗ P}
    one_mem' := by ext X i j; simp [unitaryChannel_apply]
    mul_mem' := fun {U₁ U₂} h₁ h₂ ↦ by
      have hmul : unitaryChannel (U₁ * U₂).val =
          unitaryChannel U₁.val ∘ₗ unitaryChannel U₂.val := by
        apply LinearMap.ext; intro X
        simp [unitaryChannel_apply, conjTranspose_mul, Matrix.mul_assoc]
      change P ∘ₗ unitaryChannel (U₁ * U₂).val = unitaryChannel (U₁ * U₂).val ∘ₗ P
      rw [hmul, ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc]
    inv_mem' := fun {U} hU ↦ by
      have hlr : unitaryChannel U.val ∘ₗ unitaryChannel (U⁻¹).val = LinearMap.id := by
        rw [coe_unitaryGroup_inv]; exact unitaryChannel_comp_conjTranspose U
      have hrl : unitaryChannel (U⁻¹).val ∘ₗ unitaryChannel U.val = LinearMap.id := by
        apply LinearMap.ext; intro X
        simp only [LinearMap.comp_apply, unitaryChannel_apply, LinearMap.id_apply,
          coe_unitaryGroup_inv, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
          unitary_conjTranspose_mul U.property, Matrix.one_mul]
        rw [Matrix.mul_assoc, unitary_conjTranspose_mul U.property, Matrix.mul_one]
      have hstep : unitaryChannel U.val ∘ₗ (P ∘ₗ unitaryChannel (U⁻¹).val) = P := by
        rw [show unitaryChannel U.val ∘ₗ (P ∘ₗ unitaryChannel (U⁻¹).val) =
            (unitaryChannel U.val ∘ₗ P) ∘ₗ unitaryChannel (U⁻¹).val from rfl, ← hU,
          show (P ∘ₗ unitaryChannel U.val) ∘ₗ unitaryChannel (U⁻¹).val =
            P ∘ₗ (unitaryChannel U.val ∘ₗ unitaryChannel
                (U⁻¹).val) from rfl, hlr, LinearMap.comp_id]
      change P ∘ₗ unitaryChannel (U⁻¹).val = unitaryChannel (U⁻¹).val ∘ₗ P
      rw [← LinearMap.id_comp (P ∘ₗ _), ← hrl,
        show (unitaryChannel (U⁻¹).val ∘ₗ unitaryChannel U.val) ∘ₗ (P ∘ₗ unitaryChannel (U⁻¹).val) =
          unitaryChannel (U⁻¹).val ∘ₗ (unitaryChannel U.val ∘ₗ (P ∘ₗ unitaryChannel
              (U⁻¹).val)) from rfl,
        hstep] }, fun _ ↦ Iff.rfl⟩

private lemma computationalDephasing_comm_cnotDihedral :
    ∀ U ∈ cnotDihedralGroup ι,
      computationalDephasing (ι → ZMod 2) ∘ₗ unitaryChannel U.valᴴ =
        unitaryChannel U.valᴴ ∘ₗ computationalDephasing (ι → ZMod 2) := by
  obtain ⟨H, hH⟩ := comm_subgroup_le (computationalDephasing (ι → ZMod 2))
  have hle : cnotDihedralGroup ι ≤ H := by
    rw [cnotDihedralGroup_def, Subgroup.closure_le]
    rintro U ((⟨c, t, h, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine (hH _).mpr (linearMap_eq_of_pauliHermOp fun a b ↦ ?_)
      obtain ⟨s, _, hc⟩ := cnotGate_conj_pauliHermOp h a b
      simp only [LinearMap.comp_apply, unitaryChannel_apply, hc, map_smul,
        computationalDephasing_pauliHermOp]
      have hiff : Function.update a t (a t + a c) = 0 ↔ a = 0 := by
        refine ⟨fun heq ↦ funext fun j ↦ ?_,
          by rintro rfl; ext j; by_cases hjt : j = t <;> simp [hjt]⟩
        by_cases hjt : j = t
        · subst hjt; have hc0 := congrFun heq c; have ht0 := congrFun heq j
          simp only [Function.update_of_ne h, Pi.zero_apply] at hc0
          simp only [Function.update_self, Pi.zero_apply, hc0, add_zero] at ht0; exact ht0
        · simpa [Function.update_of_ne hjt] using congrFun heq j
      simp only [hiff]; split_ifs <;> simp only [hc, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    · refine (hH _).mpr (linearMap_eq_of_pauliHermOp fun a b ↦ ?_)
      simp only [LinearMap.comp_apply, unitaryChannel_apply, phaseGate_conj_pauliHermOp,
        map_smul, computationalDephasing_pauliHermOp]
      split_ifs <;> simp only [phaseGate_conj_pauliHermOp, smul_zero, Matrix.mul_zero,
        Matrix.zero_mul]
    · refine (hH _).mpr (linearMap_eq_of_pauliHermOp fun a b ↦ ?_)
      simp only [LinearMap.comp_apply, unitaryChannel_apply, pauliXGate_conj_pauliHermOp,
        map_smul, computationalDephasing_pauliHermOp]
      split_ifs <;> simp only [pauliXGate_conj_pauliHermOp, smul_zero, Matrix.mul_zero,
        Matrix.zero_mul]
  intro U hU; have h := (hH U⁻¹).mp (hle (inv_mem hU)); rw [coe_unitaryGroup_inv] at h; exact h

private lemma localCliffordProj_comm_localClifford (w : ι → Bool) :
    ∀ U ∈ localCliffordGroup ι,
      localCliffordProj w ∘ₗ unitaryChannel U.valᴴ =
        unitaryChannel U.valᴴ ∘ₗ localCliffordProj w := by
  obtain ⟨H, hH⟩ := comm_subgroup_le (localCliffordProj w)
  have hle : localCliffordGroup ι ≤ H := by
    rw [localCliffordGroup_def, Subgroup.closure_le]
    rintro U (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine (hH _).mpr (linearMap_eq_of_pauliHermOp fun a b ↦ ?_)
      simp only [LinearMap.comp_apply, unitaryChannel_apply, hadamardGate_conj_pauliHermOp,
        map_smul, localCliffordProj_pauliHermOp]
      have hiff : (∀ j, (Function.update a i (b i) j ≠ 0 ∨
          Function.update b i (a i) j ≠ 0) ↔ w j = true) ↔
          (∀ j, (a j ≠ 0 ∨ b j ≠ 0) ↔ w j = true) := forall_congr' fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, or_comm]
        · simp only [Function.update_of_ne hji]
      simp only [hiff]
      split_ifs <;> simp only [hadamardGate_conj_pauliHermOp, smul_zero, Matrix.mul_zero,
        Matrix.zero_mul]
    · refine (hH _).mpr (linearMap_eq_of_pauliHermOp fun a b ↦ ?_)
      simp only [LinearMap.comp_apply, unitaryChannel_apply, phaseGate_conj_pauliHermOp,
        map_smul, localCliffordProj_pauliHermOp]
      have hiff : (∀ j, (a j ≠ 0 ∨ Function.update b i (b i + a i) j ≠ 0) ↔ w j = true) ↔
          (∀ j, (a j ≠ 0 ∨ b j ≠ 0) ↔ w j = true) := forall_congr' fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; by_cases ha : a j = 0 <;> simp [ha]
        · simp only [Function.update_of_ne hji]
      simp only [hiff]
      split_ifs <;> simp only [phaseGate_conj_pauliHermOp, smul_zero, Matrix.mul_zero,
        Matrix.zero_mul]
  intro U hU; have h := (hH U⁻¹).mp (hle (inv_mem hU)); rw [coe_unitaryGroup_inv] at h; exact h

private lemma neg_one_pow_sq_aux (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_eq_one_of_ne_zero {f : ι → ZMod 2} (hf : f ≠ 0) : ∃ j, f j = 1 := by
  by_contra hall; push Not at hall
  exact hf (funext fun j ↦ (zmod2_cases (f j)).resolve_right (hall j))

private lemma localClifford_orbit_to_mask (w : ι → Bool) (a b : ι → ZMod 2)
    (hw : ∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) :
    PauliOrbitRel (localCliffordGroup ι) (a, b) (maskZ w, 0) := by
  suffices h : ∀ (s : Finset ι) (a b : ι → ZMod 2),
      (∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) → (∀ i ∉ s, a i = maskZ w i ∧ b i = 0) →
      PauliOrbitRel (localCliffordGroup ι) (a, b) (maskZ w, 0) from
    h Finset.univ a b hw fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro a b _ hrest
    obtain rfl : a = maskZ w := funext fun i ↦ (hrest i (Finset.notMem_empty i)).1
    obtain rfl : b = 0 := funext fun i ↦ (hrest i (Finset.notMem_empty i)).2
    exact pauliOrbitRel_refl _ _
  | @insert j s hjs ih =>
    intro a b hwf hrest; cases hwi : w j
    · have h0 : a j = 0 ∧ b j = 0 := by simpa [hwi] using hwf j
      exact ih a b hwf fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; simp [maskZ, hwi, h0]
        · exact hrest i (by simp [Finset.mem_insert, hij, hi])
    · have h1 : a j ≠ 0 ∨ b j ≠ 0 := (hwf j).mpr hwi
      rcases zmod2_cases (a j) with haj | haj <;> rcases zmod2_cases (b j) with hbj | hbj
      · exact absurd haj (h1.resolve_right (not_not.mpr hbj))
      · let a' := Function.update a j (b j); let b' := Function.update b j (a j)
        refine pauliOrbitRel_trans ⟨hadamardGate j, hadamardGate_mem_localCliffordGroup j, _,
          neg_one_pow_sq_aux _, hadamardGate_conj_pauliHermOp j a b⟩
          (ih a' b' (fun i ↦ ?_) (fun i hi ↦ ?_))
        · by_cases hij : i = j
          · subst hij; simp only [a', b', Function.update_self, or_comm, hwf i]
          · simp only [a', b', Function.update_of_ne hij, hwf i]
        · by_cases hij : i = j
          · subst hij; simp [a', b', maskZ, hwi, haj, hbj]
          · simp [a', b', hij, hrest i (by simp [Finset.mem_insert, hij, hi])]
      · exact ih a b hwf fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; exact ⟨by simp [maskZ, hwi, haj], hbj⟩
          · exact hrest i (by simp [Finset.mem_insert, hij, hi])
      · let b' := Function.update b j (b j + a j)
        refine pauliOrbitRel_trans ⟨phaseGate j, phaseGate_mem_localCliffordGroup j, _,
          neg_one_pow_sq_aux _, phaseGate_conj_pauliHermOp j a b⟩
          (ih a b' (fun i ↦ ?_) (fun i hi ↦ ?_))
        · by_cases hij : i = j
          · subst hij; simp [b', haj, hwi]
          · simp [b', hij, hwf i]
        · by_cases hij : i = j
          · subst hij; exact ⟨by simp [maskZ, hwi, haj],
              by simp [b', haj, hbj, show (1 : ZMod 2) + 1 = 0 by decide]⟩
          · simp [b', hij, hrest i (by simp [Finset.mem_insert, hij, hi])]

private lemma cnotDihedral_clear_b (i₀ : ι) (a : ι → ZMod 2) (ha0 : ∀ k, k ≠ i₀ → a k = 0)
    (b : ι → ZMod 2) (hb0 : b i₀ = 1) :
    PauliOrbitRel (cnotDihedralGroup ι) (a, b) (a, Pi.single i₀ 1) := by
  suffices h : ∀ (s : Finset ι) (b' : ι → ZMod 2), b' i₀ = 1 →
      (∀ k, k ≠ i₀ → k ∉ s → b' k = 0) →
      PauliOrbitRel (cnotDihedralGroup ι) (a, b') (a, Pi.single i₀ 1) from
    h (Finset.univ.erase i₀) b hb0 fun k hk hmem ↦
      absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hmem
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro b' hb' hrest
    obtain rfl : b' = Pi.single i₀ 1 := funext fun k ↦ by
      by_cases hk : k = i₀
      · subst hk; simp [hb']
      · simp [Pi.single_eq_of_ne hk, hrest k hk (Finset.notMem_empty k)]
    exact pauliOrbitRel_refl _ _
  | @insert j s hjs ih =>
    intro b' hb' hrest; by_cases hji : j = i₀
    · exact ih b' hb' fun k hk hks ↦ hrest k hk (by simp [Finset.mem_insert, hji, hk, hks])
    · rcases zmod2_cases (b' j) with hbj | hbj
      · exact ih b' hb' fun k hk hks ↦ by
          by_cases hkj : k = j
          · subst hkj; exact hbj
          · exact hrest k hk (by simp [Finset.mem_insert, hkj, hks])
      · obtain ⟨s', hs', hc⟩ := cnotGate_conj_pauliHermOp hji a b'
        have haeq : Function.update a i₀ (a i₀ + a j) = a := by
          ext k; by_cases hk : k = i₀ <;> simp [hk, ha0 j hji]
        rw [haeq] at hc; let b'' := Function.update b' j (b' j + b' i₀)
        refine pauliOrbitRel_trans
          ⟨cnotGate hji, cnotGate_mem_cnotDihedralGroup hji, s', hs', hc⟩ (ih b''
          (by simp [b'', Function.update_of_ne (Ne.symm hji), hb']) fun k hk hks ↦ ?_)
        by_cases hkj : k = j
        · subst hkj; simp [b'', hbj, hb', show (1 : ZMod 2) + 1 = 0 by decide]
        · simp [b'', hkj, hrest k hk (by simp [Finset.mem_insert, hkj, hks])]

private lemma cnotDihedral_orbit_Z (i₀ : ι) (b : ι → ZMod 2) (hb : b ≠ 0) :
    PauliOrbitRel (cnotDihedralGroup ι) (0, b) (0, Pi.single i₀ 1) := by
  rcases zmod2_cases (b i₀) with h0 | h0
  · obtain ⟨j, hj⟩ := exists_eq_one_of_ne_zero hb
    have hne : i₀ ≠ j := fun heq ↦ by simp [heq, hj] at h0
    obtain ⟨s, hs, hc⟩ := cnotGate_conj_pauliHermOp hne (0 : ι → ZMod 2) b
    have hupd0 : Function.update (0 : ι → ZMod 2) j ((0 : ι → ZMod 2) j + (0 : ι → ZMod 2) i₀) =
        0 := by ext k; by_cases hk : k = j <;> simp [hk]
    rw [hupd0] at hc; let b₁ := Function.update b i₀ (b i₀ + b j)
    exact pauliOrbitRel_trans ⟨cnotGate hne, cnotGate_mem_cnotDihedralGroup hne, s, hs, hc⟩
      (cnotDihedral_clear_b i₀ 0 (fun _ _ ↦ rfl) b₁ (by simp [b₁, h0, hj]))
  · exact cnotDihedral_clear_b i₀ 0 (fun _ _ ↦ rfl) b h0

private lemma cnotDihedral_orbit_X (i₀ : ι) (a b : ι → ZMod 2) (ha : a ≠ 0) :
    PauliOrbitRel (cnotDihedralGroup ι) (a, b) (Pi.single i₀ 1, 0) := by
  have hstep1 : ∃ a₁ b₁, PauliOrbitRel (cnotDihedralGroup ι) (a, b) (a₁, b₁) ∧ a₁ i₀ = 1 := by
    rcases zmod2_cases (a i₀) with h0 | h0
    · obtain ⟨j, hj⟩ := exists_eq_one_of_ne_zero ha
      have hne : j ≠ i₀ := fun heq ↦ by simp [heq, h0] at hj
      obtain ⟨s, hs, hc⟩ := cnotGate_conj_pauliHermOp hne a b
      let a₁ := Function.update a i₀ (a i₀ + a j); let b₁ := Function.update b j (b j + b i₀)
      exact ⟨a₁, b₁, ⟨cnotGate hne, cnotGate_mem_cnotDihedralGroup hne, s, hs, hc⟩,
        by simp [a₁, h0, hj]⟩
    · exact ⟨a, b, pauliOrbitRel_refl _ _, h0⟩
  obtain ⟨a₁, b₁, hrel1, ha₁⟩ := hstep1
  have hstep2 : ∀ (s : Finset ι) (a' b' : ι → ZMod 2), a' i₀ = 1 →
      (∀ k, k ≠ i₀ → k ∉ s → a' k = 0) →
      ∃ b'', PauliOrbitRel (cnotDihedralGroup ι) (a', b') (Pi.single i₀ 1, b'') := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro a' b' ha' hrest
      obtain rfl : a' = Pi.single i₀ 1 := funext fun k ↦ by
        by_cases hk : k = i₀
        · subst hk; simp [ha']
        · simp [Pi.single_eq_of_ne hk, hrest k hk (Finset.notMem_empty k)]
      exact ⟨b', pauliOrbitRel_refl _ _⟩
    | @insert j s hjs ih =>
      intro a' b' ha' hrest; by_cases hji : j = i₀
      · exact ih a' b' ha' fun k hk hks ↦ hrest k hk (by simp [Finset.mem_insert, hji, hk, hks])
      · rcases zmod2_cases (a' j) with haj | haj
        · exact ih a' b' ha' fun k hk hks ↦ by
            by_cases hkj : k = j
            · subst hkj; exact haj
            · exact hrest k hk (by simp [Finset.mem_insert, hkj, hks])
        · have hne : i₀ ≠ j := Ne.symm hji
          obtain ⟨s', hs', hc⟩ := cnotGate_conj_pauliHermOp hne a' b'
          let a'' := Function.update a' j (a' j + a' i₀)
          let b''' := Function.update b' i₀ (b' i₀ + b' j)
          obtain ⟨b'', hb''⟩ := ih a'' b''' (by simp [a'', Function.update_of_ne hne, ha'])
            fun k hk hks ↦ by
              by_cases hkj : k = j
              · subst hkj; simp [a'', haj, ha', show (1 : ZMod 2) + 1 = 0 by decide]
              · simp [a'', hkj, hrest k hk (by simp [Finset.mem_insert, hkj, hks])]
          exact ⟨b'', pauliOrbitRel_trans
            ⟨cnotGate hne, cnotGate_mem_cnotDihedralGroup hne, s', hs', hc⟩ hb''⟩
  obtain ⟨b₂, hrel2⟩ := hstep2 (Finset.univ.erase i₀) a₁ b₁ ha₁ fun k hk hmem ↦
    absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hmem
  let e₀ : ι → ZMod 2 := Pi.single i₀ 1
  have hstep3 : ∃ b₃, PauliOrbitRel (cnotDihedralGroup ι) (e₀, b₂) (e₀, b₃) ∧ b₃ i₀ = 1 := by
    rcases zmod2_cases (b₂ i₀) with h0 | h0
    · exact ⟨Function.update b₂ i₀ (b₂ i₀ + e₀ i₀),
        ⟨phaseGate i₀, phaseGate_mem_cnotDihedralGroup i₀, _, neg_one_pow_sq_aux _,
          phaseGate_conj_pauliHermOp i₀ e₀ b₂⟩, by simp [e₀, h0]⟩
    · exact ⟨b₂, pauliOrbitRel_refl _ _, h0⟩
  obtain ⟨b₃, hrel3, hb₃⟩ := hstep3
  have hrel5 : PauliOrbitRel (cnotDihedralGroup ι) (e₀, e₀) (e₀, 0) := by
    have hc := phaseGate_conj_pauliHermOp i₀ e₀ e₀
    rw [show Function.update e₀ i₀ (e₀ i₀ + e₀ i₀) = 0 by
      ext k; by_cases hk : k = i₀ <;>
        simp [hk, e₀, Pi.single_eq_of_ne, show (1 : ZMod 2) + 1 = 0 by decide]] at hc
    exact ⟨phaseGate i₀, phaseGate_mem_cnotDihedralGroup i₀, _, neg_one_pow_sq_aux _, hc⟩
  exact pauliOrbitRel_trans hrel1 (pauliOrbitRel_trans hrel2 (pauliOrbitRel_trans hrel3
    (pauliOrbitRel_trans (cnotDihedral_clear_b i₀ e₀ (fun k hk ↦ Pi.single_eq_of_ne hk _) b₃ hb₃)
      hrel5)))

private lemma clifford_orbit_nontriv (i₀ : ι) (a b : ι → ZMod 2) (h : ¬(a = 0 ∧ b = 0)) :
    PauliOrbitRel (cliffordGroup ι) (a, b) (Pi.single i₀ 1, 0) := by
  by_cases ha : a = 0
  · subst ha; have hb : b ≠ 0 := fun hb0 ↦ h ⟨rfl, hb0⟩
    let e₀ : ι → ZMod 2 := Pi.single i₀ 1
    have hc := hadamardGate_conj_pauliHermOp i₀ (0 : ι → ZMod 2) e₀
    rw [show Function.update (0 : ι → ZMod 2) i₀ (e₀ i₀) = e₀ by
        ext k; by_cases hk : k = i₀ <;> simp [hk, e₀, Pi.single_eq_of_ne],
      show Function.update e₀ i₀ ((0 : ι → ZMod 2) i₀) = 0 by
        ext k; by_cases hk : k = i₀ <;> simp [hk, e₀, Pi.single_eq_of_ne]] at hc
    exact pauliOrbitRel_trans (pauliOrbitRel_mono cnotDihedralGroup_le_cliffordGroup
      (cnotDihedral_orbit_Z i₀ b hb))
      ⟨hadamardGate i₀, hadamardGate_mem_cliffordGroup i₀, _, neg_one_pow_sq_aux _, hc⟩
  · exact pauliOrbitRel_mono cnotDihedralGroup_le_cliffordGroup (cnotDihedral_orbit_X i₀ a b ha)

omit [DecidableEq ι] in
private lemma two_pow_card_ge_two [Nonempty ι] : 2 ≤ 2 ^ Fintype.card ι :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) Fintype.card_pos)

omit [DecidableEq ι] in
private lemma two_pow_card_sub_one_ne_zero [Nonempty ι] : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 :=
  fun h0 ↦ by
    have h2 : 2 ≤ 2 ^ Fintype.card ι := two_pow_card_ge_two
    have hnat : 2 ^ Fintype.card ι = 1 := Nat.cast_injective
      (by simpa [sub_eq_zero] using h0 : ((2 ^ Fintype.card ι : ℕ) : ℂ) = (1 : ℕ))
    omega

/-- Exact channel-twirl formula for the multi-qubit Clifford group. -/
theorem channelTwirl_cliffordFinset [Nonempty ι]
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    channelTwirl (cliffordFinset ι) Φ =
      superopTrace (trivProj (ι → ZMod 2) ∘ₗ Φ) • trivProj (ι → ZMod 2) +
        (superopTrace (adjProj (ι → ZMod 2) ∘ₗ Φ) / superopTrace (adjProj (ι → ZMod 2))) •
          adjProj (ι → ZMod 2) := by
  rw [cliffordFinset_def]; have i₀ : ι := Classical.arbitrary ι
  let c₀ : ℂ := ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * (pauliHermOp 0 0 *
    channelTwirl (subgroupFinset (cliffordGroup ι) cliffordGroup_finite) Φ (pauliHermOp 0 0)).trace
  let c₁ : ℂ := ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * (pauliHermOp (Pi.single i₀ 1) 0 *
    channelTwirl (subgroupFinset (cliffordGroup ι) cliffordGroup_finite) Φ
      (pauliHermOp (Pi.single i₀ 1) 0)).trace
  have hT : channelTwirl (subgroupFinset (cliffordGroup ι) cliffordGroup_finite) Φ =
      c₀ • trivProj (ι → ZMod 2) + c₁ • adjProj (ι → ZMod 2) := by
    apply linearMap_eq_of_pauliHermOp; intro a b
    rw [channelTwirl_diag_pauliHermOp cliffordGroup_finite pauliOpUnitary_mem_cliffordGroup Φ a b]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, trivProj_pauliHermOp, adjProj_pauliHermOp]
    by_cases h : a = 0 ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, smul_zero, add_zero, c₀]
    · simp only [h, ↓reduceIte, smul_zero, zero_add]
      rw [channelTwirl_eigenvalue_eq_of_orbit cliffordGroup_finite Φ
        (clifford_orbit_nontriv i₀ a b h)]
  have hc₀ : superopTrace (trivProj (ι → ZMod 2) ∘ₗ Φ) = c₀ := by
    simpa [superopTrace_trivProj] using superopTrace_coeff_eq cliffordGroup_finite (trivProj _) Φ c₀
      (fun U _ ↦ trivProj_comm_unitary U)
      (by simp only [hT, LinearMap.comp_add, LinearMap.comp_smul, trivProj_comp_trivProj,
        trivProj_comp_adjProj, smul_zero, add_zero]) (by rw [superopTrace_trivProj]; norm_num)
  have hc₁ : superopTrace (adjProj (ι → ZMod 2) ∘ₗ Φ) / superopTrace (adjProj (ι → ZMod 2)) =
      c₁ := by
    refine superopTrace_coeff_eq cliffordGroup_finite (adjProj _) Φ c₁
      (fun U _ ↦ adjProj_comm_unitary U)
      (by simp only [hT, LinearMap.comp_add, LinearMap.comp_smul, adjProj_comp_trivProj,
        adjProj_comp_adjProj, smul_zero, zero_add]) ?_
    rw [superopTrace_adjProj, Fintype.card_fun, ZMod.card]; intro h0
    have h2 := two_pow_card_ge_two (ι := ι)
    have : (2 ^ Fintype.card ι) ^ 2 = 1 := Nat.cast_injective (by
      simpa [sub_eq_zero, Nat.cast_pow] using h0 : (((2 ^ Fintype.card ι) ^ 2 : ℕ) : ℂ) = (1 : ℕ))
    nlinarith
  rw [hc₀, hc₁]; exact hT

/-- Exact channel-twirl formula for the multi-qubit CNOT-dihedral group. -/
theorem channelTwirl_cnotDihedralFinset [Nonempty ι]
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    channelTwirl (cnotDihedralFinset ι) Φ =
      superopTrace (trivProj (ι → ZMod 2) ∘ₗ Φ) • trivProj (ι → ZMod 2) +
        (superopTrace (pauliZProj (ι → ZMod 2) ∘ₗ Φ) / superopTrace (pauliZProj (ι → ZMod 2))) •
          pauliZProj (ι → ZMod 2) +
        (superopTrace (cnotDihedralOrtProj (ι → ZMod 2) ∘ₗ Φ) /
          superopTrace (cnotDihedralOrtProj (ι → ZMod 2))) •
          cnotDihedralOrtProj (ι → ZMod 2) := by
  rw [cnotDihedralFinset_def]; have i₀ : ι := Classical.arbitrary ι
  let c₀ : ℂ := ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * (pauliHermOp 0 0 *
    channelTwirl (subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite) Φ
      (pauliHermOp 0 0)).trace
  let cZ : ℂ := ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * (pauliHermOp 0 (Pi.single i₀ 1) *
    channelTwirl (subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite) Φ
      (pauliHermOp 0 (Pi.single i₀ 1))).trace
  let cX : ℂ := ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * (pauliHermOp (Pi.single i₀ 1) 0 *
    channelTwirl (subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite) Φ
      (pauliHermOp (Pi.single i₀ 1) 0)).trace
  have hT : channelTwirl (subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite) Φ =
      c₀ • trivProj (ι → ZMod 2) + cZ • pauliZProj (ι → ZMod 2) +
        cX • cnotDihedralOrtProj (ι → ZMod 2) := by
    apply linearMap_eq_of_pauliHermOp; intro a b
    rw [channelTwirl_diag_pauliHermOp cnotDihedralGroup_finite
      pauliOpUnitary_mem_cnotDihedralGroup Φ a b]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, trivProj_pauliHermOp,
      pauliZProj_pauliHermOp, cnotDihedralOrtProj_pauliHermOp]
    by_cases ha : a = 0
    · subst ha; by_cases hb : b = 0
      · subst hb; simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          smul_zero, add_zero, c₀]
      · simp only [hb, and_false, ↓reduceIte, smul_zero, true_and, ne_eq, not_false_eq_true,
          not_true_eq_false, zero_add, add_zero]
        rw [channelTwirl_eigenvalue_eq_of_orbit cnotDihedralGroup_finite Φ
          (cnotDihedral_orbit_Z i₀ b hb)]
    · simp only [ha, false_and, ↓reduceIte, smul_zero, zero_add, ne_eq, not_false_eq_true]
      rw [channelTwirl_eigenvalue_eq_of_orbit cnotDihedralGroup_finite Φ
        (cnotDihedral_orbit_X i₀ a b ha)]
  have hc₀ : superopTrace (trivProj (ι → ZMod 2) ∘ₗ Φ) = c₀ := by
    simpa [superopTrace_trivProj] using superopTrace_coeff_eq cnotDihedralGroup_finite (trivProj _)
      Φ c₀ (fun U _ ↦ trivProj_comm_unitary U)
      (by simp only [hT, LinearMap.comp_add, LinearMap.comp_smul, trivProj_comp_trivProj,
        trivProj_comp_pauliZProj, trivProj_comp_cnotDihedralOrtProj, smul_zero, add_zero])
      (by rw [superopTrace_trivProj]; norm_num)
  have hcZ : superopTrace (pauliZProj (ι → ZMod 2) ∘ₗ Φ) /
      superopTrace (pauliZProj (ι → ZMod 2)) = cZ := by
    refine superopTrace_coeff_eq cnotDihedralGroup_finite (pauliZProj _) Φ cZ
      (fun U hU ↦ by rw [pauliZProj_def, LinearMap.sub_comp, LinearMap.comp_sub,
        computationalDephasing_comm_cnotDihedral U hU, trivProj_comm_unitary U])
      (by simp only [hT, LinearMap.comp_add, LinearMap.comp_smul, pauliZProj_comp_trivProj,
        pauliZProj_comp_pauliZProj, pauliZProj_comp_cnotDihedralOrtProj, smul_zero, zero_add,
        add_zero]) ?_
    rw [superopTrace_pauliZProj, Fintype.card_fun, ZMod.card]
    simpa [Nat.cast_pow] using two_pow_card_sub_one_ne_zero (ι := ι)
  have hcX : superopTrace (cnotDihedralOrtProj (ι → ZMod 2) ∘ₗ Φ) /
      superopTrace (cnotDihedralOrtProj (ι → ZMod 2)) = cX := by
    refine superopTrace_coeff_eq cnotDihedralGroup_finite (cnotDihedralOrtProj _) Φ cX
      (fun U hU ↦ by rw [cnotDihedralOrtProj_def, LinearMap.sub_comp, LinearMap.comp_sub,
        LinearMap.id_comp, LinearMap.comp_id, computationalDephasing_comm_cnotDihedral U hU])
      (by simp only [hT, LinearMap.comp_add, LinearMap.comp_smul, cnotDihedralOrtProj_comp_trivProj,
        cnotDihedralOrtProj_comp_pauliZProj, cnotDihedralOrtProj_comp_cnotDihedralOrtProj,
        smul_zero, add_zero, zero_add]) ?_
    rw [superopTrace_cnotDihedralOrtProj, Fintype.card_fun, ZMod.card]; intro h0
    have h2 := two_pow_card_ge_two (ι := ι)
    have : (2 ^ Fintype.card ι) ^ 2 = 2 ^ Fintype.card ι := Nat.cast_injective (by
      simpa [sub_eq_zero, Nat.cast_pow] using h0 :
        (((2 ^ Fintype.card ι) ^ 2 : ℕ) : ℂ) = ((2 ^ Fintype.card ι : ℕ) : ℂ))
    nlinarith
  rw [hc₀, hcZ, hcX]; exact hT

/-- Exact channel-twirl formula for the multi-qubit local Clifford group. -/
theorem channelTwirl_localCliffordFinset
    (Φ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    channelTwirl (localCliffordFinset ι) Φ =
      ∑ w : ι → Bool,
        (superopTrace (localCliffordProj w ∘ₗ Φ) /
          ((3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card)) • localCliffordProj w := by
  rw [localCliffordFinset_def]
  let c : (ι → Bool) → ℂ := fun w ↦ ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * (pauliHermOp (maskZ w) 0 *
    channelTwirl (subgroupFinset (localCliffordGroup ι) localCliffordGroup_finite) Φ
      (pauliHermOp (maskZ w) 0)).trace
  have hT : channelTwirl (subgroupFinset (localCliffordGroup ι) localCliffordGroup_finite) Φ =
      ∑ w : ι → Bool, c w • localCliffordProj w := by
    apply linearMap_eq_of_pauliHermOp; intro a b
    rw [channelTwirl_diag_pauliHermOp localCliffordGroup_finite
      pauliOpUnitary_mem_localCliffordGroup Φ a b]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, localCliffordProj_pauliHermOp]
    let w₀ : ι → Bool := fun i ↦ decide (a i ≠ 0 ∨ b i ≠ 0)
    have hw₀ : ∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w₀ i = true := fun i ↦ by simp [w₀]
    rw [Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _)]
    · split_ifs
      rw [channelTwirl_eigenvalue_eq_of_orbit localCliffordGroup_finite Φ
        (localClifford_orbit_to_mask w₀ a b hw₀)]
    · intro w _ hne
      simp only [show ¬(∀ i, (a i ≠ 0 ∨ b i ≠ 0) ↔ w i = true) from fun h ↦ hne <| funext fun i ↦
        by have hi := h i; cases hwi : w i <;> simp_all [w₀], ↓reduceIte, smul_zero]
  have hc : ∀ w : ι → Bool,
      superopTrace (localCliffordProj w ∘ₗ Φ) /
        ((3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card) = c w := fun w ↦ by
    rw [← superopTrace_localCliffordProj w]
    refine superopTrace_coeff_eq localCliffordGroup_finite (localCliffordProj w) Φ (c w)
      (localCliffordProj_comm_localClifford w) ?_
      (by rw [superopTrace_localCliffordProj]; exact pow_ne_zero _ (by norm_num))
    rw [hT]; apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun w' _ hne ↦ by
      have h1 := congrArg (fun f ↦ f X) (localCliffordProj_comp_localCliffordProj w w')
      simp only [LinearMap.comp_apply, hne.symm, ↓reduceIte, LinearMap.zero_apply] at h1
      rw [h1, smul_zero])]
    simpa using congrArg (fun f ↦ c w • f X) (localCliffordProj_comp_localCliffordProj w w)
  rw [hT]; exact Finset.sum_congr rfl fun w _ ↦ by rw [hc w]

/-- Clifford channel twirl of computational-basis dephasing. -/
theorem channelTwirl_cliffordFinset_computationalDephasing [Nonempty ι] :
    channelTwirl (cliffordFinset ι) (computationalDephasing (ι → ZMod 2)) =
      trivProj (ι → ZMod 2) +
        (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)⁻¹ • adjProj (ι → ZMod 2) := by
  rw [channelTwirl_cliffordFinset,
    superopTrace_trivProj_comp_of_tp computationalDephasing_isQuantumChannel.isTracePreservingMap,
    one_smul, ← pauliZProj_eq_adjProj_comp_computationalDephasing, superopTrace_pauliZProj,
    superopTrace_adjProj, Fintype.card_fun, ZMod.card]; congr 2
  have hsub : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := two_pow_card_sub_one_ne_zero
  rw [Nat.cast_pow, Nat.cast_ofNat] at hsub ⊢
  rw [show ((2 : ℂ) ^ Fintype.card ι) ^ 2 - 1 =
      ((2 : ℂ) ^ Fintype.card ι - 1) * ((2 : ℂ) ^ Fintype.card ι + 1) by ring,
    div_mul_eq_div_div, div_self hsub, one_div]

end ExactTwirls

end Matrix
