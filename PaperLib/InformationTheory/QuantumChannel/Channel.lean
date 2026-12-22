module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Trace.Duality
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear

/-!
# Finite-Dimensional Quantum Channels, Density Matrices, and Heisenberg Duals

Foundational theory of finite-dimensional quantum states and quantum channels on matrix
C⋆-algebras `CStarMatrix n n ℂ`:

1. **Matrix trace and density matrices**: `CStarMatrix.trace`, trace positivity on positive
   products (`CStarMatrix.trace_mul_nonneg`), density matrices (`CStarMatrix.IsDensityMatrix`),
   rank-one pure states (`CStarMatrix.pureState`), density-matrix separation of linear maps
   (`CStarMatrix.linearMap_eq_of_forall_isDensityMatrix_apply_eq`), and Schrödinger-picture Kraus
   maps (`CStarMatrix.schrodingerKrausMap`).
2. **Operations and Heisenberg duals on CP maps**: additive and nonnegative-scalar combinations
   (`CompletelyPositiveMap.addCP`, `CompletelyPositiveMap.smulNonneg`,
   `CompletelyPositiveMap.sumCP`), Schrödinger-picture Kraus existence
   (`CompletelyPositiveMap.exists_schrodingerKraus`), and the Hilbert–Schmidt Heisenberg dual
   (`CompletelyPositiveMap.dual`) with trace-duality and algebraic laws.
3. **Trace-preserving maps and quantum channels**: `QuantumInformation.IsTracePreserving`
   (including density-matrix, unital-dual, and Kraus-normalization characterizations), the subtype
   `QuantumInformation.QuantumChannel` with `FunLike`, `LinearMapClass`, and
   `CompletelyPositiveMapClass` instances, identity, composition, Kraus channels, state-replacement
   channels (`QuantumInformation.QuantumChannel.replace`), and explicit `Fin 2` witnesses.

## Main declarations

- `CStarMatrix.trace`, `CStarMatrix.trace_mul_nonneg`, `CStarMatrix.IsDensityMatrix`,
  `CStarMatrix.pureState`, `CStarMatrix.linearMap_eq_of_forall_isDensityMatrix_apply_eq`,
  `CStarMatrix.eq_of_forall_isDensityMatrix_trace_mul_eq`, `CStarMatrix.schrodingerKrausLinearMap`,
  `CStarMatrix.schrodingerKrausMap`.
- `CompletelyPositiveMap.addCP`, `CompletelyPositiveMap.smulNonneg`,
  `CompletelyPositiveMap.sumCP`, `CompletelyPositiveMap.exists_schrodingerKraus`,
  `CompletelyPositiveMap.dual`, `CompletelyPositiveMap.trace_mul_dual`,
  `CompletelyPositiveMap.trace_dual_mul`, `CompletelyPositiveMap.dual_eq_iff`,
  `CompletelyPositiveMap.dual_comp`, `CompletelyPositiveMap.dual_id`.
- `QuantumInformation.IsTracePreserving`,
  `QuantumInformation.isTracePreserving_iff_forall_isDensityMatrix`,
  `QuantumInformation.isTracePreserving_iff_dual_one`,
  `QuantumInformation.isTracePreserving_schrodingerKrausMap_iff`,
  `QuantumInformation.QuantumChannel`, `QuantumInformation.QuantumChannel.id`,
  `QuantumInformation.QuantumChannel.comp`, `QuantumInformation.QuantumChannel.replace`,
  `QuantumInformation.exists_quantumChannel_fin_two`,
  `QuantumInformation.not_isTracePreserving_zero_fin_two`.

## References

* Arindam Mitra, Máté Farkas, *On the compatibility of quantum instruments*, arXiv:2110.00932
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace CStarMatrix

/-! ### Matrix trace and trace-duality basics -/

section Trace

/-- The trace of a square matrix in `CStarMatrix n n R`, defined via `Matrix.trace`. -/
def trace {n R : Type*} [Fintype n] [AddCommMonoid R] (M : CStarMatrix n n R) : R :=
  (ofMatrix.symm M).trace

/-- Definitional unfolding of `CStarMatrix.trace` as `Matrix.trace`. -/
theorem trace_def {n R : Type*} [Fintype n] [AddCommMonoid R] (M : CStarMatrix n n R) :
    trace M = (ofMatrix.symm M).trace := rfl

/-- The trace of `CStarMatrix.ofMatrix M` equals `M.trace`. -/
@[simp, grind =] theorem trace_ofMatrix {n R : Type*} [Fintype n] [AddCommMonoid R]
    (M : Matrix n n R) : trace (ofMatrix M) = M.trace := rfl

/-- The trace of the zero matrix in `CStarMatrix n n R` is `0`. -/
@[simp] theorem trace_zero {n R : Type*} [Fintype n] [AddCommMonoid R] :
    trace (0 : CStarMatrix n n R) = 0 := Matrix.trace_zero n R

/-- Trace distributes over addition in `CStarMatrix n n R`. -/
@[simp] theorem trace_add {n R : Type*} [Fintype n] [AddCommMonoid R]
    (A B : CStarMatrix n n R) : trace (A + B) = trace A + trace B := Matrix.trace_add _ _

/-- Trace distributes over subtraction in `CStarMatrix n n R`. -/
@[simp] theorem trace_sub {n R : Type*} [Fintype n] [AddCommGroup R]
    (A B : CStarMatrix n n R) : trace (A - B) = trace A - trace B := Matrix.trace_sub _ _

/-- Trace commutes with negation in `CStarMatrix n n R`. -/
@[simp] theorem trace_neg {n R : Type*} [Fintype n] [AddCommGroup R]
    (A : CStarMatrix n n R) : trace (-A) = -trace A := Matrix.trace_neg _

/-- Trace commutes with scalar multiplication in `CStarMatrix n n R`. -/
@[simp] theorem trace_smul {n α R : Type*} [Fintype n] [AddCommMonoid R] [DistribSMul α R]
    (r : α) (A : CStarMatrix n n R) : trace (r • A) = r • trace A := Matrix.trace_smul r _

/-- Trace commutes with finite sums in `CStarMatrix n n R`. -/
@[simp] theorem trace_sum {ι n R : Type*} [Fintype n] [AddCommMonoid R]
    (s : Finset ι) (f : ι → CStarMatrix n n R) :
    trace (∑ i ∈ s, f i) = ∑ i ∈ s, trace (f i) := by
  simp only [trace_def, Matrix.trace, Matrix.diag_apply, ofMatrix_symm_apply, sum_apply]
  exact Finset.sum_comm

/-- Cyclicity of trace for conformable rectangular products `A * B` and `B * A`. -/
theorem trace_mul_comm {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R] [CommMagma R]
    (A : CStarMatrix m n R) (B : CStarMatrix n m R) : trace (A * B) = trace (B * A) :=
  Matrix.trace_mul_comm (ofMatrix.symm A) (ofMatrix.symm B)

/-- Three-factor cyclicity `trace (A * B * C) = trace (C * A * B)` for conformable matrices. -/
theorem trace_mul_cycle {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p]
    [NonUnitalCommSemiring R] (A : CStarMatrix m n R) (B : CStarMatrix n p R)
    (C : CStarMatrix p m R) : trace (A * B * C) = trace (C * A * B) :=
  Matrix.trace_mul_cycle (ofMatrix.symm A) (ofMatrix.symm B) (ofMatrix.symm C)

/-- The trace of a conjugate transpose equals the star of the trace. -/
@[simp] theorem trace_conjTranspose {n R : Type*} [Fintype n] [AddCommMonoid R] [StarAddMonoid R]
    (A : CStarMatrix n n R) : trace A.conjTranspose = star (trace A) :=
  Matrix.trace_conjTranspose _

/-- Transposition preserves the trace of a square matrix. -/
@[simp] theorem trace_transpose {n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : CStarMatrix n n R) : trace A.transpose = trace A := rfl

/-- The trace of the identity matrix `1 : CStarMatrix n n ℂ` equals `Fintype.card n`. -/
@[simp] theorem trace_one {n : Type*} [Fintype n] [DecidableEq n] :
    trace (1 : CStarMatrix n n ℂ) = (Fintype.card n : ℂ) := Matrix.trace_one

/-- The trace of a standard matrix unit `stdBasis i j` is `1` on the diagonal and `0` otherwise. -/
@[simp] theorem trace_stdBasis {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    trace (stdBasis i j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [trace_def, stdBasis_def]
  · simp [trace_def, stdBasis_def, h]

/-- Trace against a standard matrix unit on the left extracts entry `(j, i)`. -/
@[simp] theorem trace_stdBasis_mul {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (X : CStarMatrix n n ℂ) : trace (stdBasis i j * X) = X j i :=
  (Matrix.trace_single_mul i j (1 : ℂ) (ofMatrix.symm X)).trans (one_smul ℂ (X j i))

/-- Trace against a standard matrix unit on the right extracts entry `(j, i)`. -/
@[simp] theorem trace_mul_stdBasis {n : Type*} [Fintype n] [DecidableEq n]
    (X : CStarMatrix n n ℂ) (i j : n) : trace (X * stdBasis i j) = X j i := by
  rw [trace_mul_comm, trace_stdBasis_mul]

/-- Two matrices in `CStarMatrix m n ℂ` coincide iff their left trace pairings agree. -/
theorem ext_iff_trace_mul_left {m n : Type*} [Fintype m] [Fintype n]
    {A B : CStarMatrix m n ℂ} :
    A = B ↔ ∀ X : CStarMatrix n m ℂ, trace (X * A) = trace (X * B) :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦
    ofMatrix.symm.injective (Matrix.ext_iff_trace_mul_left.mpr fun X ↦ h (ofMatrix X))⟩

/-- Two matrices in `CStarMatrix m n ℂ` coincide iff their right trace pairings agree. -/
theorem ext_iff_trace_mul_right {m n : Type*} [Fintype m] [Fintype n]
    {A B : CStarMatrix m n ℂ} :
    A = B ↔ ∀ X : CStarMatrix n m ℂ, trace (A * X) = trace (B * X) :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦
    ofMatrix.symm.injective (Matrix.ext_iff_trace_mul_right.mpr fun X ↦ h (ofMatrix X))⟩

/-- The Hilbert–Schmidt inner product `trace (A * B)` of two positive matrices is nonnegative. -/
theorem trace_mul_nonneg {n : Type*} [Fintype n] {A B : CStarMatrix n n ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ trace (A * B) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  have hcyc : trace (star R * R * B) = trace (R * B * star R) := by
    rw [mul_assoc, trace_mul_comm (star R) (R * B)]
  rw [hcyc]
  have hpsd : (ofMatrix.symm (R * B * star R)).PosSemidef := by
    have hB' : (ofMatrix.symm B).PosSemidef := nonneg_iff_posSemidef.mp hB
    simpa [ofMatrix_symm_mul, ofMatrix_symm_star] using
      hB'.mul_mul_conjTranspose_same (ofMatrix.symm R)
  exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg

end Trace

/-! ### Density matrices, pure states, and density-matrix separation -/

section DensityMatrix

/-- A matrix `ρ : CStarMatrix n n ℂ` is a *density matrix* if its underlying `Matrix` is positive
semidefinite with unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) : Prop :=
  (ofMatrix.symm ρ).IsDensityMatrix

/-- Definitional unfolding of `CStarMatrix.IsDensityMatrix` in terms of `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_def {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) :
    IsDensityMatrix ρ = (ofMatrix.symm ρ).IsDensityMatrix := rfl

/-- Order and trace characterization of `CStarMatrix.IsDensityMatrix`. -/
@[simp, grind =] theorem isDensityMatrix_iff {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) :
    IsDensityMatrix ρ ↔ 0 ≤ ρ ∧ trace ρ = 1 := by
  rw [isDensityMatrix_def, Matrix.isDensityMatrix_iff, nonneg_iff_posSemidef, trace_def]

/-- A density matrix is positive in `CStarMatrix n n ℂ`. -/
theorem IsDensityMatrix.nonneg {n : Type*} [Fintype n] {ρ : CStarMatrix n n ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ ρ := (isDensityMatrix_iff ρ).mp hρ |>.1

/-- A density matrix has trace equal to `1`. -/
theorem IsDensityMatrix.trace_eq_one {n : Type*} [Fintype n] {ρ : CStarMatrix n n ℂ}
    (hρ : IsDensityMatrix ρ) : trace ρ = 1 := (isDensityMatrix_iff ρ).mp hρ |>.2

/-- The index type of a density matrix is nonempty. -/
theorem IsDensityMatrix.nonempty {n : Type*} [Fintype n] {ρ : CStarMatrix n n ℂ}
    (hρ : IsDensityMatrix ρ) : Nonempty n :=
  Matrix.IsDensityMatrix.nonempty hρ

/-- Every diagonal matrix unit `stdBasis i i` is a pure density matrix. -/
theorem isDensityMatrix_pure_stdBasis {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    IsDensityMatrix (stdBasis i i) :=
  (isDensityMatrix_iff _).mpr ⟨stdBasis_diag_nonneg i, by simp⟩

/-- On a nonempty finite index type `n`, the maximally mixed state `(card n)⁻¹ • 1` is a density
matrix. -/
theorem isDensityMatrix_inv_card_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    IsDensityMatrix ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)) :=
  Matrix.isDensityMatrix_inv_card_smul_one

/-- The rank-one outer product $|v\rangle\langle v|$ with `(i, j)`-entry `v i * star (v j)`. -/
def pureState {n : Type*} (v : n → ℂ) : CStarMatrix n n ℂ :=
  ofMatrix (Matrix.of fun i j ↦ v i * star (v j))

/-- Definitional unfolding of `CStarMatrix.pureState`. -/
theorem pureState_def {n : Type*} (v : n → ℂ) :
    pureState v = ofMatrix (Matrix.of fun i j ↦ v i * star (v j)) := rfl

/-- Entrywise evaluation of `CStarMatrix.pureState v` at `(i, j)`. -/
@[simp, grind =] theorem pureState_apply {n : Type*} (v : n → ℂ) (i j : n) :
    pureState v i j = v i * star (v j) := rfl

/-- Every rank-one matrix `pureState v` is positive in `CStarMatrix n n ℂ`. -/
theorem pureState_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ pureState v :=
  nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star v)

/-- The trace of `pureState v` equals `∑ i, v i * star (v i)`. -/
@[simp] theorem trace_pureState {n : Type*} [Fintype n] (v : n → ℂ) :
    trace (pureState v) = ∑ i, v i * star (v i) := rfl

/-- Any unit vector `v` (`∑ i, v i * star (v i) = 1`) defines a density matrix `pureState v`. -/
theorem isDensityMatrix_pureState {n : Type*} [Fintype n] {v : n → ℂ}
    (hv : ∑ i, v i * star (v i) = 1) : IsDensityMatrix (pureState v) :=
  (isDensityMatrix_iff _).mpr ⟨pureState_nonneg v, by simpa using hv⟩

private lemma inv_sqrt_two_mul_star :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [hstar, ← mul_inv, hsq, one_div]

private lemma isDensityMatrix_polar_pair {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (w : ℂ) (hw : w * star w = 1) :
    IsDensityMatrix (pureState ((Real.sqrt 2 : ℂ)⁻¹ •
      (Pi.single i (1 : ℂ) + w • Pi.single j 1))) := by
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let v : n → ℂ := c • (Pi.single i (1 : ℂ) + w • Pi.single j 1)
  have hvi : v i = c := by simp [v, hij]
  have hvj : v j = c * w := by simp [v, hij.symm]
  have hvk (k : n) (hk : k ≠ i ∧ k ≠ j) : v k = 0 := by simp [v, hk.1, hk.2]
  refine isDensityMatrix_pureState ?_
  change ∑ k : n, v k * star (v k) = 1
  rw [Fintype.sum_eq_add i j hij (fun k hk ↦ by simp [hvk k hk]), hvi, hvj, star_mul]
  calc c * star c + c * w * (star w * star c)
      = (c * star c) + (c * star c) * (w * star w) := by ring
    _ = (1 / 2 : ℂ) + (1 / 2 : ℂ) * 1 := by rw [inv_sqrt_two_mul_star, hw]
    _ = 1 := by norm_num

/-- Two `ℂ`-linear maps out of `CStarMatrix n n ℂ` that agree on all density matrices are
equal. -/
theorem linearMap_eq_of_forall_isDensityMatrix_apply_eq {n M : Type*} [Fintype n]
    [AddCommGroup M] [Module ℂ M] {f g : CStarMatrix n n ℂ →ₗ[ℂ] M}
    (h : ∀ ρ, IsDensityMatrix ρ → f ρ = g ρ) : f = g := by
  classical
  have hbasis (i j : n) : f (stdBasis i j) = g (stdBasis i j) := by
    by_cases hij : i = j
    · subst hij
      exact h (stdBasis i i) (isDensityMatrix_pure_stdBasis i)
    · let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      let e₁ : n → ℂ := Pi.single i 1
      let e₂ : n → ℂ := Pi.single j 1
      let ρp := pureState (c • (e₁ + (1 : ℂ) • e₂))
      let ρm := pureState (c • (e₁ + (-1 : ℂ) • e₂))
      let ρpi := pureState (c • (e₁ + Complex.I • e₂))
      let ρmi := pureState (c • (e₁ + (-Complex.I) • e₂))
      have hρp : IsDensityMatrix ρp :=
        isDensityMatrix_polar_pair hij 1 (by simp)
      have hρm : IsDensityMatrix ρm :=
        isDensityMatrix_polar_pair hij (-1) (by simp)
      have hρpi : IsDensityMatrix ρpi :=
        isDensityMatrix_polar_pair hij Complex.I (by simp)
      have hρmi : IsDensityMatrix ρmi :=
        isDensityMatrix_polar_pair hij (-Complex.I) (by simp)
      have hstd : stdBasis i j = (1 / 2 : ℂ) • ((ρp - ρm) + Complex.I • (ρpi - ρmi)) := by
        have hc : c * star c = (1 / 2 : ℂ) := inv_sqrt_two_mul_star
        ext a b
        have hx' : star (e₁ b) = e₁ b := by
          by_cases hb : b = i <;> simp [e₁, hb]
        have hy' : star (e₂ b) = e₂ b := by
          by_cases hb : b = j <;> simp [e₂, hb]
        have hlhs : stdBasis i j a b = e₁ a * e₂ b := by
          by_cases ha : a = i <;> by_cases hb : b = j
          · subst ha hb; simp [e₁, e₂]
          · have hnb : ¬ j = b := fun h ↦ hb h.symm
            simp [e₁, e₂, hb, hnb]
          · have hna : ¬ i = a := fun h ↦ ha h.symm
            simp [e₁, e₂, ha, hna]
          · have hna : ¬ i = a := fun h ↦ ha h.symm
            simp [e₁, e₂, ha, hna]
        have hring : ((1 / 2 : ℂ) • ((ρp - ρm) + Complex.I • (ρpi - ρmi))) a b =
            (c * star c) * (1 - Complex.I ^ 2) * (e₁ a * e₂ b) +
              (c * star c) * (1 + Complex.I ^ 2) * (e₂ a * e₁ b) := by
          simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, ρp, ρm, ρpi, ρmi,
            pureState_apply, Pi.smul_apply, Pi.add_apply, star_add, star_mul, star_neg,
            hx', hy']
          simp_rw [Complex.star_def, Complex.conj_I, map_one]
          ring
        rw [hlhs, hring, hc, Complex.I_sq]
        norm_num
      simp only [hstd, map_smul, map_add, map_sub, h ρp hρp, h ρm hρm, h ρpi hρpi, h ρmi hρmi]
  ext X
  rw [matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul, hbasis]

/-- Two matrices `A B : CStarMatrix n n ℂ` coincide if `trace (ρ * A) = trace (ρ * B)` for all
density matrices `ρ`. -/
theorem eq_of_forall_isDensityMatrix_trace_mul_eq {n : Type*} [Fintype n]
    {A B : CStarMatrix n n ℂ}
    (h : ∀ ρ, IsDensityMatrix ρ → trace (ρ * A) = trace (ρ * B)) : A = B := by
  classical
  let f : CStarMatrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ trace (X * A)
      map_add' := fun X Y ↦ by simp [CStarMatrix.add_mul]
      map_smul' := fun c X ↦ by simp }
  let g : CStarMatrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ trace (X * B)
      map_add' := fun X Y ↦ by simp [CStarMatrix.add_mul]
      map_smul' := fun c X ↦ by simp }
  have hfg : f = g := linearMap_eq_of_forall_isDensityMatrix_apply_eq h
  ext i j
  have hij := DFunLike.congr_fun hfg (stdBasis j i)
  simpa [f, g] using hij

end DensityMatrix

/-! ### Schrödinger-picture Kraus maps -/

section SchrodingerKraus

variable {ι n m : Type*} [Fintype ι] [Fintype n]

/-- Schrödinger-picture Kraus linear map `X ↦ ∑ s, K s * X * (K s).conjTranspose`. -/
def schrodingerKrausLinearMap (K : ι → CStarMatrix m n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun X := ∑ s : ι, K s * X * (K s).conjTranspose
  map_add' X Y := by
    simp only [CStarMatrix.mul_add, CStarMatrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional unfolding of `CStarMatrix.schrodingerKrausLinearMap`. -/
theorem schrodingerKrausLinearMap_def (K : ι → CStarMatrix m n ℂ) :
    ⇑(schrodingerKrausLinearMap K) = fun X ↦ ∑ s : ι, K s * X * (K s).conjTranspose := rfl

/-- Evaluation of `schrodingerKrausLinearMap K` at `X`. -/
@[simp, grind =] theorem schrodingerKrausLinearMap_apply (K : ι → CStarMatrix m n ℂ)
    (X : CStarMatrix n n ℂ) :
    schrodingerKrausLinearMap K X = ∑ s : ι, K s * X * (K s).conjTranspose := rfl

/-- Schrödinger-picture Kraus map `X ↦ ∑ s, K s * X * (K s).conjTranspose` bundled as a
completely positive map. -/
def schrodingerKrausMap [Fintype m] (K : ι → CStarMatrix m n ℂ) :
    CStarMatrix n n ℂ →CP CStarMatrix m m ℂ where
  toLinearMap := schrodingerKrausLinearMap K
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map (schrodingerKrausLinearMap K) =
        M.map (krausMap fun s ↦ (K s).conjTranspose) := by
      ext p q i j
      simp [conjTranspose_conjTranspose]
    exact hmap ▸ (krausMap fun s ↦ (K s).conjTranspose).map_cstarMatrix_nonneg' k M hM

/-- The underlying linear map of `schrodingerKrausMap K` is `schrodingerKrausLinearMap K`. -/
@[simp, grind =] theorem toLinearMap_schrodingerKrausMap [Fintype m]
    (K : ι → CStarMatrix m n ℂ) :
    (schrodingerKrausMap K).toLinearMap = schrodingerKrausLinearMap K := rfl

/-- Evaluation of `schrodingerKrausMap K` at `X` as `∑ s, K s * X * (K s).conjTranspose`. -/
@[simp, grind =] theorem schrodingerKrausMap_apply [Fintype m]
    (K : ι → CStarMatrix m n ℂ) (X : CStarMatrix n n ℂ) :
    schrodingerKrausMap K X = ∑ s : ι, K s * X * (K s).conjTranspose := rfl

/-- `schrodingerKrausMap K` coincides with `krausMap (fun s ↦ (K s).conjTranspose)`. -/
theorem schrodingerKrausMap_eq_krausMap [Fintype m] (K : ι → CStarMatrix m n ℂ) :
    schrodingerKrausMap K = krausMap fun s ↦ (K s).conjTranspose := by
  refine DFunLike.ext _ _ fun X ↦ ?_
  ext i j; simp

end SchrodingerKraus

end CStarMatrix

/-! ### Operations, Kraus representation, and Heisenberg duals on CP maps -/

namespace CompletelyPositiveMap

section Basic

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

end Basic

section Arithmetic

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Pointwise sum `φ + ψ` of two completely positive maps `A →CP B`. -/
def addCP (φ ψ : A →CP B) : A →CP B where
  toLinearMap := φ.toLinearMap + ψ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map (φ.toLinearMap + ψ.toLinearMap).toFun = M.map φ.toFun + M.map ψ.toFun := by
      ext i j; rfl
    rw [hmap]
    exact add_nonneg (φ.map_cstarMatrix_nonneg' k M hM) (ψ.map_cstarMatrix_nonneg' k M hM)

/-- Definitional unfolding of `CompletelyPositiveMap.addCP`. -/
theorem addCP_def (φ ψ : A →CP B) :
    (addCP φ ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := rfl

/-- Underlying linear map of `addCP φ ψ`. -/
@[simp] theorem toLinearMap_addCP (φ ψ : A →CP B) :
    (addCP φ ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.addCP`. -/
@[simp, grind =] theorem addCP_apply (φ ψ : A →CP B) (a : A) :
    addCP φ ψ a = φ a + ψ a := rfl

/-- Nonnegative real scalar multiple `(c : ℂ) • φ` of a completely positive map `φ : A →CP B`. -/
def smulNonneg (c : ℝ) (hc : 0 ≤ c) (φ : A →CP B) : A →CP B where
  toLinearMap := (c : ℂ) • φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map ((c : ℂ) • φ.toLinearMap).toFun = (c : ℂ) • M.map φ.toFun := by
      ext i j; rfl
    rw [hmap]
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (φ.map_cstarMatrix_nonneg' k M hM)
    let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
    have hstar : star s = s := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hs : s * s = (c : ℂ) := by
      dsimp only [s]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
    have hprod : star (s • R) * (s • R) = (c : ℂ) • M.map φ.toFun := by
      rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hs, ← hR]
    exact hprod ▸ star_mul_self_nonneg (s • R)

/-- Definitional unfolding of `CompletelyPositiveMap.smulNonneg`. -/
theorem smulNonneg_def (c : ℝ) (hc : 0 ≤ c) (φ : A →CP B) :
    (smulNonneg c hc φ).toLinearMap = (c : ℂ) • φ.toLinearMap := rfl

/-- Underlying linear map of `smulNonneg c hc φ`. -/
@[simp] theorem toLinearMap_smulNonneg (c : ℝ) (hc : 0 ≤ c) (φ : A →CP B) :
    (smulNonneg c hc φ).toLinearMap = (c : ℂ) • φ.toLinearMap := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.smulNonneg`. -/
@[simp, grind =] theorem smulNonneg_apply (c : ℝ) (hc : 0 ≤ c) (φ : A →CP B) (a : A) :
    smulNonneg c hc φ a = (c : ℂ) • φ a := rfl

/-- Finite sum `∑ i ∈ s, f i` of completely positive maps `A →CP B`. -/
def sumCP {ι : Type*} (s : Finset ι) (f : ι → A →CP B) : A →CP B where
  toLinearMap := ∑ i ∈ s, (f i).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hge : 0 ≤ ∑ i ∈ s, M.map (f i).toFun :=
      Finset.sum_nonneg fun i _ ↦ (f i).map_cstarMatrix_nonneg' k M hM
    refine Eq.mpr (congrArg (0 ≤ ·) ?_) hge
    ext p q
    simp only [CStarMatrix.map_apply, CStarMatrix.sum_apply]
    exact LinearMap.sum_apply s (fun i ↦ (f i).toLinearMap) (M p q)

/-- Definitional unfolding of `CompletelyPositiveMap.sumCP`. -/
theorem sumCP_def {ι : Type*} (s : Finset ι) (f : ι → A →CP B) :
    (sumCP s f).toLinearMap = ∑ i ∈ s, (f i).toLinearMap := rfl

/-- Underlying linear map of `sumCP s f`. -/
@[simp] theorem toLinearMap_sumCP {ι : Type*} (s : Finset ι) (f : ι → A →CP B) :
    (sumCP s f).toLinearMap = ∑ i ∈ s, (f i).toLinearMap := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.sumCP`. -/
@[simp, grind =] theorem sumCP_apply {ι : Type*} (s : Finset ι) (f : ι → A →CP B) (a : A) :
    sumCP s f a = ∑ i ∈ s, f i a := by
  change (∑ i ∈ s, (f i).toLinearMap) a = _
  rw [LinearMap.sum_apply]
  rfl

end Arithmetic

section SchrodingerKrausAndDual

/-- Every completely positive map `CStarMatrix n n ℂ →CP CStarMatrix m m ℂ` admits a
Schrödinger-picture Kraus representation `φ X = ∑ s, K s * X * (K s).conjTranspose`. -/
theorem exists_schrodingerKraus {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    ∃ K : (n × m) → CStarMatrix m n ℂ,
      ∀ X, φ X = ∑ s, K s * X * (K s).conjTranspose := by
  obtain ⟨L, hL⟩ := φ.exists_kraus
  refine ⟨fun s ↦ (L s).conjTranspose, fun X ↦ ?_⟩
  rw [hL X]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [CStarMatrix.conjTranspose_conjTranspose]

/-- The Hilbert–Schmidt Heisenberg dual `Φ.dual : CStarMatrix k k ℂ →CP CStarMatrix n n ℂ` of a
completely positive map `Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ`, uniquely characterized by
`trace (ρ * Φ.dual X) = trace (Φ ρ * X)`. -/
def dual {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    CStarMatrix k k ℂ →CP CStarMatrix n n ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    CStarMatrix.trace (Φ (@CStarMatrix.stdBasis n (Classical.decEq n) j i) * X))
  map_add' X Y := by
    ext i j
    simp [CStarMatrix.mul_add]
  map_smul' c X := by
    ext i j
    simp [CStarMatrix.mul_smul]
  map_cstarMatrix_nonneg' l M hM := by
    classical
    obtain ⟨K, hK⟩ := exists_schrodingerKraus Φ
    let f : CStarMatrix k k ℂ → CStarMatrix n n ℂ := fun X ↦
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        CStarMatrix.trace (Φ (@CStarMatrix.stdBasis n (Classical.decEq n) j i) * X))
    have heq (X : CStarMatrix k k ℂ) : f X = CStarMatrix.krausMap K X := by
      ext i j
      simp only [f, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.krausMap_apply,
        CStarMatrix.sum_apply]
      rw [hK (@CStarMatrix.stdBasis n (Classical.decEq n) j i)]
      simp only [Finset.sum_mul, CStarMatrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcyc :
          CStarMatrix.trace (K s * @CStarMatrix.stdBasis n (Classical.decEq n) j i *
              (K s).conjTranspose * X) =
            CStarMatrix.trace (@CStarMatrix.stdBasis n (Classical.decEq n) j i *
              ((K s).conjTranspose * X * K s)) := by
        have hassoc1 :
            K s * @CStarMatrix.stdBasis n (Classical.decEq n) j i * (K s).conjTranspose * X =
              K s * @CStarMatrix.stdBasis n (Classical.decEq n) j i *
                ((K s).conjTranspose * X) :=
          CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _)
        rw [hassoc1, CStarMatrix.trace_mul_cycle, CStarMatrix.trace_mul_comm]
      rw [hcyc]
      exact CStarMatrix.trace_stdBasis_mul j i ((K s).conjTranspose * X * K s)
    have hmap : M.map f = M.map (CStarMatrix.krausMap K) := by
      ext p q i j
      exact congrArg (fun Z : CStarMatrix n n ℂ ↦ Z i j) (heq (M p q))
    change 0 ≤ M.map f
    rw [hmap]
    exact (CStarMatrix.krausMap K).map_cstarMatrix_nonneg' l M hM

/-- Entrywise evaluation of the Heisenberg dual `Φ.dual X` at `(i, j)`. -/
@[simp, grind =] theorem dual_apply {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) (X : CStarMatrix k k ℂ) (i j : n) :
    Φ.dual X i j = CStarMatrix.trace (Φ (CStarMatrix.stdBasis j i) * X) :=
  congrArg (fun d ↦ CStarMatrix.trace (Φ (@CStarMatrix.stdBasis n d j i) * X))
    (Subsingleton.elim (Classical.decEq n) ‹DecidableEq n›)

/-- Definitional entrywise formula for `CompletelyPositiveMap.dual`. -/
theorem dual_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) (X : CStarMatrix k k ℂ) :
    Φ.dual X = CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      CStarMatrix.trace (Φ (CStarMatrix.stdBasis j i) * X)) := by
  ext i j; simp

/-- Hilbert–Schmidt trace duality `trace (ρ * Φ.dual X) = trace (Φ ρ * X)`. -/
@[simp] theorem trace_mul_dual {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) (ρ : CStarMatrix n n ℂ)
    (X : CStarMatrix k k ℂ) :
    CStarMatrix.trace (ρ * Φ.dual X) = CStarMatrix.trace (Φ ρ * X) := by
  classical
  calc CStarMatrix.trace (ρ * Φ.dual X)
      = CStarMatrix.trace ((∑ i, ∑ j, ρ i j • CStarMatrix.stdBasis i j) * Φ.dual X) := by
        rw [← CStarMatrix.matrix_eq_sum_stdBasis ρ]
    _ = ∑ i, ∑ j, ρ i j * CStarMatrix.trace (CStarMatrix.stdBasis i j * Φ.dual X) := by
        simp [Finset.sum_mul]
    _ = ∑ i, ∑ j, ρ i j * CStarMatrix.trace (Φ (CStarMatrix.stdBasis i j) * X) := by
        simp
    _ = CStarMatrix.trace ((∑ i, ∑ j, ρ i j • Φ (CStarMatrix.stdBasis i j)) * X) := by
        simp [Finset.sum_mul]
    _ = CStarMatrix.trace (Φ (∑ i, ∑ j, ρ i j • CStarMatrix.stdBasis i j) * X) := by
        simp [map_sum, map_smul]
    _ = CStarMatrix.trace (Φ ρ * X) := by
        rw [← CStarMatrix.matrix_eq_sum_stdBasis ρ]

/-- Hilbert–Schmidt trace duality with factors reversed:
`trace (Φ.dual X * ρ) = trace (X * Φ ρ)`. -/
@[simp] theorem trace_dual_mul {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) (X : CStarMatrix k k ℂ)
    (ρ : CStarMatrix n n ℂ) :
    CStarMatrix.trace (Φ.dual X * ρ) = CStarMatrix.trace (X * Φ ρ) := by
  rw [CStarMatrix.trace_mul_comm (Φ.dual X) ρ, trace_mul_dual, CStarMatrix.trace_mul_comm]

/-- Double Heisenberg dual is the identity: `Φ.dual.dual = Φ`. -/
@[simp] theorem dual_dual {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) : Φ.dual.dual = Φ := by
  refine DFunLike.ext _ _ fun ρ ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_right]
  intro X
  calc CStarMatrix.trace (Φ.dual.dual ρ * X)
      = CStarMatrix.trace (X * Φ.dual.dual ρ) := CStarMatrix.trace_mul_comm _ _
    _ = CStarMatrix.trace (Φ.dual X * ρ) := by rw [← trace_mul_dual]
    _ = CStarMatrix.trace (ρ * Φ.dual X) := CStarMatrix.trace_mul_comm _ _
    _ = CStarMatrix.trace (Φ ρ * X) := trace_mul_dual Φ ρ X

/-- Two completely positive maps have equal Heisenberg duals iff they are equal. -/
theorem dual_eq_iff {n k : Type*} [Fintype n] [Fintype k]
    (Φ Ψ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) : Φ.dual = Ψ.dual ↔ Φ = Ψ :=
  ⟨fun h ↦ by simpa [dual_dual] using congrArg dual h, fun h ↦ h ▸ rfl⟩

/-- The Heisenberg dual reverses composition: `(PaperLib.Analysis.OperatorAlgebraClassification.comp
Ψ Φ).dual = PaperLib.Analysis.OperatorAlgebraClassification.comp Φ.dual Ψ.dual`. -/
theorem dual_comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    (Ψ : CStarMatrix k k ℂ →CP CStarMatrix m m ℂ)
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    (_root_.CompletelyPositiveMap.dual
      (PaperLib.Analysis.OperatorAlgebraClassification.comp Ψ Φ)) =
        PaperLib.Analysis.OperatorAlgebraClassification.comp Φ.dual Ψ.dual := by
  refine DFunLike.ext _ _ fun X ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro ρ
  simp [trace_mul_dual]

/-- The Heisenberg dual of the identity CP map is the identity CP map. -/
@[simp] theorem dual_id (n : Type*) [Fintype n] :
    (PaperLib.Analysis.OperatorAlgebraClassification.id (CStarMatrix n n ℂ)).dual =
      PaperLib.Analysis.OperatorAlgebraClassification.id (CStarMatrix n n ℂ) := by
  refine DFunLike.ext _ _ fun X ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro ρ
  simp

/-- The Heisenberg dual is additive with respect to `addCP`. -/
theorem dual_addCP {n k : Type*} [Fintype n] [Fintype k]
    (Φ Ψ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    (addCP Φ Ψ).dual = addCP Φ.dual Ψ.dual := by
  refine DFunLike.ext _ _ fun X ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro ρ
  simp [CStarMatrix.mul_add, CStarMatrix.add_mul]

/-- The Heisenberg dual commutes with nonnegative real scalar multiplication `smulNonneg`. -/
theorem dual_smulNonneg {n k : Type*} [Fintype n] [Fintype k] (c : ℝ) (hc : 0 ≤ c)
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    (smulNonneg c hc Φ).dual = smulNonneg c hc Φ.dual := by
  refine DFunLike.ext _ _ fun X ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro ρ
  rw [trace_mul_dual, smulNonneg_apply, smulNonneg_apply, CStarMatrix.smul_mul,
    CStarMatrix.mul_smul, CStarMatrix.trace_smul, CStarMatrix.trace_smul, trace_mul_dual]

/-- The Heisenberg dual commutes with finite sums `sumCP`. -/
theorem dual_sumCP {ι n k : Type*} [Fintype n] [Fintype k] (s : Finset ι)
    (f : ι → CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    (sumCP s f).dual = sumCP s fun i ↦ (f i).dual := by
  refine DFunLike.ext _ _ fun X ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro ρ
  simp [Finset.mul_sum, Finset.sum_mul]

end SchrodingerKrausAndDual

end CompletelyPositiveMap

/-! ### Trace-preserving maps and quantum channels -/

namespace QuantumInformation

section TracePreserving

/-- A complex linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is *trace-preserving*
if `trace (Φ X) = trace X` for all `X`. -/
def IsTracePreserving {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : Prop :=
  ∀ X, CStarMatrix.trace (Φ X) = CStarMatrix.trace X

/-- Definitional unfolding of `QuantumInformation.IsTracePreserving`. -/
theorem isTracePreserving_def {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsTracePreserving Φ = ∀ X, CStarMatrix.trace (Φ X) = CStarMatrix.trace X := rfl

/-- Characterization of `QuantumInformation.IsTracePreserving`. -/
@[simp, grind =] theorem isTracePreserving_iff {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsTracePreserving Φ ↔ ∀ X, CStarMatrix.trace (Φ X) = CStarMatrix.trace X := Iff.rfl

/-- The identity linear map on `CStarMatrix n n ℂ` is trace-preserving. -/
theorem isTracePreserving_id (n : Type*) [Fintype n] :
    IsTracePreserving (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :=
  fun _ ↦ rfl

/-- Composition of trace-preserving linear maps is trace-preserving. -/
theorem IsTracePreserving.comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    {Ψ : CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (hΨ : IsTracePreserving Ψ) (hΦ : IsTracePreserving Φ) :
    IsTracePreserving (Ψ.comp Φ) :=
  fun X ↦ (hΨ (Φ X)).trans (hΦ X)

/-- A linear map on `CStarMatrix n n ℂ` is trace-preserving iff it sends every density matrix to a
matrix of trace `1`. -/
theorem isTracePreserving_iff_forall_isDensityMatrix {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsTracePreserving Φ ↔ ∀ ρ, CStarMatrix.IsDensityMatrix ρ → CStarMatrix.trace (Φ ρ) = 1 := by
  refine ⟨fun h ρ hρ ↦ (h ρ).trans hρ.trace_eq_one, fun h ↦ ?_⟩
  let f : CStarMatrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ CStarMatrix.trace (Φ X)
      map_add' := fun X Y ↦ by simp
      map_smul' := fun c X ↦ by simp }
  let g : CStarMatrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := CStarMatrix.trace
      map_add' := fun X Y ↦ by simp
      map_smul' := fun c X ↦ by simp }
  have hfg : f = g := CStarMatrix.linearMap_eq_of_forall_isDensityMatrix_apply_eq fun ρ hρ ↦
    (h ρ hρ).trans hρ.trace_eq_one.symm
  exact fun X ↦ DFunLike.congr_fun hfg X

/-- A completely positive map `Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ` is trace-preserving iff
its Heisenberg dual `Φ.dual` is unital (`Φ.dual 1 = 1`). -/
theorem isTracePreserving_iff_dual_one {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    IsTracePreserving Φ.toLinearMap ↔ Φ.dual 1 = 1 := by
  rw [isTracePreserving_iff, CStarMatrix.ext_iff_trace_mul_left]
  refine ⟨fun h ρ ↦ ?_, fun h ρ ↦ ?_⟩
  · have hρ := h ρ
    change CStarMatrix.trace (Φ ρ) = CStarMatrix.trace ρ at hρ
    simpa [CompletelyPositiveMap.trace_mul_dual] using hρ
  · have hρ := h ρ
    change CStarMatrix.trace (Φ ρ) = CStarMatrix.trace ρ
    simpa [CompletelyPositiveMap.trace_mul_dual] using hρ

/-- A Schrödinger-picture Kraus map `schrodingerKrausMap K` is trace-preserving iff its Kraus
operators satisfy `∑ s, (K s).conjTranspose * K s = 1`. -/
theorem isTracePreserving_schrodingerKrausMap_iff {ι n m : Type*} [Fintype ι] [Fintype n]
    [Fintype m] [DecidableEq n] (K : ι → CStarMatrix m n ℂ) :
    IsTracePreserving (CStarMatrix.schrodingerKrausMap K).toLinearMap ↔
      ∑ s, (K s).conjTranspose * K s = 1 := by
  have htr (X : CStarMatrix n n ℂ) :
      CStarMatrix.trace ((CStarMatrix.schrodingerKrausMap K).toLinearMap X) =
        CStarMatrix.trace ((∑ s, (K s).conjTranspose * K s) * X) := by
    change CStarMatrix.trace (CStarMatrix.schrodingerKrausMap K X) = _
    simp only [CStarMatrix.schrodingerKrausMap_apply, CStarMatrix.trace_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hassoc :
        (K s).conjTranspose * K s * X = (K s).conjTranspose * (K s * X) :=
      CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _)
    rw [hassoc, CStarMatrix.trace_mul_comm]
  rw [isTracePreserving_iff, CStarMatrix.ext_iff_trace_mul_right]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · rw [one_mul]
    exact (htr X).symm.trans (h X)
  · have hX := h X
    rw [one_mul] at hX
    exact (htr X).trans hX

end TracePreserving

section QuantumChannel

/-- A finite-dimensional *quantum channel* from `n`-level to `k`-level systems is a completely
positive trace-preserving (CPTP) map `CStarMatrix n n ℂ →CP CStarMatrix k k ℂ`. -/
def QuantumChannel (n k : Type*) [Fintype n] [Fintype k] : Type _ :=
  { Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ // IsTracePreserving Φ.toLinearMap }

section Id

/-- The identity quantum channel on `CStarMatrix n n ℂ`. -/
def QuantumChannel.id (n : Type*) [Fintype n] : QuantumChannel n n :=
  ⟨PaperLib.Analysis.OperatorAlgebraClassification.id (CStarMatrix n n ℂ), isTracePreserving_id n⟩

end Id

section API

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Coerce a `QuantumChannel n k` to its underlying `CompletelyPositiveMap`. -/
@[coe] def QuantumChannel.toCP (Φ : QuantumChannel n k) :
    CStarMatrix n n ℂ →CP CStarMatrix k k ℂ := Φ.val

/-- Construct a `QuantumChannel n k` from a completely positive map and a trace-preservation
proof. -/
def QuantumChannel.mk (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ)
    (hΦ : IsTracePreserving Φ.toLinearMap) : QuantumChannel n k := ⟨Φ, hΦ⟩

/-- Definitional unfolding of `QuantumChannel.toCP`. -/
theorem QuantumChannel.toCP_def (Φ : QuantumChannel n k) : Φ.toCP = Φ.val := rfl

instance : FunLike (QuantumChannel n k) (CStarMatrix n n ℂ) (CStarMatrix k k ℂ) where
  coe Φ := Φ.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : LinearMapClass (QuantumChannel n k) ℂ (CStarMatrix n n ℂ) (CStarMatrix k k ℂ) where
  map_add Φ := map_add Φ.val
  map_smulₛₗ Φ := map_smulₛₗ Φ.val

instance : CompletelyPositiveMapClass (QuantumChannel n k)
    (CStarMatrix n n ℂ) (CStarMatrix k k ℂ) where
  map_cstarMatrix_nonneg' Φ := Φ.val.map_cstarMatrix_nonneg'

/-- Evaluating `Φ.toCP` agrees with applying `Φ`. -/
@[simp, grind =] theorem QuantumChannel.toCP_apply (Φ : QuantumChannel n k)
    (X : CStarMatrix n n ℂ) : Φ.toCP X = Φ X := rfl

/-- Evaluating `QuantumChannel.mk Φ hΦ` agrees with applying `Φ`. -/
@[simp, grind =] theorem QuantumChannel.mk_apply (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ)
    (hΦ : IsTracePreserving Φ.toLinearMap) (X : CStarMatrix n n ℂ) :
    QuantumChannel.mk Φ hΦ X = Φ X := rfl

/-- The underlying completely positive map of `QuantumChannel.mk Φ hΦ` is `Φ`. -/
@[simp, grind =] theorem QuantumChannel.toCP_mk (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ)
    (hΦ : IsTracePreserving Φ.toLinearMap) : (QuantumChannel.mk Φ hΦ).toCP = Φ := rfl

/-- Eta rule for `QuantumChannel`: reconstructing from `toCP` and `isTracePreserving` yields `Φ`. -/
theorem QuantumChannel.eta (Φ : QuantumChannel n k) :
    QuantumChannel.mk Φ.toCP Φ.property = Φ := rfl

/-- The coercion `QuantumChannel.toCP` is injective. -/
theorem QuantumChannel.toCP_injective :
    Function.Injective (QuantumChannel.toCP (n := n) (k := k)) :=
  Subtype.val_injective

/-- Extensionality for `QuantumChannel`: channels agreeing on all inputs are equal. -/
@[ext] theorem QuantumChannel.ext {Φ Ψ : QuantumChannel n k} (h : ∀ X, Φ X = Ψ X) :
    Φ = Ψ := DFunLike.ext Φ Ψ h

/-- Every quantum channel is trace-preserving. -/
theorem QuantumChannel.isTracePreserving (Φ : QuantumChannel n k) :
    IsTracePreserving Φ.toCP.toLinearMap := Φ.property

/-- Every quantum channel preserves matrix trace. -/
@[simp] theorem QuantumChannel.trace_map (Φ : QuantumChannel n k) (X : CStarMatrix n n ℂ) :
    CStarMatrix.trace (Φ X) = CStarMatrix.trace X := Φ.property X

/-- Every quantum channel maps positive matrices to positive matrices. -/
theorem QuantumChannel.map_nonneg (Φ : QuantumChannel n k) {X : CStarMatrix n n ℂ}
    (hX : 0 ≤ X) : 0 ≤ Φ X := _root_.map_nonneg Φ hX

/-- Every quantum channel maps density matrices to density matrices. -/
theorem QuantumChannel.map_isDensityMatrix (Φ : QuantumChannel n k)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (Φ ρ) :=
  (CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨Φ.map_nonneg hρ.nonneg, (Φ.trace_map ρ).trans hρ.trace_eq_one⟩

/-- The Heisenberg dual of any quantum channel is unital. -/
@[simp] theorem QuantumChannel.dual_one [DecidableEq n] [DecidableEq k]
    (Φ : QuantumChannel n k) : Φ.toCP.dual 1 = 1 :=
  (isTracePreserving_iff_dual_one Φ.toCP).mp Φ.property

/-- Composition of quantum channels. -/
def QuantumChannel.comp {m : Type*} [Fintype m] (Ψ : QuantumChannel k m)
    (Φ : QuantumChannel n k) : QuantumChannel n m :=
  ⟨PaperLib.Analysis.OperatorAlgebraClassification.comp Ψ.toCP Φ.toCP, Ψ.property.comp Φ.property⟩

/-- Underlying completely positive map of `QuantumChannel.comp`. -/
@[simp] theorem QuantumChannel.toCP_comp {m : Type*} [Fintype m] (Ψ : QuantumChannel k m)
    (Φ : QuantumChannel n k) : (Ψ.comp Φ).toCP
      = PaperLib.Analysis.OperatorAlgebraClassification.comp Ψ.toCP Φ.toCP := rfl

/-- Pointwise evaluation of `QuantumChannel.comp`. -/
@[simp, grind =] theorem QuantumChannel.comp_apply {m : Type*} [Fintype m]
    (Ψ : QuantumChannel k m) (Φ : QuantumChannel n k) (X : CStarMatrix n n ℂ) :
    (Ψ.comp Φ) X = Ψ (Φ X) := rfl

/-- Quantum channel constructed from a normalized family of Schrödinger-picture Kraus operators
satisfying `∑ s, (K s).conjTranspose * K s = 1`. -/
def QuantumChannel.ofSchrodingerKraus {ι : Type*} [Fintype ι] [DecidableEq n]
    (K : ι → CStarMatrix k n ℂ) (hK : ∑ s, (K s).conjTranspose * K s = 1) :
    QuantumChannel n k :=
  ⟨CStarMatrix.schrodingerKrausMap K,
    (isTracePreserving_schrodingerKrausMap_iff K).mpr hK⟩

/-- Pointwise evaluation of `QuantumChannel.ofSchrodingerKraus`. -/
@[simp, grind =] theorem QuantumChannel.ofSchrodingerKraus_apply {ι : Type*} [Fintype ι]
    [DecidableEq n] (K : ι → CStarMatrix k n ℂ)
    (hK : ∑ s, (K s).conjTranspose * K s = 1) (X : CStarMatrix n n ℂ) :
    QuantumChannel.ofSchrodingerKraus K hK X = ∑ s, K s * X * (K s).conjTranspose := rfl

/-- State-replacement (constant-output) quantum channel `X ↦ trace X • σ` for a density matrix
`σ : CStarMatrix k k ℂ`. -/
def QuantumChannel.replace (σ : CStarMatrix k k ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) :
    QuantumChannel n k :=
  ⟨{ toFun := fun X ↦ CStarMatrix.trace X • σ
     map_add' := fun X Y ↦ by simp [add_smul]
     map_smul' := fun c X ↦ by simp [smul_smul]
     map_cstarMatrix_nonneg' := fun l M hM ↦ by
       classical
       obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
       let K : (n × k) → CStarMatrix k n ℂ := fun s ↦
         CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if j = s.1 then (star R) i s.2 else 0)
       have hkraus (X : CStarMatrix n n ℂ) :
           CStarMatrix.trace X • σ = CStarMatrix.schrodingerKrausMap K X := by
         ext i j
         simp only [CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.schrodingerKrausMap_apply,
           CStarMatrix.sum_apply, Fintype.sum_prod_type]
         have hterm (a : n) (b : k) :
             (K (a, b) * X * (K (a, b)).conjTranspose) i j =
               X a a * ((star R) i b * R b j) := by
           have hL (m : n) : (K (a, b) * X) i m = (star R) i b * X a m := by
             rw [CStarMatrix.mul_apply, Finset.sum_eq_single a]
             · simp [K]
             · intro r _ hr; simp [K, hr]
             · intro ha; exact absurd (Finset.mem_univ a) ha
           rw [CStarMatrix.mul_apply]
           simp_rw [hL, CStarMatrix.conjTranspose_apply]
           rw [Finset.sum_eq_single a]
           · simp [K, CStarMatrix.star_apply]
             ring
           · intro m _ hm; simp [K, hm]
           · intro ha; exact absurd (Finset.mem_univ a) ha
         simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
         rw [show (∑ x : k, (star R) i x * R x j) = (star R * R) i j from rfl, ← hR]
         rfl
       have hmap : M.map (fun X ↦ CStarMatrix.trace X • σ) =
           M.map (CStarMatrix.schrodingerKrausMap K) := by
         ext p q i j
         exact congrArg (fun Z : CStarMatrix k k ℂ ↦ Z i j) (hkraus (M p q))
       change 0 ≤ M.map (fun X ↦ CStarMatrix.trace X • σ)
       rw [hmap]
       exact (CStarMatrix.schrodingerKrausMap K).map_cstarMatrix_nonneg' l M hM },
   fun X ↦ by
     change CStarMatrix.trace (CStarMatrix.trace X • σ) = CStarMatrix.trace X
     simp [CStarMatrix.trace_smul, smul_eq_mul, hσ.trace_eq_one]⟩

/-- Pointwise evaluation of the state-replacement channel `QuantumChannel.replace`. -/
@[simp, grind =] theorem QuantumChannel.replace_apply (σ : CStarMatrix k k ℂ)
    (hσ : CStarMatrix.IsDensityMatrix σ) (X : CStarMatrix n n ℂ) :
    QuantumChannel.replace (n := n) σ hσ X = CStarMatrix.trace X • σ := rfl

end API

section IdAPI

/-- Underlying completely positive map of `QuantumChannel.id`. -/
@[simp] theorem QuantumChannel.toCP_id (n : Type*) [Fintype n] :
    (QuantumChannel.id n).toCP = PaperLib.Analysis.OperatorAlgebraClassification.id
      (CStarMatrix n n ℂ) := rfl

/-- Evaluation of the identity quantum channel `QuantumChannel.id`. -/
@[simp, grind =] theorem QuantumChannel.id_apply (n : Type*) [Fintype n]
    (X : CStarMatrix n n ℂ) : QuantumChannel.id n X = X := rfl

end IdAPI

end QuantumChannel

/-! ### Explicit `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: existence of two distinct qubit quantum channels (the identity
channel and a pure state-replacement channel) with unital Heisenberg duals. -/
theorem exists_quantumChannel_fin_two :
    ∃ Φ₁ Φ₂ : QuantumChannel (Fin 2) (Fin 2),
      Φ₁ ≠ Φ₂ ∧ Φ₁.toCP.dual 1 = 1 ∧ Φ₂.toCP.dual 1 = 1 := by
  let Φ₁ : QuantumChannel (Fin 2) (Fin 2) := QuantumChannel.id (Fin 2)
  let σ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
  let Φ₂ : QuantumChannel (Fin 2) (Fin 2) :=
    QuantumChannel.replace σ (CStarMatrix.isDensityMatrix_pure_stdBasis 0)
  refine ⟨Φ₁, Φ₂, fun h ↦ ?_, Φ₁.dual_one, Φ₂.dual_one⟩
  have hval := congrArg (fun Φ : QuantumChannel (Fin 2) (Fin 2) ↦
    Φ (CStarMatrix.stdBasis 1 1) 1 1) h
  simp [Φ₁, Φ₂, σ] at hval

/-- Sharpness counterexample on `Fin 2`: the zero completely positive map is not trace-preserving
(and hence does not define a quantum channel). -/
theorem not_isTracePreserving_zero_fin_two :
    ¬ IsTracePreserving (0 : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  fun h ↦ by
    have h0 := h (CStarMatrix.stdBasis 0 0)
    simp at h0

/-- Sharpness witness on `Fin 2`: there exists a completely positive map that fails to be
trace-preserving. -/
theorem exists_completelyPositiveMap_not_isTracePreserving_fin_two :
    ∃ Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ,
      ¬ IsTracePreserving Φ.toLinearMap :=
  ⟨0, not_isTracePreserving_zero_fin_two⟩

/-- Sharpness witness on `Fin 2`: matrix transposition is trace-preserving yet fails complete
positivity. -/
theorem exists_isTracePreserving_not_completelyPositive_fin_two :
    ∃ Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsTracePreserving Φ ∧
        ¬ ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ,
          φ.toLinearMap = Φ :=
  ⟨CStarMatrix.transposeLinearMap (Fin 2), fun _ ↦ rfl,
    CStarMatrix.not_exists_completelyPositiveMap_transposeLinearMap⟩

end Witnesses

end QuantumInformation
