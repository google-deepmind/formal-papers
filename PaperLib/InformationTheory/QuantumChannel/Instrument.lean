module

public import PaperLib.InformationTheory.QuantumChannel.Channel

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Quantum Observables (POVMs), Quantum Instruments, and Measurement Compatibility

Finite-dimensional positive operator-valued measures (POVMs), quantum instruments, and their
joint-measurement compatibility theory on matrix C⋆-algebras `CStarMatrix n n ℂ`:

1. **Quantum observables (POVMs)**: `QuantumInformation.QuantumObservable` as a `Subtype` of
   positive-semidefinite effect families summing to `1`, with `FunLike` API, Born-rule outcome
   probabilities (`QuantumObservable.prob`), classical coin-flip observables
   (`QuantumObservable.trivial`), computational-basis projective measurements
   (`QuantumObservable.stdBasisProj`), and qubit `pauliZ` and `pauliX` observables.
2. **Observable–observable compatibility**: joint-POVM marginal realizability
   (`QuantumInformation.AreCompatibleObservables`), symmetry, compatibility with trivial
   observables, and the sharp `Fin 2` incompatibility witness
   `not_areCompatibleObservables_pauliZ_pauliX`.
3. **Quantum instruments**: `QuantumInformation.QuantumInstrument` as a `Subtype` of CP-map
   families summing to a trace-preserving channel, `totalChannel`, Heisenberg-dual
   `associatedObservable`, measurement implementation (`QuantumInstrument.Implements`) with Kraus
   and dual characterizations, and canonical constructors (`ofChannel`, `compChannel`,
   `measureAndPrepare`, `trivialOfChannel`).
4. **Observable–channel compatibility**: `QuantumInformation.AreObservableChannelCompatible`
   characterizing when a channel arises as the total channel of an instrument implementing a given
   observable, with compatibility for trivial observables and replacement channels, `Fin 2`
   non-trivial witnesses, and the no-measurement-without-disturbance witness
   `not_areObservableChannelCompatible_pauliZ_id`.

## Main declarations

- `QuantumInformation.QuantumObservable`, `QuantumInformation.QuantumObservable.prob`,
  `QuantumInformation.QuantumObservable.trivial`,
  `QuantumInformation.QuantumObservable.stdBasisProj`,
  `QuantumInformation.QuantumObservable.pauliZ`, `QuantumInformation.QuantumObservable.pauliX`.
- `QuantumInformation.AreCompatibleObservables`,
  `QuantumInformation.AreCompatibleObservables.symm`,
  `QuantumInformation.trivial_areCompatibleObservables`,
  `QuantumInformation.not_areCompatibleObservables_pauliZ_pauliX`.
- `QuantumInformation.QuantumInstrument`,
  `QuantumInformation.QuantumInstrument.totalChannel`,
  `QuantumInformation.QuantumInstrument.associatedObservable`,
  `QuantumInformation.QuantumInstrument.Implements`,
  `QuantumInformation.QuantumInstrument.implements_iff_associatedObservable`,
  `QuantumInformation.QuantumInstrument.implements_schrodingerKraus_iff`,
  `QuantumInformation.QuantumInstrument.ofChannel`,
  `QuantumInformation.QuantumInstrument.compChannel`,
  `QuantumInformation.QuantumInstrument.measureAndPrepare`,
  `QuantumInformation.QuantumInstrument.trivialOfChannel`.
- `QuantumInformation.AreObservableChannelCompatible`,
  `QuantumInformation.trivial_areObservableChannelCompatible`,
  `QuantumInformation.areObservableChannelCompatible_replace`,
  `QuantumInformation.exists_compatibleObservableChannel_fin_two`,
  `QuantumInformation.not_areObservableChannelCompatible_pauliZ_id`.

## References

* Arindam Mitra, Máté Farkas, *On the compatibility of quantum instruments*, arXiv:2110.00932
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace QuantumInformation

section Helpers

private lemma smul_ofReal_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {c : ℝ} (hc : 0 ≤ c) {X : A} (hX : 0 ≤ X) :
    0 ≤ (c : ℂ) • X := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
  have hstar : star s = s := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs : s * s = (c : ℂ) := by
    dsimp only [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have hprod : star (s • R) * (s • R) = (c : ℂ) • X := by
    rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hs, ← hR]
  exact hprod ▸ star_mul_self_nonneg (s • R)

private lemma nonneg_add_eq_zero_left {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 := by
  have h : a ≤ a + b := le_add_of_nonneg_right hb
  rw [hab] at h
  exact le_antisymm h ha

private lemma cstarMatrix_diag_nonneg {n : Type*} [Fintype n] {M : CStarMatrix n n ℂ}
    (hM : 0 ≤ M) (i : n) : 0 ≤ M i i :=
  (CStarMatrix.nonneg_iff_posSemidef.mp hM).diag_nonneg

private lemma cstarMatrix_eq_zero_of_diag_eq_zero_left {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) {i j : n} (hi : M i i = 0) : M i j = 0 :=
  (CStarMatrix.nonneg_iff_posSemidef.mp hM).eq_zero_of_apply_self_eq_zero_left hi

private lemma cstarMatrix_eq_zero_of_diag_eq_zero_right {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) {i j : n} (hj : M j j = 0) : M i j = 0 :=
  (CStarMatrix.nonneg_iff_posSemidef.mp hM).eq_zero_of_apply_self_eq_zero_right hj

end Helpers

/-! ### Quantum observables (POVMs) -/

section QuantumObservable

/-- A finite-outcome *quantum observable* (POVM) on `n`-level systems with outcome type `Ω` is a
family of positive semidefinite matrices `A : Ω → CStarMatrix n n ℂ` summing to `1`. -/
def QuantumObservable (n Ω : Type*) [Fintype n] [Fintype Ω] [DecidableEq n] : Type _ :=
  { A : Ω → CStarMatrix n n ℂ // (∀ x, 0 ≤ A x) ∧ ∑ x, A x = 1 }

section API

variable {n Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]

instance : FunLike (QuantumObservable n Ω) Ω (CStarMatrix n n ℂ) where
  coe A := A.val
  coe_injective _ _ h := Subtype.ext h

/-- Construct a `QuantumObservable n Ω` from an effect family, pointwise positivity, and unit
sum. -/
def QuantumObservable.mk (A : Ω → CStarMatrix n n ℂ) (hnonneg : ∀ x, 0 ≤ A x)
    (hsum : ∑ x, A x = 1) : QuantumObservable n Ω :=
  ⟨A, hnonneg, hsum⟩

/-- Evaluating `QuantumObservable.mk A hnonneg hsum` at outcome `x` gives `A x`. -/
@[simp, grind =] theorem QuantumObservable.mk_apply (A : Ω → CStarMatrix n n ℂ)
    (hnonneg : ∀ x, 0 ≤ A x) (hsum : ∑ x, A x = 1) (x : Ω) :
    QuantumObservable.mk A hnonneg hsum x = A x := rfl

/-- Eta rule for `QuantumObservable`. -/
theorem QuantumObservable.eta (A : QuantumObservable n Ω) :
    QuantumObservable.mk A A.property.1 A.property.2 = A := rfl

/-- Extensionality for `QuantumObservable`: observables with equal effects at every outcome are
equal. -/
@[ext] theorem QuantumObservable.ext {A B : QuantumObservable n Ω} (h : ∀ x, A x = B x) :
    A = B := DFunLike.ext A B h

/-- Every effect `A x` of a quantum observable is positive in `CStarMatrix n n ℂ`. -/
theorem QuantumObservable.nonneg (A : QuantumObservable n Ω) (x : Ω) : 0 ≤ A x := A.property.1 x

/-- The effects of a quantum observable sum to `1`. -/
@[simp] theorem QuantumObservable.sum_eq_one (A : QuantumObservable n Ω) : ∑ x, A x = 1 :=
  A.property.2

/-- Born-rule probability `trace (ρ * A x)` of observing outcome `x` when measuring observable `A`
on state `ρ`. -/
def QuantumObservable.prob (A : QuantumObservable n Ω) (ρ : CStarMatrix n n ℂ) (x : Ω) : ℂ :=
  CStarMatrix.trace (ρ * A x)

/-- Definitional unfolding of `QuantumObservable.prob`. -/
theorem QuantumObservable.prob_def (A : QuantumObservable n Ω) :
    A.prob = fun ρ x ↦ CStarMatrix.trace (ρ * A x) := rfl

/-- Pointwise evaluation of `QuantumObservable.prob`. -/
@[simp, grind =] theorem QuantumObservable.prob_apply (A : QuantumObservable n Ω)
    (ρ : CStarMatrix n n ℂ) (x : Ω) :
    A.prob ρ x = CStarMatrix.trace (ρ * A x) := rfl

/-- On any density matrix `ρ`, Born-rule probabilities `A.prob ρ x` are nonnegative. -/
theorem QuantumObservable.prob_nonneg (A : QuantumObservable n Ω) {ρ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (x : Ω) : 0 ≤ A.prob ρ x :=
  CStarMatrix.trace_mul_nonneg hρ.nonneg (A.nonneg x)

/-- On any density matrix `ρ`, Born-rule probabilities `A.prob ρ x` sum to `1`. -/
theorem QuantumObservable.sum_prob_eq_one (A : QuantumObservable n Ω)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∑ x, A.prob ρ x = 1 := by
  simp only [QuantumObservable.prob_apply, ← CStarMatrix.trace_sum, ← Finset.mul_sum,
    A.sum_eq_one, mul_one, hρ.trace_eq_one]

end API

section Examples

/-- Trivial (classical coin-flip) observable `x ↦ (p x : ℂ) • 1` determined by a probability
distribution `p : Ω → ℝ`. -/
def QuantumObservable.trivial (n : Type*) {Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) : QuantumObservable n Ω :=
  ⟨fun x ↦ (p x : ℂ) • (1 : CStarMatrix n n ℂ),
    fun x ↦ by
      let s : ℂ := ((Real.sqrt (p x) : ℝ) : ℂ)
      have hstar : star s = s := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hs : s * s = (p x : ℂ) := by
        dsimp only [s]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp x)]
      have hprod : star (s • (1 : CStarMatrix n n ℂ)) * (s • (1 : CStarMatrix n n ℂ)) =
          (p x : ℂ) • (1 : CStarMatrix n n ℂ) := by
        rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hs, star_one, one_mul]
      change 0 ≤ (p x : ℂ) • (1 : CStarMatrix n n ℂ)
      rw [← hprod]
      exact star_mul_self_nonneg (s • (1 : CStarMatrix n n ℂ)),
    by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]⟩

/-- Pointwise evaluation of `QuantumObservable.trivial`. -/
@[simp, grind =] theorem QuantumObservable.trivial_apply (n : Type*) {Ω : Type*} [Fintype n]
    [Fintype Ω] [DecidableEq n] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (x : Ω) :
    QuantumObservable.trivial n p hp hsum x = (p x : ℂ) • (1 : CStarMatrix n n ℂ) := rfl

/-- Projective computational-basis observable `i ↦ stdBasis i i`. -/
def QuantumObservable.stdBasisProj (n : Type*) [Fintype n] [DecidableEq n] :
    QuantumObservable n n :=
  ⟨fun i ↦ CStarMatrix.stdBasis i i,
    fun i ↦ CStarMatrix.stdBasis_diag_nonneg i,
    CStarMatrix.one_eq_sum_stdBasis.symm⟩

/-- Pointwise evaluation of `QuantumObservable.stdBasisProj`. -/
@[simp, grind =] theorem QuantumObservable.stdBasisProj_apply (n : Type*) [Fintype n]
    [DecidableEq n] (i : n) :
    QuantumObservable.stdBasisProj n i = CStarMatrix.stdBasis i i := rfl

/-- Computational-basis qubit Pauli-$Z$ observable on `Fin 2`. -/
def QuantumObservable.pauliZ : QuantumObservable (Fin 2) (Fin 2) :=
  QuantumObservable.stdBasisProj (Fin 2)

/-- Outcome `0` effect of `QuantumObservable.pauliZ` is `stdBasis 0 0`. -/
@[simp] theorem QuantumObservable.pauliZ_zero :
    QuantumObservable.pauliZ 0 = CStarMatrix.stdBasis 0 0 := rfl

/-- Outcome `1` effect of `QuantumObservable.pauliZ` is `stdBasis 1 1`. -/
@[simp] theorem QuantumObservable.pauliZ_one :
    QuantumObservable.pauliZ 1 = CStarMatrix.stdBasis 1 1 := rfl

/-- Hadamard-basis qubit Pauli-$X$ observable on `Fin 2`. -/
def QuantumObservable.pauliX : QuantumObservable (Fin 2) (Fin 2) :=
  ⟨fun x ↦ CStarMatrix.pureState (if x = 0 then
      (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 + Pi.single 1 1)
    else
      (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 - Pi.single 1 1)),
    fun _ ↦ CStarMatrix.pureState_nonneg _,
    by
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num)
        rw [← mul_inv, h2, one_div]
      ext i j
      rw [Fin.sum_univ_two, CStarMatrix.add_apply]
      fin_cases i <;> fin_cases j <;>
        simp [CStarMatrix.pureState_apply, mul_neg, neg_mul, hsq] <;> norm_num⟩

/-- Entrywise formula for outcome `0` of `QuantumObservable.pauliX`. -/
@[simp] theorem QuantumObservable.pauliX_zero_apply (i j : Fin 2) :
    QuantumObservable.pauliX 0 i j = (1 / 2 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, h2, one_div]
  change CStarMatrix.pureState (if (0 : Fin 2) = 0 then
      (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 + Pi.single 1 1)
    else
      (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 - Pi.single 1 1)) i j = (1 / 2 : ℂ)
  fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.pureState_apply, hsq]

/-- Entrywise formula for outcome `1` of `QuantumObservable.pauliX`. -/
@[simp] theorem QuantumObservable.pauliX_one_apply (i j : Fin 2) :
    QuantumObservable.pauliX 1 i j = if i = j then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, h2, one_div]
  change CStarMatrix.pureState (if (1 : Fin 2) = 0 then
      (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 + Pi.single 1 1)
    else
      (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 - Pi.single 1 1)) i j =
    if i = j then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
  fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.pureState_apply, mul_neg, neg_mul, hsq]

end Examples

end QuantumObservable

/-! ### Observable–observable compatibility -/

section ObservableCompatibility

/-- Two observables `A : QuantumObservable n Ω₁` and `B : QuantumObservable n Ω₂` are
*compatible* (jointly measurable) if there exists a joint observable
`G : QuantumObservable n (Ω₁ × Ω₂)` recovering `A` and `B` as marginals. -/
def AreCompatibleObservables {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] (A : QuantumObservable n Ω₁) (B : QuantumObservable n Ω₂) : Prop :=
  ∃ G : QuantumObservable n (Ω₁ × Ω₂),
    (∀ x, ∑ y, G (x, y) = A x) ∧ (∀ y, ∑ x, G (x, y) = B y)

/-- Definitional unfolding of `AreCompatibleObservables`. -/
theorem areCompatibleObservables_def {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] (A : QuantumObservable n Ω₁) (B : QuantumObservable n Ω₂) :
    AreCompatibleObservables A B =
      ∃ G : QuantumObservable n (Ω₁ × Ω₂),
        (∀ x, ∑ y, G (x, y) = A x) ∧ (∀ y, ∑ x, G (x, y) = B y) := rfl

/-- Characterization of `AreCompatibleObservables` via existence of a joint POVM. -/
theorem areCompatibleObservables_iff {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] (A : QuantumObservable n Ω₁) (B : QuantumObservable n Ω₂) :
    AreCompatibleObservables A B ↔
      ∃ G : QuantumObservable n (Ω₁ × Ω₂),
        (∀ x, ∑ y, G (x, y) = A x) ∧ (∀ y, ∑ x, G (x, y) = B y) := Iff.rfl

/-- Compatibility of quantum observables is symmetric. -/
theorem AreCompatibleObservables.symm {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] {A : QuantumObservable n Ω₁} {B : QuantumObservable n Ω₂}
    (h : AreCompatibleObservables A B) : AreCompatibleObservables B A := by
  obtain ⟨G, hG₁, hG₂⟩ := h
  refine ⟨⟨fun p ↦ G (p.2, p.1), fun p ↦ G.nonneg (p.2, p.1), ?_⟩, hG₂, hG₁⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
  exact G.sum_eq_one

/-- Any trivial (coin-flip) observable is compatible with every observable `B`. -/
theorem trivial_areCompatibleObservables {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] (p : Ω₁ → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (B : QuantumObservable n Ω₂) :
    AreCompatibleObservables (QuantumObservable.trivial n p hp hsum) B := by
  let G : QuantumObservable n (Ω₁ × Ω₂) :=
    ⟨fun q ↦ (p q.1 : ℂ) • B q.2,
      fun q ↦ smul_ofReal_nonneg (hp q.1) (B.nonneg q.2),
      by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.smul_sum, B.sum_eq_one]
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]⟩
  refine ⟨G, fun x ↦ ?_, fun y ↦ ?_⟩
  · change ∑ y, (p x : ℂ) • B y = QuantumObservable.trivial n p hp hsum x
    rw [← Finset.smul_sum, B.sum_eq_one, QuantumObservable.trivial_apply]
  · change ∑ x, (p x : ℂ) • B y = B y
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- Sharp incompatibility witness on `Fin 2`: the qubit Pauli-$Z$ and Pauli-$X$ observables are
not jointly measurable. -/
theorem not_areCompatibleObservables_pauliZ_pauliX :
    ¬ AreCompatibleObservables QuantumObservable.pauliZ QuantumObservable.pauliX := by
  rintro ⟨G, hZ, hX⟩
  have hZ0 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (hZ 0)
  rw [Fin.sum_univ_two, CStarMatrix.add_apply, QuantumObservable.pauliZ_zero,
    CStarMatrix.stdBasis_apply] at hZ0
  simp only [Fin.isValue, and_self, zero_ne_one, ↓reduceIte] at hZ0
  have h00_11 : G (0, 0) 1 1 = 0 := nonneg_add_eq_zero_left
    (cstarMatrix_diag_nonneg (G.nonneg (0, 0)) 1)
    (cstarMatrix_diag_nonneg (G.nonneg (0, 1)) 1) hZ0
  have h00_01 : G (0, 0) 0 1 = 0 :=
    cstarMatrix_eq_zero_of_diag_eq_zero_right (G.nonneg (0, 0)) h00_11
  have hZ1 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hZ 1)
  rw [Fin.sum_univ_two, CStarMatrix.add_apply, QuantumObservable.pauliZ_one,
    CStarMatrix.stdBasis_apply] at hZ1
  simp only [Fin.isValue, one_ne_zero, and_self, ↓reduceIte] at hZ1
  have h10_00 : G (1, 0) 0 0 = 0 := nonneg_add_eq_zero_left
    (cstarMatrix_diag_nonneg (G.nonneg (1, 0)) 0)
    (cstarMatrix_diag_nonneg (G.nonneg (1, 1)) 0) hZ1
  have h10_01 : G (1, 0) 0 1 = 0 :=
    cstarMatrix_eq_zero_of_diag_eq_zero_left (G.nonneg (1, 0)) h10_00
  have hX0 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (hX 0)
  rw [Fin.sum_univ_two, CStarMatrix.add_apply, QuantumObservable.pauliX_zero_apply,
    h00_01, h10_01] at hX0
  norm_num at hX0

end ObservableCompatibility

/-! ### Quantum instruments -/

section QuantumInstrument

/-- A finite-outcome *quantum instrument* from `n`-level to `k`-level systems with outcome type `Ω`
is a family of completely positive maps `I : Ω → CStarMatrix n n ℂ →CP CStarMatrix k k ℂ` whose
sum is trace-preserving. -/
def QuantumInstrument (n k Ω : Type*) [Fintype n] [Fintype k] [Fintype Ω] : Type _ :=
  { I : Ω → CStarMatrix n n ℂ →CP CStarMatrix k k ℂ //
      IsTracePreserving (CompletelyPositiveMap.sumCP Finset.univ I).toLinearMap }

section API

variable {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]

instance : FunLike (QuantumInstrument n k Ω) Ω (CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) where
  coe I := I.val
  coe_injective _ _ h := Subtype.ext h

/-- Construct a `QuantumInstrument n k Ω` from a CP-map family and a proof that its sum is
trace-preserving. -/
def QuantumInstrument.mk (I : Ω → CStarMatrix n n ℂ →CP CStarMatrix k k ℂ)
    (hI : IsTracePreserving (CompletelyPositiveMap.sumCP Finset.univ I).toLinearMap) :
    QuantumInstrument n k Ω := ⟨I, hI⟩

/-- Evaluating `QuantumInstrument.mk I hI` at outcome `x` gives `I x`. -/
@[simp, grind =] theorem QuantumInstrument.mk_apply
    (I : Ω → CStarMatrix n n ℂ →CP CStarMatrix k k ℂ)
    (hI : IsTracePreserving (CompletelyPositiveMap.sumCP Finset.univ I).toLinearMap) (x : Ω) :
    QuantumInstrument.mk I hI x = I x := rfl

/-- Eta rule for `QuantumInstrument`. -/
theorem QuantumInstrument.eta (I : QuantumInstrument n k Ω) :
    QuantumInstrument.mk I I.property = I := rfl

/-- Extensionality for `QuantumInstrument`: instruments with equal CP components at every outcome
are equal. -/
@[ext] theorem QuantumInstrument.ext {I J : QuantumInstrument n k Ω} (h : ∀ x, I x = J x) :
    I = J := DFunLike.ext I J h

/-- The sum of the components of a quantum instrument is trace-preserving. -/
theorem QuantumInstrument.isTracePreserving_sum (I : QuantumInstrument n k Ω) :
    IsTracePreserving (CompletelyPositiveMap.sumCP Finset.univ I).toLinearMap := I.property

/-- The total quantum channel `X ↦ ∑ x, I x X` obtained by marginalizing out the classical outcome
of a quantum instrument `I`. -/
def QuantumInstrument.totalChannel (I : QuantumInstrument n k Ω) : QuantumChannel n k :=
  ⟨CompletelyPositiveMap.sumCP Finset.univ I, I.property⟩

/-- Definitional unfolding of `QuantumInstrument.totalChannel`. -/
theorem QuantumInstrument.totalChannel_def (I : QuantumInstrument n k Ω) :
    I.totalChannel = QuantumChannel.mk (CompletelyPositiveMap.sumCP Finset.univ I) I.property := rfl

/-- Pointwise evaluation of `I.totalChannel X` as `∑ x, I x X`. -/
@[simp, grind =] theorem QuantumInstrument.totalChannel_apply (I : QuantumInstrument n k Ω)
    (X : CStarMatrix n n ℂ) :
    I.totalChannel X = ∑ x, I x X :=
  CompletelyPositiveMap.sumCP_apply Finset.univ I X

/-- The Heisenberg duals `(I x).dual 1` of a quantum instrument sum to `1`. -/
@[simp] theorem QuantumInstrument.sum_dual_one [DecidableEq n] [DecidableEq k]
    (I : QuantumInstrument n k Ω) :
    ∑ x, (I x).dual 1 = 1 := by
  have h1 : (I.totalChannel).toCP.dual 1 = 1 := I.totalChannel.dual_one
  have h2 : (I.totalChannel).toCP.dual =
      CompletelyPositiveMap.sumCP Finset.univ (fun x ↦ (I x).dual) := by
    change (CompletelyPositiveMap.sumCP Finset.univ I).dual = _
    exact CompletelyPositiveMap.dual_sumCP Finset.univ I
  rw [h2, CompletelyPositiveMap.sumCP_apply] at h1
  exact h1

/-- The unique quantum observable `x ↦ (I x).dual 1` associated with a quantum instrument `I` via
Heisenberg duality. -/
def QuantumInstrument.associatedObservable [DecidableEq n] [DecidableEq k]
    (I : QuantumInstrument n k Ω) : QuantumObservable n Ω :=
  ⟨fun x ↦ (I x).dual 1,
    fun x ↦ _root_.map_nonneg (I x).dual (zero_le_one : (0 : CStarMatrix k k ℂ) ≤ 1),
    I.sum_dual_one⟩

/-- Definitional unfolding of `QuantumInstrument.associatedObservable`. -/
theorem QuantumInstrument.associatedObservable_def [DecidableEq n] [DecidableEq k]
    (I : QuantumInstrument n k Ω) :
    ⇑I.associatedObservable = fun x ↦ (I x).dual 1 := rfl

/-- Pointwise evaluation of `I.associatedObservable` at outcome `x`. -/
@[simp, grind =] theorem QuantumInstrument.associatedObservable_apply [DecidableEq n]
    [DecidableEq k] (I : QuantumInstrument n k Ω) (x : Ω) :
    I.associatedObservable x = (I x).dual 1 := rfl

/-- A quantum instrument `I` *implements* an observable `A` if for every outcome `x` and density
matrix `ρ`, `trace (I x ρ) = trace (ρ * A x)`. -/
def QuantumInstrument.Implements [DecidableEq n] (I : QuantumInstrument n k Ω)
    (A : QuantumObservable n Ω) : Prop :=
  ∀ (x : Ω) (ρ : CStarMatrix n n ℂ), CStarMatrix.IsDensityMatrix ρ →
    CStarMatrix.trace (I x ρ) = CStarMatrix.trace (ρ * A x)

/-- Definitional unfolding of `QuantumInstrument.Implements`. -/
theorem QuantumInstrument.implements_def [DecidableEq n] (I : QuantumInstrument n k Ω)
    (A : QuantumObservable n Ω) :
    I.Implements A = ∀ (x : Ω) (ρ : CStarMatrix n n ℂ), CStarMatrix.IsDensityMatrix ρ →
      CStarMatrix.trace (I x ρ) = CStarMatrix.trace (ρ * A x) := rfl

/-- Characterization of `QuantumInstrument.Implements`. -/
theorem QuantumInstrument.implements_iff [DecidableEq n] (I : QuantumInstrument n k Ω)
    (A : QuantumObservable n Ω) :
    I.Implements A ↔ ∀ (x : Ω) (ρ : CStarMatrix n n ℂ), CStarMatrix.IsDensityMatrix ρ →
      CStarMatrix.trace (I x ρ) = CStarMatrix.trace (ρ * A x) := Iff.rfl

/-- An instrument `I` implements `A` iff `A` equals `I.associatedObservable`. -/
theorem QuantumInstrument.implements_iff_associatedObservable [DecidableEq n] [DecidableEq k]
    (I : QuantumInstrument n k Ω) (A : QuantumObservable n Ω) :
    I.Implements A ↔ I.associatedObservable = A := by
  have hdual (x : Ω) (ρ : CStarMatrix n n ℂ) :
      CStarMatrix.trace (I x ρ) = CStarMatrix.trace (ρ * I.associatedObservable x) := by
    rw [associatedObservable_apply, CompletelyPositiveMap.trace_mul_dual, mul_one]
  rw [implements_iff, QuantumObservable.ext_iff]
  refine ⟨fun h x ↦ CStarMatrix.eq_of_forall_isDensityMatrix_trace_mul_eq fun ρ hρ ↦ ?_,
    fun h x ρ hρ ↦ ?_⟩
  · exact (hdual x ρ).symm.trans (h x ρ hρ)
  · rw [hdual x ρ, h x]

/-- An instrument `I` implements `A` iff `(I x).dual 1 = A x` for every outcome `x`. -/
theorem QuantumInstrument.implements_iff_forall_dual_one [DecidableEq n] [DecidableEq k]
    (I : QuantumInstrument n k Ω) (A : QuantumObservable n Ω) :
    I.Implements A ↔ ∀ x, (I x).dual 1 = A x :=
  (I.implements_iff_associatedObservable A).trans QuantumObservable.ext_iff

/-- Every quantum instrument implements its own associated observable. -/
theorem QuantumInstrument.implements_associatedObservable [DecidableEq n] [DecidableEq k]
    (I : QuantumInstrument n k Ω) :
    I.Implements I.associatedObservable :=
  (I.implements_iff_associatedObservable I.associatedObservable).mpr rfl

/-- Kraus characterization of `QuantumInstrument.Implements`: if each `I x` has Schrödinger-picture
Kraus operators `K x j`, then `I` implements `A` iff `∑ j, (K x j).conjTranspose * K x j = A x`
for every outcome `x`. -/
theorem QuantumInstrument.implements_schrodingerKraus_iff {ι : Type*} [Fintype ι] [DecidableEq n]
    (I : QuantumInstrument n k Ω) (A : QuantumObservable n Ω) (K : Ω → ι → CStarMatrix k n ℂ)
    (hK : ∀ x X, I x X = ∑ j, K x j * X * (K x j).conjTranspose) :
    I.Implements A ↔ ∀ x, ∑ j, (K x j).conjTranspose * K x j = A x := by
  have htr (x : Ω) (X : CStarMatrix n n ℂ) :
      CStarMatrix.trace (I x X) =
        CStarMatrix.trace (X * ∑ j, (K x j).conjTranspose * K x j) := by
    rw [hK x X, CStarMatrix.trace_sum, Finset.mul_sum, CStarMatrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hassoc : K x j * X * (K x j).conjTranspose = K x j * (X * (K x j).conjTranspose) :=
      CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _)
    have hassoc2 :
        X * ((K x j).conjTranspose * K x j) = X * (K x j).conjTranspose * K x j :=
      CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _).symm
    rw [hassoc, CStarMatrix.trace_mul_comm, hassoc2]
  rw [implements_iff]
  refine ⟨fun h x ↦ CStarMatrix.eq_of_forall_isDensityMatrix_trace_mul_eq fun ρ hρ ↦ ?_,
    fun h x ρ _ ↦ ?_⟩
  · exact (htr x ρ).symm.trans (h x ρ hρ)
  · rw [htr x ρ, h x]

end API

section InstrumentConstructors

variable {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]

/-- Single-outcome quantum instrument formed from a quantum channel `Λ`. -/
def QuantumInstrument.ofChannel (Λ : QuantumChannel n k) : QuantumInstrument n k (Fin 1) :=
  ⟨fun _ ↦ Λ.toCP, by
    have hsum : CompletelyPositiveMap.sumCP Finset.univ (fun _ : Fin 1 ↦ Λ.toCP) = Λ.toCP := by
      ext X; simp
    rw [hsum]
    exact Λ.isTracePreserving⟩

/-- Pointwise evaluation of `QuantumInstrument.ofChannel`. -/
@[simp, grind =] theorem QuantumInstrument.ofChannel_apply (Λ : QuantumChannel n k) (x : Fin 1) :
    QuantumInstrument.ofChannel Λ x = Λ.toCP := rfl

/-- The total channel of `QuantumInstrument.ofChannel Λ` is `Λ`. -/
@[simp] theorem QuantumInstrument.totalChannel_ofChannel (Λ : QuantumChannel n k) :
    (QuantumInstrument.ofChannel Λ).totalChannel = Λ := by
  ext X; simp

/-- Precomposition of a quantum instrument `J` with an upstream quantum channel `Λ`. -/
def QuantumInstrument.compChannel {m : Type*} [Fintype m] (J : QuantumInstrument k m Ω)
    (Λ : QuantumChannel n k) : QuantumInstrument n m Ω :=
  ⟨fun x ↦ _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (J x) Λ.toCP, fun X ↦ by
    change CStarMatrix.trace ((CompletelyPositiveMap.sumCP Finset.univ
      (fun x ↦ _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (J x) Λ.toCP)) X) =
        CStarMatrix.trace X
    rw [CompletelyPositiveMap.sumCP_apply]
    simp_rw [_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp_apply,
      QuantumChannel.toCP_apply]
    rw [← J.totalChannel_apply (Λ X), J.totalChannel.trace_map, Λ.trace_map]⟩

/-- Pointwise evaluation of `QuantumInstrument.compChannel`. -/
@[simp, grind =] theorem QuantumInstrument.compChannel_apply {m : Type*} [Fintype m]
    (J : QuantumInstrument k m Ω) (Λ : QuantumChannel n k) (x : Ω) :
    (J.compChannel Λ) x = _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (J x) Λ.toCP
      := rfl

/-- The total channel of `J.compChannel Λ` equals `J.totalChannel.comp Λ`. -/
@[simp] theorem QuantumInstrument.totalChannel_compChannel {m : Type*} [Fintype m]
    (J : QuantumInstrument k m Ω) (Λ : QuantumChannel n k) :
    (J.compChannel Λ).totalChannel = J.totalChannel.comp Λ := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp

/-- Measure-and-prepare quantum instrument `x ↦ (X ↦ trace (X * A x) • σ)` associated with an
observable `A` and a fixed prepared density matrix `σ`. -/
def QuantumInstrument.measureAndPrepare [DecidableEq n] (A : QuantumObservable n Ω)
    (σ : CStarMatrix k k ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) : QuantumInstrument n k Ω :=
  ⟨fun x ↦
    { toFun := fun X ↦ CStarMatrix.trace (X * A x) • σ
      map_add' := fun X Y ↦ by simp [CStarMatrix.add_mul, add_smul]
      map_smul' := fun c X ↦ by simp [smul_smul]
      map_cstarMatrix_nonneg' := fun l M hM ↦ by
        obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (A.nonneg x)
        let ψ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ :=
          _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (QuantumChannel.replace σ
            hσ).toCP
            (CStarMatrix.schrodingerKrausMap fun _ : Unit ↦ R)
        have hψ (X : CStarMatrix n n ℂ) : CStarMatrix.trace (X * A x) • σ = ψ X := by
          have hconj : R.conjTranspose = star R := rfl
          have htr : CStarMatrix.trace (R * X * R.conjTranspose) =
              CStarMatrix.trace (X * A x) := by
            have hassoc1 : R * X * R.conjTranspose = R * (X * R.conjTranspose) :=
              CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _)
            have hassoc2 : X * R.conjTranspose * R = X * (R.conjTranspose * R) :=
              CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _)
            rw [hassoc1, CStarMatrix.trace_mul_comm, hassoc2, hconj, hR]
          simp [ψ, htr]
        have hmap : M.map (fun X ↦ CStarMatrix.trace (X * A x) • σ) = M.map ψ := by
          ext p q i j
          exact congrArg (fun Z : CStarMatrix k k ℂ ↦ Z i j) (hψ (M p q))
        change 0 ≤ M.map (fun X ↦ CStarMatrix.trace (X * A x) • σ)
        rw [hmap]
        exact ψ.map_cstarMatrix_nonneg' l M hM },
    fun X ↦ by
      rw [CompletelyPositiveMap.toLinearMap_sumCP, LinearMap.sum_apply]
      change CStarMatrix.trace (∑ x, CStarMatrix.trace (X * A x) • σ) = CStarMatrix.trace X
      rw [← Finset.sum_smul, ← CStarMatrix.trace_sum, ← Finset.mul_sum, A.sum_eq_one, mul_one,
        CStarMatrix.trace_smul, smul_eq_mul, hσ.trace_eq_one, mul_one]⟩

/-- Pointwise evaluation of `QuantumInstrument.measureAndPrepare`. -/
@[simp, grind =] theorem QuantumInstrument.measureAndPrepare_apply [DecidableEq n]
    (A : QuantumObservable n Ω) (σ : CStarMatrix k k ℂ) (hσ : CStarMatrix.IsDensityMatrix σ)
    (x : Ω) (X : CStarMatrix n n ℂ) :
    QuantumInstrument.measureAndPrepare A σ hσ x X = CStarMatrix.trace (X * A x) • σ := rfl

/-- `QuantumInstrument.measureAndPrepare A σ hσ` implements `A`. -/
theorem QuantumInstrument.implements_measureAndPrepare [DecidableEq n]
    (A : QuantumObservable n Ω) (σ : CStarMatrix k k ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) :
    (QuantumInstrument.measureAndPrepare A σ hσ).Implements A := by
  intro x ρ _
  simp [hσ.trace_eq_one]

/-- The total channel of `QuantumInstrument.measureAndPrepare A σ hσ` is the state-replacement
channel `QuantumChannel.replace σ hσ`. -/
@[simp] theorem QuantumInstrument.totalChannel_measureAndPrepare [DecidableEq n]
    (A : QuantumObservable n Ω) (σ : CStarMatrix k k ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) :
    (QuantumInstrument.measureAndPrepare A σ hσ).totalChannel = QuantumChannel.replace σ hσ := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [totalChannel_apply, measureAndPrepare_apply, QuantumChannel.replace_apply,
    ← Finset.sum_smul, ← CStarMatrix.trace_sum, ← Finset.mul_sum, A.sum_eq_one, mul_one]

/-- Trivial (coin-flip) quantum instrument `x ↦ (p x : ℂ) • Λ` obtained by scaling a quantum
channel `Λ` by a probability distribution `p : Ω → ℝ`. -/
def QuantumInstrument.trivialOfChannel (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (Λ : QuantumChannel n k) : QuantumInstrument n k Ω :=
  ⟨fun x ↦ CompletelyPositiveMap.smulNonneg (p x) (hp x) Λ.toCP, fun X ↦ by
    change CStarMatrix.trace ((CompletelyPositiveMap.sumCP Finset.univ
      (fun x ↦ CompletelyPositiveMap.smulNonneg (p x) (hp x) Λ.toCP)) X) = CStarMatrix.trace X
    rw [CompletelyPositiveMap.sumCP_apply]
    simp_rw [CompletelyPositiveMap.smulNonneg_apply, QuantumChannel.toCP_apply]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul, Λ.trace_map]⟩

/-- Pointwise evaluation of `QuantumInstrument.trivialOfChannel`. -/
@[simp, grind =] theorem QuantumInstrument.trivialOfChannel_apply (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (Λ : QuantumChannel n k) (x : Ω) :
    QuantumInstrument.trivialOfChannel p hp hsum Λ x =
      CompletelyPositiveMap.smulNonneg (p x) (hp x) Λ.toCP := rfl

/-- `QuantumInstrument.trivialOfChannel p hp hsum Λ` implements `QuantumObservable.trivial`. -/
theorem QuantumInstrument.implements_trivialOfChannel [DecidableEq n] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (Λ : QuantumChannel n k) :
    (QuantumInstrument.trivialOfChannel p hp hsum Λ).Implements
      (QuantumObservable.trivial n p hp hsum) := by
  intro x ρ _
  rw [QuantumInstrument.trivialOfChannel_apply, CompletelyPositiveMap.smulNonneg_apply,
    QuantumChannel.toCP_apply, CStarMatrix.trace_smul, Λ.trace_map,
    QuantumObservable.trivial_apply, CStarMatrix.mul_smul, mul_one, CStarMatrix.trace_smul]

/-- The total channel of `QuantumInstrument.trivialOfChannel p hp hsum Λ` is `Λ`. -/
@[simp] theorem QuantumInstrument.totalChannel_trivialOfChannel (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (Λ : QuantumChannel n k) :
    (QuantumInstrument.trivialOfChannel p hp hsum Λ).totalChannel = Λ := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [totalChannel_apply, trivialOfChannel_apply, CompletelyPositiveMap.smulNonneg_apply,
    QuantumChannel.toCP_apply]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

end InstrumentConstructors

end QuantumInstrument

/-! ### Observable–channel compatibility -/

section ObservableChannelCompatibility

/-- An observable `A : QuantumObservable n Ω` and a quantum channel `Λ : QuantumChannel n k` are
*compatible* if there exists a quantum instrument `I : QuantumInstrument n k Ω` implementing `A`
whose total channel is `Λ`. -/
def AreObservableChannelCompatible {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]
    [DecidableEq n] (A : QuantumObservable n Ω) (Λ : QuantumChannel n k) : Prop :=
  ∃ I : QuantumInstrument n k Ω, I.Implements A ∧ I.totalChannel = Λ

/-- Definitional unfolding of `AreObservableChannelCompatible`. -/
theorem areObservableChannelCompatible_def {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]
    [DecidableEq n] (A : QuantumObservable n Ω) (Λ : QuantumChannel n k) :
    AreObservableChannelCompatible A Λ =
      ∃ I : QuantumInstrument n k Ω, I.Implements A ∧ I.totalChannel = Λ := rfl

/-- Characterization of `AreObservableChannelCompatible` via existence of a realizing
instrument. -/
theorem areObservableChannelCompatible_iff {n k Ω : Type*} [Fintype n] [Fintype k] [Fintype Ω]
    [DecidableEq n] (A : QuantumObservable n Ω) (Λ : QuantumChannel n k) :
    AreObservableChannelCompatible A Λ ↔
      ∃ I : QuantumInstrument n k Ω, I.Implements A ∧ I.totalChannel = Λ := Iff.rfl

/-- Every trivial (coin-flip) observable is compatible with every quantum channel `Λ`. -/
theorem trivial_areObservableChannelCompatible {n k Ω : Type*} [Fintype n] [Fintype k]
    [Fintype Ω] [DecidableEq n] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (Λ : QuantumChannel n k) :
    AreObservableChannelCompatible (QuantumObservable.trivial n p hp hsum) Λ :=
  ⟨QuantumInstrument.trivialOfChannel p hp hsum Λ,
    QuantumInstrument.implements_trivialOfChannel p hp hsum Λ,
    QuantumInstrument.totalChannel_trivialOfChannel p hp hsum Λ⟩

/-- Every observable `A` is compatible with any state-replacement channel `replace σ hσ`. -/
theorem areObservableChannelCompatible_replace {n k Ω : Type*} [Fintype n] [Fintype k]
    [Fintype Ω] [DecidableEq n] (A : QuantumObservable n Ω) (σ : CStarMatrix k k ℂ)
    (hσ : CStarMatrix.IsDensityMatrix σ) :
    AreObservableChannelCompatible A (QuantumChannel.replace σ hσ) :=
  ⟨QuantumInstrument.measureAndPrepare A σ hσ,
    QuantumInstrument.implements_measureAndPrepare A σ hσ,
    QuantumInstrument.totalChannel_measureAndPrepare A σ hσ⟩

/-- Non-vacuity witness on `Fin 2`: the nontrivial projective observable `pauliZ` is compatible
with the pure state-replacement channel `replace (stdBasis 0 0)`. -/
theorem exists_compatibleObservableChannel_fin_two :
    ∃ (A : QuantumObservable (Fin 2) (Fin 2)) (Λ : QuantumChannel (Fin 2) (Fin 2)),
      AreObservableChannelCompatible A Λ ∧
        ¬ ∃ (p : Fin 2 → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1),
          A = QuantumObservable.trivial (Fin 2) p hp hsum := by
  refine ⟨QuantumObservable.pauliZ,
    QuantumChannel.replace (CStarMatrix.stdBasis 0 0) (CStarMatrix.isDensityMatrix_pure_stdBasis 0),
    areObservableChannelCompatible_replace _ _ _, ?_⟩
  rintro ⟨p, hp, hsum, hEq⟩
  have h00 := congrArg (fun A : QuantumObservable (Fin 2) (Fin 2) ↦ A 0 0 0) hEq
  have h11 := congrArg (fun A : QuantumObservable (Fin 2) (Fin 2) ↦ A 0 1 1) hEq
  simp only [QuantumObservable.pauliZ_zero, QuantumObservable.trivial_apply,
    CStarMatrix.stdBasis_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
    Fin.isValue, and_self, ↓reduceIte, zero_ne_one, mul_one] at h00 h11
  exact one_ne_zero (h00.trans h11.symm)

/-- Sharp incompatibility witness on `Fin 2` (no-information-without-disturbance): the
computational-basis observable `pauliZ` is incompatible with the qubit identity channel. -/
theorem not_areObservableChannelCompatible_pauliZ_id :
    ¬ AreObservableChannelCompatible QuantumObservable.pauliZ (QuantumChannel.id (Fin 2)) := by
  rintro ⟨I, hImp, hTot⟩
  let ρp : CStarMatrix (Fin 2) (Fin 2) ℂ := QuantumObservable.pauliX 0
  let ρm : CStarMatrix (Fin 2) (Fin 2) ℂ := QuantumObservable.pauliX 1
  have hρp_nonneg : 0 ≤ ρp := QuantumObservable.pauliX.nonneg 0
  have hρm_nonneg : 0 ≤ ρm := QuantumObservable.pauliX.nonneg 1
  have hρp_dens : CStarMatrix.IsDensityMatrix ρp :=
    (CStarMatrix.isDensityMatrix_iff ρp).mpr ⟨hρp_nonneg, by
      rw [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two]
      simp [ρp]; norm_num⟩
  have hsum_pm : ρp + ρm = 1 := by
    have h := QuantumObservable.pauliX.sum_eq_one
    rwa [Fin.sum_univ_two] at h
  have htot_p : I 0 ρp + I 1 ρp = ρp := by
    have h := congrArg (fun Λ : QuantumChannel (Fin 2) (Fin 2) ↦ Λ ρp) hTot
    simpa [QuantumInstrument.totalChannel_apply, Fin.sum_univ_two] using h
  have htr_pm : CStarMatrix.trace (ρm * ρp) = 0 := by
    change ∑ i : Fin 2, ∑ j : Fin 2, ρm i j * ρp j i = 0
    simp [Fin.sum_univ_two, ρm, ρp]
  have htr_prod : CStarMatrix.trace (ρm * I 0 ρp) + CStarMatrix.trace (ρm * I 1 ρp) = 0 := by
    rw [← CStarMatrix.trace_add, ← CStarMatrix.mul_add, htot_p, htr_pm]
  have htr_zero : CStarMatrix.trace (ρm * I 0 ρp) = 0 := nonneg_add_eq_zero_left
    (CStarMatrix.trace_mul_nonneg hρm_nonneg (_root_.map_nonneg (I 0) hρp_nonneg))
    (CStarMatrix.trace_mul_nonneg hρm_nonneg (_root_.map_nonneg (I 1) hρp_nonneg)) htr_prod
  have hI0_std1 : I 0 (CStarMatrix.stdBasis 1 1) = 0 := by
    have htr1 : CStarMatrix.trace (I 0 (CStarMatrix.stdBasis 1 1)) = 0 := by
      rw [hImp 0 (CStarMatrix.stdBasis 1 1) (CStarMatrix.isDensityMatrix_pure_stdBasis 1)]
      simp
    have hdiag : (I 0 (CStarMatrix.stdBasis 1 1)) 0 0 +
        (I 0 (CStarMatrix.stdBasis 1 1)) 1 1 = 0 := by
      simpa [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two] using htr1
    have hnn : 0 ≤ I 0 (CStarMatrix.stdBasis 1 1) :=
      _root_.map_nonneg (I 0) (CStarMatrix.stdBasis_diag_nonneg 1)
    have hd0 : (I 0 (CStarMatrix.stdBasis 1 1)) 0 0 = 0 := nonneg_add_eq_zero_left
      (cstarMatrix_diag_nonneg hnn 0) (cstarMatrix_diag_nonneg hnn 1) hdiag
    have hd1 : (I 0 (CStarMatrix.stdBasis 1 1)) 1 1 = 0 := by simpa [hd0] using hdiag
    ext i j
    fin_cases i <;> fin_cases j
    · exact hd0
    · exact cstarMatrix_eq_zero_of_diag_eq_zero_left hnn hd0
    · exact cstarMatrix_eq_zero_of_diag_eq_zero_right hnn hd0
    · exact hd1
  have hI1_std0 : I 1 (CStarMatrix.stdBasis 0 0) = 0 := by
    have htr0 : CStarMatrix.trace (I 1 (CStarMatrix.stdBasis 0 0)) = 0 := by
      rw [hImp 1 (CStarMatrix.stdBasis 0 0) (CStarMatrix.isDensityMatrix_pure_stdBasis 0)]
      simp
    have hdiag : (I 1 (CStarMatrix.stdBasis 0 0)) 0 0 +
        (I 1 (CStarMatrix.stdBasis 0 0)) 1 1 = 0 := by
      simpa [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two] using htr0
    have hnn : 0 ≤ I 1 (CStarMatrix.stdBasis 0 0) :=
      _root_.map_nonneg (I 1) (CStarMatrix.stdBasis_diag_nonneg 0)
    have hd0 : (I 1 (CStarMatrix.stdBasis 0 0)) 0 0 = 0 := nonneg_add_eq_zero_left
      (cstarMatrix_diag_nonneg hnn 0) (cstarMatrix_diag_nonneg hnn 1) hdiag
    have hd1 : (I 1 (CStarMatrix.stdBasis 0 0)) 1 1 = 0 := by simpa [hd0] using hdiag
    ext i j
    fin_cases i <;> fin_cases j
    · exact hd0
    · exact cstarMatrix_eq_zero_of_diag_eq_zero_left hnn hd0
    · exact cstarMatrix_eq_zero_of_diag_eq_zero_right hnn hd0
    · exact hd1
  have hI0_std0 : I 0 (CStarMatrix.stdBasis 0 0) = CStarMatrix.stdBasis 0 0 := by
    have h := congrArg (fun Λ : QuantumChannel (Fin 2) (Fin 2) ↦
      Λ (CStarMatrix.stdBasis 0 0)) hTot
    simpa [QuantumInstrument.totalChannel_apply, Fin.sum_univ_two, hI1_std0] using h
  have hI0_sum : I 0 ρp + I 0 ρm = CStarMatrix.stdBasis 0 0 := by
    rw [← map_add, hsum_pm, CStarMatrix.one_eq_sum_stdBasis, Fin.sum_univ_two, map_add,
      hI0_std0, hI0_std1, add_zero]
  have h11 : (I 0 ρp) 1 1 = 0 := by
    have h := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hI0_sum
    rw [CStarMatrix.add_apply, CStarMatrix.stdBasis_apply] at h
    simp only [Fin.isValue, zero_ne_one, and_self, ↓reduceIte] at h
    exact nonneg_add_eq_zero_left
      (cstarMatrix_diag_nonneg (_root_.map_nonneg (I 0) hρp_nonneg) 1)
      (cstarMatrix_diag_nonneg (_root_.map_nonneg (I 0) hρm_nonneg) 1) h
  have hI0p_nn : 0 ≤ I 0 ρp := _root_.map_nonneg (I 0) hρp_nonneg
  have h01 : (I 0 ρp) 0 1 = 0 := cstarMatrix_eq_zero_of_diag_eq_zero_right hI0p_nn h11
  have h10 : (I 0 ρp) 1 0 = 0 := cstarMatrix_eq_zero_of_diag_eq_zero_left hI0p_nn h11
  have h00 : (I 0 ρp) 0 0 = (1 / 2 : ℂ) := by
    have htrp := hImp 0 ρp hρp_dens
    have hlhs : CStarMatrix.trace (I 0 ρp) = (I 0 ρp) 0 0 := by
      simp [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two, h11]
    have hrhs : CStarMatrix.trace (ρp * QuantumObservable.pauliZ 0) = (1 / 2 : ℂ) := by
      simp [ρp]
    exact hlhs.symm.trans (htrp.trans hrhs)
  have hcalc : CStarMatrix.trace (ρm * I 0 ρp) = (1 / 4 : ℂ) := by
    change ∑ i : Fin 2, ∑ j : Fin 2, ρm i j * (I 0 ρp) j i = (1 / 4 : ℂ)
    simp [Fin.sum_univ_two, ρm, h00, h01, h10, h11]
    norm_num
  rw [htr_zero] at hcalc
  norm_num at hcalc

end ObservableChannelCompatibility

end QuantumInformation
