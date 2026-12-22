module

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl

import PaperLib.InformationTheory.UnitaryDesign.ThreeDesignTwirl
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Data.Matrix.Basis
import TauCeti.Topology.Instances.Matrix

/-!
# Projective Single-Qubit Clifford 3-Design and Pauli 1-Design Sharpness

Explicit finite unitary designs on a single-qubit register `Fin 2`: the Pauli gates `X` and `Z`,
phase gate `S`, and Hadamard gate `H`; the 4-element projective Pauli ensemble `Matrix.pauliFour`
(a minimum-cardinality unitary `1`-design that is not a `2`-design); and the 24-element projective
single-qubit Clifford ensemble `Matrix.singleQubitClifford` (`Matrix.cliffordSix` times
`Matrix.pauliFour`), proved to be an exact unitary `3`-design (and hence a `2`-design and
`1`-design) under standard Lean axioms.

## Main declarations
* `Matrix.qubitPauliX`, `Matrix.qubitPauliZ`, `Matrix.qubitPhaseS`, `Matrix.qubitHadamard`:
  single-qubit Pauli, phase, and Hadamard matrices in `Matrix.unitaryGroup (Fin 2) ℂ`.
* `Matrix.pauliFour`, `Matrix.cliffordSix`, `Matrix.singleQubitClifford`: finite ensembles of
  exact cardinalities `4`, `6`, and `24` in `Matrix.unitaryGroup (Fin 2) ℂ`.
* `Matrix.isUnitaryOneDesign_pauliFour`, `Matrix.isUnitaryDesign_one_pauliFour`,
  `Matrix.not_isUnitaryDesign_two_pauliFour`: Pauli `1`-design theorem and non-`2`-design witness.
* `Matrix.isUnitaryDesign_three_singleQubitClifford`,
  `Matrix.isUnitaryDesign_two_singleQubitClifford`,
  `Matrix.isUnitaryDesign_one_singleQubitClifford`: single-qubit Clifford `3`-, `2`-, `1`-designs.

## References

* Mohsen Heidari, Wojciech Szpankowski, *New Bounds on Quantum Sample Complexity of Measurement
  Classes*, arXiv:2408.12683 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Elementary single-qubit Pauli, phase, and Hadamard gates -/

/-- The single-qubit Pauli bit-flip matrix `X = [[0, 1], [1, 0]]` on `Fin 2`. -/
def qubitPauliX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

theorem qubitPauliX_def : qubitPauliX = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- The single-qubit Pauli phase-flip matrix `Z = [[1, 0], [0, -1]]` on `Fin 2`. -/
def qubitPauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

theorem qubitPauliZ_def : qubitPauliZ = Matrix.of ![![1, 0], ![0, -1]] := by rfl

/-- The single-qubit Clifford phase gate `S = [[1, 0], [0, i]]` on `Fin 2`. -/
def qubitPhaseS : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, Complex.I]]

theorem qubitPhaseS_def : qubitPhaseS = Matrix.of ![![1, 0], ![0, Complex.I]] := by rfl

/-- The single-qubit Hadamard gate `H = (√2)⁻¹ • [[1, 1], [1, -1]]` on `Fin 2`. -/
def qubitHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of ![![1, 1], ![1, -1]]

theorem qubitHadamard_def :
    qubitHadamard = (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of ![![1, 1], ![1, -1]] := by rfl

private def hadamardCore : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, -1]]

private lemma qubitHadamard_eq_smul_core :
    qubitHadamard = (Real.sqrt 2 : ℂ)⁻¹ • hadamardCore := by rfl

private lemma inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private lemma hadamardCore_conjTranspose : hadamardCoreᴴ = hadamardCore := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardCore]

private lemma hadamardCore_mul_self :
    hadamardCore * hadamardCore = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardCore] <;> norm_num

private lemma qubitHadamard_conjTranspose : qubitHadamardᴴ = qubitHadamard := by
  rw [qubitHadamard_eq_smul_core, conjTranspose_smul, hadamardCore_conjTranspose]; simp

private lemma qubitHadamard_conj_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitHadamard * M * qubitHadamardᴴ = (2 : ℂ)⁻¹ • (hadamardCore * M * hadamardCore) := by
  rw [qubitHadamard_conjTranspose, qubitHadamard_eq_smul_core, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, inv_sqrt_two_mul_self]

/-- The Pauli bit-flip gate `qubitPauliX` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem qubitPauliX_mem_unitaryGroup : qubitPauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [qubitPauliX, star_eq_conjTranspose, vecMul, vecHead, vecTail]

/-- The Pauli phase-flip gate `qubitPauliZ` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem qubitPauliZ_mem_unitaryGroup : qubitPauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [qubitPauliZ, star_eq_conjTranspose, vecMul, vecHead, vecTail]

/-- The phase gate `qubitPhaseS` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem qubitPhaseS_mem_unitaryGroup : qubitPhaseS ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [qubitPhaseS, star_eq_conjTranspose, vecMul, vecHead, vecTail]

/-- The Hadamard gate `qubitHadamard` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem qubitHadamard_mem_unitaryGroup : qubitHadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h1 : qubitHadamard * qubitHadamardᴴ = qubitHadamard * 1 * qubitHadamardᴴ := by simp
  rw [h1, qubitHadamard_conj_eq 1, Matrix.mul_one, hadamardCore_mul_self, smul_smul]; norm_num

/-! ### 2. Hermitian Pauli basis, signed Bloch permutations, and Clifford ensembles -/

private def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => qubitPauliX | 2 => qubitPauliZ | 3 => Complex.I • (qubitPauliX * qubitPauliZ)

private lemma pauliBasis_zero : pauliBasis 0 = 1 := rfl

private abbrev pauliTraceless (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := pauliBasis i.succ

private lemma trace_pauliBasis (a : Fin 4) :
    (pauliBasis a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauliBasis, qubitPauliX, qubitPauliZ, Matrix.trace, Fin.sum_univ_two]

private lemma trace_pauliBasis_mul (a b : Fin 4) :
    (pauliBasis a * pauliBasis b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliBasis, qubitPauliX, qubitPauliZ, Matrix.trace, Fin.sum_univ_two] <;>
    norm_num [Complex.I_sq]

private lemma eq_sum_pauliBasis (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ a : Fin 4, ((2 : ℂ)⁻¹ * (pauliBasis a * A).trace) • pauliBasis a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pauliBasis, qubitPauliX, qubitPauliZ, Matrix.trace, Fin.sum_univ_two,
      Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private def pauliGate : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => qubitPauliX | 2 => qubitPauliZ | 3 => qubitPauliX * qubitPauliZ

private lemma pauliGate_mem_unitaryGroup (p : Fin 4) : pauliGate p ∈ unitaryGroup (Fin 2) ℂ := by
  fin_cases p <;> first
    | exact Submonoid.one_mem _
    | exact qubitPauliX_mem_unitaryGroup
    | exact qubitPauliZ_mem_unitaryGroup
    | exact Submonoid.mul_mem _ qubitPauliX_mem_unitaryGroup qubitPauliZ_mem_unitaryGroup

private def pauliSignInt (p m : Fin 4) : ℤ :=
  (![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] : Fin 4 → Fin 4 → ℤ) p m

private def pauliSign (p m : Fin 4) : ℂ := (pauliSignInt p m : ℂ)

private lemma pauliSign_sq (p m : Fin 4) : pauliSign p m * pauliSign p m = 1 := by
  fin_cases p <;> fin_cases m <;> norm_num [pauliSign, pauliSignInt]

private lemma pauliSign_ne_zero (p m : Fin 4) : pauliSign p m ≠ 0 := by
  intro hz; have h := pauliSign_sq p m; rw [hz, zero_mul] at h; exact zero_ne_one h

private lemma pauliSign_zero_left (m : Fin 4) : pauliSign 0 m = 1 := by
  fin_cases m <;> norm_num [pauliSign, pauliSignInt]

private lemma pauliSign_three_left (m : Fin 4) :
    pauliSign 3 m = pauliSign 1 m * pauliSign 2 m := by
  fin_cases m <;> norm_num [pauliSign, pauliSignInt]

private lemma pauliGate_conj_pauliBasis (p m : Fin 4) :
    pauliGate p * pauliBasis m * (pauliGate p)ᴴ = pauliSign p m • pauliBasis m := by
  fin_cases p <;> fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliGate, pauliBasis, pauliSign, pauliSignInt, qubitPauliX, qubitPauliZ,
      vecMul, vecHead, vecTail]

private lemma pauliSignInt_eq_iff :
    ∀ p₁ p₂ : Fin 4, pauliSignInt p₁ 1 = pauliSignInt p₂ 1 →
      pauliSignInt p₁ 2 = pauliSignInt p₂ 2 → p₁ = p₂ := by decide

private lemma pauliGate_injective : Function.Injective pauliGate := by
  intro p₁ p₂ h
  have h1 := congr_arg (fun M ↦ M 0 1)
    ((pauliGate_conj_pauliBasis p₁ 1).symm.trans (by rw [h, pauliGate_conj_pauliBasis]))
  have h2 := congr_arg (fun M ↦ M 0 0)
    ((pauliGate_conj_pauliBasis p₁ 2).symm.trans (by rw [h, pauliGate_conj_pauliBasis]))
  exact pauliSignInt_eq_iff p₁ p₂ (by simpa [pauliSign, pauliBasis, qubitPauliX] using h1)
    (by simpa [pauliSign, pauliBasis, qubitPauliZ] using h2)

private def cliffordCoset : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => qubitHadamard | 2 => qubitPhaseS
  | 3 => qubitHadamard * qubitPhaseS | 4 => qubitPhaseS * qubitHadamard
  | 5 => qubitHadamard * qubitPhaseS * qubitHadamard

private lemma cliffordCoset_mem_unitaryGroup (c : Fin 6) :
    cliffordCoset c ∈ unitaryGroup (Fin 2) ℂ := by
  fin_cases c <;> first
    | exact Submonoid.one_mem _
    | exact qubitHadamard_mem_unitaryGroup
    | exact qubitPhaseS_mem_unitaryGroup
    | exact Submonoid.mul_mem _ qubitHadamard_mem_unitaryGroup qubitPhaseS_mem_unitaryGroup
    | exact Submonoid.mul_mem _ qubitPhaseS_mem_unitaryGroup qubitHadamard_mem_unitaryGroup
    | exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ qubitHadamard_mem_unitaryGroup qubitPhaseS_mem_unitaryGroup)
        qubitHadamard_mem_unitaryGroup

private structure IsSignedPauliPerm (U : Matrix (Fin 2) (Fin 2) ℂ)
    (π : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) : Prop where
  conj (i : Fin 3) : U * pauliTraceless i * Uᴴ = η i • pauliTraceless (π i)
  sq (i : Fin 3) : η i * η i = 1
  prod_eq_sign : (∏ i : Fin 3, η i) = (Equiv.Perm.sign π : ℤ)

private lemma isSignedPauliPerm_one : IsSignedPauliPerm 1 1 (fun _ ↦ 1) :=
  ⟨fun _ ↦ by simp, fun _ ↦ mul_one 1, by simp⟩

private lemma swap_zero_one_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

private lemma swap_zero_two_one : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide

private lemma swap_one_two_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide

private lemma isSignedPauliPerm_hadamard :
    IsSignedPauliPerm qubitHadamard (Equiv.swap 0 1) ![1, 1, -1] :=
  ⟨fun i ↦ by
      rw [qubitHadamard_conj_eq]; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [swap_zero_one_two, pauliTraceless, pauliBasis, hadamardCore, qubitPauliX,
          qubitPauliZ] <;> ring,
    fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.prod_univ_three, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]⟩

private lemma isSignedPauliPerm_phaseS :
    IsSignedPauliPerm qubitPhaseS (Equiv.swap 0 2) ![1, 1, -1] :=
  ⟨fun i ↦ by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [swap_zero_two_one, pauliTraceless, pauliBasis, qubitPhaseS, qubitPauliX,
          qubitPauliZ, vecMul, vecHead, vecTail],
    fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.prod_univ_three, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]⟩

private lemma IsSignedPauliPerm.mul {U V : Matrix (Fin 2) (Fin 2) ℂ}
    {σ τ : Equiv.Perm (Fin 3)} {α β : Fin 3 → ℂ}
    (hU : IsSignedPauliPerm U σ α) (hV : IsSignedPauliPerm V τ β) :
    IsSignedPauliPerm (U * V) (σ * τ) (fun i ↦ β i * α (τ i)) :=
  ⟨fun i ↦ by
      calc (U * V) * pauliTraceless i * (U * V)ᴴ
          = U * (V * pauliTraceless i * Vᴴ) * Uᴴ := by simp only [conjTranspose_mul, mul_assoc]
        _ = β i • (U * pauliTraceless (τ i) * Uᴴ) := by
            rw [hV.conj i, mul_smul_comm, smul_mul_assoc]
        _ = (β i * α (τ i)) • pauliTraceless ((σ * τ) i) := by
            rw [hU.conj (τ i), smul_smul, Equiv.Perm.mul_apply],
    fun i ↦ by linear_combination α (τ i) * α (τ i) * hV.sq i + hU.sq (τ i),
    by rw [Finset.prod_mul_distrib, Equiv.prod_comp τ (fun j ↦ α j), hV.prod_eq_sign,
        hU.prod_eq_sign, map_mul, Units.val_mul, Int.cast_mul, mul_comm]⟩

private def cliffordPerm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 0 2
  | 3 => Equiv.swap 0 1 * Equiv.swap 0 2 | 4 => Equiv.swap 0 2 * Equiv.swap 0 1
  | 5 => Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1

private abbrev baseSign : Fin 3 → ℂ := ![1, 1, -1]

private def cliffordSign : Fin 6 → Fin 3 → ℂ
  | 0 => fun _ ↦ 1 | 1 => baseSign | 2 => baseSign
  | 3 => fun i ↦ baseSign i * baseSign (Equiv.swap 0 2 i)
  | 4 => fun i ↦ baseSign i * baseSign (Equiv.swap 0 1 i)
  | 5 => fun i ↦ baseSign i * (baseSign (Equiv.swap 0 1 i) *
      baseSign (Equiv.swap 0 2 (Equiv.swap 0 1 i)))

private lemma isSignedPauliPerm_cliffordCoset (c : Fin 6) :
    IsSignedPauliPerm (cliffordCoset c) (cliffordPerm c) (cliffordSign c) := by
  fin_cases c <;> first
    | exact isSignedPauliPerm_one
    | exact isSignedPauliPerm_hadamard
    | exact isSignedPauliPerm_phaseS
    | exact isSignedPauliPerm_hadamard.mul isSignedPauliPerm_phaseS
    | exact isSignedPauliPerm_phaseS.mul isSignedPauliPerm_hadamard
    | exact (isSignedPauliPerm_hadamard.mul isSignedPauliPerm_phaseS).mul
        isSignedPauliPerm_hadamard

private lemma cliffordSign_ne_zero (c : Fin 6) (i : Fin 3) : cliffordSign c i ≠ 0 := by
  intro hz; have h := (isSignedPauliPerm_cliffordCoset c).sq i
  rw [hz, zero_mul] at h; exact zero_ne_one h

private lemma cliffordPerm_injective : Function.Injective cliffordPerm := by decide

private lemma cliffordPerm_bijective : Function.Bijective cliffordPerm :=
  (Fintype.bijective_iff_injective_and_card cliffordPerm).mpr ⟨cliffordPerm_injective, by decide⟩

private def cliffordPermEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective cliffordPerm cliffordPerm_bijective

private lemma cliffordPermEquiv_apply (c : Fin 6) : cliffordPermEquiv c = cliffordPerm c := by rfl

private def cliffordGate (cp : Fin 6 × Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  cliffordCoset cp.1 * pauliGate cp.2

private lemma cliffordGate_conj_traceless (c : Fin 6) (p : Fin 4) (i : Fin 3) :
    cliffordGate (c, p) * pauliTraceless i * (cliffordGate (c, p))ᴴ =
      (pauliSign p i.succ * cliffordSign c i) • pauliTraceless (cliffordPerm c i) := by
  calc (cliffordCoset c * pauliGate p) * pauliTraceless i * (cliffordCoset c * pauliGate p)ᴴ
      = cliffordCoset c * (pauliGate p * pauliTraceless i * (pauliGate p)ᴴ) *
          (cliffordCoset c)ᴴ := by simp only [conjTranspose_mul, mul_assoc]
    _ = pauliSign p i.succ • (cliffordCoset c * pauliTraceless i * (cliffordCoset c)ᴴ) := by
          rw [pauliGate_conj_pauliBasis, mul_smul_comm, smul_mul_assoc]
    _ = (pauliSign p i.succ * cliffordSign c i) • pauliTraceless (cliffordPerm c i) := by
          rw [(isSignedPauliPerm_cliffordCoset c).conj i, smul_smul]

private lemma cliffordGate_injective : Function.Injective cliffordGate := by
  rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ h
  have htr (i : Fin 3) :
      pauliSign p₁ i.succ * cliffordSign c₁ i * 2 = pauliSign p₂ i.succ * cliffordSign c₂ i *
        if cliffordPerm c₂ i = cliffordPerm c₁ i then 2 else 0 := by
    have hconj := congr_arg (fun U ↦ (U * pauliTraceless i * Uᴴ *
      pauliTraceless (cliffordPerm c₁ i)).trace) h
    simpa only [cliffordGate_conj_traceless, smul_mul_assoc, trace_smul, pauliTraceless,
      trace_pauliBasis_mul, Fin.succ_inj, ite_true, smul_eq_mul] using hconj
  have hc : c₁ = c₂ := by
    apply cliffordPerm_injective; ext i; by_contra hne
    have hne' : cliffordPerm c₂ i ≠ cliffordPerm c₁ i := fun e ↦ hne (congr_arg Fin.val e.symm)
    have hi := htr i
    rw [ite_eq_right_iff.mpr fun e ↦ False.elim (hne' e), mul_zero] at hi
    exact mul_ne_zero (mul_ne_zero (pauliSign_ne_zero p₁ i.succ) (cliffordSign_ne_zero c₁ i))
      (by norm_num) hi
  subst hc
  have hsign (i : Fin 3) : pauliSignInt p₁ i.succ = pauliSignInt p₂ i.succ := by
    have hi := htr i; simp only [ite_true] at hi
    exact Int.cast_injective (mul_right_cancel₀ (cliffordSign_ne_zero c₁ i)
      (mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hi))
  rw [pauliSignInt_eq_iff p₁ p₂ (hsign 0) (hsign 1)]

private lemma cliffordCoset_injective : Function.Injective cliffordCoset := fun c₁ c₂ h ↦
  (Prod.ext_iff.mp (cliffordGate_injective (by simp [cliffordGate, pauliGate, h] :
    cliffordGate (c₁, 0) = cliffordGate (c₂, 0)))).1

/-- The 4-element projective single-qubit Pauli unitary ensemble `{1, X, Z, X Z}` on `Fin 2`. -/
def pauliFour : Finset (Matrix (Fin 2) (Fin 2) ℂ) :=
  Finset.univ.map ⟨pauliGate, pauliGate_injective⟩

@[simp]
theorem mem_pauliFour_iff {U : Matrix (Fin 2) (Fin 2) ℂ} :
    U ∈ pauliFour ↔
      U = 1 ∨ U = qubitPauliX ∨ U = qubitPauliZ ∨ U = qubitPauliX * qubitPauliZ := by
  simp only [pauliFour, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨by rintro ⟨p, rfl⟩; fin_cases p <;> simp [pauliGate],
    by rintro (rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩

/-- The projective single-qubit Pauli ensemble `pauliFour` has cardinality `4`. -/
@[simp] theorem card_pauliFour : pauliFour.card = 4 := by simp [pauliFour]

/-- The projective single-qubit Pauli ensemble `pauliFour` is nonempty. -/
theorem pauliFour_nonempty : pauliFour.Nonempty := ⟨1, mem_pauliFour_iff.mpr (Or.inl rfl)⟩

/-- Every matrix in `pauliFour` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem pauliFour_subset_unitaryGroup :
    ∀ U ∈ pauliFour, U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro U hU; simp only [pauliFour, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and] at hU
  rcases hU with ⟨p, rfl⟩; exact pauliGate_mem_unitaryGroup p

/-- The 6-element symplectic coset transversal `{1, H, S, H S, S H, H S H}` of the projective
single-qubit Clifford group modulo the projective Pauli subgroup. -/
def cliffordSix : Finset (Matrix (Fin 2) (Fin 2) ℂ) :=
  Finset.univ.map ⟨cliffordCoset, cliffordCoset_injective⟩

@[simp]
theorem mem_cliffordSix_iff {U : Matrix (Fin 2) (Fin 2) ℂ} :
    U ∈ cliffordSix ↔
      U = 1 ∨ U = qubitHadamard ∨ U = qubitPhaseS ∨ U = qubitHadamard * qubitPhaseS ∨
        U = qubitPhaseS * qubitHadamard ∨
        U = qubitHadamard * qubitPhaseS * qubitHadamard := by
  simp only [cliffordSix, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨by rintro ⟨c, rfl⟩; fin_cases c <;> simp [cliffordCoset],
    by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
            | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩⟩

/-- The symplectic coset transversal `cliffordSix` has cardinality `6`. -/
@[simp] theorem card_cliffordSix : cliffordSix.card = 6 := by simp [cliffordSix]

/-- The symplectic coset transversal `cliffordSix` is nonempty. -/
theorem cliffordSix_nonempty : cliffordSix.Nonempty := ⟨1, mem_cliffordSix_iff.mpr (Or.inl rfl)⟩

/-- Every matrix in `cliffordSix` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem cliffordSix_subset_unitaryGroup :
    ∀ U ∈ cliffordSix, U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro U hU; simp only [cliffordSix, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and] at hU
  rcases hU with ⟨c, rfl⟩; exact cliffordCoset_mem_unitaryGroup c

/-- The 24-element projective single-qubit Clifford unitary ensemble `{C * P | C ∈ cliffordSix,
P ∈ pauliFour}` on `Fin 2`. -/
def singleQubitClifford : Finset (Matrix (Fin 2) (Fin 2) ℂ) :=
  Finset.univ.map ⟨cliffordGate, cliffordGate_injective⟩

@[simp]
theorem mem_singleQubitClifford_iff {U : Matrix (Fin 2) (Fin 2) ℂ} :
    U ∈ singleQubitClifford ↔ ∃ C ∈ cliffordSix, ∃ P ∈ pauliFour, C * P = U := by
  simp only [singleQubitClifford, cliffordSix, pauliFour, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and, Prod.exists, cliffordGate]
  exact ⟨fun ⟨c, p, h⟩ ↦ ⟨cliffordCoset c, ⟨c, rfl⟩, pauliGate p, ⟨p, rfl⟩, h⟩,
    fun ⟨_, ⟨c, rfl⟩, _, ⟨p, rfl⟩, h⟩ ↦ ⟨c, p, h⟩⟩

/-- The projective single-qubit Clifford ensemble `singleQubitClifford` has cardinality `24`. -/
@[simp] theorem card_singleQubitClifford : singleQubitClifford.card = 24 := by
  simp [singleQubitClifford]

/-- The projective single-qubit Clifford ensemble `singleQubitClifford` is nonempty. -/
theorem singleQubitClifford_nonempty : singleQubitClifford.Nonempty :=
  ⟨1, mem_singleQubitClifford_iff.mpr
    ⟨1, mem_cliffordSix_iff.mpr (Or.inl rfl), 1, mem_pauliFour_iff.mpr (Or.inl rfl), mul_one 1⟩⟩

/-- Every matrix in `singleQubitClifford` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem singleQubitClifford_subset_unitaryGroup :
    ∀ U ∈ singleQubitClifford, U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro U hU; rcases mem_singleQubitClifford_iff.mp hU with ⟨C, hC, P, hP, rfl⟩
  exact Submonoid.mul_mem _ (cliffordSix_subset_unitaryGroup C hC)
    (pauliFour_subset_unitaryGroup P hP)

/-! ### 3. Pauli `1`-design theorem and `2`-design sharpness non-example -/

private lemma empiricalTwirl_pauliFour_pauliBasis (a : Fin 4) :
    empiricalTwirl pauliFour (pauliBasis a) = haarTwirl (pauliBasis a) := by
  rw [empiricalTwirl_def, card_pauliFour, pauliFour, Finset.sum_map, haarTwirl_eq_trace_smul_one,
    trace_pauliBasis]
  simp only [Function.Embedding.coeFn_mk, pauliGate_conj_pauliBasis, ← Finset.sum_smul,
    Fin.sum_univ_four, Fintype.card_fin, smul_smul]
  fin_cases a <;> norm_num [pauliSign, pauliSignInt, pauliBasis]

private lemma map_sum_of_add {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (L : α → β) (h0 : L 0 = 0) (hadd : ∀ x y, L (x + y) = L x + L y)
    (s : Finset ι) (f : ι → α) : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

/-- The 4-element projective Pauli ensemble `pauliFour` is a direct unitary `1`-design. -/
theorem isUnitaryOneDesign_pauliFour : IsUnitaryOneDesign pauliFour := by
  rw [isUnitaryOneDesign_def]
  refine ⟨pauliFour_nonempty, pauliFour_subset_unitaryGroup, fun O ↦ ?_⟩
  rw [eq_sum_pauliBasis O,
    map_sum_of_add _ (empiricalTwirl_zero pauliFour) (empiricalTwirl_add pauliFour),
    map_sum_of_add _ haarTwirl_zero haarTwirl_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [empiricalTwirl_smul, haarTwirl_smul, empiricalTwirl_pauliFour_pauliBasis]

/-- The 4-element projective Pauli ensemble `pauliFour` is a `1`-fold tensor unitary design. -/
theorem isUnitaryDesign_one_pauliFour : IsUnitaryDesign 1 pauliFour :=
  isUnitaryDesign_one_iff.mpr isUnitaryOneDesign_pauliFour

/-- **Sharpness of design order (`1`-design vs. `2`-design):** the 4-element projective Pauli
ensemble `pauliFour` is NOT a unitary `2`-design on `Fin 2`. -/
theorem not_isUnitaryDesign_two_pauliFour : ¬ IsUnitaryDesign 2 pauliFour := by
  intro h2
  have hhaar :=
    empiricalTensorTwirl_two_single_const_of_isUnitaryDesign h2 (0 : Fin 2) ![0, 1] ![1, 0]
  have hemp : empiricalTensorTwirl pauliFour 2
      (Matrix.single (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ ↦ 0) (1 : ℂ)) ![0, 1] ![1, 0] = 0 := by
    rw [empiricalTensorTwirl_def, card_pauliFour, pauliFour, Finset.sum_map, Matrix.smul_apply,
      Matrix.sum_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
    simp only [Function.Embedding.coeFn_mk, mul_single_one_mul_apply, piKronecker_apply,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hp : pauliGate p 0 0 * pauliGate p 1 0 = 0 := by
      fin_cases p <;> simp [pauliGate, qubitPauliX, qubitPauliZ]
    rw [hp, zero_mul]
  rw [hemp] at hhaar; norm_num [Fintype.card_fin] at hhaar

/-! ### 4. Multi-qubit Pauli strings, permutation invariants, and the Clifford `3`-design -/

private def pauliString {k : ℕ} (s : Fin k → Fin 4) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ := piKronecker fun r : Fin k ↦ pauliBasis (s r)

private lemma piKronecker_smul {k : ℕ} (c : Fin k → ℂ) (M : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    piKronecker (fun r ↦ c r • M r) = (∏ r : Fin k, c r) • piKronecker M := by
  ext σ τ; simp [piKronecker_apply, Finset.prod_mul_distrib]

private lemma single_pi_eq_sum_pauliString {k : ℕ} (α β : Fin k → Fin 2) :
    (Matrix.single α β (1 : ℂ) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) =
      ∑ s : Fin k → Fin 4,
        (∏ r : Fin k, ((2 : ℂ)⁻¹ * (pauliBasis (s r) * Matrix.single (α r) (β r) 1).trace)) •
          pauliString s := by
  ext σ τ; rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, pauliString, piKronecker_apply, smul_eq_mul]
  have hsingle : (Matrix.single α β (1 : ℂ) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) σ τ =
      ∏ r : Fin k,
        (Matrix.single (α r) (β r) (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) (σ r) (τ r) := by
    by_cases h : α = σ ∧ β = τ
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [single_apply, h, ↓reduceIte]
      have hex : ∃ r : Fin k, ¬ (α r = σ r ∧ β r = τ r) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun r ↦ (hall r).1, funext fun r ↦ (hall r).2⟩
      rcases hex with ⟨r₀, hr₀⟩; symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  have hcoord (r : Fin k) :
      (Matrix.single (α r) (β r) (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) (σ r) (τ r) =
        ∑ a : Fin 4, ((2 : ℂ)⁻¹ * (pauliBasis a * Matrix.single (α r) (β r) 1).trace) *
          pauliBasis a (σ r) (τ r) := by
    have he := congr_arg (fun M ↦ M (σ r) (τ r)) (eq_sum_pauliBasis (Matrix.single (α r) (β r) 1))
    rw [Matrix.sum_apply] at he; simpa only [Matrix.smul_apply, smul_eq_mul] using he
  rw [hsingle]; simp_rw [hcoord, Fintype.prod_sum, Finset.prod_mul_distrib]

private lemma eq_of_pauliString_eq {k : ℕ} {S : Finset (Matrix (Fin 2) (Fin 2) ℂ)}
    (hs : ∀ s : Fin k → Fin 4, empiricalTensorTwirl S k (pauliString s) =
      haarTensorTwirl k (pauliString s))
    (O : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    empiricalTensorTwirl S k O = haarTensorTwirl k O := by
  rw [matrix_eq_sum_single O,
    map_sum_of_add _ (empiricalTensorTwirl_zero S k) (empiricalTensorTwirl_add S k),
    map_sum_of_add _ (haarTensorTwirl_zero k) (haarTensorTwirl_add k)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sum_of_add _ (empiricalTensorTwirl_zero S k) (empiricalTensorTwirl_add S k),
    map_sum_of_add _ (haarTensorTwirl_zero k) (haarTensorTwirl_add k)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h1 : Matrix.single α β (O α β) = O α β • Matrix.single α β (1 : ℂ) := by
    ext σ τ; simp [single_apply]
  rw [h1, empiricalTensorTwirl_smul, haarTensorTwirl_smul, single_pi_eq_sum_pauliString,
    map_sum_of_add _ (empiricalTensorTwirl_zero S k) (empiricalTensorTwirl_add S k),
    map_sum_of_add _ (haarTensorTwirl_zero k) (haarTensorTwirl_add k)]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [empiricalTensorTwirl_smul, haarTensorTwirl_smul, hs s]

private lemma piKronecker_conj_mul {k : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (O : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    piKronecker (fun _ : Fin k ↦ A * B) * O * (piKronecker (fun _ : Fin k ↦ A * B))ᴴ =
      piKronecker (fun _ : Fin k ↦ A) *
        (piKronecker (fun _ : Fin k ↦ B) * O * (piKronecker (fun _ : Fin k ↦ B))ᴴ) *
        (piKronecker (fun _ : Fin k ↦ A))ᴴ := by
  simp only [← piKronecker_mul, piKronecker_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]

private lemma empiricalTensorTwirl_singleQubitClifford_eq (k : ℕ)
    (O : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    empiricalTensorTwirl singleQubitClifford k O =
      empiricalTensorTwirl cliffordSix k (empiricalTensorTwirl pauliFour k O) := by
  rw [empiricalTensorTwirl_def pauliFour k O, empiricalTensorTwirl_smul, empiricalTensorTwirl_def,
    empiricalTensorTwirl_def, card_singleQubitClifford, card_cliffordSix, card_pauliFour,
    singleQubitClifford, cliffordSix, pauliFour, Finset.sum_map, Finset.sum_map, Finset.sum_map,
    Fintype.sum_prod_type]
  simp only [Function.Embedding.coeFn_mk, cliffordGate, piKronecker_conj_mul, Finset.mul_sum,
    Finset.sum_mul, smul_smul]; congr 1; norm_num

private lemma pauliGate_piKronecker_conj_pauliString {k : ℕ} (p : Fin 4) (s : Fin k → Fin 4) :
    piKronecker (fun _ : Fin k ↦ pauliGate p) * pauliString s *
        (piKronecker (fun _ : Fin k ↦ pauliGate p))ᴴ =
      (∏ r : Fin k, pauliSign p (s r)) • pauliString s := by
  rw [pauliString, piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul,
    show (fun r : Fin k ↦ pauliGate p * pauliBasis (s r) * (pauliGate p)ᴴ) =
        fun r : Fin k ↦ pauliSign p (s r) • pauliBasis (s r) from
      funext fun r ↦ pauliGate_conj_pauliBasis p (s r), piKronecker_smul]

private lemma prod_pauliSign_dichotomy {k : ℕ} (p : Fin 4) (s : Fin k → Fin 4) :
    (∏ r : Fin k, pauliSign p (s r)) = 1 ∨ (∏ r : Fin k, pauliSign p (s r)) = -1 :=
  mul_self_eq_one_iff.mp (by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun r _ ↦ pauliSign_sq p (s r))

private lemma empiricalTensorTwirl_pauliFour_pauliString {k : ℕ} (s : Fin k → Fin 4) :
    empiricalTensorTwirl pauliFour k (pauliString s) =
      ((4 : ℂ)⁻¹ * ((1 + ∏ r : Fin k, pauliSign 1 (s r)) *
        (1 + ∏ r : Fin k, pauliSign 2 (s r)))) • pauliString s := by
  rw [empiricalTensorTwirl_def, card_pauliFour, pauliFour, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pauliGate_piKronecker_conj_pauliString,
    ← Finset.sum_smul, smul_smul, Fin.sum_univ_four]
  have h0 : (∏ r : Fin k, pauliSign 0 (s r)) = 1 := by simp [pauliSign_zero_left]
  have h3 : (∏ r : Fin k, pauliSign 3 (s r)) =
      (∏ r : Fin k, pauliSign 1 (s r)) * (∏ r : Fin k, pauliSign 2 (s r)) := by
    simp_rw [pauliSign_three_left, Finset.prod_mul_distrib]
  rw [h0, h3]; congr 1; norm_num; ring

private lemma haarTensorTwirl_pauliString_eq_zero_of_sign_neg {k : ℕ} {p : Fin 4}
    {s : Fin k → Fin 4} (hp : (∏ r : Fin k, pauliSign p (s r)) = -1) :
    haarTensorTwirl k (pauliString s) = 0 := by
  have hinv := haarTensorTwirl_unitary_piKronecker_conj k (pauliString s)
    (pauliGate_mem_unitaryGroup p)
  rw [pauliGate_piKronecker_conj_pauliString, hp, haarTensorTwirl_smul, neg_one_smul] at hinv
  have h2 : (2 : ℂ) • haarTensorTwirl k (pauliString s) = 0 := by
    rw [two_smul]; nth_rw 1 [← hinv]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private def permMatrix (π : Equiv.Perm (Fin 3)) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ if σ = τ ∘ π then 1 else 0

private lemma piKronecker_mul_permMatrix (V : Matrix (Fin 2) (Fin 2) ℂ) (π : Equiv.Perm (Fin 3)) :
    piKronecker (fun _ : Fin 3 ↦ V) * permMatrix π =
      permMatrix π * piKronecker (fun _ : Fin 3 ↦ V) := by
  ext σ τ
  simp only [Matrix.mul_apply, permMatrix, of_apply, piKronecker_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  have hiff (ρ : Fin 3 → Fin 2) : (σ = ρ ∘ π) ↔ ρ = σ ∘ π.symm :=
    ⟨fun h ↦ by subst h; ext r; simp, fun h ↦ by subst h; ext r; simp⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (τ ∘ π), Finset.sum_ite_eq' Finset.univ (σ ∘ π.symm)]
  simp only [Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp π fun r ↦ V (σ (π.symm r)) (τ r)

private lemma haarTensorTwirl_permMatrix (π : Equiv.Perm (Fin 3)) :
    haarTensorTwirl 3 (permMatrix π) = permMatrix π := by
  rw [haarTensorTwirl_def]
  have hcongr : (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      piKronecker (fun _ : Fin 3 ↦ (U : Matrix (Fin 2) (Fin 2) ℂ)) * permMatrix π *
        (piKronecker (fun _ : Fin 3 ↦ (U : Matrix (Fin 2) (Fin 2) ℂ)))ᴴ) =
      fun _ ↦ permMatrix π := by
    funext U
    have hUU : (fun _ : Fin 3 ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = fun _ ↦ 1 :=
      funext fun _ ↦ by
        rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem U.property
    rw [piKronecker_mul_permMatrix, Matrix.mul_assoc, piKronecker_conjTranspose, piKronecker_mul,
      hUU, piKronecker_one, Matrix.mul_one]
  rw [hcongr, MeasureTheory.integral_const]; simp

private def pairString (r₀ i : Fin 3) : Fin 3 → Fin 4 := fun r ↦ if r = r₀ then 0 else i.succ

private def otherSwap : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 1 2 | 1 => Equiv.swap 0 2 | 2 => Equiv.swap 0 1

private def pairSum (r₀ : Fin 3) : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  ∑ j : Fin 3, pauliString (pairString r₀ j)

private lemma sum_pauliTraceless_mul_entry (a₁ b₁ a₂ b₂ : Fin 2) :
    (∑ j : Fin 3, pauliTraceless j a₁ b₁ * pauliTraceless j a₂ b₂) =
      2 * (if a₁ = b₂ ∧ a₂ = b₁ then (1 : ℂ) else 0) -
        (if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0) := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Fin.sum_univ_three, pauliTraceless, pauliBasis, qubitPauliX, qubitPauliZ] <;>
    norm_num [Complex.I_sq]

private lemma fun_fin_three_eq_iff {α : Type*} (f g : Fin 3 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ by ext r; fin_cases r <;> assumption⟩

private lemma pairSum_eq_permMatrix (r₀ : Fin 3) :
    pairSum r₀ = (2 : ℂ) • permMatrix (otherSwap r₀) - 1 := by
  ext σ τ; rw [pairSum, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp only [permMatrix, of_apply, Matrix.one_apply, fun_fin_three_eq_iff, Function.comp_apply,
    smul_eq_mul, pauliString, piKronecker_apply, Fin.prod_univ_three]
  rcases (by fin_cases r₀ <;> decide : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2) with rfl | rfl | rfl
  · have hp (j : Fin 3) :
        pauliBasis (pairString 0 j 0) (σ 0) (τ 0) * pauliBasis (pairString 0 j 1) (σ 1) (τ 1) *
          pauliBasis (pairString 0 j 2) (σ 2) (τ 2) =
        (if σ 0 = τ 0 then 1 else 0) *
          (pauliTraceless j (σ 1) (τ 1) * pauliTraceless j (σ 2) (τ 2)) := by
      simp [pairString, pauliBasis_zero, Matrix.one_apply, pauliTraceless]
    simp_rw [hp, ← Finset.mul_sum, sum_pauliTraceless_mul_entry, otherSwap, swap_one_two_zero,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases h0 : σ 0 = τ 0 <;> simp [h0]
  · have hp (j : Fin 3) :
        pauliBasis (pairString 1 j 0) (σ 0) (τ 0) * pauliBasis (pairString 1 j 1) (σ 1) (τ 1) *
          pauliBasis (pairString 1 j 2) (σ 2) (τ 2) =
        (if σ 1 = τ 1 then 1 else 0) *
          (pauliTraceless j (σ 0) (τ 0) * pauliTraceless j (σ 2) (τ 2)) := by
      simp [pairString, pauliBasis_zero, Matrix.one_apply, pauliTraceless]
    simp_rw [hp, ← Finset.mul_sum, sum_pauliTraceless_mul_entry, otherSwap, swap_zero_two_one,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases h1 : σ 1 = τ 1 <;> simp [h1]
  · have hp (j : Fin 3) :
        pauliBasis (pairString 2 j 0) (σ 0) (τ 0) * pauliBasis (pairString 2 j 1) (σ 1) (τ 1) *
          pauliBasis (pairString 2 j 2) (σ 2) (τ 2) =
        (if σ 2 = τ 2 then 1 else 0) *
          (pauliTraceless j (σ 0) (τ 0) * pauliTraceless j (σ 1) (τ 1)) := by
      simp [pairString, pauliBasis_zero, Matrix.one_apply, pauliTraceless]
    simp_rw [hp, ← Finset.mul_sum, sum_pauliTraceless_mul_entry, otherSwap, swap_zero_one_two,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases h2 : σ 2 = τ 2 <;> simp [h2]

private lemma haarTensorTwirl_pairSum (r₀ : Fin 3) :
    haarTensorTwirl 3 (pairSum r₀) = pairSum r₀ := by
  have hsub : (2 : ℂ) • permMatrix (otherSwap r₀) - 1 =
      (2 : ℂ) • permMatrix (otherSwap r₀) + (-1 : ℂ) • (1 : Matrix _ _ ℂ) := by
    simp [sub_eq_add_neg]
  rw [pairSum_eq_permMatrix, hsub, haarTensorTwirl_add, haarTensorTwirl_smul,
    haarTensorTwirl_smul, haarTensorTwirl_permMatrix, haarTensorTwirl_one]

private lemma cliffordCoset_conj_pairString (c : Fin 6) (r₀ i : Fin 3) :
    piKronecker (fun _ : Fin 3 ↦ cliffordCoset c) * pauliString (pairString r₀ i) *
        (piKronecker (fun _ : Fin 3 ↦ cliffordCoset c))ᴴ =
      pauliString (pairString r₀ (cliffordPerm c i)) := by
  rw [pauliString, pauliString, piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul]
  have hfun :
      (fun r : Fin 3 ↦ cliffordCoset c * pauliBasis (pairString r₀ i r) * (cliffordCoset c)ᴴ) =
        fun r : Fin 3 ↦ (if r = r₀ then (1 : ℂ) else cliffordSign c i) •
          pauliBasis (pairString r₀ (cliffordPerm c i) r) := by
    funext r; by_cases hr : r = r₀
    · simp only [pairString, hr, ↓reduceIte, pauliBasis, Matrix.mul_one, one_smul]
      rw [← star_eq_conjTranspose]
      exact Unitary.mul_star_self_of_mem (cliffordCoset_mem_unitaryGroup c)
    · simp only [pairString, hr, ↓reduceIte]; exact (isSignedPauliPerm_cliffordCoset c).conj i
  have hprod : (∏ r : Fin 3, if r = r₀ then (1 : ℂ) else cliffordSign c i) = 1 := by
    have hsq := (isSignedPauliPerm_cliffordCoset c).sq i
    fin_cases r₀ <;> simp [Fin.prod_univ_three, hsq]
  rw [hfun, piKronecker_smul, hprod, one_smul]

private lemma empiricalTensorTwirl_cliffordSix_pairString (r₀ i : Fin 3) :
    empiricalTensorTwirl cliffordSix 3 (pauliString (pairString r₀ i)) =
      (3 : ℂ)⁻¹ • pairSum r₀ := by
  rw [empiricalTensorTwirl_def, card_cliffordSix, cliffordSix, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, cliffordCoset_conj_pairString]
  have hsum :
      (∑ c : Fin 6, pauliString (pairString r₀ (cliffordPerm c i))) = (2 : ℂ) • pairSum r₀ := by
    fin_cases i <;> simp [pairSum, Fin.sum_univ_six, Fin.sum_univ_three, cliffordPerm,
      swap_zero_one_two, swap_zero_two_one, two_smul] <;> abel
  rw [hsum, smul_smul]; norm_num

private lemma haarTensorTwirl_pairString (r₀ i : Fin 3) :
    haarTensorTwirl 3 (pauliString (pairString r₀ i)) = (3 : ℂ)⁻¹ • pairSum r₀ := by
  have heq0 (j : Fin 3) : haarTensorTwirl 3 (pauliString (pairString r₀ j)) =
      haarTensorTwirl 3 (pauliString (pairString r₀ 0)) := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 6, cliffordPerm c 0 = j := by
      fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    rw [← hc, ← cliffordCoset_conj_pairString c r₀ 0]
    exact haarTensorTwirl_unitary_piKronecker_conj 3 _ (cliffordCoset_mem_unitaryGroup c)
  have hsum : haarTensorTwirl 3 (pairSum r₀) =
      (3 : ℂ) • haarTensorTwirl 3 (pauliString (pairString r₀ 0)) := by
    rw [pairSum, Fin.sum_univ_three, haarTensorTwirl_add, haarTensorTwirl_add, heq0 1, heq0 2]
    module
  rw [heq0 i]; rw [haarTensorTwirl_pairSum] at hsum
  calc haarTensorTwirl 3 (pauliString (pairString r₀ 0))
      = (3 : ℂ)⁻¹ • (3 : ℂ) • haarTensorTwirl 3 (pauliString (pairString r₀ 0)) := by
        rw [smul_smul]; norm_num
    _ = (3 : ℂ)⁻¹ • pairSum r₀ := by rw [← hsum]

private def permString (π : Equiv.Perm (Fin 3)) : Fin 3 → Fin 4 := fun r ↦ (π r).succ

private def altPauliThree : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) • pauliString (permString π)

private def cycle012 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

private def cycle021 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2

private def realTracelessInt : Fin 3 → Fin 2 → Fin 2 → ℤ
  | 0 => ![![0, 1], ![1, 0]] | 1 => ![![1, 0], ![0, -1]] | 2 => ![![0, -1], ![1, 0]]

private lemma pauliTraceless_apply (i : Fin 3) (a b : Fin 2) :
    pauliTraceless i a b = (if i = 2 then Complex.I else 1) * (realTracelessInt i a b : ℂ) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [pauliTraceless, pauliBasis, realTracelessInt, qubitPauliX, qubitPauliZ,
      vecHead, vecTail]

private lemma pauliString_permString_apply (π : Equiv.Perm (Fin 3)) (σ τ : Fin 3 → Fin 2) :
    pauliString (permString π) σ τ =
      Complex.I * ↑(realTracelessInt (π 0) (σ 0) (τ 0) *
        realTracelessInt (π 1) (σ 1) (τ 1) * realTracelessInt (π 2) (σ 2) (τ 2)) := by
  have htr (r : Fin 3) : pauliBasis (permString π r) (σ r) (τ r) =
      (if π r = 2 then Complex.I else 1) * (realTracelessInt (π r) (σ r) (τ r) : ℂ) :=
    pauliTraceless_apply (π r) (σ r) (τ r)
  simp only [pauliString, piKronecker_apply, htr, Finset.prod_mul_distrib]
  have hI : (∏ r : Fin 3, if π r = 2 then Complex.I else 1) = Complex.I := by
    rw [Equiv.prod_comp π fun i : Fin 3 ↦ if i = 2 then Complex.I else 1]; simp
  rw [hI]; simp [Fin.prod_univ_three]

private lemma altPauliThree_int_eq :
    ∀ a₀ a₁ a₂ b₀ b₁ b₂ : Fin 2,
      (∑ c : Fin 6, (Equiv.Perm.sign (cliffordPerm c) : ℤ) *
        (realTracelessInt (cliffordPerm c 0) a₀ b₀ *
          realTracelessInt (cliffordPerm c 1) a₁ b₁ *
          realTracelessInt (cliffordPerm c 2) a₂ b₂)) =
      2 * ((if a₀ = b₁ ∧ a₁ = b₂ ∧ a₂ = b₀ then 1 else 0) -
           (if a₀ = b₂ ∧ a₁ = b₀ ∧ a₂ = b₁ then 1 else 0)) := by decide

private lemma altPauliThree_eq_permMatrix :
    altPauliThree = (2 * Complex.I) • (permMatrix cycle012 - permMatrix cycle021) := by
  ext σ τ
  have hsum : altPauliThree = ∑ c : Fin 6,
      ((Equiv.Perm.sign (cliffordPerm c) : ℤ) : ℂ) •
        pauliString (permString (cliffordPerm c)) := by
    simpa [altPauliThree, cliffordPermEquiv_apply] using
      (Equiv.sum_comp cliffordPermEquiv fun π ↦
        ((Equiv.Perm.sign π : ℤ) : ℂ) • pauliString (permString π)).symm
  have hc12 : cycle012 0 = 1 ∧ cycle012 1 = 2 ∧ cycle012 2 = 0 := by decide
  have hc21 : cycle021 0 = 2 ∧ cycle021 1 = 0 ∧ cycle021 2 = 1 := by decide
  rw [hsum, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pauliString_permString_apply,
    Int.cast_mul, permMatrix, of_apply, fun_fin_three_eq_iff, Function.comp_apply, hc12.1,
    hc12.2.1, hc12.2.2, hc21.1, hc21.2.1, hc21.2.2]
  have hint := congr_arg (Int.cast (R := ℂ))
    (altPauliThree_int_eq (σ 0) (σ 1) (σ 2) (τ 0) (τ 1) (τ 2))
  push_cast at hint
  calc (∑ c : Fin 6, ((Equiv.Perm.sign (cliffordPerm c) : ℤ) : ℂ) *
          (Complex.I * ((realTracelessInt (cliffordPerm c 0) (σ 0) (τ 0) : ℂ) *
            (realTracelessInt (cliffordPerm c 1) (σ 1) (τ 1) : ℂ) *
            (realTracelessInt (cliffordPerm c 2) (σ 2) (τ 2) : ℂ))))
      = Complex.I * ∑ c : Fin 6, ((Equiv.Perm.sign (cliffordPerm c) : ℤ) : ℂ) *
          ((realTracelessInt (cliffordPerm c 0) (σ 0) (τ 0) : ℂ) *
            (realTracelessInt (cliffordPerm c 1) (σ 1) (τ 1) : ℂ) *
            (realTracelessInt (cliffordPerm c 2) (σ 2) (τ 2) : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * Complex.I * ((if σ 0 = τ 1 ∧ σ 1 = τ 2 ∧ σ 2 = τ 0 then 1 else 0) -
          if σ 0 = τ 2 ∧ σ 1 = τ 0 ∧ σ 2 = τ 1 then 1 else 0) := by rw [hint]; ring

private lemma haarTensorTwirl_altPauliThree :
    haarTensorTwirl 3 altPauliThree = altPauliThree := by
  have hrw : (2 * Complex.I) • (permMatrix cycle012 - permMatrix cycle021) =
      (2 * Complex.I) • permMatrix cycle012 +
        (-(2 * Complex.I)) • permMatrix cycle021 := by module
  rw [altPauliThree_eq_permMatrix, hrw, haarTensorTwirl_add, haarTensorTwirl_smul,
    haarTensorTwirl_smul, haarTensorTwirl_permMatrix, haarTensorTwirl_permMatrix]

private lemma cliffordCoset_conj_permString (c : Fin 6) (π₀ : Equiv.Perm (Fin 3)) :
    piKronecker (fun _ : Fin 3 ↦ cliffordCoset c) * pauliString (permString π₀) *
        (piKronecker (fun _ : Fin 3 ↦ cliffordCoset c))ᴴ =
      ((Equiv.Perm.sign (cliffordPerm c) : ℤ) : ℂ) •
        pauliString (permString (cliffordPerm c * π₀)) := by
  have hfun :
      (fun r : Fin 3 ↦ cliffordCoset c * pauliBasis (permString π₀ r) * (cliffordCoset c)ᴴ) =
        fun r ↦ cliffordSign c (π₀ r) • pauliBasis (permString (cliffordPerm c * π₀) r) :=
    funext fun r ↦ (isSignedPauliPerm_cliffordCoset c).conj (π₀ r)
  rw [pauliString, pauliString, piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul,
    hfun, piKronecker_smul, Equiv.prod_comp π₀ fun i ↦ cliffordSign c i,
    (isSignedPauliPerm_cliffordCoset c).prod_eq_sign]

private lemma sign_cast_sq (π : Equiv.Perm (Fin 3)) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private lemma empiricalTensorTwirl_cliffordSix_permString (π₀ : Equiv.Perm (Fin 3)) :
    empiricalTensorTwirl cliffordSix 3 (pauliString (permString π₀)) =
      (6 : ℂ)⁻¹ • ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • altPauliThree := by
  rw [empiricalTensorTwirl_def, card_cliffordSix, cliffordSix, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, cliffordCoset_conj_permString]
  have hsum1 : (∑ c : Fin 6, ((Equiv.Perm.sign (cliffordPerm c) : ℤ) : ℂ) •
        pauliString (permString (cliffordPerm c * π₀))) =
      ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • pauliString (permString (σ * π₀)) := by
    simpa [cliffordPermEquiv_apply] using Equiv.sum_comp cliffordPermEquiv fun σ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • pauliString (permString (σ * π₀))
  let mulRightEquiv : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
    ⟨fun σ ↦ σ * π₀, fun σ ↦ σ * π₀⁻¹, fun σ ↦ mul_inv_cancel_right σ π₀,
      fun σ ↦ inv_mul_cancel_right σ π₀⟩
  have hsum2 : (∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • pauliString (permString (σ * π₀))) =
      ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • altPauliThree := by
    rw [altPauliThree, Finset.smul_sum, ← Equiv.sum_comp mulRightEquiv fun τ ↦
      ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • ((Equiv.Perm.sign τ : ℤ) : ℂ) • pauliString (permString τ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) • pauliString (permString (σ * π₀)) =
      ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • ((Equiv.Perm.sign (σ * π₀) : ℤ) : ℂ) •
        pauliString (permString (σ * π₀))
    rw [map_mul, Units.val_mul, Int.cast_mul, smul_smul]; congr 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with h | h <;> simp [h]
  rw [hsum1, hsum2]; norm_num

private lemma haarTensorTwirl_permString (π₀ : Equiv.Perm (Fin 3)) :
    haarTensorTwirl 3 (pauliString (permString π₀)) =
      (6 : ℂ)⁻¹ • ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • altPauliThree := by
  have hrel (σ : Equiv.Perm (Fin 3)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • haarTensorTwirl 3 (pauliString (permString σ)) =
        haarTensorTwirl 3 (pauliString (permString 1)) := by
    let c := cliffordPermEquiv.symm σ
    have hc : cliffordPerm c = σ := cliffordPermEquiv.apply_symm_apply σ
    have hinv := haarTensorTwirl_unitary_piKronecker_conj 3 (pauliString (permString 1))
      (cliffordCoset_mem_unitaryGroup c)
    rw [cliffordCoset_conj_permString, mul_one, hc, haarTensorTwirl_smul] at hinv; exact hinv
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hsum : haarTensorTwirl 3 altPauliThree =
      (6 : ℂ) • haarTensorTwirl 3 (pauliString (permString 1)) := by
    rw [altPauliThree, map_sum_of_add _ (haarTensorTwirl_zero 3) (haarTensorTwirl_add 3)]
    simp_rw [haarTensorTwirl_smul, hrel, Finset.sum_const, Finset.card_univ, hcard,
      ← Nat.cast_smul_eq_nsmul ℂ]; norm_num
  rw [haarTensorTwirl_altPauliThree] at hsum
  have hid : haarTensorTwirl 3 (pauliString (permString 1)) = (6 : ℂ)⁻¹ • altPauliThree := by
    rw [hsum, smul_smul]; norm_num
  calc haarTensorTwirl 3 (pauliString (permString π₀))
      = ((Equiv.Perm.sign π₀ : ℤ) : ℂ) •
          (((Equiv.Perm.sign π₀ : ℤ) : ℂ) • haarTensorTwirl 3 (pauliString (permString π₀))) := by
        rw [smul_smul, sign_cast_sq, one_smul]
    _ = ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • haarTensorTwirl 3 (pauliString (permString 1)) := by
        rw [hrel π₀]
    _ = (6 : ℂ)⁻¹ • ((Equiv.Perm.sign π₀ : ℤ) : ℂ) • altPauliThree := by rw [hid, smul_comm]

private lemma classify_pauli_invariant_string_int :
    ∀ a₀ a₁ a₂ : Fin 4,
      pauliSignInt 1 a₀ * pauliSignInt 1 a₁ * pauliSignInt 1 a₂ = 1 →
      pauliSignInt 2 a₀ * pauliSignInt 2 a₁ * pauliSignInt 2 a₂ = 1 →
      (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0) ∨
        (∃ r₀ i : Fin 3, ![a₀, a₁, a₂] = pairString r₀ i) ∨
        (∃ c : Fin 6, ![a₀, a₁, a₂] = permString (cliffordPerm c)) := by decide

private lemma classify_pauli_invariant_string {s : Fin 3 → Fin 4}
    (h1 : (∏ r : Fin 3, pauliSign 1 (s r)) = 1) (h2 : (∏ r : Fin 3, pauliSign 2 (s r)) = 1) :
    s = (fun _ ↦ 0) ∨ (∃ r₀ i : Fin 3, s = pairString r₀ i) ∨
      (∃ π : Equiv.Perm (Fin 3), s = permString π) := by
  have hs : s = ![s 0, s 1, s 2] := by ext r; fin_cases r <;> rfl
  have h1' : pauliSignInt 1 (s 0) * pauliSignInt 1 (s 1) * pauliSignInt 1 (s 2) = 1 :=
    Int.cast_injective (α := ℂ) (by simpa [Fin.prod_univ_three, pauliSign, mul_assoc] using h1)
  have h2' : pauliSignInt 2 (s 0) * pauliSignInt 2 (s 1) * pauliSignInt 2 (s 2) = 1 :=
    Int.cast_injective (α := ℂ) (by simpa [Fin.prod_univ_three, pauliSign, mul_assoc] using h2)
  rcases classify_pauli_invariant_string_int (s 0) (s 1) (s 2) h1' h2' with
    ⟨hz0, hz1, hz2⟩ | ⟨r₀, i, hp⟩ | ⟨c, hp⟩
  · left; ext r; fin_cases r <;> simp [hz0, hz1, hz2]
  · exact Or.inr (Or.inl ⟨r₀, i, hs.trans hp⟩)
  · exact Or.inr (Or.inr ⟨cliffordPerm c, hs.trans hp⟩)

private lemma empiricalTensorTwirl_singleQubitClifford_three_pauliString (s : Fin 3 → Fin 4) :
    empiricalTensorTwirl singleQubitClifford 3 (pauliString s) =
      haarTensorTwirl 3 (pauliString s) := by
  rw [empiricalTensorTwirl_singleQubitClifford_eq, empiricalTensorTwirl_pauliFour_pauliString]
  rcases prod_pauliSign_dichotomy 1 s with h1 | h1
  · rcases prod_pauliSign_dichotomy 2 s with h2 | h2
    · rw [h1, h2]; norm_num
      rcases classify_pauli_invariant_string h1 h2 with rfl | ⟨r₀, i, rfl⟩ | ⟨π, rfl⟩
      · have hone : pauliString (fun _ : Fin 3 ↦ (0 : Fin 4)) = 1 := by
          simp [pauliString, pauliBasis, piKronecker_one]
        rw [hone, haarTensorTwirl_one, empiricalTensorTwirl_def, card_cliffordSix, cliffordSix,
          Finset.sum_map]
        have hunit (c : Fin 6) : piKronecker (fun _ : Fin 3 ↦ cliffordCoset c) * 1 *
            (piKronecker (fun _ : Fin 3 ↦ cliffordCoset c))ᴴ = 1 := by
          have hc : (fun _ : Fin 3 ↦ cliffordCoset c * (cliffordCoset c)ᴴ) = fun _ ↦ 1 :=
            funext fun _ ↦ by
              rw [← star_eq_conjTranspose]
              exact Unitary.mul_star_self_of_mem (cliffordCoset_mem_unitaryGroup c)
          rw [Matrix.mul_one, piKronecker_conjTranspose, piKronecker_mul, hc, piKronecker_one]
        simp_rw [Function.Embedding.coeFn_mk, hunit, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
      · rw [empiricalTensorTwirl_cliffordSix_pairString, haarTensorTwirl_pairString]
      · rw [empiricalTensorTwirl_cliffordSix_permString, haarTensorTwirl_permString]
    · rw [h2]; norm_num [haarTensorTwirl_pauliString_eq_zero_of_sign_neg h2]
  · rw [h1]; norm_num [haarTensorTwirl_pauliString_eq_zero_of_sign_neg h1]

/-- **Single-qubit Clifford `3`-design theorem:** the 24-element projective single-qubit Clifford
ensemble `singleQubitClifford` is an exact unitary `3`-design on `Fin 2`. -/
theorem isUnitaryDesign_three_singleQubitClifford :
    IsUnitaryDesign 3 singleQubitClifford := by
  rw [isUnitaryDesign_def]
  exact ⟨singleQubitClifford_nonempty, singleQubitClifford_subset_unitaryGroup,
    eq_of_pauliString_eq empiricalTensorTwirl_singleQubitClifford_three_pauliString⟩

/-- The 24-element projective single-qubit Clifford ensemble `singleQubitClifford` is a unitary
`2`-design on `Fin 2`. -/
theorem isUnitaryDesign_two_singleQubitClifford :
    IsUnitaryDesign 2 singleQubitClifford :=
  isUnitaryDesign_three_singleQubitClifford.two_of_three

/-- The 24-element projective single-qubit Clifford ensemble `singleQubitClifford` is a unitary
`1`-design on `Fin 2`. -/
theorem isUnitaryDesign_one_singleQubitClifford :
    IsUnitaryDesign 1 singleQubitClifford :=
  isUnitaryDesign_two_singleQubitClifford.one_of_two

end Matrix
