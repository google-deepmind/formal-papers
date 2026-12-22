module

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import TauCeti.InformationTheory.Coding.Binary.Basic

import Mathlib.LinearAlgebra.Trace

/-!
# Multi-Qubit Pauli Operators, Symplectic Algebra, and Quantum Stabilizer Codes

Canonical $n$-qubit (`ι`-qubit) Pauli matrices and operators built from `Matrix.weylHeisenberg`
(`p = 2`) and `Matrix.piKronecker`, together with the binary symplectic pairing, the `n`-qubit
Pauli group `Matrix.pauliGroup`, Pauli weights, stabilizer subgroups, stabilizer codespaces and
projectors, normalizers, Knill–Laflamme error-detection orthogonality, stabilizer minimum
distance, and the concrete `[[3, 1, 1]]` bit-flip stabilizer code witness.

## References

* Jefrin Sharmitha Prabhu, Abhinav Vaishya, Shobhit Bhatnagar, Aryaman Manish Kolhe, V. Lalitha,
  et al., *On the Efficacy of the Peeling Decoder for the Quantum Expander Code*,
  arXiv:2504.21845 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Prime-two Weyl–Heisenberg specialization and single-qubit Pauli matrices -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_10 : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmod2_11 : (1 : ZMod 2) + 1 = 0 := by decide

@[simp] theorem rootOfUnity_zmod_two_one : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := by
  rw [WeylHeisenberg.rootOfUnity_def, zmod2_val_one,
    show (2 : ℂ) * Real.pi * Complex.I * (1 : ℕ) / (2 : ℕ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]

theorem rootOfUnity_zmod_two (x : ZMod 2) : WeylHeisenberg.rootOfUnity x = (-1 : ℂ) ^ x.val := by
  rcases zmod2_cases x with rfl | rfl <;> simp [zmod2_val_one]

/-- Single-qubit Pauli identity matrix `I`. -/
noncomputable def pauliI : Matrix (ZMod 2) (ZMod 2) ℂ := weylHeisenberg 0 0

/-- Single-qubit Pauli bit-flip matrix `X`. -/
noncomputable def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ := weylHeisenberg 1 0

/-- Single-qubit Pauli phase-flip matrix `Z`. -/
noncomputable def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ := weylHeisenberg 0 1

/-- Single-qubit Pauli `Y = i X Z` matrix. -/
noncomputable def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ := Complex.I • (pauliX * pauliZ)

@[simp] theorem pauliI_eq_one : pauliI = 1 := weylHeisenberg_zero_zero

theorem pauliY_def : pauliY = Complex.I • (pauliX * pauliZ) := rfl

theorem pauliY_eq_I_smul_weylHeisenberg :
    pauliY = Complex.I • weylHeisenberg (1 : ZMod 2) 1 := by
  rw [pauliY_def, pauliX, pauliZ, weylHeisenberg_mul]; simp

@[grind =] theorem pauliI_apply (y x : ZMod 2) :
    pauliI y x = if y = x then 1 else 0 := by simp [Matrix.one_apply]

@[simp, grind =] theorem pauliX_apply (y x : ZMod 2) :
    pauliX y x = if y = x + 1 then 1 else 0 := by simp [pauliX]

@[simp, grind =] theorem pauliZ_apply (y x : ZMod 2) :
    pauliZ y x = if y = x then (-1 : ℂ) ^ x.val else 0 := by simp [pauliZ, rootOfUnity_zmod_two]

@[simp, grind =] theorem pauliY_apply (y x : ZMod 2) :
    pauliY y x = if y = x + 1 then Complex.I * (-1 : ℂ) ^ x.val else 0 := by
  rw [pauliY_eq_I_smul_weylHeisenberg, Matrix.smul_apply, weylHeisenberg_apply]
  split_ifs <;> simp [rootOfUnity_zmod_two]

theorem pauliI_entries : pauliI 0 0 = 1 ∧ pauliI 0 1 = 0 ∧ pauliI 1 0 = 0 ∧ pauliI 1 1 = 1 := by
  simp

theorem pauliX_entries : pauliX 0 0 = 0 ∧ pauliX 0 1 = 1 ∧ pauliX 1 0 = 1 ∧ pauliX 1 1 = 0 := by
  simp [zmod2_11]

theorem pauliZ_entries : pauliZ 0 0 = 1 ∧ pauliZ 0 1 = 0 ∧ pauliZ 1 0 = 0 ∧ pauliZ 1 1 = -1 := by
  simp [zmod2_val_one]

theorem pauliY_entries :
    pauliY 0 0 = 0 ∧ pauliY 0 1 = -Complex.I ∧ pauliY 1 0 = Complex.I ∧ pauliY 1 1 = 0 := by
  simp [zmod2_11, zmod2_val_one]

@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, weylHeisenberg_mul]; simp [zmod2_11]

@[simp] theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, weylHeisenberg_mul]; simp [zmod2_11]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  rw [pauliZ, pauliX, weylHeisenberg_mul, weylHeisenberg_mul]; simp [add_comm (0 : ZMod 2) 1]

@[simp] theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY_def, smul_mul_smul_comm, Complex.I_mul_I, ← Matrix.mul_assoc,
    Matrix.mul_assoc pauliX pauliZ pauliX, pauliZ_mul_pauliX, mul_neg, neg_mul, neg_smul,
    one_smul, neg_neg, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul, pauliZ_mul_self]

/-- Hermitian single-qubit Pauli matrix: `(0,0)↦I, (1,0)↦X, (0,1)↦Z, (1,1)↦Y`. -/
noncomputable def pauliHermSingle (u v : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (Complex.I ^ (u * v).val) • weylHeisenberg u v

@[simp] theorem pauliHermSingle_zero_zero : pauliHermSingle 0 0 = pauliI := by
  simp [pauliHermSingle, pauliI]

@[simp] theorem pauliHermSingle_one_zero : pauliHermSingle 1 0 = pauliX := by
  simp [pauliHermSingle, pauliX]

@[simp] theorem pauliHermSingle_zero_one : pauliHermSingle 0 1 = pauliZ := by
  simp [pauliHermSingle, pauliZ]

@[simp] theorem pauliHermSingle_one_one : pauliHermSingle 1 1 = pauliY := by
  simp [pauliHermSingle, pauliY_eq_I_smul_weylHeisenberg, zmod2_val_one]

@[simp] theorem pauliHermSingle_mul_self (u v : ZMod 2) :
    pauliHermSingle u v * pauliHermSingle u v = 1 := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> simp

@[simp] theorem pauliHermSingle_eq_one_iff (u v : ZMod 2) :
    pauliHermSingle u v = 1 ↔ u = 0 ∧ v = 0 := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · refine ⟨fun h ↦ absurd (congr_fun₂ h 1 1) ?_, fun h ↦ absurd h.2 zmod2_10⟩
    rw [pauliHermSingle_zero_one, pauliZ_entries.2.2.2]; norm_num
  · refine ⟨fun h ↦ absurd (congr_fun₂ h 0 1) ?_, fun h ↦ absurd h.1 zmod2_10⟩
    rw [pauliHermSingle_one_zero, pauliX_entries.2.1]; norm_num
  · refine ⟨fun h ↦ absurd (congr_fun₂ h 0 1) ?_, fun h ↦ absurd h.1 zmod2_10⟩
    rw [pauliHermSingle_one_one, pauliY_entries.2.1]; simp [Complex.I_ne_zero]

end Matrix

/-! ### 2. Binary symplectic pairing and symplectic Pauli weight -/

namespace QuantumCode

open _root_.Matrix

variable {ι : Type*} [Fintype ι]

/-- Standard binary symplectic inner product `a ⬝ᵥ b' + b ⬝ᵥ a'`. -/
def symplecticPairing (a b a' b' : ι → ZMod 2) : ZMod 2 := a ⬝ᵥ b' + b ⬝ᵥ a'

theorem symplecticPairing_def (a b a' b' : ι → ZMod 2) :
    symplecticPairing a b a' b' = a ⬝ᵥ b' + b ⬝ᵥ a' := rfl

@[simp, grind =] theorem symplecticPairing_zero_left (a' b' : ι → ZMod 2) :
    symplecticPairing 0 0 a' b' = 0 := by simp [symplecticPairing_def]

@[simp, grind =] theorem symplecticPairing_zero_right (a b : ι → ZMod 2) :
    symplecticPairing a b 0 0 = 0 := by simp [symplecticPairing_def]

@[simp] theorem symplecticPairing_self (a b : ι → ZMod 2) : symplecticPairing a b a b = 0 := by
  rw [symplecticPairing_def, dotProduct_comm b a]; exact CharTwo.add_self_eq_zero _

theorem symplecticPairing_comm (a b a' b' : ι → ZMod 2) :
    symplecticPairing a b a' b' = symplecticPairing a' b' a b := by
  rw [symplecticPairing_def, symplecticPairing_def, dotProduct_comm a b', dotProduct_comm b a',
    add_comm]

theorem symplecticPairing_eq_card_support_inter (a b a' b' : ι → ZMod 2) :
    symplecticPairing a b a' b' = (((Finset.univ.filter fun i ↦ a i ≠ 0 ∧ b' i ≠ 0).card +
      (Finset.univ.filter fun i ↦ b i ≠ 0 ∧ a' i ≠ 0).card : ℕ) : ZMod 2) := by
  rw [symplecticPairing_def, TauCeti.dotProduct_eq_card_support_inter,
    TauCeti.dotProduct_eq_card_support_inter, Nat.cast_add]

theorem symplecticPairing_nondegenerate {a b : ι → ZMod 2}
    (h : ∀ a' b' : ι → ZMod 2, symplecticPairing a b a' b' = 0) : a = 0 ∧ b = 0 := by
  classical
  exact ⟨funext fun i ↦ by simpa [symplecticPairing_def] using h 0 (Pi.single i 1),
    funext fun i ↦ by simpa [symplecticPairing_def] using h (Pi.single i 1) 0⟩

/-- Symplectic Pauli weight `#{i | a i ≠ 0 ∨ b i ≠ 0}` of `(a, b)`. -/
def pauliSymplecticWeight (a b : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0).card

theorem pauliSymplecticWeight_def (a b : ι → ZMod 2) :
    pauliSymplecticWeight a b = (Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0).card := rfl

@[simp, grind =] theorem pauliSymplecticWeight_zero_zero :
    pauliSymplecticWeight (0 : ι → ZMod 2) 0 = 0 := by simp [pauliSymplecticWeight_def]

@[simp] theorem pauliSymplecticWeight_eq_zero_iff (a b : ι → ZMod 2) :
    pauliSymplecticWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [pauliSymplecticWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff, not_or, forall_and]

theorem pauliSymplecticWeight_le_card (a b : ι → ZMod 2) :
    pauliSymplecticWeight a b ≤ Fintype.card ι := Finset.card_filter_le _ _

end QuantumCode

/-! ### 3. Multi-qubit Pauli operators and the `n`-qubit Pauli group -/

namespace Matrix

open QuantumCode

section MultiQubitPauliOp

variable {ι : Type*} [Fintype ι]

private lemma piKronecker_smul {α : ι → Type*} (c : ι → ℂ) (M : ∀ i, Matrix (α i) (α i) ℂ) :
    (piKronecker fun i ↦ c i • M i) = (∏ i : ι, c i) • piKronecker M := by
  ext y x; simp [piKronecker_apply, Finset.prod_mul_distrib]

/-- Canonical `ι`-qubit Pauli operator `⨂_{i : ι} weylHeisenberg (a i) (b i)`. -/
noncomputable def pauliOp (a b : ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  piKronecker fun i ↦ weylHeisenberg (a i) (b i)

theorem pauliOp_def (a b : ι → ZMod 2) :
    pauliOp a b = piKronecker fun i ↦ weylHeisenberg (a i) (b i) := rfl

@[simp, grind =] theorem pauliOp_apply (a b y x : ι → ZMod 2) :
    pauliOp a b y x = if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0 := by
  classical
  rw [pauliOp_def, piKronecker_apply]
  by_cases hy : y = x + a
  · subst hy; simp only [Pi.add_apply, weylHeisenberg_apply, ↓reduceIte,
      WeylHeisenberg.rootOfUnity_prod]; rw [rootOfUnity_zmod_two]; rfl
  · simp only [hy, ↓reduceIte]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [weylHeisenberg_apply, show y i ≠ x i + a i from hi])

@[simp] theorem pauliOp_zero_zero : pauliOp (0 : ι → ZMod 2) 0 = 1 := by simp [pauliOp_def]

private lemma neg_one_pow_zmod_two_add (x y : ZMod 2) :
    (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val = (-1 : ℂ) ^ (x + y).val := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [zmod2_val_one, zmod2_11]

theorem pauliOp_mul [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    pauliOp a b * pauliOp a' b' = (-1 : ℂ) ^ (b ⬝ᵥ a').val • pauliOp (a + a') (b + b') := by
  rw [pauliOp_def, pauliOp_def, piKronecker_mul]; simp_rw [weylHeisenberg_mul]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, rootOfUnity_zmod_two, ← pauliOp_def]
  congr 3; exact dotProduct_comm a' b

theorem pauliOp_mul_comm [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    pauliOp a b * pauliOp a' b' =
      (-1 : ℂ) ^ (symplecticPairing a b a' b').val • (pauliOp a' b' * pauliOp a b) := by
  rw [pauliOp_mul, pauliOp_mul, smul_smul, neg_one_pow_zmod_two_add, add_comm a' a,
    add_comm b' b]
  congr 3; rw [symplecticPairing_def, dotProduct_comm a b', add_comm (b' ⬝ᵥ a) (b ⬝ᵥ a'),
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem pauliOp_conjTranspose (a b : ι → ZMod 2) :
    (pauliOp a b)ᴴ = (-1 : ℂ) ^ (a ⬝ᵥ b).val • pauliOp a b := by
  rw [pauliOp_def, piKronecker_conjTranspose]
  simp_rw [weylHeisenberg_conjTranspose, ZMod.neg_eq_self_mod_two]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, rootOfUnity_zmod_two, ← pauliOp_def]; rfl

theorem pauliOp_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b * pauliOp a b = (-1 : ℂ) ^ (a ⬝ᵥ b).val • 1 := by
  rw [pauliOp_mul, show a + a = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _,
    show b + b = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _, pauliOp_zero_zero,
    dotProduct_comm]

@[simp] theorem pauliOp_conjTranspose_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    (pauliOp a b)ᴴ * pauliOp a b = 1 := by
  rw [pauliOp_def, piKronecker_conjTranspose, piKronecker_mul]; simp

@[simp] theorem pauliOp_mul_conjTranspose_self [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b * (pauliOp a b)ᴴ = 1 := by
  rw [pauliOp_def, piKronecker_conjTranspose, piKronecker_mul]; simp

theorem pauliOp_mem_unitaryGroup [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b ∈ unitaryGroup (ι → ZMod 2) ℂ :=
  mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, pauliOp_mul_conjTranspose_self])

theorem trace_pauliOp [DecidableEq ι] (a b : ι → ZMod 2) :
    (pauliOp a b).trace = if a = 0 ∧ b = 0 then ((2 ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [pauliOp_def, trace_piKronecker]; simp_rw [trace_weylHeisenberg]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [Finset.prod_const]
  · simp only [hab, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.mp (fun (h : ∀ j, a j = 0 ∧ b j = 0) ↦
      hab ⟨funext fun j ↦ (h j).1, funext fun j ↦ (h j).2⟩)
    rw [not_and_or] at hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; rcases hi with h1 | h1 <;> simp [h1]

theorem trace_conjTranspose_pauliOp_mul [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    ((pauliOp a b)ᴴ * pauliOp a' b').trace =
      if a = a' ∧ b = b' then ((2 ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [pauliOp_conjTranspose, smul_mul_assoc, pauliOp_mul, smul_smul,
    neg_one_pow_zmod_two_add, trace_smul, trace_pauliOp]
  have hiff : (a + a' = 0 ∧ b + b' = 0) ↔ (a = a' ∧ b = b') := by
    simp [funext_iff, CharTwo.add_eq_zero]
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩; simp [show a + a = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _,
      show b + b = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _,
      dotProduct_comm b a, CharTwo.add_self_eq_zero]
  · simp [mt hiff.mp h, h]

theorem pauliOp_injective :
    Function.Injective (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp ab.1 ab.2) := by
  classical
  rintro ⟨a, b⟩ ⟨a', b'⟩ heq; dsimp only at heq
  have htr := trace_conjTranspose_pauliOp_mul a b a' b'
  rw [← heq, pauliOp_conjTranspose_mul_self, trace_one, Fintype.card_fun, ZMod.card] at htr
  by_cases h : a = a' ∧ b = b'
  · exact Prod.ext h.1 h.2
  · simp only [h, ↓reduceIte] at htr
    exact absurd htr (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega)))

@[simp] theorem pauliOp_eq_one_iff (a b : ι → ZMod 2) : pauliOp a b = 1 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ Prod.ext_iff.mp (pauliOp_injective (a₁ := (a, b)) (a₂ := (0, 0)) (by simpa using h)),
   fun ⟨ha, hb⟩ ↦ by subst ha hb; exact pauliOp_zero_zero⟩

/-- Bridge between `Matrix.pauliOp` and `Matrix.quditPauli` at `p = 2, F = ZMod 2, I = Unit`. -/
theorem pauliOp_eq_submatrix_quditPauli (a b : ι → ZMod 2) :
    let e : (ι → ZMod 2) ≃ (ι → Unit → ZMod 2) :=
      Equiv.piCongrRight fun _ ↦ (Equiv.funUnique Unit (ZMod 2)).symm
    let α : Module.Basis Unit (ZMod 2) (ZMod 2) := Module.Basis.singleton Unit (ZMod 2)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    pauliOp a b = (quditPauli α α a b).submatrix e e := by
  intro e α; ext y x
  simp only [pauliOp_def, piKronecker_apply, submatrix_apply, quditPauli_apply,
    singleQuditPauli_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.univ_unique, Finset.prod_singleton]; simp [e, α]

/-- Hermitian `ι`-qubit Pauli tensor product `⨂_{i : ι} pauliHermSingle (a i) (b i)`. -/
noncomputable def pauliHermOp (a b : ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  piKronecker fun i ↦ pauliHermSingle (a i) (b i)

theorem pauliHermOp_def (a b : ι → ZMod 2) :
    pauliHermOp a b = piKronecker fun i ↦ pauliHermSingle (a i) (b i) := rfl

theorem pauliHermOp_eq_smul_pauliOp (a b : ι → ZMod 2) :
    pauliHermOp a b = (Complex.I ^ (∑ i : ι, (a i * b i).val)) • pauliOp a b := by
  ext y x; simp only [pauliHermOp, pauliHermSingle, piKronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pauliOp_def]

@[simp] theorem pauliHermOp_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliHermOp a b * pauliHermOp a b = 1 := by rw [pauliHermOp, piKronecker_mul]; simp

theorem pauliSymplecticWeight_eq_card_pauliHermSingle_ne_one (a b : ι → ZMod 2) :
    pauliSymplecticWeight a b = (Finset.univ.filter fun i ↦ pauliHermSingle (a i) (b i) ≠ 1).card :=
  congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
    simp only [ne_eq, pauliHermSingle_eq_one_iff, not_and_or])

end MultiQubitPauliOp

/-- The scalar unitary matrix `i^r • I` in `unitaryGroup (ι → ZMod 2) ℂ` for `r : ZMod 4`. -/
noncomputable def pauliPhaseUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ZMod 4) :
    unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨(Complex.I ^ r.val) • 1, by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, star_pow, ← mul_pow]
    simp [Complex.I_mul_I]⟩

/-- The `ι`-qubit Pauli operator `P(a, b)` as an element of `unitaryGroup (ι → ZMod 2) ℂ`. -/
noncomputable def pauliOpUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ZMod 2) : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨pauliOp a b, by exact pauliOp_mem_unitaryGroup a b⟩

/-- The `ι`-qubit Pauli group `𝒫_ι ≤ unitaryGroup (ι → ZMod 2) ℂ`. -/
noncomputable def pauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
  Subgroup.closure ({U | ∃ a b : ι → ZMod 2, U.val = pauliOp a b} ∪ {pauliPhaseUnitary ι 1})

section PauliGroupDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl)) | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))

private lemma coe_inv_unitary (U : unitaryGroup (ι → ZMod 2) ℂ) :
    ((U⁻¹ : unitaryGroup (ι → ZMod 2) ℂ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = U.valᴴ := by
  have hU : U.val * U.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  calc ((U⁻¹ : unitaryGroup _ ℂ) : Matrix _ _ ℂ)
      = ((U⁻¹ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) * (U.val * U.valᴴ) := by rw [hU, Matrix.mul_one]
    _ = ((U⁻¹ * U : unitaryGroup _ ℂ) : Matrix _ _ ℂ) * U.valᴴ := by
        rw [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = U.valᴴ := by simp

theorem pauliOpUnitary_mem_pauliGroup (a b : ι → ZMod 2) : pauliOpUnitary a b ∈ pauliGroup ι :=
  Subgroup.subset_closure (Set.mem_union_left _ ⟨a, b, rfl⟩)

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  have hpow4 : ∀ k : ℕ, Complex.I ^ (k % 4) = Complex.I ^ k := fun k ↦ by
    have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]
  rw [← pow_add, ZMod.val_add, hpow4]

private lemma complex_I_pow_zmod4_1 : Complex.I ^ (1 : ZMod 4).val = Complex.I := by
  rw [show (1 : ZMod 4).val = 1 by rfl, pow_one]

private lemma complex_I_pow_zmod4_2 : Complex.I ^ (2 : ZMod 4).val = -1 := by
  rw [show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq]

private lemma complex_I_pow_zmod4_3 : Complex.I ^ (3 : ZMod 4).val = -Complex.I := by
  rw [show (3 : ZMod 4).val = 3 by rfl, pow_succ, Complex.I_sq]; ring

private lemma complex_I_pow_val_eq_iff (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val = Complex.I ^ r₂.val ↔ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases zmod4_cases r₁ with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases r₂ with rfl | rfl | rfl | rfl <;>
    simp_all [complex_I_pow_zmod4_1, complex_I_pow_zmod4_2, complex_I_pow_zmod4_3,
      Complex.ext_iff] <;> norm_num at *

private lemma neg_one_pow_zmod_two_eq_I_pow (c : ZMod 2) :
    (-1 : ℂ) ^ c.val = Complex.I ^ ((2 * c.val : ℕ) : ZMod 4).val := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · rw [zmod2_val_one, pow_one, mul_one]; exact complex_I_pow_zmod4_2.symm

private lemma star_complex_I_pow_val (r : ZMod 4) :
    star (Complex.I ^ r.val) = Complex.I ^ (-r).val := by
  have hm : Complex.I ^ r.val * star (Complex.I ^ r.val) = 1 := by
    rw [star_pow, ← mul_pow]; simp [Complex.I_mul_I]
  have hm' : Complex.I ^ r.val * Complex.I ^ (-r).val = 1 := by
    rw [complex_I_pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  exact mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) (hm.trans hm'.symm)

theorem pauliPhaseUnitary_mem_pauliGroup (r : ZMod 4) : pauliPhaseUnitary ι r ∈ pauliGroup ι := by
  have heq : pauliPhaseUnitary ι r = (pauliPhaseUnitary ι 1) ^ r.val := Subtype.ext <| by
    change (Complex.I ^ r.val) • (1 : Matrix _ _ ℂ) =
      ((Complex.I ^ (1 : ZMod 4).val) • (1 : Matrix _ _ ℂ)) ^ r.val
    rw [smul_pow, one_pow, complex_I_pow_zmod4_1]
  exact heq ▸ pow_mem (Subgroup.subset_closure (Set.mem_union_right _ rfl)) r.val

theorem mem_pauliGroup_iff {U : unitaryGroup (ι → ZMod 2) ℂ} :
    U ∈ pauliGroup ι ↔
      ∃ (r : ZMod 4) (a b : ι → ZMod 2), U.val = (Complex.I ^ r.val) • pauliOp a b := by
  let H : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
    { carrier := {V | ∃ (r : ZMod 4) (a b : ι → ZMod 2), V.val = (Complex.I ^ r.val) • pauliOp a b}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by
        rintro V₁ V₂ ⟨r₁, a₁, b₁, h₁⟩ ⟨r₂, a₂, b₂, h₂⟩
        refine ⟨r₁ + r₂ + ((2 * (b₁ ⬝ᵥ a₂).val : ℕ) : ZMod 4), a₁ + a₂, b₁ + b₂, ?_⟩
        rw [Submonoid.coe_mul, h₁, h₂, smul_mul_smul_comm, pauliOp_mul, smul_smul,
          neg_one_pow_zmod_two_eq_I_pow, complex_I_pow_val_add, complex_I_pow_val_add,
          add_comm (r₁ + r₂)]
      inv_mem' := by
        rintro V ⟨r, a, b, h⟩
        refine ⟨-r + ((2 * (a ⬝ᵥ b).val : ℕ) : ZMod 4), a, b, ?_⟩
        rw [coe_inv_unitary, h, conjTranspose_smul, pauliOp_conjTranspose, smul_smul,
          star_complex_I_pow_val, neg_one_pow_zmod_two_eq_I_pow, complex_I_pow_val_add,
          add_comm (-r)] }
  have hle : pauliGroup ι ≤ H := by
    rw [pauliGroup, Subgroup.closure_le]
    rintro V (⟨a, b, hab⟩ | hV)
    · exact ⟨0, a, b, by simpa using hab⟩
    · rw [Set.mem_singleton_iff] at hV; subst hV; exact ⟨1, 0, 0, by simp [pauliPhaseUnitary]⟩
  refine ⟨fun hU ↦ hle hU, fun ⟨r, a, b, hU⟩ ↦ ?_⟩
  have heq : U = pauliPhaseUnitary ι r * pauliOpUnitary a b := Subtype.ext <| by
    rw [Submonoid.coe_mul]; change U.val = (Complex.I ^ r.val) • (1 : Matrix _ _ ℂ) * pauliOp a b
    rw [hU, smul_mul_assoc, one_mul]
  exact heq ▸ mul_mem (pauliPhaseUnitary_mem_pauliGroup r) (pauliOpUnitary_mem_pauliGroup a b)

omit [DecidableEq ι] in
theorem pauliGroup_repr_unique {r₁ r₂ : ZMod 4} {a₁ b₁ a₂ b₂ : ι → ZMod 2}
    (h : (Complex.I ^ r₁.val) • pauliOp a₁ b₁ = (Complex.I ^ r₂.val) • pauliOp a₂ b₂) :
    r₁ = r₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  have htr := congrArg (fun M ↦ ((pauliOp a₁ b₁)ᴴ * M).trace) h
  simp only [mul_smul_comm, trace_smul, pauliOp_conjTranspose_mul_self, trace_one,
    Fintype.card_fun, ZMod.card, trace_conjTranspose_pauliOp_mul, smul_eq_mul] at htr
  have hr1 : Complex.I ^ r₁.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hdim : ((2 ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hab : a₁ = a₂ ∧ b₁ = b₂ := by
    by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at htr; exact mul_ne_zero hr1 hdim htr
  rcases hab with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at htr
  exact ⟨(complex_I_pow_val_eq_iff r₁ r₂).mp (mul_right_cancel₀ hdim htr), rfl, rfl⟩

/-- The canonical symplectic pair `(a, b)` of a Pauli group element `U`. -/
noncomputable def pauliSymplecticRepr (U : pauliGroup ι) : (ι → ZMod 2) × (ι → ZMod 2) :=
  let h := mem_pauliGroup_iff.mp U.property;
      (h.choose_spec.choose, h.choose_spec.choose_spec.choose)

/-- The canonical phase exponent `r ∈ ZMod 4` of a Pauli group element `U = i^r P(a, b)`. -/
noncomputable def pauliPhase (U : pauliGroup ι) : ZMod 4 :=
    (mem_pauliGroup_iff.mp U.property).choose

theorem pauliGroup_coe_eq_phase_smul_pauliOp (U : pauliGroup ι) :
    U.val.val = (Complex.I ^ (pauliPhase U).val) •
      pauliOp (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2 :=
  (mem_pauliGroup_iff.mp U.property).choose_spec.choose_spec.choose_spec

theorem pauliSymplecticRepr_eq_iff (U : pauliGroup ι) (a b : ι → ZMod 2) :
    pauliSymplecticRepr U = (a, b) ↔
        ∃ r : ZMod 4, U.val.val = (Complex.I ^ r.val) • pauliOp a b := by
  refine ⟨fun h ↦ ⟨pauliPhase U, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hcoe := pauliGroup_coe_eq_phase_smul_pauliOp U; rwa [h] at hcoe
  · have hu := pauliGroup_repr_unique ((pauliGroup_coe_eq_phase_smul_pauliOp U).symm.trans hr)
    exact Prod.ext hu.2.1 hu.2.2

@[simp] theorem pauliSymplecticRepr_one : pauliSymplecticRepr (1 : pauliGroup ι) = (0, 0) :=
  (pauliSymplecticRepr_eq_iff 1 0 0).mpr ⟨0, by simp⟩

@[simp] theorem pauliSymplecticRepr_pauliOp (a b : ι → ZMod 2) :
    pauliSymplecticRepr ⟨pauliOpUnitary a b, pauliOpUnitary_mem_pauliGroup a b⟩ = (a, b) :=
  (pauliSymplecticRepr_eq_iff _ a b).mpr ⟨0, by simp [pauliOpUnitary]⟩

@[simp] theorem pauliSymplecticRepr_pauliPhase (r : ZMod 4) :
    pauliSymplecticRepr ⟨pauliPhaseUnitary ι r, pauliPhaseUnitary_mem_pauliGroup r⟩ = (0, 0) :=
  (pauliSymplecticRepr_eq_iff _ 0 0).mpr ⟨r, by simp [pauliPhaseUnitary]⟩

@[simp] theorem pauliSymplecticRepr_mul (U V : pauliGroup ι) :
    pauliSymplecticRepr (U * V) = pauliSymplecticRepr U + pauliSymplecticRepr V := by
  rw [pauliSymplecticRepr_eq_iff]
  refine ⟨pauliPhase U + pauliPhase V +
    ((2 * ((pauliSymplecticRepr U).2 ⬝ᵥ (pauliSymplecticRepr V).1).val : ℕ) : ZMod 4), ?_⟩
  rw [Subgroup.coe_mul, Submonoid.coe_mul, pauliGroup_coe_eq_phase_smul_pauliOp U,
    pauliGroup_coe_eq_phase_smul_pauliOp V, smul_mul_smul_comm, pauliOp_mul, smul_smul,
    neg_one_pow_zmod_two_eq_I_pow, complex_I_pow_val_add, complex_I_pow_val_add,
    add_comm (pauliPhase U + pauliPhase V)]; rfl

theorem pauliGroup_mul_comm (U V : pauliGroup ι) :
    U.val.val * V.val.val = (-1 : ℂ) ^ (symplecticPairing (pauliSymplecticRepr U).1
      (pauliSymplecticRepr U).2 (pauliSymplecticRepr V).1 (pauliSymplecticRepr V).2).val •
        (V.val.val * U.val.val) := by
  rw [pauliGroup_coe_eq_phase_smul_pauliOp U, pauliGroup_coe_eq_phase_smul_pauliOp V,
    smul_mul_smul_comm, smul_mul_smul_comm, pauliOp_mul_comm, smul_smul, smul_smul,
    mul_comm (Complex.I ^ (pauliPhase U).val), mul_comm ((-1 : ℂ) ^ _)]

theorem mem_pauliGroup_comm_iff (U V : pauliGroup ι) :
    Commute U V ↔ symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2
      (pauliSymplecticRepr V).1 (pauliSymplecticRepr V).2 = 0 := by
  have hUV : Commute U V ↔ U.val.val * V.val.val = V.val.val * U.val.val :=
    ⟨fun h ↦ by simpa [Submonoid.coe_mul] using congrArg (fun g : pauliGroup ι ↦ g.val.val) h.eq,
     fun h ↦ Subtype.ext (Subtype.ext (by simpa [Submonoid.coe_mul] using h))⟩
  rw [hUV, pauliGroup_mul_comm U V]; set M := V.val.val * U.val.val
  have hM : M ≠ 0 := fun h0 ↦ by
    have hU : U.val.val * U.val.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.val.property
    have hV : V.val.val * V.val.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.val.property
    have h1 : M * Mᴴ = 1 := by
      simp only [M, conjTranspose_mul]
      rw [Matrix.mul_assoc V.val.val, ← Matrix.mul_assoc U.val.val, hU, Matrix.one_mul, hV]
    rw [h0, zero_mul] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa using congr_fun₂ h1.symm (0 : ι → ZMod 2) (0 : ι → ZMod 2))
  set sp := symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2
    (pauliSymplecticRepr V).1 (pauliSymplecticRepr V).2
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have hc : (-1 : ℂ) ^ sp.val = 1 := smul_left_injective ℂ hM (by simpa using h)
  rcases zmod2_cases sp with hsp | hsp
  · exact hsp
  · rw [hsp, zmod2_val_one] at hc; norm_num at hc

theorem mem_center_pauliGroup_iff {U : pauliGroup ι} :
    U ∈ Subgroup.center (pauliGroup ι) ↔ pauliSymplecticRepr U = (0, 0) := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hcent ↦ ?_, fun h0 V ↦ ((mem_pauliGroup_comm_iff V U).mpr (by
    rw [h0]; exact symplecticPairing_zero_right _ _)).eq⟩
  have hsp : ∀ a' b' : ι → ZMod 2,
      symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2 a' b' = 0 :=
    fun a' b' ↦ by
      let V : pauliGroup ι := ⟨pauliOpUnitary a' b', pauliOpUnitary_mem_pauliGroup a' b'⟩
      simpa [V] using (mem_pauliGroup_comm_iff U V).mp (hcent V).symm
  exact Prod.ext
    (symplecticPairing_nondegenerate hsp).1 (symplecticPairing_nondegenerate hsp).2

theorem mem_center_pauliGroup_iff_exists_phase {U : pauliGroup ι} :
    U ∈ Subgroup.center (pauliGroup ι) ↔ ∃ r : ZMod 4, U.val.val = (Complex.I ^ r.val) • 1 := by
  rw [mem_center_pauliGroup_iff, pauliSymplecticRepr_eq_iff]; simp

theorem pauliGroup_sq_eq_one_or_neg_one (U : pauliGroup ι) : U.val.val ^ 2 = 1 ∨
    U.val.val ^ 2 = -1 := by
  rw [sq, pauliGroup_coe_eq_phase_smul_pauliOp U, smul_mul_smul_comm, pauliOp_mul_self,
    smul_smul, ← mul_pow Complex.I Complex.I, Complex.I_mul_I]
  rcases Nat.even_or_odd ((pauliPhase U).val +
      ((pauliSymplecticRepr U).1 ⬝ᵥ (pauliSymplecticRepr U).2).val) with he | ho
  · left; rw [← pow_add, he.neg_one_pow, one_smul]
  · right; rw [← pow_add, ho.neg_one_pow, neg_smul, one_smul]

end PauliGroupDefs

/-- Canonical bijection between `pauliGroup ι` and `ZMod 4 × (ι → ZMod 2) × (ι → ZMod 2)`. -/
noncomputable def pauliGroupEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    pauliGroup ι ≃ ZMod 4 × (ι → ZMod 2) × (ι → ZMod 2) where
  toFun U := (pauliPhase U, pauliSymplecticRepr U)
  invFun x := ⟨pauliPhaseUnitary ι x.1 * pauliOpUnitary x.2.1 x.2.2, by
    exact mul_mem (pauliPhaseUnitary_mem_pauliGroup x.1)
      (pauliOpUnitary_mem_pauliGroup x.2.1 x.2.2)⟩
  left_inv U := Subtype.ext <| Subtype.ext <| by
    rw [Submonoid.coe_mul]
    change ((Complex.I ^ (pauliPhase U).val) • (1 : Matrix _ _ ℂ)) *
      pauliOp (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2 = U.val.val
    rw [smul_mul_assoc, one_mul, ← pauliGroup_coe_eq_phase_smul_pauliOp]
  right_inv x := by
    have hmat : ((pauliPhaseUnitary ι x.1 * pauliOpUnitary x.2.1 x.2.2 :
        unitaryGroup (ι → ZMod 2) ℂ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
        (Complex.I ^ x.1.val) • pauliOp x.2.1 x.2.2 := by
      rw [Submonoid.coe_mul]; change ((Complex.I ^ x.1.val) • (1 : Matrix _ _ ℂ)) * _ = _
      rw [smul_mul_assoc, one_mul]; rfl
    have hu := pauliGroup_repr_unique ((pauliGroup_coe_eq_phase_smul_pauliOp
      ⟨pauliPhaseUnitary ι x.1 * pauliOpUnitary x.2.1 x.2.2, mul_mem
        (pauliPhaseUnitary_mem_pauliGroup x.1) (pauliOpUnitary_mem_pauliGroup x.2.1 x.2.2)⟩
      ).symm.trans hmat)
    exact Prod.ext hu.1 (Prod.ext hu.2.1 hu.2.2)

theorem finite_pauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] : Finite (pauliGroup ι) :=
  Finite.of_equiv _ (pauliGroupEquiv ι).symm

theorem natCard_pauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Nat.card (pauliGroup ι) = 4 * 2 ^ (2 * Fintype.card ι) := by
  rw [Nat.card_congr (pauliGroupEquiv ι), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, ← pow_add, ← two_mul]

end Matrix

/-! ### 4. Pauli weights, stabilizer codespaces, normalizers, and minimum distance -/

namespace QuantumCode

open _root_.Matrix TauCeti
open scoped Pointwise

/-- Negative identity `-I` as an element of `unitaryGroup (ι → ZMod 2) ℂ`. -/
def negOneUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨-1, by exact mem_unitaryGroup_iff.mpr (by simp)⟩

@[simp] theorem coe_negOneUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (negOneUnitary ι : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = -1 := rfl

section StabilizerTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pauli weight of `U : Matrix.pauliGroup ι`. -/
noncomputable def pauliWeight (U : pauliGroup ι) : ℕ :=
  pauliSymplecticWeight (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2

theorem pauliWeight_def (U : pauliGroup ι) :
    pauliWeight U = pauliSymplecticWeight (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2 :=
  rfl

@[simp] theorem pauliWeight_one : pauliWeight (1 : pauliGroup ι) = 0 := by simp [pauliWeight_def]

@[simp] theorem pauliWeight_pauliOp (a b : ι → ZMod 2) :
    pauliWeight ⟨pauliOpUnitary a b, pauliOpUnitary_mem_pauliGroup a b⟩ =
      pauliSymplecticWeight a b := by simp [pauliWeight_def]

@[simp] theorem pauliWeight_eq_zero_iff (U : pauliGroup ι) :
    pauliWeight U = 0 ↔ U ∈ Subgroup.center (pauliGroup ι) := by
  rw [pauliWeight_def, pauliSymplecticWeight_eq_zero_iff, mem_center_pauliGroup_iff, Prod.ext_iff]

@[simp] theorem pauliWeight_smul_phase (r : ZMod 4) (U : pauliGroup ι) :
    pauliWeight (⟨pauliPhaseUnitary ι r, pauliPhaseUnitary_mem_pauliGroup r⟩ * U) =
      pauliWeight U := by simp [pauliWeight_def]

theorem pauliWeight_eq_of_eq_phase_smul {U V : pauliGroup ι} {r : ZMod 4}
    (h : V.val.val = (Complex.I ^ r.val) • U.val.val) : pauliWeight V = pauliWeight U := by
  have hV : V = ⟨pauliPhaseUnitary ι r, pauliPhaseUnitary_mem_pauliGroup r⟩ * U := by
    apply Subtype.ext; apply Subtype.ext; rw [Submonoid.coe_mul]
    change V.val.val = ((Complex.I ^ r.val) • (1 : Matrix _ _ ℂ)) * U.val.val
    rw [h, smul_mul_assoc, one_mul]
  rw [hV, pauliWeight_smul_phase]

private lemma single_pauli_eq_pauliHermSingle {M : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hM : M = pauliI ∨ M = pauliX ∨ M = pauliY ∨ M = pauliZ) :
    ∃ u v : ZMod 2, M = pauliHermSingle u v := by
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, pauliHermSingle_zero_zero.symm⟩
  · exact ⟨1, 0, pauliHermSingle_one_zero.symm⟩
  · exact ⟨1, 1, pauliHermSingle_one_one.symm⟩
  · exact ⟨0, 1, pauliHermSingle_zero_one.symm⟩

theorem pauliWeight_eq_card_support_factor (U : pauliGroup ι) {c : ℂ} (hc : c ≠ 0)
    (f : ι → Matrix (ZMod 2) (ZMod 2) ℂ)
    (hf : ∀ i, f i = pauliI ∨ f i = pauliX ∨ f i = pauliY ∨ f i = pauliZ)
    (hU : U.val.val = c • piKronecker f) :
    pauliWeight U = (Finset.univ.filter fun i ↦ f i ≠ 1).card := by
  choose u v huv using fun i ↦ single_pauli_eq_pauliHermSingle (hf i)
  have hpi : piKronecker f = (Complex.I ^ (∑ i : ι, (u i * v i).val)) • pauliOp u v := by
    rw [show f = fun i ↦ pauliHermSingle (u i) (v i) from funext huv]
    exact pauliHermOp_eq_smul_pauliOp u v
  rw [hpi, smul_smul] at hU
  have hc' : c * Complex.I ^ (∑ i : ι, (u i * v i).val) ≠ 0 :=
    mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero)
  have htr := congrArg (fun M ↦ ((pauliOp u v)ᴴ * M).trace)
    ((pauliGroup_coe_eq_phase_smul_pauliOp U).symm.trans hU)
  simp only [mul_smul_comm, trace_smul, pauliOp_conjTranspose_mul_self, trace_one,
    Fintype.card_fun, ZMod.card, trace_conjTranspose_pauliOp_mul, smul_eq_mul] at htr
  have hdim : ((2 ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  have huv_eq : u = (pauliSymplecticRepr U).1 ∧ v = (pauliSymplecticRepr U).2 := by
    by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at htr; exact mul_ne_zero hc' hdim htr.symm
  rw [pauliWeight_def, ← huv_eq.1, ← huv_eq.2, pauliSymplecticWeight_eq_card_pauliHermSingle_ne_one]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by rw [huv i])

/-- Stabilizer subgroup predicate: abelian subgroup of `pauliGroup ι` excluding `-I`. -/
def IsStabilizerSubgroup (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) : Prop :=
  S ≤ pauliGroup ι ∧ (∀ U ∈ S, ∀ V ∈ S, U * V = V * U) ∧ negOneUnitary ι ∉ S

theorem isStabilizerSubgroup_def (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) :
    IsStabilizerSubgroup S ↔
      S ≤ pauliGroup ι ∧ (∀ U ∈ S, ∀ V ∈ S, U * V = V * U) ∧ negOneUnitary ι ∉ S := Iff.rfl

private lemma zmod4_sq_eq_one_cases {d : ZMod 4} (hsq : (Complex.I ^ d.val) ^ 2 = 1) :
    d = 0 ∨ d = 2 := by
  rcases zmod4_cases d with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; rw [complex_I_pow_zmod4_1, Complex.I_sq] at hsq; norm_num at hsq
  · exact Or.inr rfl
  · exfalso; rw [complex_I_pow_zmod4_3, neg_sq, Complex.I_sq] at hsq; norm_num at hsq

theorem IsStabilizerSubgroup.finite {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) : Finite S := by
  have : Finite (pauliGroup ι) := finite_pauliGroup ι
  exact Finite.of_injective (fun U : S ↦ (⟨U.val, hS.1 U.property⟩ : pauliGroup ι))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : pauliGroup ι ↦ x.val) h))

theorem IsStabilizerSubgroup.sq_eq_one {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ S) : U ^ 2 = 1 := by
  rcases pauliGroup_sq_eq_one_or_neg_one ⟨U, hS.1 hU⟩ with h1 | hneg
  · exact Subtype.ext (by simpa [sq, Submonoid.coe_mul] using h1)
  · exfalso; exact hS.2.2 ((Subtype.ext (by simpa [sq, Submonoid.coe_mul] using hneg.symm) :
      negOneUnitary ι = U ^ 2) ▸ pow_mem hU 2)

theorem IsStabilizerSubgroup.isHermitian {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ S) :
    U.val.IsHermitian := by
  have hsq : U.val * U.val = 1 := by
    simpa [sq, Submonoid.coe_mul] using congrArg Subtype.val (hS.sq_eq_one hU)
  have hunit : U.valᴴ * U.val = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  rw [IsHermitian]; calc U.valᴴ = U.valᴴ * (U.val * U.val) := by rw [hsq, Matrix.mul_one]
    _ = (U.valᴴ * U.val) * U.val := by rw [Matrix.mul_assoc]
    _ = U.val := by rw [hunit, Matrix.one_mul]

theorem IsStabilizerSubgroup.eq_pm_pauliHermOp {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ S) :
    ∃ (s : Bool) (a b : ι → ZMod 2), U.val = (if s then (1 : ℂ) else -1) • pauliHermOp a b := by
  let U' : pauliGroup ι := ⟨U, hS.1 hU⟩
  set a := (pauliSymplecticRepr U').1; set b := (pauliSymplecticRepr U').2
  let k : ℕ := ∑ i : ι, (a i * b i).val; let d : ZMod 4 := pauliPhase U' - (k : ZMod 4)
  have hk : Complex.I ^ k = Complex.I ^ (k : ZMod 4).val := by
    have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    rw [ZMod.val_natCast]; conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4,
      one_pow, mul_one]
  have hUH : U.val = (Complex.I ^ d.val) • pauliHermOp a b := by
    rw [pauliGroup_coe_eq_phase_smul_pauliOp U', pauliHermOp_eq_smul_pauliOp a b, smul_smul,
      hk, complex_I_pow_val_add, sub_add_cancel]
  have hsq : (Complex.I ^ d.val) ^ 2 = 1 := by
    have h1 := congrArg (fun M ↦ (M * M) 0 0) hUH
    have hU2 : U.val * U.val = 1 := by
      simpa [sq, Submonoid.coe_mul] using congrArg Subtype.val (hS.sq_eq_one hU)
    rw [hU2, smul_mul_smul_comm, pauliHermOp_mul_self, ← sq] at h1; simpa using h1.symm
  rcases zmod4_sq_eq_one_cases hsq with hd0 | hd2
  · exact ⟨true, a, b, by rw [hd0] at hUH; simpa using hUH⟩
  · exact ⟨false, a, b, by rw [hd2, complex_I_pow_zmod4_2] at hUH; simpa using hUH⟩

theorem IsStabilizerSubgroup.eq_one_of_mem_center {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ S)
    (hc : (⟨U, hS.1 hU⟩ : pauliGroup ι) ∈ Subgroup.center (pauliGroup ι)) : U = 1 := by
  obtain ⟨r, hr⟩ := mem_center_pauliGroup_iff_exists_phase.mp hc
  have hsq : (Complex.I ^ r.val) ^ 2 = 1 := by
    have h1 := congrArg (fun M ↦ (M * M) 0 0) hr
    have hU2 : U.val * U.val = 1 := by
      simpa [sq, Submonoid.coe_mul] using congrArg Subtype.val (hS.sq_eq_one hU)
    rw [hU2, smul_mul_smul_comm, Matrix.one_mul, ← sq] at h1; simpa using h1.symm
  rcases zmod4_sq_eq_one_cases hsq with hr0 | hr2
  · exact Subtype.ext (by rw [hr0] at hr; simpa using hr)
  · exact absurd ((Subtype.ext (by rw [hr2, complex_I_pow_zmod4_2] at hr; simpa using hr.symm) :
      negOneUnitary ι = U) ▸ hU) hS.2.2

theorem IsStabilizerSubgroup.trace_eq_zero_of_ne_one
    {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ S) (hne : U ≠ 1) : U.val.trace = 0 := by
  let U' : pauliGroup ι := ⟨U, hS.1 hU⟩
  have hrepr : pauliSymplecticRepr U' ≠ (0, 0) :=
    mt mem_center_pauliGroup_iff.mpr fun hc ↦ hne (hS.eq_one_of_mem_center hU hc)
  rw [pauliGroup_coe_eq_phase_smul_pauliOp U', trace_smul, trace_pauliOp]
  have hnot : ¬ ((pauliSymplecticRepr U').1 = 0 ∧ (pauliSymplecticRepr U').2 = 0) :=
    fun ⟨h1, h2⟩ ↦ hrepr (Prod.ext h1 h2)
  simp [hnot]

theorem IsStabilizerSubgroup.mem_normalizer_iff_commute
    {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {U : pauliGroup ι} :
    U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ↔
      ∀ V ∈ S, U.val * V = V * U.val := by
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun hnorm V hV ↦ ?_, fun hcomm g ↦ ⟨fun hg ↦ ?_, fun hconj ↦ ?_⟩⟩
  · let V' : pauliGroup ι := ⟨V, hS.1 hV⟩
    have hconj : (U * V' * U⁻¹).val ∈ S := (hnorm V').mp hV
    set sp := symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2
      (pauliSymplecticRepr V').1 (pauliSymplecticRepr V').2
    rcases zmod2_cases sp with hsp | hsp
    · exact congrArg Subtype.val ((mem_pauliGroup_comm_iff U V').mpr hsp).eq
    · exfalso
      have hmat : (U * V' * U⁻¹).val.val = -V.val := by
        change (U.val * V * U.val⁻¹ : unitaryGroup _ ℂ).val = -V.val
        rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_unitary]
        change (U.val.val * V'.val.val) * U.val.valᴴ = -V.val
        rw [pauliGroup_mul_comm U V',
          show symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2
            (pauliSymplecticRepr V').1 (pauliSymplecticRepr V').2 = sp from rfl, hsp,
          zmod2_val_one, pow_one, neg_smul, one_smul, neg_mul, Matrix.mul_assoc]
        have hinv : U.val.val * U.val.valᴴ = 1 := by
          simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.val.property
        rw [hinv, Matrix.mul_one]
      have hneg1 : negOneUnitary ι = (U * V' * U⁻¹).val * V⁻¹ := by
        apply Subtype.ext; rw [Submonoid.coe_mul, hmat, neg_mul]; simp
      exact hS.2.2 (hneg1 ▸ mul_mem hconj (inv_mem hV))
  · have hc : U * g = g * U := Subtype.ext (hcomm g.val hg)
    change (U * g * U⁻¹).val ∈ S; rw [hc, mul_inv_cancel_right]; exact hg
  · have hc : U * (U * g * U⁻¹) = (U * g * U⁻¹) * U := Subtype.ext (hcomm _ hconj)
    exact (by calc g = U⁻¹ * (U * (U * g * U⁻¹)) := by rw [hc]; group
      _ = U * g * U⁻¹ := by group : g = U * g * U⁻¹) ▸ hconj

/-- The stabilizer codespace `C(S) = ⋂ U ∈ S, ker (U - I)`. -/
noncomputable def stabilizerCodespace (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) :
    Submodule ℂ ((ι → ZMod 2) → ℂ) :=
  ⨅ U ∈ S, LinearMap.ker (U.val.mulVecLin - LinearMap.id)

theorem stabilizerCodespace_def (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) :
    stabilizerCodespace S = ⨅ U ∈ S, LinearMap.ker (U.val.mulVecLin - LinearMap.id) := rfl

@[simp] theorem mem_stabilizerCodespace_iff {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    {ψ : (ι → ZMod 2) → ℂ} : ψ ∈ stabilizerCodespace S ↔ ∀ U ∈ S, U.val *ᵥ ψ = ψ := by
  simp [stabilizerCodespace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- Orthogonal projector `|S|⁻¹ ∑_{U ∈ S} U` onto `stabilizerCodespace S`. -/
noncomputable def stabilizerProjector (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := by
  classical
  exact if h : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite then
    (h.toFinset.card : ℂ)⁻¹ • ∑ U ∈ h.toFinset, U.val else 0

theorem stabilizerProjector_eq_sum {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (h : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite) :
    stabilizerProjector S = (h.toFinset.card : ℂ)⁻¹ • ∑ U ∈ h.toFinset, U.val := by
  classical
  rw [stabilizerProjector]; split_ifs with h'; · rfl
  · exact (h' h).elim

theorem mul_stabilizerProjector_eq_self {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hfin : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite)
    {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ S) :
    U.val * stabilizerProjector S = stabilizerProjector S := by
  rw [stabilizerProjector_eq_sum hfin, mul_smul_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_bij (fun V _ ↦ U * V)
    (fun V hV ↦ hfin.mem_toFinset.mpr (mul_mem hU (hfin.mem_toFinset.mp hV)))
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun W hW ↦ ⟨U⁻¹ * W, hfin.mem_toFinset.mpr (mul_mem (inv_mem hU) (hfin.mem_toFinset.mp hW)),
      by simp⟩) (fun _ _ ↦ rfl)

theorem stabilizerProjector_mul_self {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hfin : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite) :
    stabilizerProjector S * stabilizerProjector S = stabilizerProjector S := by
  have hcard : (hfin.toFinset.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, hfin.mem_toFinset.mpr S.one_mem⟩).ne'
  conv_lhs => arg 1; rw [stabilizerProjector_eq_sum hfin]
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun U hU ↦
    mul_stabilizerProjector_eq_self hfin (hfin.mem_toFinset.mp hU),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

theorem range_mulVecLin_stabilizerProjector {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hfin : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite) :
    LinearMap.range (stabilizerProjector S).mulVecLin = stabilizerCodespace S := by
  ext ψ; rw [LinearMap.mem_range, mem_stabilizerCodespace_iff]
  refine ⟨fun ⟨φ, hφ⟩ U hU ↦ ?_, fun hψ ↦ ⟨ψ, ?_⟩⟩
  · rw [← hφ, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_stabilizerProjector_eq_self hfin hU]
  · have hcard : (hfin.toFinset.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, hfin.mem_toFinset.mpr S.one_mem⟩).ne'
    rw [Matrix.mulVecLin_apply, stabilizerProjector_eq_sum hfin, smul_mulVec, sum_mulVec,
      Finset.sum_congr rfl fun U hU ↦ hψ U (hfin.mem_toFinset.mp hU),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

theorem trace_stabilizerProjector {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) :
    (stabilizerProjector S).trace = ((2 ^ Fintype.card ι : ℕ) : ℂ) / (Nat.card S : ℂ) := by
  have := hS.finite; have hfin : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite := Set.toFinite _
  have hnat : hfin.toFinset.card = Nat.card S := by
    rw [← Fintype.card_coe hfin.toFinset, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.val, hfin.mem_toFinset.mp x.property⟩,
      fun x ↦ ⟨x.val, hfin.mem_toFinset.mpr x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [stabilizerProjector_eq_sum hfin, trace_smul, trace_sum, hnat, smul_eq_mul, div_eq_inv_mul]
  congr 1; rw [Finset.sum_eq_single (1 : unitaryGroup (ι → ZMod 2) ℂ)]
  · simp [ZMod.card]
  · intro U hU hne; exact hS.trace_eq_zero_of_ne_one (hfin.mem_toFinset.mp hU) hne
  · intro h; exact (h (hfin.mem_toFinset.mpr S.one_mem)).elim

/-- Exact stabilizer codespace dimension formula: `|S| * dim(C(S)) = 2 ^ |ι|`. -/
theorem natCard_mul_finrank_stabilizerCodespace {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) :
    Nat.card S * Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card ι := by
  have := hS.finite; have hfin : (S : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite := Set.toFinite _
  have hidem : IsIdempotentElem (stabilizerProjector S).mulVecLin := LinearMap.ext fun ψ ↦ by
    change stabilizerProjector S *ᵥ (stabilizerProjector S *ᵥ ψ) = stabilizerProjector S *ᵥ ψ
    rw [Matrix.mulVec_mulVec, stabilizerProjector_mul_self hfin]
  have htr := (Matrix.trace_mulVecLin_eq (stabilizerProjector S)).symm.trans
    (LinearMap.IsIdempotentElem.isProj_range (stabilizerProjector S).mulVecLin hidem).trace
  rw [trace_stabilizerProjector hS, range_mulVecLin_stabilizerProjector hfin] at htr
  have hcard_ne : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact Nat.cast_injective (R := ℂ) (by rw [Nat.cast_mul, ← htr, mul_div_cancel₀ _ hcard_ne])

theorem mem_center_sup_subgroupOf_iff (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ))
    (U : pauliGroup ι) :
    U ∈ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι) ↔
      ∃ (r : ZMod 4) (V : unitaryGroup (ι → ZMod 2) ℂ),
        V ∈ S ∧ U.val.val = (Complex.I ^ r.val) • V.val := by
  have hmul : (↑(Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι)) :
      Set (pauliGroup ι)) = (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) *
        (Subgroup.center (pauliGroup ι) : Set (pauliGroup ι)) := by
    rw [sup_comm]; exact Subgroup.mul_normal _ _
  constructor
  · intro hU; rw [← SetLike.mem_coe, hmul] at hU
    rcases Set.mem_mul.mp hU with ⟨V, hV, Z, hZ, hVZ⟩
    obtain ⟨r, hr⟩ := mem_center_pauliGroup_iff_exists_phase.mp hZ
    exact ⟨r, V.val, hV, by rw [← hVZ, Subgroup.coe_mul, Submonoid.coe_mul,
      show Z.val.val = (Complex.I ^ r.val) • 1 from hr, mul_smul_comm, Matrix.mul_one]⟩
  · rintro ⟨r, V, hV, hUV⟩
    let Z : pauliGroup ι := ⟨pauliPhaseUnitary ι r, pauliPhaseUnitary_mem_pauliGroup r⟩
    have hZ : Z ∈ Subgroup.center (pauliGroup ι) :=
      mem_center_pauliGroup_iff_exists_phase.mpr ⟨r, rfl⟩
    have hVZ_eq : (Z⁻¹ * U).val.val = V.val := by
      rw [Subgroup.coe_mul, Submonoid.coe_mul, Subgroup.coe_inv, coe_inv_unitary]
      change ((Complex.I ^ r.val) • (1 : Matrix _ _ ℂ))ᴴ * U.val.val = V.val
      rw [hUV, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul,
        star_complex_I_pow_val, complex_I_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero,
        one_smul]
    have hVmem : Z⁻¹ * U ∈ S.subgroupOf (pauliGroup ι) := by
      change (Z⁻¹ * U).val ∈ S; rw [Subtype.ext hVZ_eq]; exact hV
    rw [← SetLike.mem_coe, hmul]
    exact (by rw [← (Subgroup.mem_center_iff.mp hZ (Z⁻¹ * U)).symm, mul_inv_cancel_left] :
      U = (Z⁻¹ * U) * Z) ▸ Set.mul_mem_mul hVmem hZ

/-- Stabilizer minimum distance `d(S)` outside `Z(pauliGroup ι) ⊔ S`. -/
noncomputable def stabilizerMinDist (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) : ℕ :=
  sInf {d : ℕ | ∃ U : pauliGroup ι,
    U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ∧
    U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι) ∧ pauliWeight U = d}

theorem stabilizerMinDist_def (S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)) :
    stabilizerMinDist S = sInf {d : ℕ | ∃ U : pauliGroup ι,
      U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ∧
      U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι) ∧
      pauliWeight U = d} := rfl

theorem stabilizerMinDist_le {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)} {U : pauliGroup ι}
    (hnorm : U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)))
    (hnot : U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι)) :
    stabilizerMinDist S ≤ pauliWeight U := Nat.sInf_le ⟨U, hnorm, hnot, rfl⟩

theorem le_stabilizerMinDist_iff {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hne : ∃ U : pauliGroup ι,
      U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ∧
      U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι)) {d : ℕ} :
    d ≤ stabilizerMinDist S ↔ ∀ U : pauliGroup ι,
      U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) →
      U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι) → d ≤ pauliWeight U := by
  refine ⟨fun hd U h1 h2 ↦ hd.trans (stabilizerMinDist_le h1 h2), fun hd ↦ ?_⟩
  obtain ⟨U₀, h1₀, h2₀⟩ := hne
  obtain ⟨U, h1, h2, hwt⟩ := Nat.sInf_mem
    (show ∃ n, n ∈ {d : ℕ | ∃ U : pauliGroup ι,
      U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ∧
      U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι) ∧ pauliWeight U = d} from
      ⟨pauliWeight U₀, U₀, h1₀, h2₀, rfl⟩)
  rw [stabilizerMinDist, ← hwt]; exact hd U h1 h2

theorem stabilizerMinDist_pos_of_exists {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hne : ∃ U : pauliGroup ι,
      U ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ∧
      U ∉ Subgroup.center (pauliGroup ι) ⊔ S.subgroupOf (pauliGroup ι)) :
    0 < stabilizerMinDist S :=
  (le_stabilizerMinDist_iff hne).mpr fun U _ hnot ↦ Nat.pos_of_ne_zero fun h0 ↦
    hnot (Subgroup.mem_sup_left ((pauliWeight_eq_zero_iff U).mp h0))

/-- **Knill–Laflamme error-detection orthogonality**: Pauli errors outside `N(S)` map `C(S)`
into `C(S)⊥`. -/
theorem error_detection_stabilizerCodespace {S : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {E : pauliGroup ι}
    (hE : E ∉ Subgroup.normalizer (S.subgroupOf (pauliGroup ι) : Set (pauliGroup ι)))
    {ψ φ : (ι → ZMod 2) → ℂ} (hψ : ψ ∈ stabilizerCodespace S)
    (hφ : φ ∈ stabilizerCodespace S) : star ψ ⬝ᵥ (E.val.val *ᵥ φ) = 0 := by
  rw [hS.mem_normalizer_iff_commute] at hE; push Not at hE
  obtain ⟨V, hV, hnc⟩ := hE; let V' : pauliGroup ι := ⟨V, hS.1 hV⟩
  have hanti : V.val * E.val.val = -(E.val.val * V.val) := by
    set val := symplecticPairing (pauliSymplecticRepr V').1 (pauliSymplecticRepr V').2
      (pauliSymplecticRepr E).1 (pauliSymplecticRepr E).2
    have hsp : val ≠ 0 := fun h0 ↦
      hnc (congrArg Subtype.val ((mem_pauliGroup_comm_iff V' E).mpr h0).eq).symm
    rcases zmod2_cases val with hval | hval
    · exact (hsp hval).elim
    · have hc := pauliGroup_mul_comm V' E
      rw [show symplecticPairing (pauliSymplecticRepr V').1 (pauliSymplecticRepr V').2
        (pauliSymplecticRepr E).1 (pauliSymplecticRepr E).2 = val from rfl, hval,
        zmod2_val_one, pow_one, neg_smul, one_smul] at hc; exact hc
  have hVψ : V.val *ᵥ ψ = ψ := (mem_stabilizerCodespace_iff.mp hψ) V hV
  have hVφ : V.val *ᵥ φ = φ := (mem_stabilizerCodespace_iff.mp hφ) V hV
  have hinner : star ψ ⬝ᵥ (E.val.val *ᵥ φ) = -(star ψ ⬝ᵥ (E.val.val *ᵥ φ)) := by
    calc star ψ ⬝ᵥ (E.val.val *ᵥ φ)
        = star (V.val *ᵥ ψ) ⬝ᵥ (E.val.val *ᵥ φ) := by rw [hVψ]
      _ = star ψ ⬝ᵥ (V.valᴴ *ᵥ (E.val.val *ᵥ φ)) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star ψ ⬝ᵥ ((V.val * E.val.val) *ᵥ φ) := by
          rw [(hS.isHermitian hV).eq, Matrix.mulVec_mulVec]
      _ = -(star ψ ⬝ᵥ (E.val.val *ᵥ (V.val *ᵥ φ))) := by
          rw [hanti, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]
      _ = -(star ψ ⬝ᵥ (E.val.val *ᵥ φ)) := by rw [hVφ]
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hinner)

end StabilizerTheory

/-! ### 5. Concrete `[[3, 1, 1]]` bit-flip stabilizer code witness -/

section StabilizerWitnesses

private lemma closure_two_comm_involutions_mem {G : Type*} [Group G] {g₁ g₂ : G}
    (h1 : g₁ ^ 2 = 1) (h2 : g₂ ^ 2 = 1) (hcomm : g₁ * g₂ = g₂ * g₁) {x : G} :
    x ∈ Subgroup.closure ({g₁, g₂} : Set G) ↔ x = 1 ∨ x = g₁ ∨ x = g₂ ∨ x = g₁ * g₂ := by
  have hg1 : g₁ * g₁ = 1 := by simpa [sq] using h1
  have hg2 : g₂ * g₂ = 1 := by simpa [sq] using h2
  let H : Subgroup G :=
    { carrier := {y | y = 1 ∨ y = g₁ ∨ y = g₂ ∨ y = g₁ * g₂}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, mul_one, one_mul, hg1, hg2, true_or, or_true]
        · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hg1, one_mul])))
        · exact Or.inr (Or.inr (Or.inr hcomm.symm))
        · exact Or.inr (Or.inl (by rw [← mul_assoc, ← hcomm, mul_assoc, hg2, mul_one]))
        · exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, ← hcomm, ← mul_assoc, hg1, one_mul])))
        · exact Or.inr (Or.inl (by rw [mul_assoc, hg2, mul_one]))
        · exact Or.inl (by rw [mul_assoc, ← mul_assoc g₂, ← hcomm, mul_assoc g₁ g₂ g₂, hg2,
            mul_one, hg1])
      inv_mem' := by
        have hi1 : g₁⁻¹ = g₁ := inv_eq_of_mul_eq_one_right hg1
        have hi2 : g₂⁻¹ = g₂ := inv_eq_of_mul_eq_one_right hg2
        rintro a (rfl | rfl | rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (Or.inl hi1)
        · exact Or.inr (Or.inr (Or.inl hi2))
        · exact Or.inr (Or.inr (Or.inr (by rw [_root_.mul_inv_rev, hi1, hi2, hcomm]))) }
  refine ⟨fun hx ↦ (Subgroup.closure_le H |>.mpr ?_) hx, ?_⟩
  · rintro y (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

private lemma closure_two_comm_involutions_comm {G : Type*} [Group G] {g₁ g₂ : G}
    (hcomm : g₁ * g₂ = g₂ * g₁) :
    ∀ x ∈ Subgroup.closure ({g₁, g₂} : Set G),
      ∀ y ∈ Subgroup.closure ({g₁, g₂} : Set G), x * y = y * x := by
  have hgen : ∀ a ∈ ({g₁, g₂} : Set G), ∀ y ∈ Subgroup.closure ({g₁, g₂} : Set G), Commute a y :=
    fun a ha y hy ↦ Subgroup.closure_induction (p := fun y _ ↦ Commute a y)
      (fun b hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [Commute, SemiconjBy, hcomm])
      (Commute.one_right a) (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂)
      (fun _ _ h ↦ h.inv_right) hy
  intro x hx y hy
  exact (Subgroup.closure_induction (p := fun x _ ↦ Commute x y)
    (fun a ha ↦ hgen a ha y hy) (Commute.one_left y)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_left h₂) (fun _ _ h ↦ h.inv_left) hx).eq

private lemma closure_two_comm_involutions_natCard {G : Type*} [Group G] {g₁ g₂ : G}
    (h1 : g₁ ^ 2 = 1) (h2 : g₂ ^ 2 = 1) (hcomm : g₁ * g₂ = g₂ * g₁)
    (hne1 : g₁ ≠ 1) (hne2 : g₂ ≠ 1) (hne12 : g₁ ≠ g₂) :
    Nat.card (Subgroup.closure ({g₁, g₂} : Set G)) = 4 := by
  classical
  let s : Finset G := {1, g₁, g₂, g₁ * g₂}
  have h12_1 : g₁ * g₂ ≠ 1 := fun h ↦ hne12 (by
    calc g₁ = g₁ * (g₂ * g₂) := by rw [show g₂ * g₂ = 1 from by simpa [sq] using h2, mul_one]
      _ = (g₁ * g₂) * g₂ := by rw [mul_assoc]
      _ = g₂ := by rw [h, one_mul])
  have h12_g1 : g₁ * g₂ ≠ g₁ := fun h ↦ hne2 (mul_left_cancel (h.trans (mul_one g₁).symm))
  have h12_g2 : g₁ * g₂ ≠ g₂ := fun h ↦ hne1 (mul_right_cancel (h.trans (one_mul g₂).symm))
  have hset : (Subgroup.closure ({g₁, g₂} : Set G) : Set G) = (s : Set G) := by
    ext x; simp [s, closure_two_comm_involutions_mem h1 h2 hcomm]
  change Nat.card (Subgroup.closure ({g₁, g₂} : Set G) : Set G) = 4
  rw [hset, _root_.Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm, h12_1.symm]),
    Finset.card_insert_of_notMem (by simp [hne12, h12_g1.symm]),
    Finset.card_insert_of_notMem (by simp [h12_g2.symm]), Finset.card_singleton]

private lemma pauliOp_zero_apply_zero {ι : Type*} [Fintype ι] (b : ι → ZMod 2) :
    pauliOp (0 : ι → ZMod 2) b 0 0 = 1 := by rw [pauliOp_apply]; simp

/-- Three-qubit `[[3, 1, 1]]` bit-flip stabilizer subgroup `⟨Z₀Z₁, Z₁Z₂⟩`. -/
noncomputable def bitFlipStabilizer : Subgroup (unitaryGroup (Fin 3 → ZMod 2) ℂ) :=
  Subgroup.closure {pauliOpUnitary 0 ![1, 1, 0], pauliOpUnitary 0 ![0, 1, 1]}

private lemma bfGen1_sq : (pauliOpUnitary 0 ![1, 1, 0] : unitaryGroup (Fin 3 → ZMod 2) ℂ) ^ 2 = 1 :=
  Subtype.ext <| by rw [sq, Submonoid.coe_mul]; exact (pauliOp_mul_self _ _).trans (by simp)

private lemma bfGen2_sq : (pauliOpUnitary 0 ![0, 1, 1] : unitaryGroup (Fin 3 → ZMod 2) ℂ) ^ 2 = 1 :=
  Subtype.ext <| by rw [sq, Submonoid.coe_mul]; exact (pauliOp_mul_self _ _).trans (by simp)

private lemma bfGen_comm :
    (pauliOpUnitary 0 ![1, 1, 0] : unitaryGroup (Fin 3 → ZMod 2) ℂ) * pauliOpUnitary 0 ![0, 1, 1] =
      pauliOpUnitary 0 ![0, 1, 1] * pauliOpUnitary 0 ![1, 1, 0] := Subtype.ext <| by
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  change pauliOp 0 ![1, 1, 0] * pauliOp 0 ![0, 1, 1] = pauliOp 0 ![0, 1, 1] * pauliOp 0 ![1, 1, 0]
  rw [pauliOp_mul_comm]; simp [symplecticPairing_def]

private lemma bfGen12_coe :
    ((pauliOpUnitary 0 ![1, 1, 0] * pauliOpUnitary 0 ![0, 1, 1] :
      unitaryGroup (Fin 3 → ZMod 2) ℂ) : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ) =
      pauliOp 0 ![1, 0, 1] := by
  rw [Submonoid.coe_mul]; change pauliOp 0 ![1, 1, 0] * pauliOp 0 ![0, 1, 1] = pauliOp 0 ![1, 0, 1]
  rw [pauliOp_mul]
  simp [show (![1, 1, 0] + ![0, 1, 1] : Fin 3 → ZMod 2) = ![1, 0, 1] by
    ext i; fin_cases i <;> decide]

theorem isStabilizerSubgroup_bitFlipStabilizer : IsStabilizerSubgroup bitFlipStabilizer := by
  refine ⟨Subgroup.closure_le _ |>.mpr ?_, closure_two_comm_involutions_comm bfGen_comm, ?_⟩
  · rintro U (rfl | rfl)
    · exact pauliOpUnitary_mem_pauliGroup 0 ![1, 1, 0]
    · exact pauliOpUnitary_mem_pauliGroup 0 ![0, 1, 1]
  · rw [bitFlipStabilizer, closure_two_comm_involutions_mem bfGen1_sq bfGen2_sq bfGen_comm]
    rintro (h | h | h | h)
    · have h0 := congr_fun₂ (congrArg Subtype.val h) 0 0; simp at h0; norm_num at h0
    · have h0 := congr_fun₂ (congrArg Subtype.val h) 0 0
      change (-1 : Matrix _ _ ℂ) 0 0 = pauliOp 0 ![1, 1, 0] 0 0 at h0
      rw [Matrix.neg_apply, Matrix.one_apply_eq, pauliOp_zero_apply_zero] at h0; norm_num at h0
    · have h0 := congr_fun₂ (congrArg Subtype.val h) 0 0
      change (-1 : Matrix _ _ ℂ) 0 0 = pauliOp 0 ![0, 1, 1] 0 0 at h0
      rw [Matrix.neg_apply, Matrix.one_apply_eq, pauliOp_zero_apply_zero] at h0; norm_num at h0
    · have h0 := congr_fun₂ (congrArg Subtype.val h) 0 0
      rw [coe_negOneUnitary, bfGen12_coe, Matrix.neg_apply, Matrix.one_apply_eq,
        pauliOp_zero_apply_zero] at h0; norm_num at h0

theorem natCard_bitFlipStabilizer : Nat.card bitFlipStabilizer = 4 :=
  closure_two_comm_involutions_natCard bfGen1_sq bfGen2_sq bfGen_comm
    (fun h ↦ one_ne_zero (congrFun ((pauliOp_eq_one_iff 0 ![1, 1, 0]).mp
      (by simpa [pauliOpUnitary] using congrArg Subtype.val h)).2 0))
    (fun h ↦ one_ne_zero (congrFun ((pauliOp_eq_one_iff 0 ![0, 1, 1]).mp
      (by simpa [pauliOpUnitary] using congrArg Subtype.val h)).2 2))
    (fun h ↦ one_ne_zero (congrFun (Prod.ext_iff.mp (pauliOp_injective
      (a₁ := (0, ![1, 1, 0])) (a₂ := (0, ![0, 1, 1])) (congrArg Subtype.val h))).2 0))

theorem finrank_stabilizerCodespace_bitFlipStabilizer :
    Module.finrank ℂ (stabilizerCodespace bitFlipStabilizer) = 2 := by
  have h := natCard_mul_finrank_stabilizerCodespace isStabilizerSubgroup_bitFlipStabilizer
  rw [natCard_bitFlipStabilizer, Fintype.card_fin] at h; omega

theorem stabilizerMinDist_bitFlipStabilizer : stabilizerMinDist bitFlipStabilizer = 1 := by
  let Z1 : pauliGroup (Fin 3) := ⟨pauliOpUnitary 0 ![1, 0, 0], pauliOpUnitary_mem_pauliGroup _ _⟩
  have hZ1_norm : Z1 ∈ Subgroup.normalizer
      (bitFlipStabilizer.subgroupOf (pauliGroup (Fin 3)) : Set (pauliGroup (Fin 3))) := by
    rw [isStabilizerSubgroup_bitFlipStabilizer.mem_normalizer_iff_commute]; intro V hV
    rw [bitFlipStabilizer, closure_two_comm_involutions_mem bfGen1_sq bfGen2_sq bfGen_comm] at hV
    have hc1 : Commute Z1 ⟨pauliOpUnitary 0 ![1, 1, 0], pauliOpUnitary_mem_pauliGroup _ _⟩ :=
      (mem_pauliGroup_comm_iff _ _).mpr <| by
        simp only [Z1, pauliSymplecticRepr_pauliOp, symplecticPairing_def, dotProduct_zero,
          zero_dotProduct, add_zero]
    have hc2 : Commute Z1 ⟨pauliOpUnitary 0 ![0, 1, 1], pauliOpUnitary_mem_pauliGroup _ _⟩ :=
      (mem_pauliGroup_comm_iff _ _).mpr <| by
        simp only [Z1, pauliSymplecticRepr_pauliOp, symplecticPairing_def, dotProduct_zero,
          zero_dotProduct, add_zero]
    rcases hV with rfl | rfl | rfl | rfl
    · simp
    · exact congrArg Subtype.val hc1.eq
    · exact congrArg Subtype.val hc2.eq
    · exact congrArg Subtype.val (hc1.mul_right hc2).eq
  have hZ1_not : Z1 ∉ Subgroup.center (pauliGroup (Fin 3)) ⊔
      bitFlipStabilizer.subgroupOf (pauliGroup (Fin 3)) := by
    rw [mem_center_sup_subgroupOf_iff]; rintro ⟨r, V, hV, hmat⟩
    have hZ1_mat : Z1.val.val = (Complex.I ^ (0 : ZMod 4).val) • pauliOp 0 ![1, 0, 0] :=
      by simp [Z1, pauliOpUnitary]
    rw [bitFlipStabilizer, closure_two_comm_involutions_mem bfGen1_sq bfGen2_sq bfGen_comm] at hV
    rcases hV with rfl | rfl | rfl | rfl
    · rw [Submonoid.coe_one, ← pauliOp_zero_zero (ι := Fin 3)] at hmat
      have h0 := congrFun (pauliGroup_repr_unique (hZ1_mat.symm.trans hmat)).2.2 0
      revert h0; decide
    · have h0 := congrFun (pauliGroup_repr_unique (hZ1_mat.symm.trans
        (by simpa [pauliOpUnitary] using hmat))).2.2 1; revert h0; decide
    · have h0 := congrFun (pauliGroup_repr_unique (hZ1_mat.symm.trans
        (by simpa [pauliOpUnitary] using hmat))).2.2 0; revert h0; decide
    · rw [bfGen12_coe] at hmat
      have h0 := congrFun (pauliGroup_repr_unique (hZ1_mat.symm.trans hmat)).2.2 2
      revert h0; decide
  have hle : stabilizerMinDist bitFlipStabilizer ≤ 1 :=
    (stabilizerMinDist_le hZ1_norm hZ1_not).trans_eq (by
      simp only [Z1, pauliWeight_pauliOp, pauliSymplecticWeight_def]; decide)
  have hpos := stabilizerMinDist_pos_of_exists ⟨Z1, hZ1_norm, hZ1_not⟩; omega

end StabilizerWitnesses

end QuantumCode
