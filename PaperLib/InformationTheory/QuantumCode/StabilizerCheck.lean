module

public import PaperLib.InformationTheory.QuantumCode.CSSCode

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Binary Symplectic Parity-Check Matrices for General Stabilizer Codes

This module formalizes general (not necessarily CSS) binary stabilizer parity-check matrices
$H = [H_X \mid H_Z]$ with $H_X, H_Z \in \mathbb{F}_2^{r \times \iota}$:

1. The symplectic orthogonality condition `QuantumCode.IsSymplecticCheckPair`
   ($H_X H_Z^{\mathsf{T}} + H_Z H_X^{\mathsf{T}} = 0$) and the binary syndrome map
   `QuantumCode.checkPairSyndrome` ($\mathbf{e}_X, \mathbf{e}_Z \mapsto H_Z \mathbf{e}_X + H_X
   \mathbf{e}_Z$).
2. Hermitian Pauli unitaries `QuantumCode.pauliHermUnitary` in `Matrix.pauliGroup ι` and the
   check-matrix stabilizer subgroup `QuantumCode.checkStabilizerSubgroup`.
3. Under symplectic orthogonality and linear independence of the rows
   $(H_{X,i}, H_{Z,i}) \in \mathbb{F}_2^\iota \times \mathbb{F}_2^\iota$: validity as a
   stabilizer subgroup (`QuantumCode.isStabilizerSubgroup_checkStabilizerSubgroup`), exact
   cardinality $2^{|r|}$, codespace dimension $2^{|\iota| - |r|}$, normalizer and coset
   characterizations, and binary characterization of `QuantumCode.stabilizerMinDist`.

## Main declarations

* `QuantumCode.IsSymplecticCheckPair`, `QuantumCode.isSymplecticCheckPair_iff_symplecticPairing`,
  `QuantumCode.IsCSSPair.isSymplecticCheckPair_fromRows`
* `QuantumCode.checkPairSyndrome`, `QuantumCode.checkPairSyndrome_apply_eq_symplecticPairing`,
  `QuantumCode.singleErrorSyndromeX`, `QuantumCode.singleErrorSyndromeZ`,
  `QuantumCode.singleErrorSyndromeY`
* `QuantumCode.pauliHermUnitary`, `QuantumCode.checkStabilizerSubgroup`,
  `QuantumCode.isStabilizerSubgroup_checkStabilizerSubgroup`,
  `QuantumCode.natCard_checkStabilizerSubgroup`,
  `QuantumCode.finrank_stabilizerCodespace_checkStabilizerSubgroup`
* `QuantumCode.mem_normalizer_checkStabilizerSubgroup_iff`,
  `QuantumCode.mem_center_sup_checkStabilizerSubgroup_iff`,
  `QuantumCode.le_stabilizerMinDist_checkStabilizerSubgroup_iff`

## References

* Harsh Gupta, Mainak Bhattacharyya, Ritik Jain, Ankur Raina, *Bare-ancilla fault-tolerant
  syndrome extraction: General extensions of distance-three codes and structural criteria for
  graph codes*, arXiv:2501.12072 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumCode

open _root_.Matrix TauCeti
open PaperLib.QuantumCode

/-! ### 1. Symplectic Parity-Check Pairs and Binary Syndromes -/

section SymplecticCheckDefs

variable {r ι : Type*}

/-- Binary symplectic orthogonality condition `HX * HZᵀ + HZ * HXᵀ = 0` over `ZMod 2`. -/
def IsSymplecticCheckPair [Fintype ι] (HX HZ : Matrix r ι (ZMod 2)) : Prop :=
  HX * HZᵀ + HZ * HXᵀ = 0

theorem isSymplecticCheckPair_def [Fintype ι] (HX HZ : Matrix r ι (ZMod 2)) :
    IsSymplecticCheckPair HX HZ = (HX * HZᵀ + HZ * HXᵀ = 0) := by rfl

@[simp, grind =] theorem isSymplecticCheckPair_iff [Fintype ι]
    {HX HZ : Matrix r ι (ZMod 2)} :
    IsSymplecticCheckPair HX HZ ↔ HX * HZᵀ + HZ * HXᵀ = 0 := by rfl

/-- Row-wise symplectic pairing characterization of `IsSymplecticCheckPair`. -/
theorem isSymplecticCheckPair_iff_symplecticPairing [Fintype ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    IsSymplecticCheckPair HX HZ ↔
      ∀ i j : r, symplecticPairing (HX.row i) (HZ.row i) (HX.row j) (HZ.row j) = 0 := by
  rw [isSymplecticCheckPair_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp [symplecticPairing_def, Matrix.mul_apply, dotProduct, Matrix.row]

/-- Every CSS pair `(HX, HZ)` defines a symplectic check pair in block form `[HX | 0 ; 0 | HZ]`. -/
theorem IsCSSPair.isSymplecticCheckPair_fromRows {rX rZ : Type*} [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (hcss : IsCSSPair HX HZ) :
    IsSymplecticCheckPair (Matrix.fromRows HX (0 : Matrix rZ ι (ZMod 2)))
      (Matrix.fromRows (0 : Matrix rX ι (ZMod 2)) HZ) := by
  rw [isSymplecticCheckPair_iff_symplecticPairing]
  rintro (i | i) (j | j)
  · simp [symplecticPairing_def, dotProduct, Matrix.row]
  · rw [symplecticPairing_def]
    simp only [Matrix.row, dotProduct, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact hcss.row_dotProduct_eq_zero i j
  · rw [symplecticPairing_def]
    simp only [Matrix.row, dotProduct, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact hcss.symm.row_dotProduct_eq_zero i j
  · simp [symplecticPairing_def, dotProduct, Matrix.row]

/-- Binary syndrome `HZ *ᵥ a + HX *ᵥ b` of a Pauli error `(a, b)` for check pair `(HX, HZ)`. -/
def checkPairSyndrome [Fintype ι] (HX HZ : Matrix r ι (ZMod 2))
    (a b : ι → ZMod 2) : r → ZMod 2 :=
  HZ *ᵥ a + HX *ᵥ b

theorem checkPairSyndrome_def [Fintype ι] (HX HZ : Matrix r ι (ZMod 2))
    (a b : ι → ZMod 2) :
    checkPairSyndrome HX HZ a b = HZ *ᵥ a + HX *ᵥ b := by rfl

@[simp, grind =] theorem checkPairSyndrome_apply [Fintype ι]
    (HX HZ : Matrix r ι (ZMod 2)) (a b : ι → ZMod 2) (i : r) :
    checkPairSyndrome HX HZ a b i = (HZ *ᵥ a + HX *ᵥ b) i := by rfl

@[simp] theorem checkPairSyndrome_zero [Fintype ι] (HX HZ : Matrix r ι (ZMod 2)) :
    checkPairSyndrome HX HZ 0 0 = 0 := by
  simp [checkPairSyndrome_def]

@[simp] theorem checkPairSyndrome_add [Fintype ι] (HX HZ : Matrix r ι (ZMod 2))
    (a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    checkPairSyndrome HX HZ (a₁ + a₂) (b₁ + b₂) =
      checkPairSyndrome HX HZ a₁ b₁ + checkPairSyndrome HX HZ a₂ b₂ := by
  simp only [checkPairSyndrome_def, Matrix.mulVec_add]
  abel

/-- Row `i` of `checkPairSyndrome HX HZ a b` equals the symplectic pairing with row `i`. -/
theorem checkPairSyndrome_apply_eq_symplecticPairing [Fintype ι]
    (HX HZ : Matrix r ι (ZMod 2)) (a b : ι → ZMod 2) (i : r) :
    checkPairSyndrome HX HZ a b i = symplecticPairing (HX.row i) (HZ.row i) a b := by
  simp only [checkPairSyndrome_def, Pi.add_apply, Matrix.mulVec, symplecticPairing_def,
    Matrix.row, dotProduct]
  exact add_comm _ _

/-- Every stabilizer generator row has zero syndrome under a symplectic check pair. -/
theorem checkPairSyndrome_row_eq_zero [Fintype ι] {HX HZ : Matrix r ι (ZMod 2)}
    (h : IsSymplecticCheckPair HX HZ) (i : r) :
    checkPairSyndrome HX HZ (HX.row i) (HZ.row i) = 0 := by
  ext j
  rw [checkPairSyndrome_apply_eq_symplecticPairing, Pi.zero_apply, symplecticPairing_comm]
  exact (isSymplecticCheckPair_iff_symplecticPairing HX HZ).mp h i j

/-- Syndrome of a single-qubit `X` error at qubit `q` (column `q` of `HZ`). -/
def singleErrorSyndromeX [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (q : ι) : r → ZMod 2 :=
  checkPairSyndrome HX HZ (Pi.single q 1) 0

/-- Syndrome of a single-qubit `Z` error at qubit `q` (column `q` of `HX`). -/
def singleErrorSyndromeZ [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (q : ι) : r → ZMod 2 :=
  checkPairSyndrome HX HZ 0 (Pi.single q 1)

/-- Syndrome of a single-qubit `Y` error at qubit `q` (sum of columns `q` of `HX` and `HZ`). -/
def singleErrorSyndromeY [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (q : ι) : r → ZMod 2 :=
  checkPairSyndrome HX HZ (Pi.single q 1) (Pi.single q 1)

@[simp] theorem singleErrorSyndromeX_apply [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) (i : r) :
    singleErrorSyndromeX HX HZ q i = HZ i q := by
  simp [singleErrorSyndromeX]

@[simp] theorem singleErrorSyndromeZ_apply [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) (i : r) :
    singleErrorSyndromeZ HX HZ q i = HX i q := by
  simp [singleErrorSyndromeZ]

@[simp] theorem singleErrorSyndromeY_apply [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) (i : r) :
    singleErrorSyndromeY HX HZ q i = HX i q + HZ i q := by
  simp [singleErrorSyndromeY, add_comm]

theorem singleErrorSyndromeY_eq_add [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) :
    singleErrorSyndromeY HX HZ q = singleErrorSyndromeX HX HZ q + singleErrorSyndromeZ HX HZ q := by
  ext i
  simp [add_comm]

/-- Combined row space `{ (c ᵥ* HX, c ᵥ* HZ) | c : r → ZMod 2 }` of `(HX, HZ)`. -/
def checkRowSpace (HX HZ : Matrix r ι (ZMod 2)) :
    Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range fun i : r ↦ (HX.row i, HZ.row i))

theorem mem_checkRowSpace_iff [Fintype r] {HX HZ : Matrix r ι (ZMod 2)}
    {v : (ι → ZMod 2) × (ι → ZMod 2)} :
    v ∈ checkRowSpace HX HZ ↔ ∃ c : r → ZMod 2, v = (c ᵥ* HX, c ᵥ* HZ) := by
  rw [checkRowSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, Prod.ext ?_ ?_⟩ <;> ext q <;>
      simp [Prod.fst_sum, Prod.snd_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
  · rintro ⟨c, rfl⟩
    refine ⟨c, Prod.ext ?_ ?_⟩ <;> ext q <;>
      simp [Prod.fst_sum, Prod.snd_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]

/-- Every element in `checkRowSpace HX HZ` has zero syndrome when `(HX, HZ)` is symplectic. -/
theorem checkPairSyndrome_eq_zero_of_mem_checkRowSpace [Fintype ι]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    {a b : ι → ZMod 2} (hab : (a, b) ∈ checkRowSpace HX HZ) :
    checkPairSyndrome HX HZ a b = 0 := by
  have hv : ∀ v ∈ checkRowSpace HX HZ, checkPairSyndrome HX HZ v.1 v.2 = 0 := by
    intro v hv
    change v ∈ Submodule.span (ZMod 2) (Set.range fun i : r ↦ (HX.row i, HZ.row i)) at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact checkPairSyndrome_row_eq_zero h i
    | zero => exact checkPairSyndrome_zero HX HZ
    | add x y _ _ hx hy =>
      rw [Prod.fst_add, Prod.snd_add, checkPairSyndrome_add, hx, hy, add_zero]
    | smul c x _ hx =>
      rcases (show c = 0 ∨ c = 1 from match c with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl)
        with rfl | rfl
      · simp
      · simpa using hx
  exact hv (a, b) hab

end SymplecticCheckDefs

/-! ### 2. Hermitian Pauli Unitaries and Stabilizer Subgroup of a Check Pair -/

section CheckStabilizer

variable {r ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma complex_I_pow_mod4 (k : ℕ) :
    Complex.I ^ k = Complex.I ^ ((k : ZMod 4).val) := by
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  rw [← pow_add, complex_I_pow_mod4]; simp

/-- Hermitian multi-qubit Pauli operator `pauliHermOp a b` as a unitary matrix. -/
noncomputable def pauliHermUnitary (a b : ι → ZMod 2) : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨pauliHermOp a b, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, pauliHermOp_eq_smul_pauliOp,
      conjTranspose_smul, smul_mul_smul_comm, pauliOp_mul_conjTranspose_self,
      star_pow, Complex.star_def, Complex.conj_I, neg_pow,
      mul_left_comm (Complex.I ^ _) ((-1 : ℂ) ^ _),
      ← mul_pow Complex.I Complex.I, Complex.I_mul_I,
      ← mul_pow (-1 : ℂ) (-1), neg_mul_neg, one_mul, one_pow, one_smul]⟩

@[simp] theorem coe_pauliHermUnitary (a b : ι → ZMod 2) :
    (pauliHermUnitary a b : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = pauliHermOp a b := by rfl

theorem pauliHermUnitary_eq_phase_mul (a b : ι → ZMod 2) :
    pauliHermUnitary a b =
      pauliPhaseUnitary ι (∑ i : ι, (a i * b i).val : ℕ) * pauliOpUnitary a b := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_pauliHermUnitary]
  change pauliHermOp a b =
    ((Complex.I ^ ((∑ i : ι, (a i * b i).val : ℕ) : ZMod 4).val) • (1 : Matrix _ _ ℂ)) *
      pauliOp a b
  rw [pauliHermOp_eq_smul_pauliOp, smul_mul_assoc, Matrix.one_mul, ← complex_I_pow_mod4]

theorem pauliHermUnitary_mem_pauliGroup (a b : ι → ZMod 2) :
    pauliHermUnitary a b ∈ pauliGroup ι := by
  rw [pauliHermUnitary_eq_phase_mul]
  exact mul_mem (pauliPhaseUnitary_mem_pauliGroup _) (pauliOpUnitary_mem_pauliGroup a b)

@[simp] theorem pauliSymplecticRepr_pauliHermUnitary (a b : ι → ZMod 2) :
    pauliSymplecticRepr ⟨pauliHermUnitary a b, pauliHermUnitary_mem_pauliGroup a b⟩ = (a, b) := by
  rw [pauliSymplecticRepr_eq_iff]
  refine ⟨((∑ i : ι, (a i * b i).val : ℕ) : ZMod 4), ?_⟩
  rw [coe_pauliHermUnitary, pauliHermOp_eq_smul_pauliOp, ← complex_I_pow_mod4]

@[simp] theorem pauliHermUnitary_sq_eq_one (a b : ι → ZMod 2) :
    pauliHermUnitary a b ^ 2 = 1 :=
  Subtype.ext <| by rw [sq, Submonoid.coe_mul, coe_pauliHermUnitary, pauliHermOp_mul_self]; rfl

theorem pauliHermUnitary_comm_iff (a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    Commute (pauliHermUnitary a₁ b₁) (pauliHermUnitary a₂ b₂) ↔
      symplecticPairing a₁ b₁ a₂ b₂ = 0 := by
  let U₁ : pauliGroup ι := ⟨pauliHermUnitary a₁ b₁, pauliHermUnitary_mem_pauliGroup a₁ b₁⟩
  let U₂ : pauliGroup ι := ⟨pauliHermUnitary a₂ b₂, pauliHermUnitary_mem_pauliGroup a₂ b₂⟩
  have hiff : Commute (pauliHermUnitary a₁ b₁) (pauliHermUnitary a₂ b₂) ↔ Commute U₁ U₂ :=
    ⟨fun h ↦ Subtype.ext h.eq, fun h ↦ congrArg Subtype.val h.eq⟩
  rw [hiff, mem_pauliGroup_comm_iff]
  simp [U₁, U₂]

/-- Stabilizer subgroup generated by the Hermitian Pauli rows of `(HX, HZ)`. -/
noncomputable def checkStabilizerSubgroup (HX HZ : Matrix r ι (ZMod 2)) :
    Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
  Subgroup.closure {U | ∃ i : r, U = pauliHermUnitary (HX.row i) (HZ.row i)}

theorem pauliHermUnitary_row_mem_checkStabilizerSubgroup (HX HZ : Matrix r ι (ZMod 2)) (i : r) :
    pauliHermUnitary (HX.row i) (HZ.row i) ∈ checkStabilizerSubgroup HX HZ :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- Every element of `checkStabilizerSubgroup HX HZ` belongs to `pauliGroup ι`. -/
theorem checkStabilizerSubgroup_le_pauliGroup (HX HZ : Matrix r ι (ZMod 2)) :
    checkStabilizerSubgroup HX HZ ≤ pauliGroup ι := by
  rw [checkStabilizerSubgroup, Subgroup.closure_le]
  rintro U ⟨i, rfl⟩
  exact pauliHermUnitary_mem_pauliGroup (HX.row i) (HZ.row i)

private theorem checkStabilizerSubgroup_comm {HX HZ : Matrix r ι (ZMod 2)}
    (h : IsSymplecticCheckPair HX HZ) :
    ∀ U ∈ checkStabilizerSubgroup HX HZ, ∀ V ∈ checkStabilizerSubgroup HX HZ, U * V = V * U := by
  have hgen_comm : ∀ i j : r,
      Commute (pauliHermUnitary (HX.row i) (HZ.row i))
        (pauliHermUnitary (HX.row j) (HZ.row j)) := fun i j ↦
    (pauliHermUnitary_comm_iff _ _ _ _).mpr
      ((isSymplecticCheckPair_iff_symplecticPairing HX HZ).mp h i j)
  have hgen_sub : ∀ (i : r) V, V ∈ checkStabilizerSubgroup HX HZ →
      Commute (pauliHermUnitary (HX.row i) (HZ.row i)) V := by
    intro i V hV
    refine Subgroup.closure_induction (p := fun V _ ↦ Commute _ V)
      (fun U hU ↦ ?_) (Commute.one_right _)
      (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂) (fun _ _ h₁ ↦ h₁.inv_right) hV
    obtain ⟨j, rfl⟩ := hU
    exact hgen_comm i j
  intro U hU V hV
  refine (Subgroup.closure_induction (p := fun U _ ↦ Commute U V)
    (fun W hW ↦ ?_) (Commute.one_left V)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_left h₂) (fun _ _ h₁ ↦ h₁.inv_left) hU).eq
  obtain ⟨i, rfl⟩ := hW
  exact hgen_sub i V hV

theorem pauliSymplecticRepr_mem_checkRowSpace {HX HZ : Matrix r ι (ZMod 2)}
    {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ checkStabilizerSubgroup HX HZ) :
    pauliSymplecticRepr ⟨U, checkStabilizerSubgroup_le_pauliGroup HX HZ hU⟩ ∈
      checkRowSpace HX HZ := by
  let S' : Subgroup (pauliGroup ι) := (checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι)
  let H : Subgroup (pauliGroup ι) :=
    { carrier := {V | pauliSymplecticRepr V ∈ checkRowSpace HX HZ}
      one_mem' := by rw [Set.mem_ofPred_eq, pauliSymplecticRepr_one]; exact Submodule.zero_mem _
      mul_mem' := fun {V₁ V₂} h₁ h₂ ↦ by
        rw [Set.mem_ofPred_eq, pauliSymplecticRepr_mul]
        exact Submodule.add_mem _ h₁ h₂
      inv_mem' := fun {V} hV ↦ by
        have hrepr : pauliSymplecticRepr V⁻¹ = pauliSymplecticRepr V := by
          have h0 : pauliSymplecticRepr V⁻¹ + pauliSymplecticRepr V = 0 := by
            rw [← pauliSymplecticRepr_mul, inv_mul_cancel, pauliSymplecticRepr_one]; rfl
          exact Prod.ext
            (funext fun q ↦ CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.fst h0) q))
            (funext fun q ↦ CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.snd h0) q))
        simpa [hrepr] using hV }
  have hle : S' ≤ H := by
    intro V hV
    change V.val ∈ checkStabilizerSubgroup HX HZ at hV
    refine Subgroup.closure_induction (p := fun W (hW : W ∈ checkStabilizerSubgroup HX HZ) ↦
        (⟨W, checkStabilizerSubgroup_le_pauliGroup HX HZ hW⟩ : pauliGroup ι) ∈ H)
      ?_ ?_ ?_ ?_ hV
    · intro W hW
      obtain ⟨i, rfl⟩ := hW
      change pauliSymplecticRepr ⟨pauliHermUnitary (HX.row i) (HZ.row i), _⟩ ∈ checkRowSpace HX HZ
      rw [pauliSymplecticRepr_pauliHermUnitary]
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact H.one_mem
    · intro W₁ W₂ h₁ h₂ ih₁ ih₂
      exact H.mul_mem ih₁ ih₂
    · intro W hW ih
      exact H.inv_mem ih
  exact hle (by exact hU)

private noncomputable def checkWordList (HX HZ : Matrix r ι (ZMod 2)) (c : r → ZMod 2) :
    List r → unitaryGroup (ι → ZMod 2) ℂ
  | [] => 1
  | i :: L =>
    (if c i = 0 then 1 else pauliHermUnitary (HX.row i) (HZ.row i)) * checkWordList HX HZ c L

private lemma checkWordList_mem (HX HZ : Matrix r ι (ZMod 2)) (c : r → ZMod 2) (L : List r) :
    checkWordList HX HZ c L ∈ checkStabilizerSubgroup HX HZ := by
  induction L with
  | nil => exact one_mem _
  | cons i L ih =>
    refine mul_mem ?_ ih
    split_ifs
    · exact one_mem _
    · exact pauliHermUnitary_row_mem_checkStabilizerSubgroup HX HZ i

private lemma checkWordList_symplecticRepr (HX HZ : Matrix r ι (ZMod 2)) (c : r → ZMod 2)
    (L : List r) :
    pauliSymplecticRepr ⟨checkWordList HX HZ c L,
        checkStabilizerSubgroup_le_pauliGroup HX HZ (checkWordList_mem HX HZ c L)⟩ =
      ((L.map fun i ↦ c i • HX.row i).sum, (L.map fun i ↦ c i • HZ.row i).sum) := by
  induction L with
  | nil =>
    change pauliSymplecticRepr (1 : pauliGroup ι) = (0, 0)
    simp
  | cons i L ih =>
    let g : pauliGroup ι := ⟨if c i = 0 then 1 else pauliHermUnitary (HX.row i) (HZ.row i),
      by split_ifs; exacts [one_mem _, pauliHermUnitary_mem_pauliGroup _ _]⟩
    let t : pauliGroup ι := ⟨checkWordList HX HZ c L,
      checkStabilizerSubgroup_le_pauliGroup HX HZ (checkWordList_mem HX HZ c L)⟩
    have hgt : (⟨checkWordList HX HZ c (i :: L),
        checkStabilizerSubgroup_le_pauliGroup HX HZ (checkWordList_mem HX HZ c (i :: L))⟩ :
        pauliGroup ι) = g * t := by
      apply Subtype.ext; rfl
    rw [hgt, pauliSymplecticRepr_mul, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    rcases zmod2_cases (c i) with hc | hc
    · have hg0 : g = 1 := by apply Subtype.ext; simp [g, hc]
      simp [hg0, hc]
    · have hg1 : g = ⟨pauliHermUnitary (HX.row i) (HZ.row i),
          pauliHermUnitary_mem_pauliGroup _ _⟩ := by
        apply Subtype.ext; simp [g, hc]
      simp [hg1, hc, Prod.mk_add_mk]

private lemma checkWordList_zero (HX HZ : Matrix r ι (ZMod 2)) (L : List r) :
    checkWordList HX HZ 0 L = 1 := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [checkWordList, ih]

private lemma checkWordList_mul {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (c₁ c₂ : r → ZMod 2) (L : List r) :
    checkWordList HX HZ c₁ L * checkWordList HX HZ c₂ L = checkWordList HX HZ (c₁ + c₂) L := by
  induction L with
  | nil => simp [checkWordList]
  | cons i L ih =>
    simp only [checkWordList, Pi.add_apply]
    let a₁ : unitaryGroup (ι → ZMod 2) ℂ :=
      if c₁ i = 0 then 1 else pauliHermUnitary (HX.row i) (HZ.row i)
    let a₂ : unitaryGroup (ι → ZMod 2) ℂ :=
      if c₂ i = 0 then 1 else pauliHermUnitary (HX.row i) (HZ.row i)
    have ha₂ : a₂ ∈ checkStabilizerSubgroup HX HZ := by
      dsimp [a₂]; split_ifs
      · exact one_mem _
      · exact pauliHermUnitary_row_mem_checkStabilizerSubgroup HX HZ i
    have hcomm : checkWordList HX HZ c₁ L * a₂ = a₂ * checkWordList HX HZ c₁ L :=
      checkStabilizerSubgroup_comm h _ (checkWordList_mem HX HZ c₁ L) _ ha₂
    calc (a₁ * checkWordList HX HZ c₁ L) * (a₂ * checkWordList HX HZ c₂ L)
        = a₁ * ((checkWordList HX HZ c₁ L * a₂) * checkWordList HX HZ c₂ L) := by
            simp only [mul_assoc]
      _ = (a₁ * a₂) * (checkWordList HX HZ c₁ L * checkWordList HX HZ c₂ L) := by
            rw [hcomm]; simp only [mul_assoc]
      _ = (if c₁ i + c₂ i = 0 then 1 else pauliHermUnitary (HX.row i) (HZ.row i)) *
            checkWordList HX HZ (c₁ + c₂) L := by
            rw [ih]
            congr 1
            rcases zmod2_cases (c₁ i) with h1 | h1 <;> rcases zmod2_cases (c₂ i) with h2 | h2
            · simp [a₁, a₂, h1, h2]
            · simp [a₁, a₂, h1, h2]
            · simp [a₁, a₂, h1, h2]
            · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              simp [a₁, a₂, h1, h2, h11, ← sq]

private lemma checkWordList_single (HX HZ : Matrix r ι (ZMod 2)) [DecidableEq r]
    {L : List r} (hnodup : L.Nodup) {i : r} (hi : i ∈ L) :
    checkWordList HX HZ (Pi.single i 1) L = pauliHermUnitary (HX.row i) (HZ.row i) := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hi with rfl | hiL
    · have h0 : ∀ j ∈ L, (Pi.single i (1 : ZMod 2) : r → ZMod 2) j = 0 := fun j hj ↦
        by simp [show j ≠ i from fun hji ↦ hnodup.1 (hji ▸ hj)]
      have hrest : checkWordList HX HZ (Pi.single i 1) L = 1 := by
        clear ih hnodup hi
        induction L with
        | nil => rfl
        | cons b L' ih' =>
          simp only [checkWordList, h0 b List.mem_cons_self, ↓reduceIte, one_mul]
          exact ih' (fun j hj ↦ h0 j (List.mem_cons_of_mem b hj))
      simp [checkWordList, hrest]
    · have hne : a ≠ i := fun hai ↦ hnodup.1 (hai ▸ hiL)
      simp [checkWordList, Pi.single_eq_of_ne hne, ih hnodup.2 hiL]

private noncomputable def checkWordOp [Fintype r] (HX HZ : Matrix r ι (ZMod 2))
    (c : r → ZMod 2) : unitaryGroup (ι → ZMod 2) ℂ :=
  checkWordList HX HZ c (Finset.univ : Finset r).toList

private lemma checkWordOp_mem_checkStabilizerSubgroup [Fintype r]
    (HX HZ : Matrix r ι (ZMod 2)) (c : r → ZMod 2) :
    checkWordOp HX HZ c ∈ checkStabilizerSubgroup HX HZ :=
  checkWordList_mem HX HZ c _

private lemma checkWordOp_symplecticRepr [Fintype r]
    (HX HZ : Matrix r ι (ZMod 2)) (c : r → ZMod 2) :
    pauliSymplecticRepr ⟨checkWordOp HX HZ c,
        checkStabilizerSubgroup_le_pauliGroup HX HZ
          (checkWordOp_mem_checkStabilizerSubgroup HX HZ c)⟩ =
      (c ᵥ* HX, c ᵥ* HZ) := by
  classical
  change pauliSymplecticRepr ⟨checkWordList HX HZ c (Finset.univ : Finset r).toList, _⟩ = _
  rw [checkWordList_symplecticRepr]
  have h1 : ((Finset.univ : Finset r).toList.map fun i ↦ c i • HX.row i).sum = c ᵥ* HX := by
    rw [Finset.sum_map_toList]
    ext q; simp [Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
  have h2 : ((Finset.univ : Finset r).toList.map fun i ↦ c i • HZ.row i).sum = c ᵥ* HZ := by
    rw [Finset.sum_map_toList]
    ext q; simp [Matrix.vecMul_eq_sum, Finset.sum_apply, Matrix.row]
  exact Prod.ext h1 h2

private lemma checkStabilizerSubgroup_eq_range_checkWordOp [Fintype r]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    {U : unitaryGroup (ι → ZMod 2) ℂ} (hU : U ∈ checkStabilizerSubgroup HX HZ) :
    ∃ c : r → ZMod 2, U = checkWordOp HX HZ c := by
  classical
  let H : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
    { carrier := Set.range (checkWordOp HX HZ)
      one_mem' := ⟨0, by dsimp only [checkWordOp]; exact checkWordList_zero HX HZ _⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by dsimp only [checkWordOp]; exact (checkWordList_mul h c₁ c₂ _).symm⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        symm
        rw [inv_eq_iff_mul_eq_one]
        dsimp only [checkWordOp]
        rw [checkWordList_mul h c c _,
          show c + c = 0 from funext fun i ↦ CharTwo.add_self_eq_zero (c i),
          checkWordList_zero] }
  have hle : checkStabilizerSubgroup HX HZ ≤ H := by
    rw [checkStabilizerSubgroup, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    dsimp only [checkWordOp]
    exact checkWordList_single HX HZ (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := hle hU
  exact ⟨c, hc.symm⟩

private lemma checkWordOp_injective [Fintype r] {HX HZ : Matrix r ι (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) :
    Function.Injective (checkWordOp HX HZ) := by
  intro c₁ c₂ heq
  have hrepr :
      pauliSymplecticRepr ⟨checkWordOp HX HZ c₁,
        checkStabilizerSubgroup_le_pauliGroup HX HZ
          (checkWordOp_mem_checkStabilizerSubgroup HX HZ c₁)⟩ =
      pauliSymplecticRepr ⟨checkWordOp HX HZ c₂,
        checkStabilizerSubgroup_le_pauliGroup HX HZ
          (checkWordOp_mem_checkStabilizerSubgroup HX HZ c₂)⟩ := by
    congr 2
  rw [checkWordOp_symplecticRepr, checkWordOp_symplecticRepr] at hrepr
  have hdiff : ∑ i : r, (c₁ i - c₂ i) • (HX.row i, HZ.row i) = 0 := by
    rw [Prod.ext_iff] at hrepr
    ext q
    · have hq := congrFun hrepr.1 q
      simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        Prod.fst_zero, Pi.zero_apply]
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply] at hq
      simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hq
    · have hq := congrFun hrepr.2 q
      simp only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Prod.snd_zero, Pi.zero_apply]
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply] at hq
      simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hq
  have h0 := linearIndependent_iff'.mp hli Finset.univ (fun i ↦ c₁ i - c₂ i) hdiff
  ext i
  exact sub_eq_zero.mp (h0 i (Finset.mem_univ i))

/-- A symplectic check pair `(HX, HZ)` whose combined rows `(HX.row i, HZ.row i)` are linearly
independent over `ZMod 2` generates a valid quantum stabilizer subgroup. -/
theorem isStabilizerSubgroup_checkStabilizerSubgroup [Finite r]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) :
    IsStabilizerSubgroup (checkStabilizerSubgroup HX HZ) := by
  cases nonempty_fintype r
  refine ⟨checkStabilizerSubgroup_le_pauliGroup HX HZ, checkStabilizerSubgroup_comm h, ?_⟩
  intro hneg
  obtain ⟨c, hc⟩ := checkStabilizerSubgroup_eq_range_checkWordOp h hneg
  have hneg_repr :
      pauliSymplecticRepr ⟨negOneUnitary ι,
        checkStabilizerSubgroup_le_pauliGroup HX HZ hneg⟩ = (0, 0) := by
    rw [pauliSymplecticRepr_eq_iff]
    refine ⟨2, ?_⟩
    rw [coe_negOneUnitary, show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq, neg_smul, one_smul,
      pauliOp_zero_zero]
  have hc0 : c = 0 := by
    have hrepr :
        pauliSymplecticRepr ⟨checkWordOp HX HZ c,
          checkStabilizerSubgroup_le_pauliGroup HX HZ
            (checkWordOp_mem_checkStabilizerSubgroup HX HZ c)⟩ = (0, 0) := by
      rw [← hneg_repr]
      congr 2
      exact hc.symm
    rw [checkWordOp_symplecticRepr] at hrepr
    have hdiff : ∑ i : r, c i • (HX.row i, HZ.row i) = 0 := by
      rw [Prod.ext_iff] at hrepr
      ext q
      · have hq := congrFun hrepr.1 q
        simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Prod.fst_zero, Pi.zero_apply]
        simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.zero_apply] at hq
        exact hq
      · have hq := congrFun hrepr.2 q
        simp only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Prod.snd_zero, Pi.zero_apply]
        simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.zero_apply] at hq
        exact hq
    have h0 := linearIndependent_iff'.mp hli Finset.univ c hdiff
    exact funext fun i ↦ h0 i (Finset.mem_univ i)
  rw [hc0] at hc
  change negOneUnitary ι = checkWordList HX HZ 0 (Finset.univ : Finset r).toList at hc
  rw [checkWordList_zero] at hc
  have h00 := congr_fun₂ (congrArg Subtype.val hc) 0 0
  rw [coe_negOneUnitary, Submonoid.coe_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- Cardinality of `checkStabilizerSubgroup HX HZ` is `2 ^ Fintype.card r`. -/
theorem natCard_checkStabilizerSubgroup [Fintype r]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) :
    Nat.card (checkStabilizerSubgroup HX HZ) = 2 ^ Fintype.card r := by
  classical
  let e : (r → ZMod 2) ≃ checkStabilizerSubgroup HX HZ :=
    Equiv.ofBijective
      (fun c ↦ ⟨checkWordOp HX HZ c, checkWordOp_mem_checkStabilizerSubgroup HX HZ c⟩)
      ⟨fun c₁ c₂ h12 ↦ checkWordOp_injective hli (congrArg Subtype.val h12),
       fun U ↦ by
         obtain ⟨c, hc⟩ := checkStabilizerSubgroup_eq_range_checkWordOp h U.property
         exact ⟨c, Subtype.ext hc.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- Dimension of `stabilizerCodespace (checkStabilizerSubgroup HX HZ)` is `2 ^ (|ι| - |r|)`. -/
theorem finrank_stabilizerCodespace_checkStabilizerSubgroup [Fintype r]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    (hle : Fintype.card r ≤ Fintype.card ι) :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) =
      2 ^ (Fintype.card ι - Fintype.card r) := by
  have hS := isStabilizerSubgroup_checkStabilizerSubgroup h hli
  have hdim := natCard_mul_finrank_stabilizerCodespace hS
  rw [natCard_checkStabilizerSubgroup h hli] at hdim
  have hexp : Fintype.card ι = Fintype.card r + (Fintype.card ι - Fintype.card r) := by omega
  rw [hexp, pow_add 2 (Fintype.card r)] at hdim
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) hdim

/-- An element `U ∈ pauliGroup ι` lies in the normalizer of `checkStabilizerSubgroup HX HZ` iff
its symplectic pair has zero syndrome. -/
theorem mem_normalizer_checkStabilizerSubgroup_iff [Finite r]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {U : pauliGroup ι} :
    U ∈ Subgroup.normalizer
      ((checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ↔
      checkPairSyndrome HX HZ (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2 = 0 := by
  cases nonempty_fintype r
  have hS := isStabilizerSubgroup_checkStabilizerSubgroup h hli
  rw [hS.mem_normalizer_iff_commute]
  constructor
  · intro hcomm
    ext i
    rw [checkPairSyndrome_apply_eq_symplecticPairing, Pi.zero_apply, symplecticPairing_comm]
    let V := pauliHermUnitary (HX.row i) (HZ.row i)
    have hV : V ∈ checkStabilizerSubgroup HX HZ :=
      pauliHermUnitary_row_mem_checkStabilizerSubgroup HX HZ i
    let V' : pauliGroup ι := ⟨V, hS.1 hV⟩
    have hc := (mem_pauliGroup_comm_iff U V').mp (Subtype.ext (hcomm V hV))
    simpa [V', V] using hc
  · intro hsyn V hV
    obtain ⟨c, rfl⟩ := checkStabilizerSubgroup_eq_range_checkWordOp h hV
    let V' : pauliGroup ι := ⟨checkWordOp HX HZ c, hS.1 hV⟩
    have hc := (mem_pauliGroup_comm_iff U V').mpr <| by
      rw [show (pauliSymplecticRepr V').1 = c ᵥ* HX from
          congrArg Prod.fst (checkWordOp_symplecticRepr HX HZ c),
        show (pauliSymplecticRepr V').2 = c ᵥ* HZ from
          congrArg Prod.snd (checkWordOp_symplecticRepr HX HZ c)]
      rw [symplecticPairing_comm]
      have h1 : ((c ᵥ* HX) ⬝ᵥ (pauliSymplecticRepr U).2) =
          ∑ i : r, c i * (HX.row i ⬝ᵥ (pauliSymplecticRepr U).2) := by
        rw [Matrix.vecMul_eq_sum, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul, Matrix.row]
      have h2 : ((c ᵥ* HZ) ⬝ᵥ (pauliSymplecticRepr U).1) =
          ∑ i : r, c i * (HZ.row i ⬝ᵥ (pauliSymplecticRepr U).1) := by
        rw [Matrix.vecMul_eq_sum, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul, Matrix.row]
      rw [symplecticPairing_def, h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← mul_add, ← symplecticPairing_def, ← checkPairSyndrome_apply_eq_symplecticPairing,
        hsyn, Pi.zero_apply, mul_zero]
    exact congrArg Subtype.val hc.eq

/-- Characterization of `Z(pauliGroup ι) ⊔ checkStabilizerSubgroup HX HZ` via `checkRowSpace`. -/
theorem mem_center_sup_checkStabilizerSubgroup_iff [Finite r]
    {HX HZ : Matrix r ι (ZMod 2)} (U : pauliGroup ι) :
    U ∈ Subgroup.center (pauliGroup ι) ⊔
        (checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) ↔
      pauliSymplecticRepr U ∈ checkRowSpace HX HZ := by
  cases nonempty_fintype r
  rw [mem_center_sup_subgroupOf_iff]
  constructor
  · rintro ⟨ph, V, hV, hUV⟩
    have hVrepr := pauliSymplecticRepr_mem_checkRowSpace hV
    let V' : pauliGroup ι := ⟨V, checkStabilizerSubgroup_le_pauliGroup HX HZ hV⟩
    have heq : pauliSymplecticRepr U = pauliSymplecticRepr V' := by
      rw [pauliSymplecticRepr_eq_iff]
      refine ⟨ph + pauliPhase V', ?_⟩
      rw [hUV, pauliGroup_coe_eq_phase_smul_pauliOp V', smul_smul, complex_I_pow_val_add]
    exact heq ▸ hVrepr
  · intro hrow
    obtain ⟨c, hc⟩ := mem_checkRowSpace_iff.mp hrow
    let V := checkWordOp HX HZ c
    have hV : V ∈ checkStabilizerSubgroup HX HZ := checkWordOp_mem_checkStabilizerSubgroup HX HZ c
    let V' : pauliGroup ι := ⟨V, checkStabilizerSubgroup_le_pauliGroup HX HZ hV⟩
    have hrepr : pauliSymplecticRepr U = pauliSymplecticRepr V' := by
      rw [hc, checkWordOp_symplecticRepr]
    have hphase_eq : ∃ r' : ZMod 4, U.val.val = (Complex.I ^ r'.val) • V.val := by
      refine ⟨pauliPhase U - pauliPhase V', ?_⟩
      have hU := pauliGroup_coe_eq_phase_smul_pauliOp U
      have hV' := pauliGroup_coe_eq_phase_smul_pauliOp V'
      rw [← hrepr] at hV'
      change U.val.val = (Complex.I ^ (pauliPhase U - pauliPhase V').val) • V'.val.val
      rw [hU, hV', smul_smul, complex_I_pow_val_add, sub_add_cancel]
    obtain ⟨ph, hUV⟩ := hphase_eq
    exact ⟨ph, V, hV, hUV⟩

/-- Purely binary criterion for minimum distance `d ≤ stabilizerMinDist (checkStabilizerSubgroup)`.
-/
theorem le_stabilizerMinDist_checkStabilizerSubgroup_iff [Finite r]
    {HX HZ : Matrix r ι (ZMod 2)} (h : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    (hne : ∃ a b : ι → ZMod 2,
      checkPairSyndrome HX HZ a b = 0 ∧ (a, b) ∉ checkRowSpace HX HZ)
    {d : ℕ} :
    d ≤ stabilizerMinDist (checkStabilizerSubgroup HX HZ) ↔
      ∀ a b : ι → ZMod 2, checkPairSyndrome HX HZ a b = 0 →
        (a, b) ∉ checkRowSpace HX HZ → d ≤ pauliSymplecticWeight a b := by
  cases nonempty_fintype r
  obtain ⟨a₀, b₀, hsyn₀, hnot₀⟩ := hne
  let U₀ : pauliGroup ι := ⟨pauliOpUnitary a₀ b₀, pauliOpUnitary_mem_pauliGroup a₀ b₀⟩
  have hneU : ∃ U : pauliGroup ι,
      U ∈ Subgroup.normalizer
        ((checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) : Set (pauliGroup ι)) ∧
      U ∉ Subgroup.center (pauliGroup ι) ⊔
        (checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) :=
    ⟨U₀,
     (mem_normalizer_checkStabilizerSubgroup_iff h hli).mpr (by simpa [U₀] using hsyn₀),
     by rw [mem_center_sup_checkStabilizerSubgroup_iff]; simpa [U₀] using hnot₀⟩
  rw [le_stabilizerMinDist_iff hneU]
  constructor
  · intro hd a b hsyn hnot
    let U : pauliGroup ι := ⟨pauliOpUnitary a b, pauliOpUnitary_mem_pauliGroup a b⟩
    have h1 := hd U
      ((mem_normalizer_checkStabilizerSubgroup_iff h hli).mpr (by simpa [U] using hsyn))
      (by rw [mem_center_sup_checkStabilizerSubgroup_iff]; simpa [U] using hnot)
    simpa [U] using h1
  · intro hd U hnorm hnot
    have hsyn := (mem_normalizer_checkStabilizerSubgroup_iff h hli).mp hnorm
    rw [mem_center_sup_checkStabilizerSubgroup_iff] at hnot
    exact (hd _ _ hsyn hnot).trans_eq (pauliWeight_def U).symm

end CheckStabilizer

end QuantumCode
