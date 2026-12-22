module

public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Multi-Qubit Pauli Groups

This module formalizes the general $n$-qubit Pauli group $P_n \le \mathrm{U}(2^n)$ on
computational-basis bitstrings `Fin n → Bool`, establishing its canonical parameterization
`ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ≃ ↥(pauliQubitGroup n)`, exact cardinality $4^{n + 1}$,
$2$-group structure, sitewise generators `pauliSiteX`, `pauliSiteY`, `pauliSiteZ` with
`Matrix.toEuclideanLin` bridges to `pauliXOp`, `pauliYOp`, `pauliZOp`, and canonical group
isomorphisms `pauliQubitGroup 1 ≃* pauliGroupOne` and `pauliQubitGroup 2 ≃* pauliGroupTwo`.

## Main declarations

- `QuantumInformation.pauliNMat`, `QuantumInformation.pauliNUnitary`: tensor-product $n$-qubit
  Pauli matrices $i^k \bigotimes_{j=0}^{n-1} P_{x_j, z_j}$ in $\mathrm{U}(2^n)$.
- `QuantumInformation.pauliQubitGroup`, `QuantumInformation.mem_pauliQubitGroup_iff`,
  `QuantumInformation.equivPauliQubitGroup`, `QuantumInformation.equivPauliQubitGroup_symm_apply`,
  `QuantumInformation.natCard_pauliQubitGroup`, `QuantumInformation.isPGroup_pauliQubitGroup`:
  the $n$-qubit Pauli group $P_n$ of order $4^{n + 1}$.
- `QuantumInformation.pauliSiteX`, `QuantumInformation.pauliSiteY`,
  `QuantumInformation.pauliSiteZ`, `QuantumInformation.toEuclideanLin_pauliSiteX`,
  `QuantumInformation.toEuclideanLin_pauliSiteY`, `QuantumInformation.toEuclideanLin_pauliSiteZ`,
  `QuantumInformation.pauliQubitGroup_eq_closure_sites`: sitewise generators and Hilbert-space
  bridges onto `QubitSpace n`.
- `QuantumInformation.pauliQubitGroupOneMulEquiv`,
  `QuantumInformation.coe_pauliQubitGroupOneMulEquiv_apply`,
  `QuantumInformation.coe_pauliQubitGroupOneMulEquiv_symm_apply`,
  `QuantumInformation.twoQubitIndexEquiv`, `QuantumInformation.twoQubitIndexEquiv_apply`,
  `QuantumInformation.pauliQubitGroupTwoMulEquiv`,
  `QuantumInformation.coe_pauliQubitGroupTwoMulEquiv_apply`,
  `QuantumInformation.coe_pauliQubitGroupTwoMulEquiv_symm_apply`: canonical group isomorphisms
  linking `pauliQubitGroup 1` with `pauliGroupOne` and `pauliQubitGroup 2` with `pauliGroupTwo`,
  together with explicit index-conjugation and generator-image evaluation lemmas.

## References

* Fabio Bagarello, Yanga Bavuma, Francesco G. Russo, *On the Pauli group on 2-qubits in
  dynamical systems with pseudofermions*, arXiv:2308.05185 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix MatrixGroups

namespace QuantumInformation

section MultiQubitPauliGroup

/-- Tensor-product $n$-qubit Pauli matrix $i^k \bigotimes_{i=0}^{n-1} P_{x_i, z_i}$ indexed by
computational-basis bitstrings `Fin n → Bool`. -/
@[expose]
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))

/-- Definitional entry formula for `pauliNMat`. -/
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl

/-- Scalar factorization of `pauliNMat k x z` as `pauliPhase k • pauliNMat 0 x z`. -/
lemma pauliNMat_eq_phase_smul {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext a b
  simp [pauliNMat_def]

@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]

/-- Product law for $n$-qubit Pauli matrices. -/
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring

@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH

/-- Every `pauliNMat k x z` lies in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]

/-- $n$-qubit Pauli matrix packaged in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩

@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl

@[simp]
lemma pauliNUnitary_zero_false_false {n : ℕ} :
    pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 :=
  Subtype.ext pauliNMat_zero_false_false

/-- Multiplication law for `pauliNUnitary`. -/
lemma pauliNUnitary_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      pauliNUnitary (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) :=
  Subtype.ext (pauliNMat_mul k₁ k₂ x₁ z₁ x₂ z₂)

/-- Inverse of `pauliNUnitary k x z` is `pauliNUnitary (-k) x z`. -/
lemma pauliNUnitary_inv {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z)⁻¹ = pauliNUnitary (-k) x z := by
  apply inv_eq_of_mul_eq_one_left
  rw [pauliNUnitary_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, neg_add_cancel, add_zero, Bool.xor_self,
    pauliNUnitary_zero_false_false]

private lemma pauliBitMat_colZero_eq_zero_iff (x z a : Bool) :
    pauliBitMat x z (finTwoEquiv.symm a) 0 = 0 ↔ a ≠ x := by
  cases x <;> cases z <;> cases a <;> simp [finTwoEquiv, Complex.I_ne_zero]

private lemma pauliBitMat_colOne_eq_bitSpin (x z : Bool) :
    pauliBitMat x z (finTwoEquiv.symm (!x)) 1 =
      (bitSpin z : ℂ) * pauliBitMat x z (finTwoEquiv.symm x) 0 := by
  cases x <;> cases z <;> simp [finTwoEquiv]

private lemma pauliNMat_injective_aux {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool)
    (h : pauliNMat k₁ x₁ z₁ = pauliNMat k₂ x₂ z₂) :
    k₁ = k₂ ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  classical
  have hx1_ne : ∀ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i)) 0 ≠ 0 :=
    fun i ↦ (pauliBitMat_colZero_eq_zero_iff (x₁ i) (z₁ i) (x₁ i)).not.mpr (fun hf ↦ hf rfl)
  have hprod1_ne : (∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i)) 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx1_ne i
  have hbase := congrFun (congrFun h x₁) (fun _ ↦ false)
  have h1_ne : pauliNMat k₁ x₁ z₁ x₁ (fun _ ↦ false) ≠ 0 := by
    rw [pauliNMat_def]
    exact mul_ne_zero (pauliPhase_ne_zero k₁) (by simpa [finTwoEquiv] using hprod1_ne)
  have h2_ne : pauliNMat k₂ x₂ z₂ x₁ (fun _ ↦ false) ≠ 0 := hbase ▸ h1_ne
  rw [pauliNMat_def] at h2_ne
  have hprod2_ne := right_ne_zero_of_mul h2_ne
  have hx : x₁ = x₂ := by
    funext i
    have hi := Finset.prod_ne_zero_iff.mp hprod2_ne i (Finset.mem_univ i)
    simp only [show finTwoEquiv.symm false = (0 : Fin 2) from rfl] at hi
    by_contra hne
    exact hi ((pauliBitMat_colZero_eq_zero_iff (x₂ i) (z₂ i) (x₁ i)).mpr hne)
  subst hx
  have hz : z₁ = z₂ := by
    funext j
    let a' := Function.update x₁ j (!x₁ j)
    let b' := Function.update (fun _ : Fin n ↦ false) j true
    have hshift := congrFun (congrFun h a') b'
    rw [pauliNMat_def, pauliNMat_def] at hshift
    have hprod_split : ∀ (z : Fin n → Bool),
        (∏ i : Fin n, pauliBitMat (x₁ i) (z i) (finTwoEquiv.symm (a' i))
          (finTwoEquiv.symm (b' i))) =
          (bitSpin (z j) : ℂ) *
            ∏ i : Fin n, pauliBitMat (x₁ i) (z i) (finTwoEquiv.symm (x₁ i)) 0 := by
      intro z
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : pauliBitMat (x₁ j) (z j) (finTwoEquiv.symm (a' j)) (finTwoEquiv.symm (b' j)) =
          (bitSpin (z j) : ℂ) * pauliBitMat (x₁ j) (z j) (finTwoEquiv.symm (x₁ j)) 0 := by
        simp only [a', b', Function.update_self, show finTwoEquiv.symm true = (1 : Fin 2) from rfl]
        exact pauliBitMat_colOne_eq_bitSpin (x₁ j) (z j)
      have hrest :
          (∏ i ∈ Finset.univ.erase j, pauliBitMat (x₁ i) (z i) (finTwoEquiv.symm (a' i))
            (finTwoEquiv.symm (b' i))) =
            ∏ i ∈ Finset.univ.erase j, pauliBitMat (x₁ i) (z i) (finTwoEquiv.symm (x₁ i)) 0 := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [a', b', Function.update_of_ne hij, show finTwoEquiv.symm false = (0 : Fin 2) from rfl]
      rw [hj, hrest, mul_assoc]
    rw [hprod_split z₁, hprod_split z₂] at hshift
    have hbase' :
        pauliPhase k₁ * ∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i)) 0 =
          pauliPhase k₂ * ∏ i : Fin n, pauliBitMat (x₁ i) (z₂ i) (finTwoEquiv.symm (x₁ i)) 0 := by
      simpa [pauliNMat_def, finTwoEquiv] using hbase
    have hspin : (bitSpin (z₁ j) : ℂ) * pauliNMat k₁ x₁ z₁ x₁ (fun _ ↦ false) =
        (bitSpin (z₂ j) : ℂ) * pauliNMat k₁ x₁ z₁ x₁ (fun _ ↦ false) := by
      rw [pauliNMat_def]
      calc (bitSpin (z₁ j) : ℂ) * (pauliPhase k₁ *
            ∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i))
              (finTwoEquiv.symm false))
          = pauliPhase k₁ * ((bitSpin (z₁ j) : ℂ) *
              ∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i)) 0) := by
            simp [finTwoEquiv]; ring
        _ = pauliPhase k₂ * ((bitSpin (z₂ j) : ℂ) *
              ∏ i : Fin n, pauliBitMat (x₁ i) (z₂ i) (finTwoEquiv.symm (x₁ i)) 0) := hshift
        _ = (bitSpin (z₂ j) : ℂ) * (pauliPhase k₂ *
              ∏ i : Fin n, pauliBitMat (x₁ i) (z₂ i) (finTwoEquiv.symm (x₁ i)) 0) := by ring
        _ = (bitSpin (z₂ j) : ℂ) * (pauliPhase k₁ *
              ∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i)) 0) := by
            rw [← hbase']
        _ = (bitSpin (z₂ j) : ℂ) * (pauliPhase k₁ *
              ∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i))
                (finTwoEquiv.symm false)) := rfl
    have hc := Complex.ofReal_injective (mul_right_cancel₀ h1_ne hspin)
    cases hz1 : z₁ j <;> cases hz2 : z₂ j <;> simp [hz1, hz2] at hc ⊢ <;> norm_num at hc
  subst hz
  rw [pauliNMat_def, pauliNMat_def] at hbase
  have hprod_fin :
      (∏ i : Fin n, pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (x₁ i))
        (finTwoEquiv.symm false)) ≠ 0 := by simpa [finTwoEquiv] using hprod1_ne
  exact ⟨pauliPhase_injective (mul_right_cancel₀ hprod_fin hbase), rfl, rfl⟩

/-- The parameterization `(k, x, z) ↦ pauliNUnitary k x z` is injective. -/
lemma pauliNUnitary_injective {n : ℕ} :
    Function.Injective
      (fun p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ↦ pauliNUnitary p.1 p.2.1 p.2.2) := by
  intro ⟨k₁, x₁, z₁⟩ ⟨k₂, x₂, z₂⟩ h
  obtain ⟨hk, hx, hz⟩ := pauliNMat_injective_aux k₁ k₂ x₁ z₁ x₂ z₂ (congrArg Subtype.val h)
  simp [hk, hx, hz]

/-- The $n$-qubit Pauli group $P_n \le \mathrm{U}(2^n)$ on computational-basis bitstrings
`Fin n → Bool`. -/
@[expose]
noncomputable def pauliQubitGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := Set.range
    (fun p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ↦ pauliNUnitary p.1 p.2.1 p.2.2)
  mul_mem' := by
    rintro _ _ ⟨⟨k₁, x₁, z₁⟩, rfl⟩ ⟨⟨k₂, x₂, z₂⟩, rfl⟩
    exact ⟨(k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i),
      fun i ↦ xor (x₁ i) (x₂ i), fun i ↦ xor (z₁ i) (z₂ i)),
      (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂).symm⟩
  one_mem' := ⟨⟨0, fun _ ↦ false, fun _ ↦ false⟩, pauliNUnitary_zero_false_false⟩
  inv_mem' := by
    rintro _ ⟨⟨k, x, z⟩, rfl⟩
    exact ⟨⟨-k, x, z⟩, (pauliNUnitary_inv k x z).symm⟩

lemma pauliNUnitary_mem_pauliQubitGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNUnitary k x z ∈ pauliQubitGroup n :=
  ⟨⟨k, x, z⟩, rfl⟩

/-- Exact membership characterization of the $n$-qubit Pauli group `pauliQubitGroup n`. -/
@[simp, grind =]
theorem mem_pauliQubitGroup_iff {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ pauliQubitGroup n ↔ ∃ k : ZMod 4, ∃ x z : Fin n → Bool, U = pauliNUnitary k x z :=
  ⟨fun ⟨⟨k, x, z⟩, h⟩ ↦ ⟨k, x, z, h.symm⟩, fun ⟨k, x, z, h⟩ ↦ ⟨⟨k, x, z⟩, h.symm⟩⟩

/-- Canonical bijection `ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ≃ ↥(pauliQubitGroup n)`. -/
@[expose]
noncomputable def equivPauliQubitGroup (n : ℕ) :
    ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ≃ ↥(pauliQubitGroup n) :=
  Equiv.ofBijective
    (fun p ↦ ⟨pauliNUnitary p.1 p.2.1 p.2.2, pauliNUnitary_mem_pauliQubitGroup p.1 p.2.1 p.2.2⟩)
    ⟨fun _ _ h ↦ pauliNUnitary_injective (congrArg Subtype.val h),
     fun ⟨_, h⟩ ↦
       let ⟨k, x, z, hk⟩ := mem_pauliQubitGroup_iff.mp h
       ⟨(k, x, z), Subtype.ext hk.symm⟩⟩

@[simp, grind =]
lemma equivPauliQubitGroup_apply {n : ℕ} (p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool)) :
    (equivPauliQubitGroup n p : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      pauliNUnitary p.1 p.2.1 p.2.2 :=
  rfl

/-- Inverse evaluation of `equivPauliQubitGroup` on `pauliNUnitary k x z`. -/
@[simp, grind =]
lemma equivPauliQubitGroup_symm_apply {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (equivPauliQubitGroup n).symm ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      (k, x, z) :=
  (equivPauliQubitGroup n).symm_apply_eq.mpr rfl

/-- The $n$-qubit Pauli group $P_n$ has order $4^{n + 1}$. -/
theorem natCard_pauliQubitGroup (n : ℕ) :
    Nat.card ↥(pauliQubitGroup n) = 4 ^ (n + 1) := by
  rw [← Nat.card_congr (equivPauliQubitGroup n), Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc 4 * (2 ^ n * 2 ^ n) = 4 * (2 * 2) ^ n := by rw [← mul_pow]
    _ = 4 ^ (n + 1) := by norm_num; ring

/-- The $n$-qubit Pauli group $P_n$ is a $2$-group. -/
theorem isPGroup_pauliQubitGroup (n : ℕ) : IsPGroup 2 ↥(pauliQubitGroup n) := by
  have : Finite ↥(pauliQubitGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_pauliQubitGroup]; positivity)
  exact IsPGroup.of_card (n := 2 * (n + 1)) (by
    rw [natCard_pauliQubitGroup, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl])

/-- Site-$i$ Pauli-$X$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)

lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl

/-- Site-$i$ Pauli-$Y$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)

lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl

/-- Site-$i$ Pauli-$Z$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)

lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl

lemma pauliSiteX_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteX i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _

lemma pauliSiteY_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteY i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _

lemma pauliSiteZ_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteZ i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _

private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]

/-- Bridge identifying `pauliSiteZ i` via `Matrix.toEuclideanLin` with `pauliZOp i`. -/
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]

/-- Bridge identifying `pauliSiteX i` via `Matrix.toEuclideanLin` with `pauliXOp i`. -/
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]

/-- Bridge identifying `pauliSiteY i` via `Matrix.toEuclideanLin` with `pauliYOp i`. -/
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]

/-- For every `0 < n`, the $n$-qubit Pauli group `pauliQubitGroup n` is generated by the sitewise
generators `{pauliSiteX i, pauliSiteY i, pauliSiteZ i}`. -/
theorem pauliQubitGroup_eq_closure_sites {n : ℕ} (hn : 0 < n) :
    pauliQubitGroup n = Subgroup.closure
      ((Set.range (pauliSiteX (n := n)) ∪ Set.range (pauliSiteY (n := n))) ∪
        Set.range (pauliSiteZ (n := n))) := by
  classical
  let S : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    (Set.range (pauliSiteX (n := n)) ∪ Set.range (pauliSiteY (n := n))) ∪
      Set.range (pauliSiteZ (n := n))
  change pauliQubitGroup n = Subgroup.closure S
  refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr ?_)
  · let i₀ : Fin n := ⟨0, hn⟩
    have hI_eq : pauliSiteZ i₀ * pauliSiteX i₀ * pauliSiteY i₀ =
        pauliNUnitary (n := n) 1 (fun _ ↦ false) (fun _ ↦ false) := by
      simp only [pauliSiteZ_def, pauliSiteX_def, pauliSiteY_def, pauliNUnitary_mul]
      have h1 : ∀ j : Fin n, pauliMulPhase false (Function.update (fun _ ↦ false) i₀ true j)
          (Function.update (fun _ ↦ false) i₀ true j) false =
          if j = i₀ then (1 : ZMod 4) else 0 := by
        intro j; by_cases hj : j = i₀ <;> simp [hj]
      have h2 : ∀ j : Fin n,
          pauliMulPhase (false ^^ Function.update (fun _ ↦ false) i₀ true j)
            (Function.update (fun _ ↦ false) i₀ true j ^^ false)
            (Function.update (fun _ ↦ false) i₀ true j)
            (Function.update (fun _ ↦ false) i₀ true j) = 0 := by
        intro j; by_cases hj : j = i₀ <;> simp [hj]
      simp_rw [h1, h2, Finset.sum_ite_eq', Finset.sum_const_zero, zero_add, add_zero]
      rw [show (if i₀ ∈ Finset.univ then (1 : ZMod 4) else 0) = 1 from by simp]
      congr 1 <;> funext j <;> by_cases hj : j = i₀ <;> simp [hj]
    let pI := pauliNUnitary (n := n) 1 (fun _ ↦ false) (fun _ ↦ false)
    have hpI : pI ∈ Subgroup.closure S := by
      dsimp only [pI]
      rw [← hI_eq]
      exact (Subgroup.closure S).mul_mem ((Subgroup.closure S).mul_mem
        (Subgroup.subset_closure (Or.inr ⟨i₀, rfl⟩))
        (Subgroup.subset_closure (Or.inl (Or.inl ⟨i₀, rfl⟩))))
        (Subgroup.subset_closure (Or.inl (Or.inr ⟨i₀, rfl⟩)))
    have hphase : ∀ m : ZMod 4,
        pauliNUnitary (n := n) m (fun _ ↦ false) (fun _ ↦ false) ∈ Subgroup.closure S := by
      intro m
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 :=
        match m with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))
      rcases hm with rfl | rfl | rfl | rfl
      · simpa only [pauliNUnitary_zero_false_false] using (Subgroup.closure S).one_mem
      · exact hpI
      · have h2 : pI * pI = pauliNUnitary (n := n) 2 (fun _ ↦ false) (fun _ ↦ false) := by
          dsimp only [pI]
          rw [pauliNUnitary_mul]
          simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero,
            Bool.false_xor]
          rfl
        rw [← h2]; exact (Subgroup.closure S).mul_mem hpI hpI
      · have h3 : pI⁻¹ = pauliNUnitary (n := n) 3 (fun _ ↦ false) (fun _ ↦ false) := by
          dsimp only [pI]
          rw [pauliNUnitary_inv]
          rfl
        rw [← h3]; exact (Subgroup.closure S).inv_mem hpI
    have hsingle : ∀ (i : Fin n) (xb zb : Bool),
        pauliNUnitary (n := n) 0 (if xb then Function.update (fun _ ↦ false) i true
          else fun _ ↦ false)
          (if zb then Function.update (fun _ ↦ false) i true else fun _ ↦ false) ∈
          Subgroup.closure S := by
      intro i xb zb
      cases xb <;> cases zb
      · change pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) ∈ Subgroup.closure S
        rw [pauliNUnitary_zero_false_false]
        exact (Subgroup.closure S).one_mem
      · exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    have hsupp : ∀ (s : Finset (Fin n)) (x z : Fin n → Bool),
        (∀ j ∉ s, x j = false ∧ z j = false) →
        ∃ k : ZMod 4, pauliNUnitary k x z ∈ Subgroup.closure S := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x z hs
        have hx : x = fun _ ↦ false := funext fun j ↦ (hs j (Finset.notMem_empty j)).1
        have hz : z = fun _ ↦ false := funext fun j ↦ (hs j (Finset.notMem_empty j)).2
        subst hx hz
        exact ⟨0, hphase 0⟩
      | insert i s his ih =>
        intro x z hs
        let x' := Function.update x i false
        let z' := Function.update z i false
        obtain ⟨k₀, hk₀⟩ := ih x' z' fun j hj ↦ by
          by_cases hji : j = i
          · simp [x', z', hji]
          · simp only [x', z', Function.update_of_ne hji]
            exact hs j fun hmem ↦ hj ((Finset.mem_insert.mp hmem).resolve_left hji)
        let sx := if x i then Function.update (fun _ : Fin n ↦ false) i true else fun _ ↦ false
        let sz := if z i then Function.update (fun _ : Fin n ↦ false) i true else fun _ ↦ false
        refine ⟨k₀ + 0 + ∑ j : Fin n, pauliMulPhase (x' j) (z' j) (sx j) (sz j), ?_⟩
        have hmul : pauliNUnitary k₀ x' z' * pauliNUnitary 0 sx sz = pauliNUnitary
            (k₀ + 0 + ∑ j : Fin n, pauliMulPhase (x' j) (z' j) (sx j) (sz j)) x z := by
          rw [pauliNUnitary_mul]
          congr 1 <;> funext j <;> by_cases hji : j = i
          · subst hji; cases hx : x j <;> simp [x', sx, hx]
          · cases hx : x i <;> simp [x', sx, hji, hx]
          · subst hji; cases hz : z j <;> simp [z', sz, hz]
          · cases hz : z i <;> simp [z', sz, hji, hz]
        rw [← hmul]
        exact (Subgroup.closure S).mul_mem hk₀ (hsingle i (x i) (z i))
    intro U hU
    obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hU
    obtain ⟨m, hm⟩ := hsupp Finset.univ x z fun j hj ↦ absurd (Finset.mem_univ j) hj
    have hmul : pauliNUnitary (n := n) (k - m) (fun _ ↦ false) (fun _ ↦ false) *
        pauliNUnitary m x z = pauliNUnitary k x z := by
      rw [pauliNUnitary_mul]
      simp_rw [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor,
        sub_add_cancel]
    rw [← hmul]
    exact (Subgroup.closure S).mul_mem (hphase (k - m)) hm
  · rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact pauliSiteX_mem_pauliQubitGroup i
    · exact pauliSiteY_mem_pauliQubitGroup i
    · exact pauliSiteZ_mem_pauliQubitGroup i

/-- Reindexing `pauliNMat k x z` (`n = 1`) along `singleQubitIndexEquiv` yields
`pauliOneMat k (x 0) (z 0)`. -/
lemma reindex_singleQubitIndexEquiv_pauliNMat (k : ZMod 4) (x z : Fin 1 → Bool) :
    Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv (pauliNMat k x z) =
      pauliOneMat k (x 0) (z 0) := by
  ext i j
  change pauliNMat k x z (singleQubitIndexEquiv.symm i) (singleQubitIndexEquiv.symm j) = _
  rw [pauliNMat_def, Fin.prod_univ_one, pauliOneMat_def, Matrix.smul_apply, smul_eq_mul]
  congr 2 <;> simp [singleQubitIndexEquiv_symm_apply]

/-- Canonical group isomorphism `↥(pauliQubitGroup 1) ≃* ↥pauliGroupOne` acting by
conjugating matrix indices via `singleQubitIndexEquiv`. -/
@[expose]
noncomputable def pauliQubitGroupOneMulEquiv : ↥(pauliQubitGroup 1) ≃* ↥pauliGroupOne where
  toFun U := ⟨⟨Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv
      (U.val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
    obtain ⟨k, x, z, hU⟩ := mem_pauliQubitGroup_iff.mp U.property
    have hmat : Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv
          (U.val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = pauliOneMat k (x 0) (z 0) := by
      rw [← reindex_singleQubitIndexEquiv_pauliNMat k x z]
      exact congrArg (fun u : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
        Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv u.val) hU
    rw [hmat]
    exact pauliOneMat_mem_unitaryGroup k (x 0) (z 0)⟩, by
    obtain ⟨k, x, z, hU⟩ := mem_pauliQubitGroup_iff.mp U.property
    have hmat : Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv
          (U.val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = pauliOneMat k (x 0) (z 0) := by
      rw [← reindex_singleQubitIndexEquiv_pauliNMat k x z]
      exact congrArg (fun u : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
        Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv u.val) hU
    rw [mem_pauliGroupOne_iff]
    exact ⟨k, x 0, z 0, Subtype.ext hmat⟩⟩
  invFun V := ⟨⟨(Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm
      (V.val : Matrix (Fin 2) (Fin 2) ℂ), by
    obtain ⟨k, x, z, hV⟩ := mem_pauliGroupOne_iff.mp V.property
    have hmat : (Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm
          (V.val : Matrix (Fin 2) (Fin 2) ℂ) = pauliNMat k (fun _ ↦ x) (fun _ ↦ z) := by
      rw [(Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm_apply_eq,
        reindex_singleQubitIndexEquiv_pauliNMat, hV, coe_pauliOneUnitary]
    rw [hmat]
    exact pauliNMat_mem_unitaryGroup k (fun _ ↦ x) (fun _ ↦ z)⟩, by
    obtain ⟨k, x, z, hV⟩ := mem_pauliGroupOne_iff.mp V.property
    have hmat : (Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm
          (V.val : Matrix (Fin 2) (Fin 2) ℂ) = pauliNMat k (fun _ ↦ x) (fun _ ↦ z) := by
      rw [(Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm_apply_eq,
        reindex_singleQubitIndexEquiv_pauliNMat, hV, coe_pauliOneUnitary]
    rw [mem_pauliQubitGroup_iff]
    exact ⟨k, fun _ ↦ x, fun _ ↦ z, Subtype.ext hmat⟩⟩
  left_inv U := Subtype.ext (Subtype.ext
    ((Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm_apply_apply _))
  right_inv V := Subtype.ext (Subtype.ext
    ((Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).apply_symm_apply _))
  map_mul' U V := Subtype.ext (Subtype.ext
    (map_mul (Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv) _ _))

/-- Matrix action of `pauliQubitGroupOneMulEquiv`: conjugation by `singleQubitIndexEquiv`. -/
@[simp, grind =]
lemma coe_pauliQubitGroupOneMulEquiv_apply (U : ↥(pauliQubitGroup 1)) :
    ((pauliQubitGroupOneMulEquiv U : ↥pauliGroupOne) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv
        (U.val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :=
  rfl

/-- Inverse matrix action of `pauliQubitGroupOneMulEquiv`. -/
@[simp, grind =]
lemma coe_pauliQubitGroupOneMulEquiv_symm_apply (V : ↥pauliGroupOne) :
    ((pauliQubitGroupOneMulEquiv.symm V : ↥(pauliQubitGroup 1)) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv).symm
        (V.val : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- Evaluation of `pauliQubitGroupOneMulEquiv` on `pauliNUnitary k x z`. -/
@[simp, grind =]
lemma pauliQubitGroupOneMulEquiv_pauliNUnitary (k : ZMod 4) (x z : Fin 1 → Bool) :
    pauliQubitGroupOneMulEquiv
        ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      ⟨pauliOneUnitary k (x 0) (z 0), pauliOneUnitary_mem_pauliGroupOne k (x 0) (z 0)⟩ := by
  apply Subtype.ext; apply Subtype.ext
  exact reindex_singleQubitIndexEquiv_pauliNMat k x z

/-- Evaluation of `pauliQubitGroupOneMulEquiv.symm` on `pauliOneUnitary k x z`. -/
@[simp, grind =]
lemma pauliQubitGroupOneMulEquiv_symm_pauliOneUnitary (k : ZMod 4) (x z : Bool) :
    pauliQubitGroupOneMulEquiv.symm
        ⟨pauliOneUnitary k x z, pauliOneUnitary_mem_pauliGroupOne k x z⟩ =
      ⟨pauliNUnitary k (fun _ ↦ x) (fun _ ↦ z),
        pauliNUnitary_mem_pauliQubitGroup k (fun _ ↦ x) (fun _ ↦ z)⟩ := by
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext; apply Subtype.ext
  exact (reindex_singleQubitIndexEquiv_pauliNMat k (fun _ ↦ x) (fun _ ↦ z)).symm

@[simp]
lemma pauliQubitGroupOneMulEquiv_pauliSiteX :
    pauliQubitGroupOneMulEquiv
        ⟨pauliSiteX (0 : Fin 1), pauliSiteX_mem_pauliQubitGroup (0 : Fin 1)⟩ =
      ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩ := by
  apply Subtype.ext; apply Subtype.ext
  exact reindex_singleQubitIndexEquiv_pauliNMat 0 _ _

@[simp]
lemma pauliQubitGroupOneMulEquiv_pauliSiteY :
    pauliQubitGroupOneMulEquiv
        ⟨pauliSiteY (0 : Fin 1), pauliSiteY_mem_pauliQubitGroup (0 : Fin 1)⟩ =
      ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ := by
  apply Subtype.ext; apply Subtype.ext
  exact reindex_singleQubitIndexEquiv_pauliNMat 0 _ _

@[simp]
lemma pauliQubitGroupOneMulEquiv_pauliSiteZ :
    pauliQubitGroupOneMulEquiv
        ⟨pauliSiteZ (0 : Fin 1), pauliSiteZ_mem_pauliQubitGroup (0 : Fin 1)⟩ =
      ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩ := by
  apply Subtype.ext; apply Subtype.ext
  exact reindex_singleQubitIndexEquiv_pauliNMat 0 _ _

/-- Canonical bijection between two-qubit bitstrings `Fin 2 → Bool` and `Fin 4`. -/
@[expose]
def twoQubitIndexEquiv : (Fin 2 → Bool) ≃ Fin 4 :=
  (({ toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl } : (Fin 2 → Bool) ≃ Bool × Bool).trans
    (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm)).trans finTwoProdEquiv

/-- Definitional expansion of `twoQubitIndexEquiv`. -/
lemma twoQubitIndexEquiv_def :
    twoQubitIndexEquiv =
      (({ toFun := fun f ↦ (f 0, f 1)
          invFun := fun p ↦ ![p.1, p.2]
          left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
          right_inv := fun _ ↦ rfl } : (Fin 2 → Bool) ≃ Bool × Bool).trans
        (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm)).trans finTwoProdEquiv :=
  rfl

/-- Evaluation of `twoQubitIndexEquiv` sending $f \mapsto \pi_2(f(0), f(1))$. -/
@[simp, grind =]
lemma twoQubitIndexEquiv_apply (f : Fin 2 → Bool) :
    twoQubitIndexEquiv f = finTwoProdEquiv (finTwoEquiv.symm (f 0), finTwoEquiv.symm (f 1)) :=
  rfl

/-- Entrywise evaluation of `twoQubitIndexEquiv.symm`. -/
@[simp, grind =]
lemma twoQubitIndexEquiv_symm_apply (r : Fin 4) (s : Fin 2) :
    twoQubitIndexEquiv.symm r s =
      finTwoEquiv (if s = 0 then (finTwoProdEquiv.symm r).1 else (finTwoProdEquiv.symm r).2) := by
  fin_cases s <;> dsimp [twoQubitIndexEquiv] <;> rfl

/-- Reindexing `pauliNMat k x z` (`n = 2`) along `twoQubitIndexEquiv` yields the reindexed
Kronecker product `pauliOneMat k (x 0) (z 0) ⊗_{π₂} pauliOneMat 0 (x 1) (z 1)`. -/
lemma reindex_twoQubitIndexEquiv_pauliNMat (k : ZMod 4) (x z : Fin 2 → Bool) :
    Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv (pauliNMat k x z) =
      PaperLib.Matrix.kroneckerReindex (pauliOneMat k (x 0) (z 0))
        (pauliOneMat 0 (x 1) (z 1)) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective j
  change pauliNMat k x z (twoQubitIndexEquiv.symm (finProdFinEquiv (i₁, i₂)))
      (twoQubitIndexEquiv.symm (finProdFinEquiv (j₁, j₂))) = _
  rw [pauliNMat_def, Fin.prod_univ_two, PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
    pauliOneMat_def, pauliOneMat_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, pauliPhase_zero, one_mul]
  simp only [twoQubitIndexEquiv_symm_apply, finTwoProdEquiv_def, Equiv.symm_apply_apply]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by simp
  simp only [ite_true, h10, ite_false]
  ring

/-- Canonical group isomorphism `↥(pauliQubitGroup 2) ≃* ↥pauliGroupTwo` acting by
conjugating matrix indices via `twoQubitIndexEquiv`. -/
@[expose]
noncomputable def pauliQubitGroupTwoMulEquiv : ↥(pauliQubitGroup 2) ≃* ↥pauliGroupTwo where
  toFun U := ⟨⟨Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv
      (U.val : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ), by
    obtain ⟨k, x, z, hU⟩ := mem_pauliQubitGroup_iff.mp U.property
    have hmat : Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv
          (U.val : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        PaperLib.Matrix.kroneckerReindex (pauliOneMat k (x 0) (z 0))
          (pauliOneMat 0 (x 1) (z 1)) := by
      rw [← reindex_twoQubitIndexEquiv_pauliNMat k x z]
      exact congrArg (fun u : Matrix.unitaryGroup (Fin 2 → Bool) ℂ ↦
        Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv u.val) hU
    rw [hmat, Matrix.det_kroneckerReindex, pauliOneMat_det_sq, pauliOneMat_det_sq, one_mul]⟩, by
    obtain ⟨k, x, z, hU⟩ := mem_pauliQubitGroup_iff.mp U.property
    have hmat : Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv
          (U.val : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        PaperLib.Matrix.kroneckerReindex (pauliOneMat k (x 0) (z 0))
          (pauliOneMat 0 (x 1) (z 1)) := by
      rw [← reindex_twoQubitIndexEquiv_pauliNMat k x z]
      exact congrArg (fun u : Matrix.unitaryGroup (Fin 2 → Bool) ℂ ↦
        Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv u.val) hU
    exact mem_pauliGroupTwo_iff.mpr
      ⟨⟨pauliOneUnitary k (x 0) (z 0), pauliOneUnitary_mem_pauliGroupOne _ _ _⟩,
        ⟨pauliOneUnitary 0 (x 1) (z 1), pauliOneUnitary_mem_pauliGroupOne _ _ _⟩, hmat⟩⟩
  invFun g := ⟨⟨(Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm
      (g.val : Matrix (Fin 4) (Fin 4) ℂ), by
    obtain ⟨U, V, hUV⟩ := mem_pauliGroupTwo_iff.mp g.property
    obtain ⟨k₁, x₁, z₁, hkU⟩ := mem_pauliGroupOne_iff.mp U.property
    obtain ⟨k₂, x₂, z₂, hkV⟩ := mem_pauliGroupOne_iff.mp V.property
    have hmat : (Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm
          (g.val : Matrix (Fin 4) (Fin 4) ℂ) = pauliNMat (k₁ + k₂) ![x₁, x₂] ![z₁, z₂] := by
      rw [(Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm_apply_eq,
        reindex_twoQubitIndexEquiv_pauliNMat, hUV, hkU, hkV, coe_pauliOneUnitary,
        coe_pauliOneUnitary]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pauliOneMat_def,
        PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul,
        pauliPhase_add, smul_smul, pauliPhase_zero, one_smul,
        mul_comm (pauliPhase k₁) (pauliPhase k₂)]
    rw [hmat]
    exact pauliNMat_mem_unitaryGroup _ _ _⟩, by
    obtain ⟨U, V, hUV⟩ := mem_pauliGroupTwo_iff.mp g.property
    obtain ⟨k₁, x₁, z₁, hkU⟩ := mem_pauliGroupOne_iff.mp U.property
    obtain ⟨k₂, x₂, z₂, hkV⟩ := mem_pauliGroupOne_iff.mp V.property
    have hmat : (Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm
          (g.val : Matrix (Fin 4) (Fin 4) ℂ) = pauliNMat (k₁ + k₂) ![x₁, x₂] ![z₁, z₂] := by
      rw [(Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm_apply_eq,
        reindex_twoQubitIndexEquiv_pauliNMat, hUV, hkU, hkV, coe_pauliOneUnitary,
        coe_pauliOneUnitary]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pauliOneMat_def,
        PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul,
        pauliPhase_add, smul_smul, pauliPhase_zero, one_smul,
        mul_comm (pauliPhase k₁) (pauliPhase k₂)]
    exact mem_pauliQubitGroup_iff.mpr ⟨k₁ + k₂, ![x₁, x₂], ![z₁, z₂], Subtype.ext hmat⟩⟩
  left_inv U := Subtype.ext (Subtype.ext
    ((Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm_apply_apply _))
  right_inv g := Subtype.ext (Subtype.ext
    ((Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).apply_symm_apply _))
  map_mul' U V := Subtype.ext (Subtype.ext
    (map_mul (Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv) _ _))

/-- Matrix action of `pauliQubitGroupTwoMulEquiv`: conjugation by `twoQubitIndexEquiv`. -/
@[simp, grind =]
lemma coe_pauliQubitGroupTwoMulEquiv_apply (U : ↥(pauliQubitGroup 2)) :
    ((pauliQubitGroupTwoMulEquiv U : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv
        (U.val : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
  rfl

/-- Inverse matrix action of `pauliQubitGroupTwoMulEquiv`. -/
@[simp, grind =]
lemma coe_pauliQubitGroupTwoMulEquiv_symm_apply (g : ↥pauliGroupTwo) :
    ((pauliQubitGroupTwoMulEquiv.symm g : ↥(pauliQubitGroup 2)) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (Matrix.reindexRingEquiv ℂ twoQubitIndexEquiv).symm
        (g.val : Matrix (Fin 4) (Fin 4) ℂ) :=
  rfl

/-- Evaluation of `pauliQubitGroupTwoMulEquiv` on `pauliNUnitary k x z`. -/
@[simp, grind =]
lemma pauliQubitGroupTwoMulEquiv_pauliNUnitary (k : ZMod 4) (x z : Fin 2 → Bool) :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      ⟨leftPauliOneHom ⟨pauliOneUnitary k (x 0) (z 0),
          pauliOneUnitary_mem_pauliGroupOne k (x 0) (z 0)⟩ *
        rightPauliOneHom ⟨pauliOneUnitary 0 (x 1) (z 1),
          pauliOneUnitary_mem_pauliGroupOne 0 (x 1) (z 1)⟩,
        pauliGroupTwo.mul_mem (le_pauliGroupTwo_left ⟨_, rfl⟩)
          (le_pauliGroupTwo_right ⟨_, rfl⟩)⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]
  dsimp only
  rw [coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat,
    Matrix.SpecialLinearGroup.coe_mul, coe_leftPauliOneHom, coe_rightPauliOneHom,
    coe_pauliOneUnitary, coe_pauliOneUnitary, ← PaperLib.Matrix.kroneckerReindex_mul, mul_one,
    one_mul]

/-- Evaluation of `pauliQubitGroupTwoMulEquiv.symm` on a product
`leftPauliOneHom U * rightPauliOneHom V`. -/
@[simp, grind =]
lemma pauliQubitGroupTwoMulEquiv_symm_mul_pauliOneUnitary (k₁ k₂ : ZMod 4)
    (x₁ z₁ x₂ z₂ : Bool) :
    pauliQubitGroupTwoMulEquiv.symm
        ⟨leftPauliOneHom ⟨pauliOneUnitary k₁ x₁ z₁,
            pauliOneUnitary_mem_pauliGroupOne k₁ x₁ z₁⟩ *
          rightPauliOneHom ⟨pauliOneUnitary k₂ x₂ z₂,
            pauliOneUnitary_mem_pauliGroupOne k₂ x₂ z₂⟩,
          pauliGroupTwo.mul_mem (le_pauliGroupTwo_left ⟨_, rfl⟩)
            (le_pauliGroupTwo_right ⟨_, rfl⟩)⟩ =
      ⟨pauliNUnitary (k₁ + k₂) ![x₁, x₂] ![z₁, z₂],
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]
  dsimp only
  rw [coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat,
    Matrix.SpecialLinearGroup.coe_mul, coe_leftPauliOneHom, coe_rightPauliOneHom,
    coe_pauliOneUnitary, coe_pauliOneUnitary, ← PaperLib.Matrix.kroneckerReindex_mul, mul_one,
    one_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pauliOneMat_def,
    PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul, pauliPhase_add,
    smul_smul, pauliPhase_zero, one_smul, mul_comm (pauliPhase k₁) (pauliPhase k₂)]

@[simp]
lemma pauliQubitGroupTwoMulEquiv_pauliSiteX_zero :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliSiteX (0 : Fin 2), pauliSiteX_mem_pauliQubitGroup (0 : Fin 2)⟩ =
      ⟨leftPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
        le_pauliGroupTwo_left ⟨_, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]; dsimp only
  rw [pauliSiteX_def, coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat]
  simp [coe_pauliXU, pauliOneMat_def]

@[simp]
lemma pauliQubitGroupTwoMulEquiv_pauliSiteY_zero :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliSiteY (0 : Fin 2), pauliSiteY_mem_pauliQubitGroup (0 : Fin 2)⟩ =
      ⟨leftPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩,
        le_pauliGroupTwo_left ⟨_, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]; dsimp only
  rw [pauliSiteY_def, coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat]
  simp [coe_pauliYU, pauliOneMat_def]

@[simp]
lemma pauliQubitGroupTwoMulEquiv_pauliSiteZ_zero :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliSiteZ (0 : Fin 2), pauliSiteZ_mem_pauliQubitGroup (0 : Fin 2)⟩ =
      ⟨leftPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
        le_pauliGroupTwo_left ⟨_, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]; dsimp only
  rw [pauliSiteZ_def, coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat]
  simp [coe_pauliZU, pauliOneMat_def]

@[simp]
lemma pauliQubitGroupTwoMulEquiv_pauliSiteX_one :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliSiteX (1 : Fin 2), pauliSiteX_mem_pauliQubitGroup (1 : Fin 2)⟩ =
      ⟨rightPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
        le_pauliGroupTwo_right ⟨_, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]; dsimp only
  rw [pauliSiteX_def, coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat]
  simp [coe_pauliXU, pauliOneMat_def]

@[simp]
lemma pauliQubitGroupTwoMulEquiv_pauliSiteY_one :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliSiteY (1 : Fin 2), pauliSiteY_mem_pauliQubitGroup (1 : Fin 2)⟩ =
      ⟨rightPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩,
        le_pauliGroupTwo_right ⟨_, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]; dsimp only
  rw [pauliSiteY_def, coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat]
  simp [coe_pauliYU, pauliOneMat_def]

@[simp]
lemma pauliQubitGroupTwoMulEquiv_pauliSiteZ_one :
    pauliQubitGroupTwoMulEquiv
        ⟨pauliSiteZ (1 : Fin 2), pauliSiteZ_mem_pauliQubitGroup (1 : Fin 2)⟩ =
      ⟨rightPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
        le_pauliGroupTwo_right ⟨_, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_pauliQubitGroupTwoMulEquiv_apply]; dsimp only
  rw [pauliSiteZ_def, coe_pauliNUnitary, reindex_twoQubitIndexEquiv_pauliNMat]
  simp [coe_pauliZU, pauliOneMat_def]

end MultiQubitPauliGroup

end QuantumInformation
